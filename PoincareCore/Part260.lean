/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.UniformApproximation
import PoincareCore.Part255
import PoincareCore.Part256
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => TangentSpace
local notation:max "Qd" => NormedAddCommGroup
local notation:max "Qe" => ContMDiffOn
local notation:max "Qf" => ContinuousOn
local notation:max "Qg" => ChartedSpace
local notation:max "Qh" => ContDiffOn
local notation:max "Qi" => IsManifold
local notation:max "Qj" => NormedSpace
local notation:max "Qk" => OpenPartialHomeomorph
local notation:max "Ql" => IntervalIntegrable
local notation:max "Qm" => HasDerivAt
local notation:max "Qn" => HasDerivWithinAt
local notation:max "Qo" => MDifferentiableAt
local notation:max "Qp" => ContMDiff
local notation:max "Qq" => MeasurableSpace
local notation:max "Qr" => UniqueDiffOn
local notation:max "Qs" => IsCompact
local notation:max "Qt" => TangentBundle
local notation:max "Qu" => AddCircle
local notation:max "Qv" => ConnectedSpace
local notation:max "Qw" => PreconnectedSpace
local notation:max "Qx" => BorelSpace
local notation:max "Qy" => Continuous
local notation:max "Qz" => PartialDiffeomorph
local notation:max "Ja" => TendstoLocallyUniformly
local notation:max "Jb" => CompleteSpace
local notation:max "Jc" => HasCompactSupport
local notation:max "Jd" => InnerProductSpace
local notation:max "Je" => ContDiff
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology Bundle BigOperators
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  [Qq M] [Qx M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qv M]
private theorem yDg
    {g : RiemannianMetric n M} (D : aO g) (x : M)
    (hflat : D.iQ x = 0) (v w : Qc (𝓡 n) x) :
    D.e4 x v w = 0 := by
  classical
  have hdiag (a : Qc (𝓡 n) x) : D.e4 x a a = 0 := by
    have h := D.bxt x a
    rw [hflat, mul_zero, zero_mul] at h
    exact abs_nonpos_iff.mp h
  let b := g.orthonormalBasis x
  let B := ∑ i, D.a3N x (b i) (b i)
  have hB (a c : Qc (𝓡 n) x) : B a c = D.e4 x a c := by
    simp only [B, LinearMap.sum_apply,
      aO.bEt, aO.e4, b]
  have h := hdiag (v + w)
  rw [← hB] at h
  simp only [map_add, LinearMap.add_apply, hB, hdiag, D.ena x w v] at h
  linarith
private theorem yDh
    {g : RiemannianMetric n M} (D : aO g) (φ : M → ℝ) (c : ℝ)
    (aze : ∀ x (v w : Qc (𝓡 n) x),
      D.k8 φ x v w = c * g.inner x v w) (x : M) :
    D.laplacian φ x = (n : ℝ) * c := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hb (i : Fin (Module.finrank ℝ (Qc (𝓡 n) x))) :
      g.inner x (g.orthonormalBasis x i) (g.orthonormalBasis x i) = 1 :=
    (g.orthonormalBasis x).inner_eq_one i
  have hdim : Module.finrank ℝ (Qc (𝓡 n) x) = n := finrank_euclideanSpace_fin
  simp only [aO.laplacian, aze, hb, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hdim]
theorem bY.yDi
    {J : Set ℝ} (F : bY n M J) {f : M × ℝ → ℝ} {t : ℝ} (ht : t < 0)
    (hc : mC (F.metric t))
    (hf : Qp (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => f (x, t)))
    (adR : ∀ x (v w : Qc (𝓡 n) x),
      (F.connection t).e4 x v w + (F.connection t).k8 (fun y => f (y, t)) x v w +
        (1 / (2 * t)) * (F.metric t).inner x v w = 0)
    (hzero : ∀ x, F.dVE f t x = 0)
    (hflat : ∀ x, (F.connection t).iQ x = 0) :
    (∫ x, (-t) ^ (-(n : ℝ) / 2) * Real.exp (-f (x, t))
      ∂(F.metric t).e6) = bFY n := by
  let g := F.metric t
  let D := F.connection t
  let φ := fun x => f (x, t)
  have asQ (x : M) (v w : Qc (𝓡 n) x) : D.e4 x v w = 0 :=
    yDg D x (hflat x) v w
  have hscalar (x : M) : D.aF x = 0 := by
    simp only [aO.aF, asQ, Finset.sum_const_zero]
  have hcoeff : (1 : ℝ) / (2 * t) = -(1 / (2 * (-t))) := by
    simp only [mul_neg, one_div, inv_neg, neg_neg]
  have aze (x : M) (v w : Qc (𝓡 n) x) :
      D.k8 φ x v w = (1 / (2 * (-t))) * g.inner x v w := by
    have h := adR x v w
    rw [asQ, hcoeff] at h
    dsimp only [D, g, φ]
    linarith
  have ab7 (x : M) : D.laplacian φ x = (n : ℝ) / (2 * (-t)) := by
    rw [yDh D φ (1 / (2 * (-t))) aze x]
    ring
  have oR (x : M) : φ x = (-t) * g.inner x (D.gradient φ x) (D.gradient φ x) := by
    have h := hzero x
    change -t * (2 * D.laplacian φ x - g.inner x (D.gradient φ x) (D.gradient φ x) +
      D.aF x) + φ x - n = 0 at h
    rw [ab7, hscalar] at h
    have hn : (-t) * (2 * ((n : ℝ) / (2 * (-t)))) = n := by
      field_simp [ne_of_lt ht]
    nlinarith [hn]
  let A : dro (n := n) (M := M) :=
    { metric := g
      connection := D
      complete := hc
      potential := φ
      tau := -t
      ai5 := neg_pos.mpr ht
      dVB := hf
      jgK := aze
      gradient_eq := oR
      flat := hflat }
  obtain ⟨e, he, hp, hm⟩ := A.yDj
  exact hm
namespace ahf
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space d5.measurableSpace d5.borelSpace
  d5.abd
variable {K : oz n M} {S : afq K}
theorem yz3
    (G : ahf S) (P : agf K)
    {l : G.limit.carrier.carrier × ℝ → ℝ}
    (hl : Qe ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ l (univ ×ˢ Ioi (0 : ℝ)))
    (hlim : TendstoLocallyUniformlyOn
      (fun k z => G.aA5 k z.1 z.2) l atTop (univ ×ˢ Ioi (0 : ℝ)))
    (adR : ∀ t < 0, ∀ x : G.limit.carrier.carrier, ∀ v w : Qc (𝓡 n) x,
      (G.limit.flow.connection t).e4 x v w +
        (G.limit.flow.connection t).k8 (fun y => l (y, -t)) x v w +
        (1 / (2 * t)) * (G.limit.flow.metric t).inner x v w = 0)
    (hzero : ∀ t < 0, ∀ x : G.limit.carrier.carrier,
      G.limit.flow.dVE (fun z => l (z.1, -z.2)) t x = 0) :
    ∀ t < 0, ∃ x : G.limit.carrier.carrier,
      (G.limit.flow.connection t).iQ x ≠ 0 := by
  classical
  let : Qv G.limit.carrier.carrier :=
    { isPreconnected_univ := G.limit.carrier.connected.isPreconnected
      toNonempty := ⟨G.limit.base⟩ }
  obtain ⟨V, hV0, hVE, al5⟩ := G.mc1 P
    hl.continuousOn hlim
  intro t ht
  by_contra hflat
  push Not at hflat
  have hf : Qp (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => l (x, -t)) :=
    contMDiffOn_univ.mp (hl.comp (contMDiffOn_id.prodMk contMDiffOn_const)
      (fun x _ => ⟨mem_univ x, neg_pos.mpr ht⟩))
  have afr := G.limit.flow.yDi
    (f := fun z => l (z.1, -z.2)) ht (G.limit.complete t ht) hf
    (adR t ht) (hzero t ht) hflat
  have hm : (∫ x, (-t) ^ (-(n : ℝ) / 2) * Real.exp (-l (x, -t))
      ∂(G.limit.flow.metric t).e6) = V := by
    simpa only [neg_neg, auP] using
      (al5 (-t) (neg_pos.mpr ht)).2
  exact hVE.ne (hm.symm.trans afr)
end ahf
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.ahf
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space d5.measurableSpace d5.borelSpace
  d5.abd
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  [Qq M] [Qx M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qv M]
  {K : oz n M} {S : afq K}
  (G : ahf S)
theorem yB2
    (P : agf K)
    {l : G.limit.carrier.carrier × ℝ → ℝ}
    (hl : Qf l (univ ×ˢ Ioi (0 : ℝ)))
    (hl0 : ∀ z ∈ univ ×ˢ Ioi (0 : ℝ), 0 ≤ l z)
    (hlim : TendstoLocallyUniformlyOn
      (fun k z => G.aA5 k z.1 z.2) l atTop (univ ×ˢ Ioi (0 : ℝ)))
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    ∃ V C : ℝ, 0 ≤ V ∧ V < bFY n ∧ 0 ≤ C ∧
      ∃ χ : ℕ → G.limit.carrier.carrier → ℝ,
        (∀ j, Qp (𝓡 n) 𝓘(ℝ, ℝ) ∞ (χ j) ∧ Jc (χ j) ∧
          ∀ x, χ j x ∈ Icc 0 1) ∧
        (∀ x, ∀ᶠ j in atTop, χ j x = 1) ∧
        (∀ A : Set G.limit.carrier.carrier, Qs A →
          ∀ᶠ j in atTop, ∀ x ∈ A, χ j x = 1) ∧
        (∀ τ ∈ Icc α β,
          Integrable (fun x => τ ^ (-(n : ℝ) / 2) * Real.exp (-l (x, τ)))
            (m7 (G.limit.flow.metric (-τ))) ∧
          (∫ x, τ ^ (-(n : ℝ) / 2) * Real.exp (-l (x, τ))
            ∂m7 (G.limit.flow.metric (-τ))) = V) ∧
        (∀ τ ∈ Icc α β, ∀ j,
          Integrable (fun x => τ ^ (-(n : ℝ) / 2) * Real.exp (-l (x, τ)) * χ j x)
            (m7 (G.limit.flow.metric (-τ))) ∧
          (∫ x, τ ^ (-(n : ℝ) / 2) * Real.exp (-l (x, τ)) * χ j x
            ∂m7 (G.limit.flow.metric (-τ))) ∈ Icc 0 V) ∧
        (∀ τ ∈ Icc α β,
          Tendsto (fun j => ∫ x, τ ^ (-(n : ℝ) / 2) * Real.exp (-l (x, τ)) * χ j x
            ∂m7 (G.limit.flow.metric (-τ))) atTop (𝓝 V)) ∧
        ∀ j τ, τ ∈ Icc α β →
          (∫⁻ x, ENNReal.ofReal
            (τ ^ (-(n : ℝ) / 2) * Real.exp (-l (x, τ)) *
              |(G.limit.flow.metric (-τ)).inner x
                ((G.limit.flow.connection (-τ)).gradient (fun y => l (y, τ)) x)
                ((G.limit.flow.connection (-τ)).gradient (χ j) x)|)
            ∂m7 (G.limit.flow.metric (-τ))) ≤
              ENNReal.ofReal (C / ((j : ℝ) + 1)) := by
  classical
  let : Qw G.limit.carrier.carrier :=
    ⟨G.limit.carrier.connected.isPreconnected⟩
  obtain ⟨V, hV, hVE, al5⟩ := G.mc1 P hl hlim
  obtain ⟨C, hC, j8⟩ :=
    G.yBU P hl hl0 hlim hα hαβ
  have hj (j : ℕ) : 1 ≤ (j : ℝ) + 1 := by
    have h : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  choose χ hχs hχc hχr awy e9v yB3 using fun j : ℕ => j8 ((j : ℝ) + 1) (hj j)
  have hex (x : G.limit.carrier.carrier) : ∀ᶠ j in atTop, χ j x = 1 := by
    obtain ⟨N, hN⟩ := exists_nat_ge
      (((G.limit.flow.metric (-α)).edist G.limit.base x).toReal)
    filter_upwards [eventually_ge_atTop N] with j hjN
    exact awy j x (hN.trans ((Nat.cast_le.mpr hjN).trans (by linarith)))
  have iCr (A : Set G.limit.carrier.carrier) (hA : Qs A) :
      ∀ᶠ j in atTop, ∀ x ∈ A, χ j x = 1 := by
    obtain ⟨B, hB⟩ := hA.bddAbove_image
      ((G.limit.flow.metric (-α)).aSv G.limit.base).continuousOn
    obtain ⟨N, hN⟩ := exists_nat_ge B
    filter_upwards [eventually_ge_atTop N] with j hjN
    intro x hx
    exact awy j x ((hB (mem_image_of_mem _ hx)).trans
      (hN.trans ((Nat.cast_le.mpr hjN).trans (by linarith))))
  have hc (τ : ℝ) (hτ : τ ∈ Icc α β) :
      Qy (fun x => τ ^ (-(n : ℝ) / 2) * Real.exp (-l (x, τ))) :=
    continuous_const.mul (hl.comp_continuous
      (continuous_id.prodMk continuous_const)
      (fun x => ⟨mem_univ x, hα.trans_le hτ.1⟩)).neg.rexp
  have hn (τ : ℝ) (hτ : τ ∈ Icc α β) (x : G.limit.carrier.carrier) :
      0 ≤ τ ^ (-(n : ℝ) / 2) * Real.exp (-l (x, τ)) :=
    mul_nonneg (Real.rpow_nonneg (hα.trans_le hτ.1).le _) (Real.exp_nonneg _)
  have hb (τ : ℝ) (hτ : τ ∈ Icc α β) (j : ℕ) (x : G.limit.carrier.carrier) :
      ‖τ ^ (-(n : ℝ) / 2) * Real.exp (-l (x, τ)) * χ j x‖ ≤
        τ ^ (-(n : ℝ) / 2) * Real.exp (-l (x, τ)) := by
    rw [Real.norm_of_nonneg (mul_nonneg (hn τ hτ x) (hχr j x).1)]
    exact mul_le_of_le_one_right (hn τ hτ x) (hχr j x).2
  have hi (τ : ℝ) (hτ : τ ∈ Icc α β) (j : ℕ) :
      Integrable (fun x => τ ^ (-(n : ℝ) / 2) * Real.exp (-l (x, τ)) * χ j x)
        (m7 (G.limit.flow.metric (-τ))) :=
    ((al5 τ (hα.trans_le hτ.1)).1).mono'
      ((hc τ hτ).mul (hχs j).continuous).aestronglyMeasurable
      (ae_of_all _ (hb τ hτ j))
  refine ⟨V, C, hV, hVE, hC, χ, (fun j => ⟨hχs j, hχc j, hχr j⟩),
    hex, iCr, (fun τ hτ => al5 τ (hα.trans_le hτ.1)), ?_, ?_, yB3⟩
  · intro τ hτ j
    refine ⟨hi τ hτ j, integral_nonneg (fun x =>
      mul_nonneg (hn τ hτ x) (hχr j x).1), ?_⟩
    rw [← (al5 τ (hα.trans_le hτ.1)).2]
    exact integral_mono (hi τ hτ j) (al5 τ (hα.trans_le hτ.1)).1
      (fun x => mul_le_of_le_one_right (hn τ hτ x) (hχr j x).2)
  · intro τ hτ
    rw [← (al5 τ (hα.trans_le hτ.1)).2]
    apply tendsto_integral_of_dominated_convergence
      (fun x => τ ^ (-(n : ℝ) / 2) * Real.exp (-l (x, τ)))
    · exact fun j => (hi τ hτ j).aestronglyMeasurable
    · exact (al5 τ (hα.trans_le hτ.1)).1
    · exact fun j => ae_of_all _ (hb τ hτ j)
    · exact ae_of_all _ (fun x =>
        tendsto_const_nhds.congr' ((hex x).mono (fun j hj => by simp only [hj, mul_one])))
end PoincareMT.ahf
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin 3)) M]
  [Qi (𝓡 3) ∞ M] [Qq M] [Qx M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qv M]
noncomputable def a5L (K : oz 3 M) (p : M) : ℝ :=
  (K.flow.connection 0).aF p
section v9s
variable [NoncompactSpace M]
structure jKp (K : oz 3 M)
    (S : RiemannianMetric.aHG (K.flow.metric 0))
    (epsilon D D₁ : ℝ) : Prop where
  epsilon_pos : 0 < epsilon
  jJ9 : 0 < a5L K S.center
  v9n : 1 < D
  v9o : 1 < D₁
  lC8 : ∀ x : M,
    x ∉ (K.flow.metric 0).ball S.center
        (D * a5L K S.center ^ (-1 / 2 : ℝ)) →
      ∃ N : amh K 0 epsilon, N.center = x
  fSh : ∀ x ∈ (K.flow.metric 0).ball S.center
        (D * a5L K S.center ^ (-1 / 2 : ℝ)),
      ∀ a b : Qc (𝓡 3) x,
        (K.flow.metric 0).inner x a a = 1 →
        (K.flow.metric 0).inner x b b = 1 →
        (K.flow.metric 0).inner x a b = 0 →
        D₁⁻¹ * a5L K S.center <
            (K.flow.connection 0).oH x a b ∧
          (K.flow.connection 0).oH x a b <
            D₁ * a5L K S.center
  inm :
    ENNReal.ofReal
        (D₁ ^ (-3 / 2 : ℝ) * a5L K S.center ^ (-3 / 2 : ℝ)) <
        m7 (K.flow.metric 0)
          ((K.flow.metric 0).ball S.center
            (D * a5L K S.center ^ (-1 / 2 : ℝ))) ∧
      m7 (K.flow.metric 0)
          ((K.flow.metric 0).ball S.center
            (D * a5L K S.center ^ (-1 / 2 : ℝ))) <
        ENNReal.ofReal
          (D₁ ^ (3 / 2 : ℝ) * a5L K S.center ^ (-3 / 2 : ℝ))
end v9s
def imT : Prop :=
  ∃ atS : ℝ, 0 < atS ∧
    ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ atS →
      ∃ D D₁ : ℝ, 1 < D ∧ 1 < D₁ ∧
        ∀ {M : Type u} [Qb M]
          [Qg (Qa ℝ (Fin 3)) M]
          [Qi (𝓡 3) ∞ M] [Qq M] [Qx M]
          [T2Space M] [T3Space M] [SecondCountableTopology M]
          [Qv M],
          ∀ K : oz 3 M,
            (amp : ¬ Qs (Set.univ : Set M)) →
            bTx K 0 →
            letI : NoncompactSpace M :=
              not_compactSpace_iff.mp (fun hcompact : CompactSpace M =>
                amp (isCompact_univ_iff.mpr hcompact))
            ∀ S : RiemannianMetric.aHG (K.flow.metric 0),
              jKp K S epsilon D D₁
def pbk (_P : aJL.{u}) : Prop :=
  imT.{u}
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Topology Filter
open scoped Manifold ContDiff Bundle
noncomputable section
namespace PoincareMT.oY
variable {n : ℕ} {M : Type*} [Qb M]
  [Qg (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {J : Set ℝ}
set_option maxHeartbeats 5000000 in
theorem ojL [T2Space M]
    (F : bY n M J) (c : ℝ → ℝ → M)
    (Y : (z : ℝ × ℝ) → TangentSpace (𝓡 n) (c z.1 z.2))
    {Omega : Set (ℝ × ℝ)} (aoV : IsOpen Omega)
    (aLS : ∀ z ∈ Omega, z.2 ∈ interior J)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞
      (fun z : ℝ × ℝ => c z.1 z.2) Omega)
    (hY : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 n).tangent ∞
      (fun z => (⟨c z.1 z.2, Y z⟩ : TangentBundle (𝓡 n) M)) Omega)
    {x t : ℝ} (hxt : (x, t) ∈ Omega) (Z : TangentSpace (𝓡 n) (c x t)) :
    (F.metric t).inner (c x t)
      (adf (F.connection t) (fun r => c x r)
          (fun r => adf (F.connection r) (fun s => c s r)
            (fun s => Y (s, r)) x) t -
        adf (F.connection t) (fun s => c s t)
          (fun s => adf (F.connection t) (fun r => c s r)
            (fun r => Y (s, r)) t) x) Z =
      (let X := jV (n := n) (fun s => c s t) x;
       let U := jV (n := n) (fun r => c x r) t;
       let V := Y (x, t);
       let D := F.connection t;
       (F.metric t).inner (c x t) (D.curvature (c x t) U X V) Z -
         D.j7 D.v9 (c x t) ![X, V, Z] -
         D.j7 D.v9 (c x t) ![V, X, Z] +
         D.j7 D.v9 (c x t) ![Z, X, V]) := by
  let E := EuclideanSpace ℝ (Fin n)
  let : NormedAddCommGroup (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
  let cc : ℝ → ℝ → M := fun r s => c s r
  let YY : (z : ℝ × ℝ) → TangentSpace (𝓡 n) (cc z.1 z.2) := fun z => Y (z.2, z.1)
  let O := Prod.swap ⁻¹' Omega
  have hO : IsOpen O := aoV.preimage continuous_swap
  have hcc : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞
      (fun z : ℝ × ℝ => cc z.1 z.2) O :=
    hc.comp (contDiff_snd.prodMk contDiff_fst).contMDiff.contMDiffOn (fun z hz => hz)
  have hYY : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 n).tangent ∞
      (fun z => (⟨cc z.1 z.2, YY z⟩ : TangentBundle (𝓡 n) M)) O :=
    hY.comp (contDiff_snd.prodMk contDiff_fst).contMDiff.contMDiffOn (fun z hz => hz)
  let p := c x t
  let e := chartAt E p
  let U := O ∩ (fun z : ℝ × ℝ => cc z.1 z.2) ⁻¹' e.source
  have hU : IsOpen U := hcc.continuousOn.isOpen_inter_preimage hO e.open_source
  have hbase : p ∈ e.source := mem_chart_source E p
  have hz : (t, x) ∈ U := ⟨hxt, hbase⟩
  have he : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e e.source := contMDiffOn_chart
  have hi : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target := contMDiffOn_chart_symm
  let q : ℝ × ℝ → E := fun z => e (cc z.1 z.2)
  let W : ℝ × ℝ → E := fun z => mfderiv (𝓡 n) (𝓡 n) e (cc z.1 z.2) (YY z)
  let Gamma : ℝ × E → E →L[ℝ] E →L[ℝ] E :=
    fun z => aaH.axl (F.connection z.1) e z.2
  have hq : ContDiffOn ℝ ∞ q U :=
    (he.comp (hcc.mono inter_subset_left) (fun z hz => hz.2)).contDiffOn
  have hW : ContDiffOn ℝ ∞ W U := by
    have h := (PoincareMT.aaE.Variation.Geometry.cP9 p).comp
      (hYY.mono inter_subset_left) (fun z hz => hz.2)
    exact h.contDiffOn.snd
  have ahj : ContDiffOn ℝ ∞ Gamma (J ×ˢ e.target) := h6v F p
  have hmap : MapsTo (fun z : ℝ × ℝ => (z.1, q z)) U (J ×ˢ e.target) :=
    fun z hz => ⟨interior_subset (aLS (z.2, z.1) hz.1), e.map_source hz.2⟩
  have bsL (z : ℝ × ℝ) (hz : z ∈ U) :
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 n) (fun z : ℝ × ℝ => cc z.1 z.2) z :=
    (hcc.contMDiffAt (hO.mem_nhds hz.1)).mdifferentiableAt (by simp)
  have hfst (z : ℝ × ℝ) : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ)
      (fun r : ℝ => (r, z.2)) z.1 :=
    (differentiableAt_id.prodMk (differentiableAt_const z.2)).mdifferentiableAt
  have hsnd (z : ℝ × ℝ) : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ)
      (fun s : ℝ => (z.1, s)) z.2 :=
    ((differentiableAt_const z.1).prodMk differentiableAt_id).mdifferentiableAt
  have hT (z : ℝ × ℝ) (hz : z ∈ U) :
      PoincareMT.aaE.Variation.Geometry.aaf p (aaE.Variation.Geometry.aue q z) (cc z.1 z.2) =
        jV (fun r => cc r z.2) z.1 :=
    PoincareMT.xT.bOK p (fun r => cc r z.2) z.1
      (aaE.Variation.Geometry.aue q z) hz.2
      (by simpa only [Function.comp_def] using (bsL z hz).comp z.1 (hfst z))
      (aaE.Variation.Geometry.bkj q
        ((hq.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)))
  have hX (z : ℝ × ℝ) (hz : z ∈ U) :
      PoincareMT.aaE.Variation.Geometry.aaf p (aaE.Variation.Geometry.apJ q z) (cc z.1 z.2) =
        jV (fun s => cc z.1 s) z.2 :=
    PoincareMT.xT.bOK p (fun s => cc z.1 s) z.2
      (aaE.Variation.Geometry.apJ q z) hz.2
      (by simpa only [Function.comp_def] using (bsL z hz).comp z.2 (hsnd z))
      (aaE.Variation.Geometry.bCn q
        ((hq.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)))
  have dVL (z : ℝ × ℝ) (hz : z ∈ U) :
      PoincareMT.aaE.Variation.Geometry.aaf p (W z) (cc z.1 z.2) = YY z :=
    PoincareMT.aaE.Variation.Geometry.bms p _ _ hz.2
  have htime (A : (z : ℝ × ℝ) → TangentSpace (𝓡 n) (cc z.1 z.2))
      (V : ℝ × ℝ → E) (hV : ContDiffOn ℝ ∞ V U)
      (hvalue : ∀ z ∈ U, PoincareMT.aaE.Variation.Geometry.aaf p (V z) (cc z.1 z.2) = A z)
      (z : ℝ × ℝ) (hz : z ∈ U) :
      mfderiv (𝓡 n) (𝓡 n) e (cc z.1 z.2)
        (adf (F.connection z.1) (fun r => cc r z.2)
          (fun r => A (r, z.2)) z.1) = aaE.Variation.Geometry.bcu Gamma q V z := by
    let B := (fun r : ℝ => (r, z.2)) ⁻¹' U
    have hB : IsOpen B := hU.preimage (continuous_id.prodMk continuous_const)
    have hcongr := bsN (F.connection z.1) (γ := fun r => cc r z.2)
      (Y := fun r => A (r, z.2))
      (Z := fun r => PoincareMT.aaE.Variation.Geometry.aaf p (V (r, z.2)) (cc r z.2))
      (x := z.1) (by
        filter_upwards [hB.mem_nhds hz] with r hr
        exact (hvalue (r, z.2) hr).symm)
    rw [hcongr, fIH (F.connection z.1) p
      (gamma := fun r => cc r z.2) (x := z.1)
      (by simpa only [Function.comp_def] using (bsL z hz).comp z.1 (hfst z))
      hz.2 hB hz (fun r => V (r, z.2))
      (hV.comp (contDiffOn_id.prodMk contDiffOn_const) (fun r hr => hr))]
    rw [(aaE.Variation.Geometry.bkj V
      ((hV.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))).deriv]
    rw [← hT z hz]
    erw [aaH.cZC he hi hz.2]
    rfl
  have oD (A : (z : ℝ × ℝ) → TangentSpace (𝓡 n) (cc z.1 z.2))
      (V : ℝ × ℝ → E) (hV : ContDiffOn ℝ ∞ V U)
      (hvalue : ∀ z ∈ U, PoincareMT.aaE.Variation.Geometry.aaf p (V z) (cc z.1 z.2) = A z)
      (z : ℝ × ℝ) (hz : z ∈ U) :
      mfderiv (𝓡 n) (𝓡 n) e (cc z.1 z.2)
        (adf (F.connection z.1) (fun s => cc z.1 s)
          (fun s => A (z.1, s)) z.2) = aaE.Variation.Geometry.a71 Gamma q V z := by
    let B := (fun s : ℝ => (z.1, s)) ⁻¹' U
    have hB : IsOpen B := hU.preimage (continuous_const.prodMk continuous_id)
    have hcongr := bsN (F.connection z.1) (γ := fun s => cc z.1 s)
      (Y := fun s => A (z.1, s))
      (Z := fun s => PoincareMT.aaE.Variation.Geometry.aaf p (V (z.1, s)) (cc z.1 s))
      (x := z.2) (by
        filter_upwards [hB.mem_nhds hz] with s hs
        exact (hvalue (z.1, s) hs).symm)
    rw [hcongr, fIH (F.connection z.1) p
      (gamma := fun s => cc z.1 s) (x := z.2)
      (by simpa only [Function.comp_def] using (bsL z hz).comp z.2 (hsnd z))
      hz.2 hB hz (fun s => V (z.1, s))
      (hV.comp (contDiffOn_const.prodMk contDiffOn_id) (fun s hs => hs))]
    rw [(aaE.Variation.Geometry.bCn V
      ((hV.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))).deriv]
    rw [← hX z hz]
    erw [aaH.cZC he hi hz.2]
    rfl
  let Yx := fun z : ℝ × ℝ => adf (F.connection z.1)
    (fun s => cc z.1 s) (fun s => YY (z.1, s)) z.2
  let Yt := fun z : ℝ × ℝ => adf (F.connection z.1)
    (fun r => cc r z.2) (fun r => YY (r, z.2)) z.1
  have hWx := aaE.Variation.Geometry.j1j hU Gamma q W ahj hq hW hmap
  have hWt := aaE.Variation.Geometry.qax hU Gamma q W ahj hq hW hmap
  have hYx (z : ℝ × ℝ) (hz : z ∈ U) :
      PoincareMT.aaE.Variation.Geometry.aaf p
        (aaE.Variation.Geometry.a71 Gamma q W z) (cc z.1 z.2) = Yx z := by
    rw [← oD YY W hW dVL z hz]
    exact PoincareMT.aaE.Variation.Geometry.bms p _ _ hz.2
  have hYt (z : ℝ × ℝ) (hz : z ∈ U) :
      PoincareMT.aaE.Variation.Geometry.aaf p
        (aaE.Variation.Geometry.bcu Gamma q W z) (cc z.1 z.2) = Yt z := by
    rw [← htime YY W hW dVL z hz]
    exact PoincareMT.aaE.Variation.Geometry.bms p _ _ hz.2
  have gwN : DifferentiableAt ℝ Gamma (t, q (t, x)) :=
    (ahj.contDiffAt (prod_mem_nhds_iff.mpr
      ⟨mem_interior_iff_mem_nhds.mp (aLS (x, t) hxt),
        e.open_target.mem_nhds (e.map_source hbase)⟩)).differentiableAt (by simp)
  have yTA : HasFDerivAt (aaH.axl (F.connection t) e)
      ((fderiv ℝ Gamma (t, q (t, x))).comp
        ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E))) (q (t, x)) := by
    exact gwN.hasFDerivAt.comp (q (t, x))
      ((hasFDerivAt_const t (q (t, x))).prodMk (hasFDerivAt_id (q (t, x))))
  have qay (v : E) :
      fderiv ℝ (aaH.axl (F.connection t) e) (q (t, x)) v =
        fderiv ℝ Gamma (t, q (t, x)) (0, v) := by
    rw [yTA.fderiv]
    rfl
  have hcomm := aaE.Variation.Geometry.mhc Gamma q W
    (hq.contDiffAt (hU.mem_nhds hz)) (hW.contDiffAt (hU.mem_nhds hz)) gwN
  have hR := aaH.oLp (F.connection t) he hi (e.map_source hbase)
    (aaE.Variation.Geometry.aue q (t, x)) (aaE.Variation.Geometry.apJ q (t, x)) (W (t, x))
  rw [← aaH.bvt he hi (e.map_source hbase),
    ← aaH.bvt he hi (e.map_source hbase),
    ← aaH.bvt he hi (e.map_source hbase), e.left_inv hbase] at hR
  change mfderiv (𝓡 n) (𝓡 n) e p
    ((F.connection t).curvature p
      (PoincareMT.aaE.Variation.Geometry.aaf p (aaE.Variation.Geometry.aue q (t, x)) p)
      (PoincareMT.aaE.Variation.Geometry.aaf p (aaE.Variation.Geometry.apJ q (t, x)) p)
      (PoincareMT.aaE.Variation.Geometry.aaf p (W (t, x)) p)) = _ at hR
  rw [hT (t, x) hz, hX (t, x) hz, dVL (t, x) hz, qay, qay] at hR
  let mhd : E := mfderiv (𝓡 n) (𝓡 n) e p
    ((F.connection t).curvature p (jV (fun r => cc r x) t)
      (jV (fun s => cc t s) x) (YY (t, x)))
  let B := fderiv ℝ Gamma (t, q (t, x)) (1, 0)
    (aaE.Variation.Geometry.apJ q (t, x)) (W (t, x))
  have yTB : mhd =
      (((fderiv ℝ Gamma (t, q (t, x))) (0, aaE.Variation.Geometry.aue q (t, x)))
          (aaE.Variation.Geometry.apJ q (t, x))) (W (t, x)) -
        (((fderiv ℝ Gamma (t, q (t, x))) (0, aaE.Variation.Geometry.apJ q (t, x)))
          (aaE.Variation.Geometry.aue q (t, x))) (W (t, x)) +
        ((Gamma (t, q (t, x))) (aaE.Variation.Geometry.aue q (t, x)))
          (((Gamma (t, q (t, x))) (aaE.Variation.Geometry.apJ q (t, x))) (W (t, x))) -
      ((Gamma (t, q (t, x))) (aaE.Variation.Geometry.apJ q (t, x)))
        (((Gamma (t, q (t, x))) (aaE.Variation.Geometry.aue q (t, x))) (W (t, x))) := by
    simpa only [mhd, Gamma, q, p, cc] using hR
  have jU : aaE.Variation.Geometry.bcu Gamma q (aaE.Variation.Geometry.a71 Gamma q W) (t, x) -
      aaE.Variation.Geometry.a71 Gamma q (aaE.Variation.Geometry.bcu Gamma q W) (t, x) =
      mhd + B := by
    calc
      _ = -(aaE.Variation.Geometry.a71 Gamma q (aaE.Variation.Geometry.bcu Gamma q W) (t, x) -
          aaE.Variation.Geometry.bcu Gamma q (aaE.Variation.Geometry.a71 Gamma q W) (t, x)) := by
        simp only [sub_eq_add_neg, neg_add]
        abel
      _ = _ := by
        rw [hcomm, yTB]
        dsimp only [B, Gamma, q, p, cc]
        abel
  let L : E →L[ℝ] ℝ := ((F.metric t).inner p Z).comp
    (mfderiv (𝓡 n) (𝓡 n) e p).inverse
  have hL (V : TangentSpace (𝓡 n) p) :
      L (mfderiv (𝓡 n) (𝓡 n) e p V) = (F.metric t).inner p V Z := by
    change (F.metric t).inner p Z ((mfderiv (𝓡 n) (𝓡 n) e p).inverse
      (mfderiv (𝓡 n) (𝓡 n) e p V)) = _
    rw [(aaH.eqM he hi hbase).inverse_apply_self]
    exact (F.metric t).symm p Z V
  have hGt : HasDerivAt (fun r => Gamma (r, q (t, x)))
      (fderiv ℝ Gamma (t, q (t, x)) (1, 0)) t :=
    by
      change HasDerivAt (Gamma ∘ fun r : ℝ => (r, q (t, x)))
        (fderiv ℝ Gamma (t, q (t, x)) (1, 0)) t
      simpa only [id_eq] using gwN.hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t (q (t, x))))
  have hGB : HasDerivAt (fun r => Gamma (r, q (t, x))
      (aaE.Variation.Geometry.apJ q (t, x)) (W (t, x))) B t := by
    simpa only [map_zero, zero_add, add_zero] using
      (hGt.clm_apply (hasDerivAt_const t (aaE.Variation.Geometry.apJ q (t, x)))).clm_apply
        (hasDerivAt_const t (W (t, x)))
  have eQM := L.hasFDerivAt.comp_hasDerivAt t hGB
  have be4 := yTC F p (aLS (x, t) hxt)
    hbase (aaE.Variation.Geometry.apJ q (t, x)) (W (t, x))
      (mfderiv (𝓡 n) (𝓡 n) e p Z)
  rw [PoincareMT.aaE.Variation.Geometry.bms p p Z hbase] at be4
  have yTD : HasDerivAt (fun r => L (Gamma (r, q (t, x))
      (aaE.Variation.Geometry.apJ q (t, x)) (W (t, x)))) _ t :=
    be4.congr_of_eventuallyEq (Eventually.of_forall fun r =>
      (F.metric t).symm p Z _)
  have hB := eQM.unique yTD
  dsimp only at hB
  rw [hX (t, x) hz, dVL (t, x) hz] at hB
  have hfinal := congrArg L jU
  rw [map_sub, map_add, hL, hB] at hfinal
  rw [← htime Yx _ hWx hYx (t, x) hz, ← oD Yt _ hWt hYt (t, x) hz,
    hL, hL] at hfinal
  change (F.metric t).inner p (_ - _) Z = _
  rw [map_sub, sub_apply]
  convert hfinal using 1
  all_goals
    dsimp only [cc, YY, Yx, Yt, p]
    ring
end PoincareMT.oY
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Topology Filter
open scoped Manifold ContDiff Bundle
noncomputable section
namespace PoincareMT.oY
variable {n : ℕ} {M : Type*} [Qb M]
  [Qg (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {a b : ℝ} (F : bY n M (Set.Icc a b)) (c : ℝ → ℝ → M)
theorem czy (hc : aeE F c) :
    Qe 𝓘(ℝ, ℝ × ℝ) (𝓡 n).tangent ∞
      (fun z : ℝ × ℝ => (⟨c z.1 z.2, afv F c z.2 z.1⟩ :
        Qt (𝓡 n) M)) (Set.univ ×ˢ Set.Ioo a b) := by
  have hX := h2o F c hc
  have hv := ((bqj F c hc).inv
    (fun z hz => (aDl F c hc (Ioo_subset_Icc_self hz.2) z.1).ne')).contMDiffOn
  have hopen : IsOpen (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) := isOpen_univ.prod isOpen_Ioo
  intro z hz
  apply ContMDiffAt.contMDiffWithinAt
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨hc.aoa.contMDiffAt (hopen.mem_nhds hz), ?_⟩
  have jU := (hv.contMDiffAt (hopen.mem_nhds hz)).smul
    (Bundle.contMDiffAt_totalSpace.mp (hX.contMDiffAt (hopen.mem_nhds hz))).2
  apply jU.congr_of_eventuallyEq
  let e := trivializationAt (Qa ℝ (Fin n)) (Qc (𝓡 n)) (c z.1 z.2)
  have iJ : ∀ᶠ w in 𝓝 z, c w.1 w.2 ∈ e.baseSet :=
    (hc.aoa.contMDiffAt (hopen.mem_nhds hz)).continuousAt
      (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' (c z.1 z.2)))
  filter_upwards [iJ] with w hw
  change (e ⟨c w.1 w.2, (oc F c w.2 w.1)⁻¹ •
      jV (fun s => c s w.2) w.1⟩).2 =
    (oc F c w.2 w.1)⁻¹ • (e ⟨c w.1 w.2, jV (fun s => c s w.2) w.1⟩).2
  simpa only [e.continuousLinearMapAt_apply_of_mem ℝ hw] using
    (e.continuousLinearMapAt ℝ (c w.1 w.2)).map_smul
      (oc F c w.2 w.1)⁻¹ (jV (fun s => c s w.2) w.1)
theorem h3j [T2Space M]
    (hc : aeE F c)
    (Y : (z : ℝ × ℝ) → Qc (𝓡 n) (c z.1 z.2))
    (hY : Qe 𝓘(ℝ, ℝ × ℝ) (𝓡 n).tangent ∞
      (fun z => (⟨c z.1 z.2, Y z⟩ : Qt (𝓡 n) M))
      (Set.univ ×ˢ Set.Ioo a b)) :
    Qe 𝓘(ℝ, ℝ × ℝ) (𝓡 n).tangent ∞
      (fun z : ℝ × ℝ => (⟨c z.1 z.2,
        arh F c z.2 (fun s => Y (s, z.2)) z.1⟩ :
        Qt (𝓡 n) M)) (Set.univ ×ˢ Set.Ioo a b) := by
  have hopen : IsOpen (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) := isOpen_univ.prod isOpen_Ioo
  have hD := ojK F c Y hopen
    (fun z hz => by simpa only [interior_Icc] using hz.2) hc.aoa hY
  have hv := ((bqj F c hc).inv
    (fun z hz => (aDl F c hc (Ioo_subset_Icc_self hz.2) z.1).ne')).contMDiffOn
  intro z hz
  apply ContMDiffAt.contMDiffWithinAt
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨hc.aoa.contMDiffAt (hopen.mem_nhds hz), ?_⟩
  have jU := (hv.contMDiffAt (hopen.mem_nhds hz)).smul
    (Bundle.contMDiffAt_totalSpace.mp (hD.contMDiffAt (hopen.mem_nhds hz))).2
  apply jU.congr_of_eventuallyEq
  let e := trivializationAt (Qa ℝ (Fin n)) (Qc (𝓡 n)) (c z.1 z.2)
  have iJ : ∀ᶠ w in 𝓝 z, c w.1 w.2 ∈ e.baseSet :=
    (hc.aoa.contMDiffAt (hopen.mem_nhds hz)).continuousAt
      (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' (c z.1 z.2)))
  filter_upwards [iJ] with w hw
  change (e ⟨c w.1 w.2, (oc F c w.2 w.1)⁻¹ •
      adf (F.connection w.2) (fun s => c s w.2)
        (fun s => Y (s, w.2)) w.1⟩).2 =
    (oc F c w.2 w.1)⁻¹ • (e ⟨c w.1 w.2,
      adf (F.connection w.2) (fun s => c s w.2)
        (fun s => Y (s, w.2)) w.1⟩).2
  simpa only [e.continuousLinearMapAt_apply_of_mem ℝ hw] using
    (e.continuousLinearMapAt ℝ (c w.1 w.2)).map_smul (oc F c w.2 w.1)⁻¹
      (adf (F.connection w.2) (fun s => c s w.2)
        (fun s => Y (s, w.2)) w.1)
theorem czi (hc : aeE F c) :
    Qh ℝ ∞ (fun z : ℝ × ℝ =>
      ajm F c z.2 z.1 + abB F c z.2 z.1)
      (Set.univ ×ˢ Set.Ioo a b) := by
  let v : ℝ × ℝ → ℝ := fun z => oc F c z.2 z.1
  have hv : Qh ℝ ∞ v (univ ×ˢ Ioo a b) := bqj F c hc
  have hopen : IsOpen (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) := isOpen_univ.prod isOpen_Ioo
  have dlI := hv.inv (fun z hz => (aDl F c hc (Ioo_subset_Icc_self hz.2) z.1).ne')
  apply ((aaE.Variation.Geometry.b5a hopen v hv).neg.mul dlI).congr
  intro z hz
  have hd := (aaE.Variation.Geometry.bCn v
    ((hv.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp))).unique
      (czh F c hc hz.2 z.1)
  change ajm F c z.2 z.1 + abB F c z.2 z.1 =
    -(fderiv ℝ v z (0, 1)) * (v z)⁻¹
  rw [hd]
  dsimp only [v]
  have hnonzero := (aDl F c hc (Ioo_subset_Icc_self hz.2) z.1).ne'
  field_simp
theorem k0W (hc : aeE F c)
    {t : ℝ} (ht : t ∈ Set.Ioo a b) (x : ℝ) :
    adf (F.connection t) (fun r => c x r)
      (fun r => afv F c r x) t =
      arh F c t (adK F c t) x +
        (ajm F c t x + abB F c t x) •
          afv F c t x := by
  have hopen : IsOpen (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) := isOpen_univ.prod isOpen_Ioo
  have hmem : (x, t) ∈ (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) := ⟨mem_univ _, ht⟩
  have htime : Qo 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ)
      (fun r : ℝ => (x, r)) t :=
    ((differentiableAt_const x).prodMk differentiableAt_id).mdifferentiableAt
  have hX := ((h2o F c hc).contMDiffAt
    (hopen.mem_nhds hmem)).mdifferentiableAt (by simp)
  have hv := (aDl F c hc (Ioo_subset_Icc_self ht) x).ne'
  have dlI : Qm (fun r => (oc F c r x)⁻¹)
      ((ajm F c t x + abB F c t x) *
        (oc F c t x)⁻¹) t := by
    apply ((czh F c hc ht x).inv hv).congr_deriv
    field_simp
  have hcomm := h4e (F.connection t) c hopen hc.aoa hmem
  have heq : (fun s => jV (fun r => c s r) t) = adK F c t :=
    funext (hc.equation t ht)
  rw [heq] at hcomm
  change adf (F.connection t) (fun r => c x r)
    (fun r => (oc F c r x)⁻¹ • jV (fun s => c s r) x) t = _
  rw [dy2 (F.connection t) dlI
    (by simpa only [Function.comp_def] using hX.comp t htime), hcomm]
  simp only [arh, afv, mul_smul]
  exact add_comm _ _
end PoincareMT.oY
end
end
section
set_option autoImplicit true
namespace PoincareMT.Proofs.M09
export PoincareMT.xT (jAW)
end PoincareMT.Proofs.M09
end
section
open Set Filter
open scoped ENNReal
namespace MeasureTheory
variable {E : Type*} [Qd E] [Qj ℝ E] [FiniteDimensional ℝ E]
theorem oZs {a b : ℝ} (hab : a ≤ b)
    (B : ℝ → E →L[ℝ] E →L[ℝ] ℝ) (hB : Qf B (Icc a b))
    (hpos : ∀ s ∈ Icc a b, ∀ v : E, v ≠ 0 → 0 < B s v v)
    (d : ℝ → E) (hd : AEStronglyMeasurable d (volume.restrict (Icc a b)))
    (zQ : Ql (fun s => B s (d s) (d s)) volume a b) :
    MemLp d 2 (volume.restrict (Icc a b)) := by
  obtain ⟨c, hc, atg⟩ :=
    PoincareMT.M08.eQU isCompact_Icc B hB hpos
  have hq := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp zQ
  have hd2 : Integrable (fun s => ‖d s‖ ^ 2) (volume.restrict (Icc a b)) := by
    apply (hq.const_mul c⁻¹).mono' (hd.norm.pow 2)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    change |‖d s‖ ^ 2| ≤ c⁻¹ * B s (d s) (d s)
    rw [abs_of_nonneg (sq_nonneg ‖d s‖)]
    calc
      ‖d s‖ ^ 2 = c⁻¹ * (c * ‖d s‖ ^ 2) := by
        rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
      _ ≤ c⁻¹ * B s (d s) (d s) :=
        mul_le_mul_of_nonneg_left (atg s hs (d s)) (inv_pos.mpr hc).le
  exact (memLp_two_iff_integrable_sq_norm hd).mpr hd2
end MeasureTheory
end
section
open Set Filter MeasureTheory
open scoped ContDiff Topology intervalIntegral
namespace ODE
variable {E : Type*} [Qd E] [Jd ℝ E] [Jb E]
theorem vDY {a b : ℝ} (hab : a < b)
    {S : Set E} (A : ℝ × E → E →L[ℝ] E) (F : ℝ → E × E → E)
    (hA : Qh ℝ ∞ A (Icc a b ×ˢ S))
    (hunit : ∀ z ∈ Icc a b ×ˢ S, IsUnit (A z))
    (hF : Qh ℝ ∞ (Function.uncurry F) (Icc a b ×ˢ (S ×ˢ univ)))
    (u d : ℝ → E) (hu : Qf u (Icc a b)) (hmem : MapsTo u (Icc a b) S)
    (hud : ∀ s ∈ Ioo a b, Qm u (d s) s)
    (hd : MemLp d 2 (volume.restrict (Icc a b)))
    (hQ : Ql (fun s => F s (u s, d s)) volume a b)
    (hPd : ∀ s ∈ Ioo a b, Qm (fun r => A (r, u r) (d r))
      (F s (u s, d s)) s) :
    Qh ℝ ∞ u (Icc a b) ∧ EqOn (derivWithin u (Icc a b)) d (Ioo a b) ∧
      ∀ s ∈ Icc a b,
        Qn (fun r => A (r, u r) (derivWithin u (Icc a b) r))
          (F s (u s, derivWithin u (Icc a b) s)) (Icc a b) s := by
  let C := Icc a b
  let P := fun s => A (s, u s) (d s)
  let Q := fun s => F s (u s, d s)
  let B := fun s => Ring.inverse (A (s, u s))
  have r7 : Qf (fun s => (s, u s)) C := continuousOn_id.prodMk hu
  have cA9 : MapsTo (fun s => (s, u s)) C (C ×ˢ S) :=
    fun _ hs => ⟨hs, hmem hs⟩
  have hB : Qf B C :=
    (PoincareMT.M08.d3Z A hA hunit).continuousOn.comp r7 cA9
  have hinv (s : ℝ) (hs : s ∈ C) (v : E) : B s (A (s, u s) v) = v :=
    PoincareMT.M08.cyC _ (hunit _ (cA9 hs)) v
  obtain ⟨c, q, aGI, lvW, hq, hPc, hqc, aQg, hqeq, _, jFO, _⟩ :=
    PoincareMT.M08.lvX hab u d P Q hu hud hd
      (fun s => A (s, u s)) B hB hinv (fun _ _ => rfl) hQ hPd
  let cud := fun s => F s (u s, q s)
  have ii6 : Qf cud C := hF.continuousOn.comp
    (continuousOn_id.prodMk (hu.prodMk hqc)) (fun _ hs => ⟨hs, hmem hs, mem_univ _⟩)
  have aoW : EqOn cud Q (Ioo a b) := by
    intro s hs
    dsimp only [cud, Q]
    rw [hqeq hs]
  have jFP (s : ℝ) (hs : s ∈ C) : Qn aGI (cud s) C s := by
    rw [show aGI = (fun r => c + ∫ t in a..r, Q t) from funext lvW]
    exact PoincareMT.M08.lvY
      hab c Q cud aoW ii6 s hs
  let phase := fun t (z : E × E) =>
    let v := Ring.inverse (A (t, z.1)) z.2
    (v, F t (z.1, v))
  let Ω := C ×ˢ (S ×ˢ (univ : Set E))
  let k := fun z : ℝ × (E × E) => (z.1, z.2.1)
  have hk : Qh ℝ ∞ k Ω := contDiffOn_fst.prodMk contDiffOn_snd.fst
  have hmap : MapsTo k Ω (C ×ˢ S) := fun _ hz => ⟨hz.1, hz.2.1⟩
  have aVs := (PoincareMT.M08.d3Z A hA hunit).comp hk hmap
  have hv := aVs.clm_apply contDiffOn_snd.snd
  have ayH := hF.comp (contDiffOn_fst.prodMk (contDiffOn_snd.fst.prodMk hv))
    (fun _ hz => ⟨hz.1, hz.2.1, mem_univ _⟩)
  have zW : Qh ℝ ∞ (Function.uncurry phase) Ω := hv.prodMk ayH
  have iif (s : ℝ) : Ring.inverse (A (s, u s)) (aGI s) = q s := (hq s).symm
  have lvZ (s : ℝ) (hs : s ∈ C) :
      Qn (fun r => (u r, aGI r)) (phase s (u s, aGI s)) C s := by
    simpa only [phase, iif s, cud] using (jFO s hs).prodMk (jFP s hs)
  have lv0 : MapsTo (fun s => (u s, aGI s)) C (S ×ˢ univ) :=
    fun _ hs => ⟨hmem hs, mem_univ _⟩
  have hsmooth := contDiffOn_enat_Icc_of_hasDerivWithinAt (n := ⊤)
    zW lvZ lv0
  have hqd (s : ℝ) (hs : s ∈ C) : derivWithin u C s = q s :=
    (jFO s hs).derivWithin (uniqueDiffOn_Icc hab s hs)
  have vD6 : EqOn (fun s => A (s, u s) (q s)) aGI (Ioo a b) := by
    intro s hs
    dsimp only
    rw [hqeq hs]
    exact (aQg hs).symm
  have vD7 : EqOn (fun s => A (s, u s) (q s)) aGI C :=
    vD6.of_subset_closure
      ((hA.continuousOn.comp r7 cA9).clm_apply hqc) hPc Ioo_subset_Icc_self
      (by rw [closure_Ioo hab.ne])
  have adD : EqOn (fun s => A (s, u s) (derivWithin u C s)) aGI C := by
    intro s hs
    dsimp only
    rw [hqd s hs]
    exact vD7 hs
  refine ⟨hsmooth.fst, fun s hs => (hqd s (Ioo_subset_Icc_self hs)).trans (hqeq hs), ?_⟩
  intro s hs
  rw [hqd s hs]
  exact (jFP s hs).congr_of_mem (fun _ hr => adD hr) hs
end ODE
end
section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
open Set Filter MeasureTheory
open scoped NNReal intervalIntegral
namespace PoincareMT.k6
variable {E : Type*} [Qd E] [Jd ℝ E] [Jb E]
private noncomputable local instance cIM : Qd (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance cA5 : Qj ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private noncomputable local instance c1t :
    Qd (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance cA6 :
    Qj ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private noncomputable local instance d9a :
    Qd (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance euf :
    Qj ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
theorem vDM {a b m M : ℝ} (hab : a ≤ b) (hm : 0 < m)
    {S : Set E} (hS : Convex ℝ S) (K : ℝ≥0)
    (B : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (V : ℝ × E → ℝ)
    (DB : ℝ × E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (DV : ℝ × E → E →L[ℝ] ℝ)
    (hB : Qf B (Icc a b ×ˢ S)) (hV : Qf V (Icc a b ×ˢ S))
    (hDB : Qf DB (Icc a b ×ˢ S)) (hDV : Qf DV (Icc a b ×ˢ S))
    (hBd : ∀ s ∈ Icc a b, ∀ z ∈ S,
      HasFDerivWithinAt (fun q => B (s, q)) (DB (s, z)) S z)
    (hVd : ∀ s ∈ Icc a b, ∀ z ∈ S,
      HasFDerivWithinAt (fun q => V (s, q)) (DV (s, z)) S z)
    (vDN : ∀ s ∈ Icc a b, LipschitzOnWith K (fun z => B (s, z)) S)
    (vDO : ∀ s ∈ Icc a b, LipschitzOnWith K (fun z => DB (s, z)) S)
    (vDP : ∀ s ∈ Icc a b, LipschitzOnWith K (fun z => DV (s, z)) S)
    (hsym : ∀ z ∈ Icc a b ×ˢ S, ∀ v w : E, B z v w = B z w v)
    (hpos : ∀ z ∈ Icc a b ×ˢ S, ∀ v : E, m * ‖v‖ ^ 2 ≤ B z v v)
    (u v : ℝ → E) (hu : Qf u (Icc a b)) (hv : Qf v (Icc a b))
    (b0n : MapsTo u (Icc a b) S) (oM : ∀ s ∈ Icc a b, ‖v s‖ ≤ M)
    (hud : ∀ s ∈ Ioo a b, Qm u (v s) s)
    (atM : ∀ s ∈ Ioo a b,
      Qm (fun r => M08.aPc (B (r, u r)) (v r))
        (M08.aQC (DB (s, u s)) (DV (s, u s)) (v s)) s)
    (tO : 0 < m / 4 -
      ((K : ℝ) * M ^ 2 / 2 + K + ((K : ℝ) * M) ^ 2 / m) * (b - a) ^ 2)
    (z r : ℝ → E) (hz : Qf z (Icc a b)) (hzmem : MapsTo z (Icc a b) S)
    (hzd : ∀ s ∈ Ioo a b, Qm z (r s) s)
    (hr : MemLp r 2 (volume.restrict (Icc a b))) (ha : z a = u a) (hb : z b = u b)
    (hg : Ql (fun s => B (s, z s) (r s) (r s) / 2 + V (s, z s)) volume a b) :
    (∫ s in a..b, B (s, u s) (v s) (v s) / 2 + V (s, u s)) ≤
        ∫ s in a..b, B (s, z s) (r s) (r s) / 2 + V (s, z s) ∧
      ((∫ s in a..b, B (s, z s) (r s) (r s) / 2 + V (s, z s)) ≤
          ∫ s in a..b, B (s, u s) (v s) (v s) / 2 + V (s, u s) →
        EqOn z u (Icc a b)) := by
  let w := fun s => z s - u s
  let P := fun s => M08.aPc (B (s, u s)) (v s)
  let Q := fun s => M08.aQC (DB (s, u s)) (DV (s, u s)) (v s)
  let L := fun s => inner ℝ (Q s) (w s) + inner ℝ (P s) (deriv w s)
  let β := (K : ℝ) * M ^ 2 / 2 + K + ((K : ℝ) * M) ^ 2 / m
  have hβ : 0 ≤ β := by dsimp only [β]; positivity
  have r7 := continuousOn_id.prodMk hu
  have hmap : MapsTo (fun s => (s, u s)) (Icc a b) (Icc a b ×ˢ S) :=
    fun _ hs => ⟨hs, b0n hs⟩
  have hBc := hB.comp r7 hmap
  have hVc := hV.comp r7 hmap
  have hP : Qf P (Icc a b) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn (hBc.clm_apply hv)
  have hQ : Qf Q (Icc a b) :=
    M08.fQt (hDB.comp r7 hmap) (hDV.comp r7 hmap) hv
  have hw : Qf w (Icc a b) := hz.sub hu
  have hwd (s : ℝ) (hs : s ∈ Ioo a b) : Qm w (r s - v s) s :=
    (hzd s hs).sub (hud s hs)
  have lvU : DifferentiableOn ℝ w (Ioo a b) :=
    fun s hs => (hwd s hs).differentiableAt.differentiableWithinAt
  have cYm : MemLp v 2 (volume.restrict (Icc a b)) := by
    apply (memLp_two_iff_integrable_sq_norm (hv.aestronglyMeasurable measurableSet_Icc)).mpr
    have hi : Ql (fun s => ‖v s‖ ^ 2) volume a b :=
      ((continuous_pow 2).comp_continuousOn hv.norm).intervalIntegrable_of_Icc hab
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hi
  have hd : MemLp (deriv w) 2 (volume.restrict (Icc a b)) := by
    have heq : (r - v) =ᵐ[volume.restrict (Icc a b)] deriv w := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact (hwd s hs).deriv.symm
    exact (memLp_congr_ae heq).mp (hr.sub cYm)
  have hwa : w a = 0 := sub_eq_zero.mpr ha
  have hwb : w b = 0 := sub_eq_zero.mpr hb
  obtain ⟨hL, aX7⟩ :=
    vDQ hab P Q w hP hQ hw atM lvU hd hwa hwb
  have hf : Ql (fun s => B (s, u s) (v s) (v s) / 2 + V (s, u s))
      volume a b :=
    ((((hBc.clm_apply hv).clm_apply hv).div_const 2).add hVc).intervalIntegrable_of_Icc hab
  have aj7 (s : ℝ) : L s = DB (s, u s) (w s) (v s) (v s) / 2 +
      B (s, u s) (v s) (deriv w s) + DV (s, u s) (w s) := by
    dsimp only [L, P, Q]
    rw [real_inner_comm _ (M08.aQC _ _ _), M08.dbN,
      real_inner_comm _ (M08.aPc _ _), M08.dbM]
    ring
  have hpoint (s : ℝ) (hs : s ∈ Ioo a b) :
      m / 4 * ‖deriv w s‖ ^ 2 - β * ‖w s‖ ^ 2 ≤
        (B (s, z s) (r s) (r s) / 2 + V (s, z s)) -
          (B (s, u s) (v s) (v s) / 2 + V (s, u s)) - L s := by
    have hsC := Ioo_subset_Icc_self hs
    have vDR := oZ6 hS (hBd s hsC) (vDO s hsC)
      (b0n hsC) (hzmem hsC)
    have vDS := oZ6 hS (hVd s hsC) (vDP s hsC)
      (b0n hsC) (hzmem hsC)
    have aQh : -((K : ℝ) * ‖w s‖ ^ 2) ≤
        V (s, z s) - V (s, u s) - DV (s, u s) (w s) :=
      (abs_le.mp (by simpa only [Real.norm_eq_abs] using vDS)).1
    have h := vDT
      (B (s, u s)) (B (s, z s)) (DB (s, u s) (w s)) (v s) (r s - v s) (w s)
      (V (s, u s)) (V (s, z s)) (DV (s, u s) (w s)) m K M hm K.coe_nonneg
      (oM s hsC) (hsym _ ⟨hsC, hzmem hsC⟩ _ _) (hpos _ ⟨hsC, hzmem hsC⟩ _)
      ((vDN s hsC).norm_sub_le (hzmem hsC) (b0n hsC)) vDR aQh
    rw [aj7, (hwd s hs).deriv]
    rw [show v s + (r s - v s) = r s by abel] at h
    exact h
  have o8 := oZ7 hab hβ hf hg hL aX7 hw lvU hd hwb hpoint
  have he : 0 ≤ ∫ s in a..b, ‖deriv w s‖ ^ 2 :=
    intervalIntegral.integral_nonneg hab (fun s _ => sq_nonneg ‖deriv w s‖)
  refine ⟨?_, ?_⟩
  · have hnonneg := mul_nonneg tO.le he
    exact sub_nonneg.mp (hnonneg.trans o8)
  · intro afT s hs
    have ara := vDU hab hβ tO hf hg hL
      aX7 hw lvU hd hwb hpoint afT s hs
    exact sub_eq_zero.mp ara
end PoincareMT.k6
end
section
set_option synthInstance.maxSize 2048
open Set Filter MeasureTheory
open scoped ContDiff Topology intervalIntegral
namespace intervalIntegral
variable {E : Type*} [Qd E] [Qj ℝ E]
private noncomputable local instance cIM : Qd (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance cA5 : Qj ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private noncomputable local instance c1t :
    Qd (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance cA6 :
    Qj ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private noncomputable local instance d9a :
    Qd (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
theorem vDZ {a b : ℝ} (hab : a ≤ b)
    {Ω : Set (ℝ × E)} {P : Set ℝ} (hP : IsOpen P) (hzero : (0 : ℝ) ∈ P)
    (B : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (V : ℝ × E → ℝ)
    (DB : ℝ × E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (DV : ℝ × E → E →L[ℝ] ℝ)
    (hB : Qf B Ω) (hV : Qf V Ω)
    (hDB : Qf DB Ω) (hDV : Qf DV Ω)
    (hBd : ∀ z ∈ Ω, HasFDerivAt (fun x => B (z.1, x)) (DB z) z.2)
    (hVd : ∀ z ∈ Ω, HasFDerivAt (fun x => V (z.1, x)) (DV z) z.2)
    (hsym : ∀ z ∈ Ω, ∀ v w : E, B z v w = B z w v)
    (u w η ν : ℝ → E) (hu : Qf u (Icc a b)) (hw : Qf w (Icc a b))
    (hη : Qf η (Icc a b)) (hν : Qf ν (Icc a b))
    (hmem : ∀ s ∈ Icc a b, ∀ v ∈ P, (s, u s + v • η s) ∈ Ω) :
    Ql (fun s => DB (s, u s) (η s) (w s) (w s) / 2 +
      B (s, u s) (w s) (ν s) + DV (s, u s) (η s)) volume a b ∧
      Qm (fun v : ℝ => ∫ s in a..b,
        B (s, u s + v • η s) (w s + v • ν s) (w s + v • ν s) / 2 +
          V (s, u s + v • η s))
        (∫ s in a..b, DB (s, u s) (η s) (w s) (w s) / 2 +
          B (s, u s) (w s) (ν s) + DV (s, u s) (η s)) 0 := by
  let C := Icc a b ×ˢ P
  let Γ := fun z : ℝ × ℝ => (z.1, u z.1 + z.2 • η z.1)
  let W := fun z : ℝ × ℝ => w z.1 + z.2 • ν z.1
  have hu' : Qf (fun z : ℝ × ℝ => u z.1) C :=
    hu.comp continuousOn_fst (fun _ hz => hz.1)
  have hw' : Qf (fun z : ℝ × ℝ => w z.1) C :=
    hw.comp continuousOn_fst (fun _ hz => hz.1)
  have hη' : Qf (fun z : ℝ × ℝ => η z.1) C :=
    hη.comp continuousOn_fst (fun _ hz => hz.1)
  have hν' : Qf (fun z : ℝ × ℝ => ν z.1) C :=
    hν.comp continuousOn_fst (fun _ hz => hz.1)
  have hΓ : Qf Γ C := continuousOn_fst.prodMk (hu'.add (continuousOn_snd.smul hη'))
  have hW : Qf W C := hw'.add (continuousOn_snd.smul hν')
  have hmap : MapsTo Γ C Ω := fun z hz => hmem z.1 hz.1 z.2 hz.2
  let L := fun z : ℝ × ℝ => B (Γ z) (W z) (W z) / 2 + V (Γ z)
  let L' := fun z : ℝ × ℝ => DB (Γ z) (η z.1) (W z) (W z) / 2 +
    B (Γ z) (W z) (ν z.1) + DV (Γ z) (η z.1)
  have hL : Qf L C :=
    ((((hB.comp hΓ hmap).clm_apply hW).clm_apply hW).div_const 2).add (hV.comp hΓ hmap)
  have hL' : Qf L' C :=
    ((((((hDB.comp hΓ hmap).clm_apply hη').clm_apply hW).clm_apply hW).div_const 2).add
      (((hB.comp hΓ hmap).clm_apply hW).clm_apply hν')).add ((hDV.comp hΓ hmap).clm_apply hη')
  have hd (s : ℝ) (hs : s ∈ Icc a b) (v : ℝ) (hv : v ∈ P) :
      Qm (fun e => L (s, e)) (L' (s, v)) v :=
    PoincareMT.M08.gAe (fun x => B (s, x)) (fun x => V (s, x))
      (DB (s, u s + v • η s)) (DV (s, u s + v • η s)) (u s) (η s) (w s) (ν s) v
      (hBd _ (hmem s hs v hv)) (hVd _ (hmem s hs v hv)) (hsym _ (hmem s hs v hv))
  simpa only [L, L', Γ, W, zero_smul, add_zero] using
    vD1 (μ := volume) hab hP L L' hL hL' hd hzero
end intervalIntegral
end
section
open Set Filter MeasureTheory
open scoped ContDiff Topology intervalIntegral
namespace ODE
variable {E : Type*} [Qd E] [Jd ℝ E] [Jb E]
theorem vD0 {a b : ℝ} (hab : a < b)
    {S : Set E} (A : ℝ × E → E →L[ℝ] E) (F : ℝ → E × E → E)
    (hA : Qh ℝ ∞ A (Icc a b ×ˢ S))
    (hunit : ∀ z ∈ Icc a b ×ˢ S, IsUnit (A z))
    (hF : Qh ℝ ∞ (Function.uncurry F) (Icc a b ×ˢ (S ×ˢ univ)))
    (u : ℝ → E) (hu : Qh ℝ 1 u (Icc a b)) (hmem : MapsTo u (Icc a b) S)
    (aaj : ∀ φ : ℝ → ℝ, Je ℝ ∞ φ → Jc φ →
      tsupport φ ⊆ Ioo a b →
      (∫ s in a..b, deriv φ s • A (s, u s) (derivWithin u (Icc a b) s)) =
        -(∫ s in a..b, φ s • F s (u s, derivWithin u (Icc a b) s))) :
    Qh ℝ ∞ u (Icc a b) ∧ ∀ s ∈ Icc a b,
      Qn (fun t => A (t, u t) (derivWithin u (Icc a b) t))
        (F s (u s, derivWithin u (Icc a b) s)) (Icc a b) s := by
  let C := Icc a b
  let q := derivWithin u C
  let P := fun s => A (s, u s) (q s)
  let Q := fun s => F s (u s, q s)
  have hq : Qf q C := hu.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hud (s : ℝ) (hs : s ∈ C) : Qn u (q s) C s :=
    ((hu.differentiableOn (by simp)) s hs).hasDerivWithinAt
  have r7 : Qf (fun s => (s, u s)) C :=
    continuousOn_id.prodMk hu.continuousOn
  have cA9 : MapsTo (fun s => (s, u s)) C (C ×ˢ S) :=
    fun _ hs => ⟨hs, hmem hs⟩
  have hP : Qf P C := (hA.continuousOn.comp r7 cA9).clm_apply hq
  have hQ : Qf Q C := hF.continuousOn.comp
    (continuousOn_id.prodMk (hu.continuousOn.prodMk hq))
    (fun _ hs => ⟨hs, hmem hs, mem_univ _⟩)
  have bLk : Ql P volume a b := hP.intervalIntegrable_of_Icc hab.le
  have bCh : Ql Q volume a b := hQ.intervalIntegrable_of_Icc hab.le
  obtain ⟨c, hc⟩ := PoincareMT.M08.eNe hab P Q bLk bCh aaj
  have anz (s : ℝ) (hs : s ∈ C) : P s = c + ∫ r in a..s, Q r := by
    have h := intervalIntegral.continuousOn_primitive_interval' bCh left_mem_uIcc
    rw [uIcc_of_le hab.le] at h
    exact (Measure.eqOn_Icc_of_ae_eq volume hab.ne hc hP (continuousOn_const.add h)) hs
  have hca : c = P a := by
    simpa only [intervalIntegral.integral_same, add_zero] using
      (anz a ⟨le_rfl, hab.le⟩).symm
  have ii7 (s : ℝ) (hs : s ∈ C) : P s = P a + ∫ r in a..s, Q r := by
    rw [anz s hs, hca]
  obtain ⟨hPd, _⟩ := PoincareMT.M08.erq hab P Q hQ ii7
  let phase := fun t (z : E × E) =>
    let v := Ring.inverse (A (t, z.1)) z.2
    (v, F t (z.1, v))
  let Ω := C ×ˢ (S ×ˢ (univ : Set E))
  let k := fun z : ℝ × (E × E) => (z.1, z.2.1)
  have hk : Qh ℝ ∞ k Ω := contDiffOn_fst.prodMk contDiffOn_snd.fst
  have hmap : MapsTo k Ω (C ×ˢ S) := fun _ hz => ⟨hz.1, hz.2.1⟩
  have hB := (PoincareMT.M08.d3Z A hA hunit).comp hk hmap
  have hv := hB.clm_apply contDiffOn_snd.snd
  have ayH := hF.comp (contDiffOn_fst.prodMk (contDiffOn_snd.fst.prodMk hv))
    (fun _ hz => ⟨hz.1, hz.2.1, mem_univ _⟩)
  have zW : Qh ℝ ∞ (Function.uncurry phase) Ω := hv.prodMk ayH
  have hinv (s : ℝ) (hs : s ∈ C) : Ring.inverse (A (s, u s)) (P s) = q s :=
    PoincareMT.M08.cyC _ (hunit _ (cA9 hs)) (q s)
  have lvZ (s : ℝ) (hs : s ∈ C) :
      Qn (fun t => (u t, P t)) (phase s (u s, P s)) C s := by
    simpa only [phase, hinv s hs] using (hud s hs).prodMk (hPd s hs)
  have lv0 : MapsTo (fun s => (u s, P s)) C (S ×ˢ univ) :=
    fun _ hs => ⟨hmem hs, mem_univ _⟩
  have hsmooth := contDiffOn_enat_Icc_of_hasDerivWithinAt (n := ⊤) zW lvZ lv0
  exact ⟨hsmooth.fst, hPd⟩
end ODE
end
section
set_option synthInstance.maxSize 2048
open Set
open scoped ContDiff NNReal
namespace PoincareMT.k6
variable {E F : Type*} [Qd E] [Qj ℝ E]
  [Qd F] [Qj ℝ F]
theorem lvT {a b : ℝ} (hab : a < b)
    {U S : Set E} (hU : IsOpen U) (hS : Qs S) (hconvex : Convex ℝ S) (hsub : S ⊆ U)
    (f : ℝ × E → F) (hf : Qh ℝ ∞ f (Icc a b ×ˢ U)) :
    ∃ K : ℝ≥0, ∀ s ∈ Icc a b, LipschitzOnWith K (fun z => f (s, z)) S := by
  let D := M08.auF (Icc a b) U f
  have hD := M08.btF (uniqueDiffOn_Icc hab) hU f hf
  have cQ : Icc a b ×ˢ S ⊆ Icc a b ×ˢ U := prod_mono_right hsub
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hS).exists_bound_of_continuousOn
    (hD.continuousOn.mono cQ)
  refine ⟨⟨max C 0, le_max_right _ _⟩, ?_⟩
  intro s hs
  apply hconvex.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
    (fun z hz => (M08.bdT hU f hf hs (hsub hz)).hasFDerivWithinAt)
  intro z hz
  change ‖D (s, z)‖ ≤ max C 0
  exact (hC (s, z) ⟨hs, hz⟩).trans (le_max_left _ _)
end PoincareMT.k6
end
section
open Set Filter Topology
namespace PoincareMT.k6
structure luT {X : ℝ → Type*}
    (Sol : ℝ → ℝ → (∀ s, X s) → Prop) : Prop where
  restrict : ∀ {a b c d : ℝ} {f : ∀ s, X s},
    a ≤ c → c < d → d ≤ b → Sol a b f → Sol c d f
  paste : ∀ {a l c r : ℝ} {f g : ∀ s, X s},
    a ≤ l → l < c → c < r → Sol a c f → Sol l r g →
      (∀ s ∈ Icc l c, f s = g s) →
      Sol a r (fun s => if s ≤ c then f s else g s)
variable {X : ℝ → Type*} {E : Type*}
  (Sol : ℝ → ℝ → (∀ s, X s) → Prop)
  (doB : luT Sol) (e : ∀ s, E ≃ X s)
include doB e
private theorem o0e :
    M08.ijb (fun a b f => Sol a b (fun s => e s (f s))) where
  restrict hac hcd hdb hf := doB.restrict hac hcd hdb hf
  paste hal hlc hcr hf hg heq := by
    have h := doB.paste hal hlc hcr hf hg (fun s hs => congrArg (e s) (heq hs))
    convert h using 1
    funext s
    dsimp only
    split_ifs <;> rfl
theorem oYF
    {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 0 < m)
    (t : Fin (m + 1) → ℝ) (l r : Fin m → ℝ)
    (ht : Monotone t) (hta : t 0 = a) (htb : t (Fin.last m) = b)
    (aiE : ∀ i, a ≤ l i ∧ l i < r i ∧ r i ≤ b ∧ l i ≤ t i.castSucc ∧
      t i.succ ≤ r i ∧ ∀ s ∈ Icc (t i.castSucc) (t i.succ),
        Icc (l i) (r i) ∈ 𝓝[Icc a b] s)
    (hlocal : ∀ i s, s ∈ Icc (l i) (r i) → ∀ z : X s,
      ∃ f : ∀ s, X s, Sol (l i) (r i) f ∧ f s = z)
    (hunique : ∀ i {c d : ℝ}, l i ≤ c → c < d → d ≤ r i →
      ∀ {f g : ∀ s, X s}, Sol c d f → Sol c d g →
        ∀ s ∈ Icc c d, f s = g s → ∀ r ∈ Icc c d, f r = g r)
    (z₀ : X a) : ∃ f : ∀ s, X s, Sol a b f ∧ f a = z₀ := by
  let Enc : ℝ → ℝ → (ℝ → E) → Prop := fun a b f => Sol a b (fun s => e s (f s))
  obtain ⟨f, hf, hf₀⟩ := M08.lwa Enc
    (o0e Sol doB e) hab hm t l r ht hta htb aiE
    (fun i s hs z => by
      obtain ⟨g, hg, hg₀⟩ := hlocal i s hs (e s z)
      refine ⟨fun r => (e r).symm (g r), ?_, ?_⟩
      · simpa only [Enc, Equiv.apply_symm_apply] using hg
      · simpa only [Equiv.symm_apply_apply] using congrArg (e s).symm hg₀)
    (fun i _ _ hlc hcd hdr f g hf hg s hs oC => by
      have heq := hunique i hlc hcd hdr hf hg s hs (congrArg (e s) oC)
      exact fun r hr => (e r).injective (heq r hr)) ((e a).symm z₀)
  refine ⟨fun s => e s (f s), hf, ?_⟩
  simpa only [Equiv.apply_symm_apply] using congrArg (e a) hf₀
theorem vDt
    {a b : ℝ} {m : ℕ} (hm : 0 < m)
    (t : Fin (m + 1) → ℝ) (l r : Fin m → ℝ)
    (ht : Monotone t) (hta : t 0 = a) (htb : t (Fin.last m) = b)
    (aiE : ∀ i, a ≤ l i ∧ l i < r i ∧ r i ≤ b ∧
      l i ≤ t i.castSucc ∧ t i.succ ≤ r i)
    (hunique : ∀ i {f g : ∀ s, X s}, Sol (l i) (r i) f → Sol (l i) (r i) g →
      ∀ s ∈ Icc (l i) (r i), f s = g s → ∀ u ∈ Icc (l i) (r i), f u = g u)
    {f g : ∀ s, X s} (hf : Sol a b f) (hg : Sol a b g) (oC : f a = g a) :
    ∀ s ∈ Icc a b, f s = g s := by
  let Enc : ℝ → ℝ → (ℝ → E) → Prop := fun a b f => Sol a b (fun s => e s (f s))
  have hf' : Enc a b (fun s => (e s).symm (f s)) := by
    simpa only [Enc, Equiv.apply_symm_apply] using hf
  have hg' : Enc a b (fun s => (e s).symm (g s)) := by
    simpa only [Enc, Equiv.apply_symm_apply] using hg
  have heq := M08.lwb Enc (o0e Sol doB e)
    hm t l r ht hta htb aiE
    (fun i f g hf hg s hs oC => by
      have h := hunique i hf hg s hs (congrArg (e s) oC)
      exact fun r hr => (e r).injective (h r hr)) hf' hg'
    (congrArg (e a).symm oC)
  exact fun s hs => (e s).symm.injective (heq hs)
end PoincareMT.k6
end
section
open Set
open scoped ContDiff
namespace PoincareMT.k6
variable {E F : Type*} [Qd E] [Qj ℝ E]
  [Qd F] [Qj ℝ F]
theorem vEJ {U : Set E} {C : Set ℝ}
    (hU : IsOpen U) (hC : Qr ℝ C) (q : E × ℝ → F)
    (hq : Qh ℝ ∞ q (U ×ˢ C)) :
    Qh ℝ ∞ (fun z => derivWithin (fun s => q (z.1, s)) C z.2) (U ×ˢ C) := by
  let f : ℝ × E → F := fun z => q (z.2, z.1)
  have hf : Qh ℝ ∞ f (C ×ˢ U) :=
    hq.comp (contDiffOn_snd.prodMk contDiffOn_fst) (fun _ hz => ⟨hz.2, hz.1⟩)
  have hD := (M08.dOY hC hU f hf).comp
    (contDiffOn_snd.prodMk contDiffOn_fst) (fun z (hz : z ∈ U ×ˢ C) => ⟨hz.2, hz.1⟩)
  apply hD.congr
  intro z hz
  exact (M08.dzp f hf hz.2 hz.1).derivWithin (hC z.2 hz.2)
end PoincareMT.k6
end
section
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.k6
variable {E H : Type*} [Qd E] [Qj ℝ E]
  [Qd H] [Qj ℝ H]
theorem vDy
    {C : Set ℝ} {U : Set E} (hC : Qr ℝ C) (hU : IsOpen U)
    (f : ℝ × E → H) (hf : Qh ℝ ∞ f (C ×ˢ U))
    {x : E} (hx : x ∈ U) (v : E) :
    Qh ℝ ∞ (fun r => fderiv ℝ (fun y => f (r, y)) x v) C := by
  have hD := (M08.btF hC hU f hf).comp
    (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hr => ⟨hr, hx⟩)
  apply (hD.clm_apply (contDiffOn_const (c := v))).congr
  intro r hr
  exact congrArg (fun L : E →L[ℝ] H => L v)
    (M08.bdT hU f hf hr hx).fderiv
theorem vEH
    {C : Set ℝ} {U : Set E} (hC : Qr ℝ C) (hU : IsOpen U)
    (f : ℝ × E → H) (hf : Qh ℝ ∞ f (C ×ˢ U))
    {s : ℝ} {x : E} (hs : s ∈ C) (hx : x ∈ U)
    (hcl : (s, x) ∈ closure (interior (C ×ˢ U))) (v : E) :
    Qn (fun r => fderiv ℝ (fun y => f (r, y)) x v)
      (fderiv ℝ (fun y => derivWithin (fun r => f (r, y)) C s) x v) C s := by
  let D := M08.auF C U f
  let A := M08.aYK C U f
  have hD := M08.btF hC hU f hf
  have hA := M08.dOY hC hU f hf
  have hd := (M08.dzp D hD hs hx).clm_apply
    (hasDerivWithinAt_const s C v)
  have hcomm := M08.jFT hC hU f hf ⟨hs, hx⟩ hcl v
  have ht : (fun y => derivWithin (fun r => f (r, y)) C s) =ᶠ[𝓝 x] fun y => A (s, y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (M08.dzp f hf hs hy).derivWithin (hC s hs)
  have kPc := (M08.bdT hU A hA hs hx).fderiv
  have htarget : fderiv ℝ (fun y => derivWithin (fun r => f (r, y)) C s) x v =
      M08.aYK C U D (s, x) v := by
    rw [ht.fderiv_eq, kPc]
    exact hcomm.symm
  rw [htarget]
  apply (show HasDerivWithinAt (fun r => D (r, x) v)
      (M08.aYK C U D (s, x) v) C s by
    simpa only [map_zero, add_zero] using hd).congr_of_mem _ hs
  intro r hr
  exact congrArg (fun L : E →L[ℝ] H => L v)
    (M08.bdT hU f hf hr hx).fderiv
theorem o0g
    {a b : ℝ} (hab : a < b) {U : Set E} (hU : IsOpen U)
    (f : ℝ × E → H) (hf : Qh ℝ ∞ f (Icc a b ×ˢ U))
    {s : ℝ} {x : E} (hs : s ∈ Icc a b) (hx : x ∈ U) (v : E) :
    Qn (fun r => fderiv ℝ (fun y => f (r, y)) x v)
      (fderiv ℝ (fun y => derivWithin (fun r => f (r, y)) (Icc a b) s) x v)
      (Icc a b) s :=
  vEH (uniqueDiffOn_Icc hab) hU f hf hs hx
    (M08.fim hab hU hs hx) v
end PoincareMT.k6
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
theorem oY0 {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) (x₀ : M)
    {a b s₀ : ℝ} (hab : a < b) (htime : ∀ s ∈ Icc a b, T - s ^ 2 ∈ J)
    {f g : ℝ → Qa ℝ (Fin n) × Qa ℝ (Fin n)}
    (hsrc : ∀ s ∈ Icc a b, (f s).1 ∈ (extChartAt (𝓡 n) x₀).target)
    (hf : ∀ s ∈ Icc a b,
      Qn f (M08.aSd F T x₀ (Icc a b) s (f s)) (Icc a b) s)
    (hg : ∀ s ∈ Icc a b,
      Qn g (M08.aSd F T x₀ (Icc a b) s (g s)) (Icc a b) s)
    (hs₀ : s₀ ∈ Icc a b) (heq : f s₀ = g s₀) : EqOn f g (Icc a b) := by
  exact lwf hab
    ((isOpen_extChartAt_target (I := 𝓡 n) x₀).prod isOpen_univ)
    (Function.uncurry (M08.aSd F T x₀ (Icc a b)))
    (M08.eQW F jo T x₀ (uniqueDiffOn_Icc hab) htime)
    (fun s hs => ⟨hsrc s hs, mem_univ _⟩) hf hg hs₀ heq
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
  {C : Type u} [Qb C]
  [Qg (Qa ℝ (Fin n)) C] [Qi (𝓡 n) ∞ C]
  [T3Space C] [Qv C] [SecondCountableTopology C]
  [Qq C] [Qx C] {K : mO}
  {e : auf G.e9 (G.oZ.interval K) C}
  {g : aPa e} {F : bY n C K.domain} {T iE : ℝ}
  (D : ctB G C K e g F T iE)
  (v8 : aR5.{u, u} G.wC G.oZ)
include v8
theorem o17 {τ₁ τ₂ : ℝ} {x y : G.Point}
    (hx : x ∈ range e.tol9) (hy : y ∈ range e.tol9)
    (htx : G.e9.rW x = T - τ₁)
    (hty : G.e9.rW y = T - τ₂)
    (q : adA F T τ₁ τ₂)
    (hq₁ : q.curve τ₁ = D.point_map x) (hq₂ : q.curve τ₂ = D.point_map y) :
    ∃ p : zH G T τ₁ τ₂ x y,
      ag4 F T τ₁ τ₂ q.curve = ag5 G p := by
  obtain ⟨p, hc, hp⟩ := lxP D hx hy htx hty q hq₁ hq₂
  exact ⟨p, (M08.o04 F T q.ordered.le hp).symm.trans
    (gAG D v8 p hc)⟩
theorem vJP {τ₁ τ₂ : ℝ} {x y : G.Point}
    (hmax : τ₂ ≤ iE) (hx : x ∈ range e.tol9)
    (hy : y ∈ range e.tol9)
    (htx : G.e9.rW x = T - τ₁)
    (hty : G.e9.rW y = T - τ₂) :
    c0P G T τ₁ τ₂ x y =
      {a | ∃ q : adA F T τ₁ τ₂,
        q.curve τ₁ = D.point_map x ∧ q.curve τ₂ = D.point_map y ∧
        a = ag4 F T τ₁ τ₂ q.curve} := by
  ext a
  constructor
  · rintro ⟨p, hp⟩
    let hc := D.eOW τ₁ τ₂ x y hmax hx p
    refine ⟨D.bqN τ₁ τ₂ x y p hc, D.esP τ₁ τ₂ x y p hc,
      D.dRb τ₁ τ₂ x y p hc, ?_⟩
    exact hp.symm.trans (gAG D v8 p hc).symm
  · rintro ⟨q, hq₁, hq₂, ha⟩
    obtain ⟨p, hp⟩ := o17 D v8 hx hy htx hty q hq₁ hq₂
    exact ⟨p, hp.symm.trans ha.symm⟩
theorem o18 {τ : ℝ} {x y : G.Point}
    (hτ : 0 < τ) (hmax : τ ≤ iE)
    (htx : G.e9.rW x = T)
    (hty : G.e9.rW y = T - τ)
    (hx : x ∈ range e.tol9) (hy : y ∈ range e.tol9) :
    aQx G T 0 τ x y =
      aat F T (D.point_map x) (D.point_map y) τ := by
  have vJQ : G.e9.rW x = T - 0 := by simpa only [sub_zero] using htx
  unfold aQx aMx
  rw [vJP D v8 hmax hx hy vJQ hty]
  simp only [aat, dif_pos hτ]
theorem gAH {τ₁ τ₂ : ℝ} {x y : G.Point}
    (hmax : τ₂ ≤ iE) (hx : x ∈ range e.tol9)
    (p : zH G T τ₁ τ₂ x y)
    (hc : ∀ s ∈ Icc τ₁ τ₂, p.curve s ∈ range e.tol9) :
    ajV p ↔
      aEx F T τ₁ τ₂ (D.bqN τ₁ τ₂ x y p hc) := by
  have hy : y ∈ range e.tol9 := by
    have h := hc τ₂ ⟨p.ad4.le, le_rfl⟩
    rwa [p.aQy] at h
  constructor
  · intro hp q hq₁ hq₂
    obtain ⟨r, hr⟩ := o17 D v8 hx hy
      p.a0H p.bhl q
      (hq₁.trans (D.esP τ₁ τ₂ x y p hc))
      (hq₂.trans (D.dRb τ₁ τ₂ x y p hc))
    rw [gAG D v8 p hc, hr]
    exact hp r
  · intro hp r
    let hr := D.eOW τ₁ τ₂ x y hmax hx r
    rw [← gAG D v8 p hc,
      ← gAG D v8 r hr]
    apply hp (D.bqN τ₁ τ₂ x y r hr)
    · exact (D.esP τ₁ τ₂ x y r hr).trans
        (D.esP τ₁ τ₂ x y p hc).symm
    · exact (D.dRb τ₁ τ₂ x y r hr).trans
        (D.dRb τ₁ τ₂ x y p hc).symm
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO}
noncomputable def a4q (G : wN n X time I)
    (α : ℝ → G.Point) (J : Set ℝ) (s : ℝ) : ℝ :=
  2 * s ^ 2 * afA G.wC (α s) +
    (1 / 2 : ℝ) * G.e9.q8.inner (α s)
      (bcs G α J s) (bcs G α J s)
variable {G : wN n X time I} {α : ℝ → G.Point} {J : Set ℝ}
theorem ijf (j5 : aaM.{u} n)
    (hJ : Qr ℝ J) (hα : Qe (𝓘(ℝ, ℝ)) (gI n) ∞ α J) :
    Qh ℝ ∞ (a4q G α J) J := by
  have hA := lvz (G := G) hJ hα
  have d7 := G.e9.q8.contMDiff.comp_contMDiffOn hα
  have hpair := d7.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial G.Point ℝ) hA hA
  have hg : Qe (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) ∞
      (fun s => G.e9.q8.inner (α s)
        (bcs G α J s) (bcs G α J s)) J := by
    intro s hs
    simpa only [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_apply]
      using (Bundle.contMDiffWithinAt_totalSpace.mp (hpair s hs)).2
  have H := (j5.a1E X time I G.e9 G.slices
    G.oZ G.jN).2 G.wC
  have hscalar := (H.bdO.comp_contMDiffOn hα).contDiffOn
  exact ((contDiffOn_const.mul (contDiffOn_id.pow 2)).mul hscalar).add
    (contDiffOn_const.mul hg.contDiffOn)
theorem jGo {a b : ℝ} (ha : 0 ≤ a)
    (hα : Qe (𝓘(ℝ, ℝ)) (gI n) ∞ α (nU a b)) :
    Qe (𝓘(ℝ, ℝ)) (gI n) ∞ (fun τ => α (Real.sqrt τ)) (Ioo a b) := by
  intro τ hτ
  have hτ0 : 0 < τ := ha.trans_lt hτ.1
  have hs : Real.sqrt τ ∈ Ioo (Real.sqrt a) (Real.sqrt b) :=
    ⟨Real.sqrt_lt_sqrt ha hτ.1, Real.sqrt_lt_sqrt hτ0.le hτ.2⟩
  have hα' := (hα _ (Ioo_subset_Icc_self hs)).contMDiffAt (Icc_mem_nhds hs.1 hs.2)
  exact (hα'.comp τ (Real.contDiffAt_sqrt (ne_of_gt hτ0)).contMDiffAt).contMDiffWithinAt
theorem vJa {a b s : ℝ} (ha : 0 ≤ a)
    (hα : Qe (𝓘(ℝ, ℝ)) (gI n) ∞ α (nU a b))
    (hs : s ∈ Ioo (Real.sqrt a) (Real.sqrt b)) :
    (bcs G α (nU a b) s).val =
      (2 * s) • (aEb G (fun τ => α (Real.sqrt τ)) (s ^ 2)).val := by
  let β : ℝ → G.Point := fun τ => α (Real.sqrt τ)
  have hs0 : 0 < s := (Real.sqrt_nonneg a).trans_lt hs.1
  have hτ : s ^ 2 ∈ Ioo a b :=
    ⟨Real.lt_sq_of_sqrt_lt hs.1, (Real.lt_sqrt hs0.le).mp hs.2⟩
  have hβ := ((jGo ha hα _ hτ).contMDiffAt
    (isOpen_Ioo.mem_nhds hτ)).mdifferentiableAt (by simp)
  have iJ : α =ᶠ[𝓝 s] fun r => β (r ^ 2) := by
    filter_upwards [Ioi_mem_nhds hs0] with r hr
    simp only [β, Real.sqrt_sq hr.le]
  have hg := congrArg (fun L : ℝ →L[ℝ] ahC n => L 1)
    (iJ.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := gI n))
  have hw := congrArg (fun L : ℝ →L[ℝ] ahC n => L 1)
    (mfderivWithin_of_mem_nhds (I := 𝓘(ℝ, ℝ)) (I' := gI n)
      (f := α) (Icc_mem_nhds hs.1 hs.2))
  have hsq : Qm (fun r : ℝ => r ^ 2) (2 * s) s := by
    simpa using hasDerivAt_pow 2 s
  have fP8 : mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) (fun r : ℝ => r ^ 2) s (1 : ℝ) =
      (2 * s) • (1 : Qc (𝓘(ℝ, ℝ)) (s ^ 2)) := by
    have hm := hsq.hasFDerivAt.hasMFDerivAt.mfderiv
    have hv := congrArg (fun L : Qc (𝓘(ℝ, ℝ)) s →L[ℝ]
      Qc (𝓘(ℝ, ℝ)) (s ^ 2) => L 1) hm
    change mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) (fun r : ℝ => r ^ 2) s (1 : ℝ) =
      (ContinuousLinearMap.toSpanSingleton ℝ (2 * s)) (1 : ℝ) at hv
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul, smul_eq_mul, mul_one, one_mul]
      using hv
  have hchain := mfderiv_comp_apply s (f := fun r : ℝ => r ^ 2) (g := β)
    hβ hsq.differentiableAt.mdifferentiableAt (1 : ℝ)
  rw [fP8, map_smul] at hchain
  have aks := hw.trans (hg.trans hchain)
  have hp := congrArg (fun v : ahC n =>
    (G.e9.aou (α s) v).val) aks
  let v : ahC n := mfderiv (𝓘(ℝ, ℝ)) (gI n) β (s ^ 2) 1
  have hb : α s = β (s ^ 2) := by simp only [β, Real.sqrt_sq hs0.le]
  calc
    _ = (G.e9.aou (α s) ((2 * s) • v)).val := hp
    _ = (2 * s) • (G.e9.aou (α s) v).val := by
      rw [map_smul]
      rfl
    _ = (2 * s) • (G.e9.aou (β (s ^ 2)) v).val :=
      congrArg (fun w : ahC n => (2 * s) • w)
        (congrArg (fun q : G.Point => (G.e9.aou q v).val) hb)
private theorem vJb {q r : G.Point} (h : q = r)
    {A : G.Horizontal q} {B : G.Horizontal r} {c : ℝ} (hv : A.val = c • B.val) :
    G.e9.q8.inner q A A =
      c ^ 2 * G.e9.q8.inner r B B := by
  cases h
  have hAB : A = c • B := Subtype.ext hv
  rw [hAB]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring
theorem o1O {a b s : ℝ} (ha : 0 ≤ a)
    (hα : Qe (𝓘(ℝ, ℝ)) (gI n) ∞ α (nU a b))
    (hs : s ∈ Ioo (Real.sqrt a) (Real.sqrt b)) :
    a4q G α (nU a b) s =
      aD5 G (fun τ => α (Real.sqrt τ))
        (aEb G (fun τ => α (Real.sqrt τ))) (s ^ 2) * (2 * s) := by
  have hs0 : 0 < s := (Real.sqrt_nonneg a).trans_lt hs.1
  have abx := vJa (G := G) ha hα hs
  have hbase : α (Real.sqrt (s ^ 2)) = α s := by rw [Real.sqrt_sq hs0.le]
  have hpair : G.e9.q8.inner (α s)
      (bcs G α (nU a b) s)
      (bcs G α (nU a b) s) =
    (2 * s) ^ 2 * G.e9.q8.inner (α (Real.sqrt (s ^ 2)))
      (aEb G (fun τ => α (Real.sqrt τ)) (s ^ 2))
      (aEb G (fun τ => α (Real.sqrt τ)) (s ^ 2)) :=
    vJb hbase.symm abx
  unfold a4q aD5
  rw [hpair, congrArg (afA G.wC) hbase.symm]
  let kin := G.e9.q8.inner (α (Real.sqrt (s ^ 2)))
    (aEb G (fun τ => α (Real.sqrt τ)) (s ^ 2))
    (aEb G (fun τ => α (Real.sqrt τ)) (s ^ 2))
  let pot := afA G.wC (α (Real.sqrt (s ^ 2)))
  change 2 * s ^ 2 * pot + (1 / 2 : ℝ) * ((2 * s) ^ 2 * kin) =
    Real.sqrt (s ^ 2) * (pot + kin) * (2 * s)
  rw [Real.sqrt_sq hs0.le]
  ring
theorem o1M (j5 : aaM.{u} n)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hα : Qe (𝓘(ℝ, ℝ)) (gI n) ∞ α (nU a b)) :
    Ql (aD5 G (fun τ => α (Real.sqrt τ))
      (aEb G (fun τ => α (Real.sqrt τ)))) MeasureTheory.volume a b := by
  have yT : Real.sqrt a < Real.sqrt b := Real.sqrt_lt_sqrt ha hab
  have hdensity := (ijf j5 (uniqueDiffOn_Icc yT) hα).continuousOn
  exact M08.gAr ha hab.le
    (hdensity.intervalIntegrable_of_Icc yT.le)
    (fun _ hs => o1O ha hα hs)
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
theorem d9b {n : ℕ}
    (U : TopologicalSpace.Opens (Qa ℝ (Fin n)))
    (x y : U) (v : Qa ℝ (Fin n)) : M08.oX x v y = v :=
  U.vBI x y v
private theorem iiQ {n : ℕ}
    (U : TopologicalSpace.Opens (Qa ℝ (Fin n))) (x y : U) :
    extChartAt (𝓡 n) x y = y.val := by
  rw [extChartAt_coe]
  rfl
theorem oYs {n : ℕ}
    (U : TopologicalSpace.Opens (Qa ℝ (Fin n)))
    {J C : Set ℝ} (F : bY n U J) (T : ℝ)
    (htime : ∀ s ∈ C, T - s ^ 2 ∈ J) (x y : U) {s : ℝ} (hs : s ∈ C)
    (v w : Qa ℝ (Fin n)) :
    (F.connection (T - s ^ 2)).connection (fun _ : U => w) y v =
      M08.aEa F T x C (s, y.val) v w := by
  have hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source := by
    rw [U.bAE]
    exact mem_univ y
  have hframe : M08.oX x w = fun _ : U => w :=
    funext (fun y => d9b U x y w)
  have h := M08.doz F T htime hy hs v w
  rw [hframe] at h
  simpa only [d9b, iiQ,
    M08.fQf] using h
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  (b : G.jN.index)
  (W : aZN G.wC (G.jN.cylinder b) (G.jN.metric b))
private theorem d9c (x y : G.jN.wA b) :
    y ∈ (chartAt (Qa ℝ (Fin n)) x).source := by
  rw [(G.jN.wA b).bAE]
  exact mem_univ y
theorem eua (T : ℝ) (x y : G.jN.wA b) (s : ℝ)
    (t : (G.oZ.interval (G.jN.interval b)).Point)
    (ht : T - s ^ 2 = t.val) (v w : Qa ℝ (Fin n)) :
    M08.ac9 W.flow T x (s, y.val) v w =
      G.e9.q8.inner ((G.jN.cylinder b).tol9 (t, y))
        ((G.jN.metric b).abS t y v)
        ((G.jN.metric b).abS t y w) := by
  have h := M08.a5H W.flow T (d9c b x y) s v w
  rw [d9b, d9b, ht, W.amg] at h
  exact h
theorem vBJ
    (v8 : aR5.{u, 0} G.wC G.oZ)
    (T : ℝ) (x y : G.jN.wA b) (s : ℝ)
    (t : (G.oZ.interval (G.jN.interval b)).Point)
    (ht : T - s ^ 2 = t.val) :
    M08.ay9 W.flow T x (s, y.val) =
      2 * s ^ 2 * afA G.wC
        ((G.jN.cylinder b).tol9 (t, y)) := by
  have h := M08.fQn W.flow T (d9c b x y) s
  rw [ht, (dop b v8 W).scalar_eq] at h
  exact h
theorem vBK
    (v8 : aR5.{u, 0} G.wC G.oZ)
    (jo : kD.{0}) (T : ℝ) {C : Set ℝ}
    (hC : Qr ℝ C) (htime : ∀ s ∈ C, T - s ^ 2 ∈ (G.jN.interval b).domain)
    (x y : G.jN.wA b) {s : ℝ} (hs : s ∈ C) (hsN : C ∈ 𝓝 s)
    (t : (G.oZ.interval (G.jN.interval b)).Point)
    (ht : T - s ^ 2 = t.val) (v a w z : Qa ℝ (Fin n)) :
    M08.ac9 W.flow T x (s, y.val)
        (M08.be2 (M08.aEa W.flow T x C)
          (s, y.val) v a w) z =
      byg G.wC ((G.jN.cylinder b).tol9 (t, y))
        ((G.jN.metric b).abS t y v)
        ((G.jN.metric b).abS t y a)
        ((G.jN.metric b).abS t y z)
        ((G.jN.metric b).abS t y w) := by
  have h := M08.iiR W.flow jo T hC htime
    (d9c b x y) hs hsN v a w z
  rw [ht, (dop b v8 W).dNA] at h
  simpa only [d9b, iiQ, dCo,
    auf.toaFv] using h
theorem vBL
    (v8 : aR5.{u, 0} G.wC G.oZ)
    (hscalar : Qp (gI n) (𝓘(ℝ, ℝ)) ∞
      (afA G.wC))
    (jo : kD.{0}) (T : ℝ) {C : Set ℝ}
    (hC : Qr ℝ C) (htime : ∀ s ∈ C, T - s ^ 2 ∈ (G.jN.interval b).domain)
    (x y : G.jN.wA b) {s : ℝ} (hs : s ∈ C)
    (t : (G.oZ.interval (G.jN.interval b)).Point)
    (ht : T - s ^ 2 = t.val) (v w : Qa ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (fun q => M08.ay9 W.flow T x (s, q))) y.val v w -
      fderiv ℝ (fun q => M08.ay9 W.flow T x (s, q)) y.val
        (M08.aEa W.flow T x C (s, y.val) v w) =
      2 * s ^ 2 * dRY G
        ((G.jN.cylinder b).tol9 (t, y))
        ((G.jN.metric b).abS t y v)
        ((G.jN.metric b).abS t y w) := by
  have h := M08.iiS W.flow jo T hC htime
    (d9c b x y) hs v w
  rw [ht, oZl
    (dop b v8 W) hscalar] at h
  simpa only [d9b, iiQ, dCo,
    auf.toaFv] using h
theorem vBM
    (v8 : aR5.{u, 0} G.wC G.oZ)
    (jo : kD.{0}) (T : ℝ) {C : Set ℝ}
    (hC : Qr ℝ C) (htime : ∀ s ∈ C, T - s ^ 2 ∈ (G.jN.interval b).domain)
    (x y : G.jN.wA b) {s : ℝ} (hs : s ∈ C) (hsN : C ∈ 𝓝 s)
    (t : (G.oZ.interval (G.jN.interval b)).Point)
    (ht : T - s ^ 2 = t.val) (v w z : Qa ℝ (Fin n)) :
    M08.ac9 W.flow T x (s, y.val)
        (fderiv ℝ (M08.aEa W.flow T x C) (s, y.val) (1, 0) v w) z =
      2 * s * dRX G ((G.jN.cylinder b).tol9 (t, y))
        ((G.jN.metric b).abS t y v)
        ((G.jN.metric b).abS t y w)
        ((G.jN.metric b).abS t y z) := by
  have h := M08.lvp W.flow jo T hC htime
    (d9c b x y) hs hsN v w z
  rw [ht, oZm (dop b v8 W)] at h
  simpa only [d9b, iiQ, dCo,
    auf.toaFv] using h
theorem vBN
    (v8 : aR5.{u, 0} G.wC G.oZ)
    (jo : kD.{0}) (T : ℝ) {C : Set ℝ}
    (hC : Qr ℝ C) (htime : ∀ s ∈ C, T - s ^ 2 ∈ (G.jN.interval b).domain)
    (x y : G.jN.wA b) {s : ℝ} (hs : s ∈ C) (hsN : C ∈ 𝓝 s)
    (t : (G.oZ.interval (G.jN.interval b)).Point)
    (ht : T - s ^ 2 = t.val) (v w : Qa ℝ (Fin n)) :
    fderiv ℝ (M08.ac9 W.flow T x) (s, y.val) (1, 0) v w =
      4 * s * arB G.wC ((G.jN.cylinder b).tol9 (t, y))
        ((G.jN.metric b).abS t y v)
        ((G.jN.metric b).abS t y w) := by
  have h := M08.iiT W.flow jo T hC htime
    (d9c b x y) hs hsN v w
  rw [ht, (dop b v8 W).b86] at h
  simpa only [d9b, iiQ, dCo,
    auf.toaFv] using h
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
  {T τ₁ τ₂ : ℝ} {x y : G.Point} (p : zH G T τ₁ τ₂ x y)
  (b : G.jN.index)
  (lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
    G.jN.wA b) (η : ℝ → Qa ℝ (Fin n))
theorem jFw {U : Set G.Point} (hU : IsOpen U)
    (hlift : Qe (gI n) (gI n) ∞ lift U)
    (hη : Je ℝ ∞ η) (hsupport : tsupport η ⊆ Ioo τ₁ τ₂)
    (hsrc : ∀ t ∈ tsupport η, p.curve t ∈ U) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ tsupport η, ∀ v ∈ Ioo (-r) r,
      (lift (p.curve t)).2.val + v • η t ∈ G.jN.wA b := by
  let J := Ioo τ₁ τ₂ ∩ p.curve ⁻¹' U
  have hp := p.a2Y.continuousOn
  have hJ : IsOpen J := hp.isOpen_inter_preimage isOpen_Ioo hU
  have hL : Qf (fun t => lift (p.curve t)) J :=
    hlift.continuousOn.comp (hp.mono inter_subset_left) (fun _ ht => ht.2)
  have hshift : Qf
      (fun z : ℝ × ℝ => (lift (p.curve z.1)).2.val + z.2 • η z.1) (J ×ˢ univ) :=
    ((continuous_subtype_val.comp_continuousOn hL.snd).comp continuousOn_fst
      (fun _ hz => hz.1)).add
        (continuousOn_snd.smul (hη.continuous.comp continuous_fst).continuousOn)
  let Ω := (J ×ˢ univ) ∩
    (fun z : ℝ × ℝ => (lift (p.curve z.1)).2.val + z.2 • η z.1) ⁻¹'
      (G.jN.wA b : Set (Qa ℝ (Fin n)))
  have hΩ : IsOpen Ω :=
    hshift.isOpen_inter_preimage (hJ.prod isOpen_univ) (G.jN.wA b).isOpen
  have hK : Qs (tsupport η) := isCompact_Icc.of_isClosed_subset
    (isClosed_tsupport η) (hsupport.trans Ioo_subset_Icc_self)
  have hzero : tsupport η ×ˢ {(0 : ℝ)} ⊆ Ω := by
    rintro ⟨t, v⟩ ⟨ht, hv⟩
    have hv0 : v = 0 := mem_singleton_iff.mp hv
    refine ⟨⟨⟨hsupport ht, hsrc t ht⟩, mem_univ v⟩, ?_⟩
    change (lift (p.curve t)).2.val + v • η t ∈ G.jN.wA b
    simpa only [hv0, zero_smul, add_zero] using (lift (p.curve t)).2.property
  obtain ⟨r, hr, _, hKr⟩ := M08.gzP hK hΩ hzero zero_lt_one
  exact ⟨r, hr, fun t ht v hv => (hKr (show (t, v) ∈ tsupport η ×ˢ Ioo (-r) r
    from ⟨ht, hv⟩)).2⟩
noncomputable def vys (j5 : aaM.{u} n)
    {U : Set G.Point} (hU : IsOpen U)
    (hlift : Qe (gI n) (gI n) ∞ lift U)
    (hright : ∀ q ∈ U, (G.jN.cylinder b).tol9 (lift q) = q)
    {a c : ℝ} (ha : τ₁ < a) (hac : a < c) (hc : c < τ₂)
    (hη : Je ℝ ∞ η) (hsupport : tsupport η ⊆ Ioo a c)
    (hsrc : ∀ t ∈ tsupport η, p.curve t ∈ U) (v : ℝ)
    (hshift : ∀ t ∈ tsupport η,
      (lift (p.curve t)).2.val + v • η t ∈ G.jN.wA b) :
    zH G T τ₁ τ₂ x y := by
  have hsupp : tsupport η ⊆ Ioo τ₁ τ₂ :=
    fun _ ht => ⟨ha.trans (hsupport ht).1, (hsupport ht).2.trans hc⟩
  apply luN j5 p (bhw p b lift η v)
    ha hac hc
  · exact oYx p b lift η hU hlift hright hη
      hsupp hsrc hshift
  · exact luE p b lift η hU hlift hright hη hsrc hshift
  · intro t ht
    apply jE8 p b lift η (fun s hs => ?_) ht v
    exact ((G.jN.cylinder b).asE (lift (p.curve s))).symm.trans
      (congrArg G.e9.rW (hright _ (hsrc s hs)))
  · intro t ht
    exact eQH p b lift η
      (fun hs => ht (Ioo_subset_Icc_self (hsupport hs))) v
theorem vBW
    (j5 : aaM.{u} n) (hmin : ajV p)
    {U : Set G.Point} (hU : IsOpen U)
    (hlift : Qe (gI n) (gI n) ∞ lift U)
    (hright : ∀ q ∈ U, (G.jN.cylinder b).tol9 (lift q) = q)
    {a c : ℝ} (ha : τ₁ < a) (hac : a < c) (hc : c < τ₂)
    (hη : Je ℝ ∞ η) (hsupport : tsupport η ⊆ Ioo a c)
    (hsrc : ∀ t ∈ tsupport η, p.curve t ∈ U) :
    IsLocalMin (fun v => ∫ t in a..c,
      aD5 G (bhw p b lift η v)
        (aEb G (bhw p b lift η v)) t) 0 := by
  have hsupp : tsupport η ⊆ Ioo τ₁ τ₂ :=
    fun _ ht => ⟨ha.trans (hsupport ht).1, (hsupport ht).2.trans hc⟩
  obtain ⟨r, hr, hshift⟩ := jFw p b lift η hU hlift hη hsupp hsrc
  have hzero : bhw p b lift η 0 = p.curve :=
    funext (jE7 p b lift η (fun t ht => hright _ (hsrc t ht)))
  have hbase : (∫ t in a..c, aD5 G (bhw p b lift η 0)
      (aEb G (bhw p b lift η 0)) t) =
        ∫ t in a..c, a0I G p t := by
    apply intervalIntegral.integral_congr_Ioo_of_le hac.le
    intro t ht
    exact gzR p ⟨ha.trans ht.1, ht.2.trans hc⟩
      (Filter.EventuallyEq.of_eq hzero)
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hr) hr] with v hv
  rw [hbase]
  apply vAh j5 p hmin
    (bhw p b lift η v) ha hac hc
  · exact oYx p b lift η hU hlift hright hη hsupp hsrc
      (fun t ht => hshift t ht v hv)
  · exact luE p b lift η hU hlift hright hη hsrc
      (fun t ht => hshift t ht v hv)
  · intro t ht
    apply jE8 p b lift η (fun s hs => ?_) ht v
    exact ((G.jN.cylinder b).asE (lift (p.curve s))).symm.trans
      (congrArg G.e9.rW (hright _ (hsrc s hs)))
  · intro t ht
    exact eQH p b lift η
      (fun hs => ht (Ioo_subset_Icc_self (hsupport hs))) v
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {γ : ℝ → G.Point} {Y : ∀ s, G.Horizontal (γ s)}
noncomputable def vzQ
    (e : Bundle.Trivialization (Qa ℝ (Fin n))
      (Bundle.TotalSpace.proj : Bundle.TotalSpace (Qa ℝ (Fin n))
        G.Horizontal → G.Point)) [MemTrivializationAtlas e]
    {J U : Set ℝ} (hU : IsOpen U) (hJU : J ⊆ U)
    (y : ℝ → Qa ℝ (Fin n)) (hy : Qh ℝ ∞ y U)
    (hγ : ∀ s ∈ J, γ s ∈ e.baseSet)
    (hY : ∀ s ∈ J, e.symm (γ s) (y s) = Y s) :
    ahK G γ J Y where
  extension r p := e.symm p (y r)
  domain := e.baseSet
  aHN := e.open_baseSet
  arY := hγ
  wA_smooth r := by
    have hmap : Qe (gI n)
        ((gI n).prod (𝓡 n)) ∞
        (fun p : G.Point => (p, y r)) e.baseSet :=
      contMDiffOn_id.prodMk contMDiffOn_const
    exact (e.contMDiffOn_symm.comp hmap
      (fun _ hp => e.mem_target.mpr hp)).congr
        (fun p hp => e.mk_symm hp (y r))
  aoa := by
    refine ⟨U ×ˢ e.baseSet, hU.prod e.open_baseSet,
      fun s hs => ⟨hJU hs, hγ s hs⟩, ?_⟩
    have hmap : Qe ((𝓘(ℝ, ℝ)).prod (gI n))
        ((gI n).prod (𝓡 n)) ∞
        (fun z : ℝ × G.Point => (z.2, y z.1)) (U ×ˢ e.baseSet) :=
      contMDiffOn_snd.prodMk (hy.contMDiffOn.comp contMDiffOn_fst (fun _ hz => hz.1))
    exact (e.contMDiffOn_symm.comp hmap
      (fun _ hz => e.mem_target.mpr hz.2)).congr
        (fun z hz => e.mk_symm hz.2 (y z.1))
  agrees := hY
  b5X s hs := by
    let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
      ⟨G.e9.q8.toRiemannianMetric⟩
    have hd := (hy.contDiffAt (hU.mem_nhds (hJU hs))).differentiableAt (by simp)
    refine ⟨e.symmL ℝ (γ s) (deriv y s), ?_⟩
    simpa only [Function.comp_def, e.symmL_apply (hγ s hs)] using
      ((e.symmL ℝ (γ s)).hasFDerivAt.comp_hasDerivAt s hd.hasDerivAt)
end PoincareMT.k6
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {J : Set ℝ} (F : bY n M J) (T : ℝ) (x : M)
noncomputable def ii5 (C : Set ℝ)
    (q : ℝ → Qa ℝ (Fin n)) (s : ℝ) :
    (Qa ℝ (Fin n) × Qa ℝ (Fin n)) →L[ℝ]
      Qa ℝ (Fin n) × Qa ℝ (Fin n) :=
  M08.dSe
    (M08.dow F T x (s, q s))
    (M08.aEa F T x C (s, q s) (derivWithin q C s))
    (M08.cgI F T x C (s, q s) (derivWithin q C s))
    (M08.aYK C (extChartAt (𝓡 n) x).target (M08.ac9 F T x) (s, q s))
theorem oZ5
    (jo : kD.{u}) {C : Set ℝ} (hC : Qr ℝ C)
    (htime : ∀ s ∈ C, T - s ^ 2 ∈ J) {q : ℝ → Qa ℝ (Fin n)}
    (hq : Qh ℝ ∞ q C) (hmem : MapsTo q C (extChartAt (𝓡 n) x).target) :
    Qh ℝ ∞ (ii5 F T x C q) C := by
  have hpoint := contDiffOn_id.prodMk hq
  have hmap : MapsTo (fun s => (s, q s)) C (C ×ˢ (extChartAt (𝓡 n) x).target) :=
    fun _ hs => ⟨hs, hmem hs⟩
  have hA := hq.derivWithin hC (m := ∞) (by simp)
  have hB := (M08.jFf F T x htime).comp hpoint hmap
  have hΓ := ((M08.d88 F T x hC htime).comp hpoint hmap).clm_apply hA
  have hV := (M08.jFx F jo T x hC htime).comp
    (hpoint.prodMk hA) (fun s hs => ⟨hmap hs, mem_univ _⟩)
  have hH := (M08.dOY hC (isOpen_extChartAt_target (I := 𝓡 n) x)
    (M08.ac9 F T x) (M08.btE F T x htime)).comp
    hpoint hmap
  exact M08.jFK hB hΓ hV hH
theorem vDI
    (jo : kD.{u}) {a b t₀ : ℝ} (hab : a < b)
    (htime : ∀ s ∈ Icc a b, T - s ^ 2 ∈ J) {q : ℝ → Qa ℝ (Fin n)}
    (hq : Qh ℝ ∞ q (Icc a b))
    (hmem : MapsTo q (Icc a b) (extChartAt (𝓡 n) x).target)
    (ht₀ : t₀ ∈ Icc a b) (z₀ : Qa ℝ (Fin n) × Qa ℝ (Fin n)) :
    ∃ z : ℝ → Qa ℝ (Fin n) × Qa ℝ (Fin n),
      z t₀ = z₀ ∧ Qh ℝ ∞ z (Icc a b) ∧
      ∀ s ∈ Icc a b, Qn z
        (ii5 F T x (Icc a b) q s (z s)) (Icc a b) s := by
  have hL := oZ5 F T x jo (uniqueDiffOn_Icc hab)
    htime hq hmem
  obtain ⟨z, hz₀, hzd⟩ := M08.jFg _ hL.continuousOn ht₀ z₀
  exact ⟨z, hz₀, M08.jFh _ hL hzd, hzd⟩
theorem vDq
    (jo : kD.{u}) {a b t₀ : ℝ} (hab : a < b)
    (htime : ∀ s ∈ Icc a b, T - s ^ 2 ∈ J) {q : ℝ → Qa ℝ (Fin n)}
    (hq : Qh ℝ ∞ q (Icc a b))
    (hmem : MapsTo q (Icc a b) (extChartAt (𝓡 n) x).target)
    (ht₀ : t₀ ∈ Icc a b) {f g : ℝ → Qa ℝ (Fin n) × Qa ℝ (Fin n)}
    (hf : ∀ s ∈ Icc a b, Qn f
      (ii5 F T x (Icc a b) q s (f s)) (Icc a b) s)
    (hg : ∀ s ∈ Icc a b, Qn g
      (ii5 F T x (Icc a b) q s (g s)) (Icc a b) s)
    (heq : f t₀ = g t₀) : EqOn f g (Icc a b) :=
  M08.lvR _
    (oZ5 F T x jo (uniqueDiffOn_Icc hab)
      htime hq hmem).continuousOn ht₀ hf hg heq
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  (R : agU G p)
theorem gz3 {s : ℝ}
    (hs : s ∈ nU τ₁ τ₂) :
    ∃ (b : G.jN.index) (N : Set ℝ)
      (β : ℝ → (G.oZ.interval (G.jN.interval b)).Point ×
        G.jN.wA b), IsOpen N ∧ s ∈ N ∧
      Qe (𝓘(ℝ, ℝ)) (gI n) ∞ β (nU τ₁ τ₂ ∩ N) ∧
      (∀ r ∈ nU τ₁ τ₂ ∩ N,
        (G.jN.cylinder b).tol9 (β r) = R.curve r) ∧
      (∀ r ∈ nU τ₁ τ₂ ∩ N, (β r).1.val = T - r ^ 2) := by
  obtain ⟨b, U, lift, hU, hsU, hlift, hright, lB⟩ := cbj G (R.curve s)
  have hR := R.smooth.mono R.adn
  have hpre : R.curve ⁻¹' U ∈ 𝓝[nU τ₁ τ₂] s :=
    (hR.continuousOn s hs).preimage_mem_nhdsWithin (hU.mem_nhds hsU)
  obtain ⟨N, hN, hsN, hsub⟩ := mem_nhdsWithin.mp hpre
  have hmap : MapsTo R.curve (nU τ₁ τ₂ ∩ N) U :=
    fun _ hr => hsub ⟨hr.2, hr.1⟩
  refine ⟨b, N, fun r => lift (R.curve r), hN, hsN,
    hlift.comp (hR.mono inter_subset_left) hmap, ?_, ?_⟩
  · intro r hr
    exact hright _ (hmap hr)
  · intro r hr
    exact (lB _ (hmap hr)).trans (R.ay6 r hr.1)
theorem luO :
    ∃ (m : ℕ) (t : Fin (m + 1) → ℝ) (b : Fin m → G.jN.index)
      (l r : Fin m → ℝ)
      (β : ∀ i, ℝ → (G.oZ.interval (G.jN.interval (b i))).Point ×
        G.jN.wA (b i)),
      0 < m ∧ Monotone t ∧ t 0 = Real.sqrt τ₁ ∧ t (Fin.last m) = Real.sqrt τ₂ ∧
      ∀ i, Real.sqrt τ₁ ≤ l i ∧ l i < r i ∧ r i ≤ Real.sqrt τ₂ ∧
        l i ≤ t i.castSucc ∧ t i.succ ≤ r i ∧
        Qe (𝓘(ℝ, ℝ)) (gI n) ∞ (β i) (Icc (l i) (r i)) ∧
        (∀ s ∈ Icc (l i) (r i),
          (G.jN.cylinder (b i)).tol9 (β i s) = R.curve s) ∧
        (∀ s ∈ Icc (l i) (r i), (β i s).1.val = T - s ^ 2) ∧
        ∀ s ∈ Icc (t i.castSucc) (t i.succ),
          Icc (l i) (r i) ∈ 𝓝[nU τ₁ τ₂] s := by
  classical
  let C := nU τ₁ τ₂
  choose b N β hN hsN hβ hrec lB using
    (fun s : C => gz3 R s.property)
  have hcover : C ⊆ ⋃ i, N i := by
    intro s hs
    exact mem_iUnion.mpr ⟨⟨s, hs⟩, hsN ⟨s, hs⟩⟩
  obtain ⟨m, t, k, l, r, hm, ht, hta, htb, hp⟩ :=
    M08.ii2 N hN
      (Real.sqrt_lt_sqrt p.akW p.ad4) hcover
  refine ⟨m, t, fun i => b (k i), l, r, fun i => β (k i), hm, ht, hta, htb, ?_⟩
  intro i
  obtain ⟨hal, hlr, hrb, hlt, htr, hsub, iJ⟩ := hp i
  have hmap : Icc (l i) (r i) ⊆ C ∩ N (k i) :=
    fun _ hs => ⟨Icc_subset_Icc hal hrb hs, hsub hs⟩
  exact ⟨hal, hlr, hrb, hlt, htr, (hβ (k i)).mono hmap,
    fun s hs => hrec (k i) s (hmap hs), fun s hs => lB (k i) s (hmap hs), iJ⟩
end PoincareMT.k6
end
section
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.k6
variable {E : Type*} [Qd E] [Qj ℝ E]
  {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (q : ℝ × ℝ → E)
  (hq : Qh ℝ ∞ q Ω) {p : ℝ × ℝ} (hp : p ∈ Ω)
  (Γ : ℝ × E → E →L[ℝ] E →L[ℝ] E)
include hΩ hq hp
theorem oZG :
    M08.a71 Γ q (M08.apJ q) p =
      deriv (deriv (fun v => q (p.1, v))) p.2 +
        Γ (p.1, q p) (deriv (fun v => q (p.1, v)) p.2)
          (deriv (fun v => q (p.1, v)) p.2) := by
  have hqd := (hq.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
  have hY := M08.b5a hΩ q hq
  have hYd := (hY.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
  have iJ : ∀ᶠ v in 𝓝 p.2, (p.1, v) ∈ Ω :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hΩ.mem_nhds hp)
  have heq : (fun v => M08.apJ q (p.1, v)) =ᶠ[𝓝 p.2]
      deriv (fun v => q (p.1, v)) := by
    filter_upwards [iJ] with v hv
    exact (M08.bCn q
      ((hq.contDiffAt (hΩ.mem_nhds hv)).differentiableAt (by simp))).deriv.symm
  change fderiv ℝ (M08.apJ q) p (0, 1) +
    Γ (p.1, q p) (fderiv ℝ q p (0, 1)) (fderiv ℝ q p (0, 1)) = _
  rw [← (M08.bCn _ hYd).deriv, heq.deriv_eq,
    ← (M08.bCn q hqd).deriv]
theorem vCJ {S : Set ℝ} (hS : S ∈ 𝓝 p.1) :
    M08.bcu Γ q (M08.apJ q) p =
      derivWithin (fun r => deriv (fun v => q (r, v)) p.2) S p.1 +
        Γ (p.1, q p) (derivWithin (fun r => q (r, p.2)) S p.1)
          (deriv (fun v => q (p.1, v)) p.2) := by
  have hqd := (hq.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
  have hY := M08.b5a hΩ q hq
  have hYd := (hY.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
  have iJ : ∀ᶠ r in 𝓝 p.1, (r, p.2) ∈ Ω :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hΩ.mem_nhds hp)
  have heq : (fun r => M08.apJ q (r, p.2)) =ᶠ[𝓝 p.1]
      (fun r => deriv (fun v => q (r, v)) p.2) := by
    filter_upwards [iJ] with r hr
    exact (M08.bCn q
      ((hq.contDiffAt (hΩ.mem_nhds hr)).differentiableAt (by simp))).deriv.symm
  change fderiv ℝ (M08.apJ q) p (1, 0) +
    Γ (p.1, q p) (fderiv ℝ q p (1, 0)) (fderiv ℝ q p (0, 1)) = _
  rw [← (M08.bkj _ hYd).deriv, heq.deriv_eq,
    ← (M08.bkj q hqd).deriv,
    ← (M08.bCn q hqd).deriv,
    derivWithin_of_mem_nhds hS, derivWithin_of_mem_nhds hS]
theorem vCO {S : Set ℝ} (hS : S ∈ 𝓝 p.1) :
    M08.bcu Γ q (M08.aue q) p =
      derivWithin (derivWithin (fun r => q (r, p.2)) S) S p.1 +
        Γ (p.1, q p) (derivWithin (fun r => q (r, p.2)) S p.1)
          (derivWithin (fun r => q (r, p.2)) S p.1) := by
  have hqd := (hq.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
  have hA := M08.b48 hΩ q hq
  have hAd := (hA.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
  have iJ : ∀ᶠ r in 𝓝 p.1, (r, p.2) ∈ Ω :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hΩ.mem_nhds hp)
  have heq : (fun r => M08.aue q (r, p.2)) =ᶠ[𝓝 p.1]
      derivWithin (fun r => q (r, p.2)) S := by
    filter_upwards [iJ, isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hS)]
      with r hr hrS
    exact (M08.bkj q
      ((hq.contDiffAt (hΩ.mem_nhds hr)).differentiableAt (by simp))).deriv.symm.trans
        (derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hrS)).symm
  change fderiv ℝ (M08.aue q) p (1, 0) +
    Γ (p.1, q p) (fderiv ℝ q p (1, 0)) (fderiv ℝ q p (1, 0)) = _
  rw [← (M08.bkj _ hAd).deriv, heq.deriv_eq,
    ← (M08.bkj q hqd).deriv,
    derivWithin_of_mem_nhds hS, derivWithin_of_mem_nhds hS]
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
noncomputable def bfR (α : ℝ × ℝ → G.Point) (s u : ℝ) :
    G.Horizontal (α (s, u)) :=
  G.e9.aou (α (s, u))
    (mfderiv 𝓘(ℝ) (gI n) (fun r => α (r, u)) s (1 : ℝ))
noncomputable def bq3 (α : ℝ × ℝ → G.Point) (s u : ℝ) :
    G.Horizontal (α (s, u)) :=
  G.e9.aou (α (s, u))
    (mfderiv 𝓘(ℝ) (gI n) (fun r => α (s, r)) u (1 : ℝ))
set_option maxHeartbeats 2000000 in
theorem lu2
    (v8 : ao8.{0} n)
    {α : ℝ × ℝ → G.Point} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hα : Qe ((𝓘(ℝ)).prod 𝓘(ℝ)) (gI n) ∞ α Ω)
    {s u : ℝ} (hp : (s, u) ∈ Ω) {J K : Set ℝ}
    (hJ : J ∈ 𝓝 s) (hK : K ∈ 𝓝 u)
    (ES : ahK G (fun r => α (r, u)) J
      (fun r => bq3 α r u))
    (EU : ahK G (fun r => α (s, r)) K
      (fun r => bfR α s r)) :
    as7 G (fun r => α (r, u)) J
        (fun r => bq3 α r u) ES s =
      as7 G (fun r => α (s, r)) K
        (fun r => bfR α s r) EU u := by
  let x := α (s, u)
  let e := trivializationAt (Qa ℝ (Fin n)) G.Horizontal x
  let c := extChartAt (gI n) x
  let O := Ω ∩ α ⁻¹' (c.source ∩ e.baseSet)
  let z := c ∘ α
  let a := fun r => deriv (fun v => z (r, v)) u
  let b := fun v => deriv (fun r => z (r, v)) s
  have hO : IsOpen O := hα.continuousOn.isOpen_inter_preimage hΩ
    ((isOpen_extChartAt_source (I := gI n) x).inter e.open_baseSet)
  have hx : x ∈ c.source := mem_extChartAt_source x
  have he : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hpO : (s, u) ∈ O := ⟨hp, hx, he⟩
  have hA (q : ℝ × ℝ) (hq : q ∈ O) :
      Qo ((𝓘(ℝ)).prod 𝓘(ℝ)) (gI n) α q :=
    (hα.contMDiffAt (hΩ.mem_nhds hq.1)).mdifferentiableAt (by simp)
  have hz : Qh ℝ ∞ z O := by
    intro q hq
    have hc : ContMDiffAt (gI n) 𝓘(ℝ, ahC n) ∞ c (α q) :=
      contMDiffAt_extChartAt' (I := gI n) (n := ∞)
        (by simpa only [c, extChartAt_source] using hq.2.1)
    have h := hc.comp q (hα.contMDiffAt (hΩ.mem_nhds hq.1))
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h.contDiffAt.contDiffWithinAt
  obtain ⟨k, hb, ha⟩ := M08.gqW hO z hz hpO
  have hsA : Qo 𝓘(ℝ) (gI n) (fun r => α (r, u)) s :=
    (hA _ hpO).comp s (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have huA : Qo 𝓘(ℝ) (gI n) (fun v => α (s, v)) u :=
    (hA _ hpO).comp u (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have hC := (vCh e hx he).mdifferentiableAt
    (by simp)
  have lvL := oZX hC hsA ha
  have g7p := oZX hC huA hb
  have dCw : ∀ᶠ r in 𝓝 s, (r, u) ∈ O :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hO.mem_nhds hpO)
  have b0m : ∀ᶠ v in 𝓝 u, (s, v) ∈ O :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hO.mem_nhds hpO)
  have vDe : (fun r => e.continuousLinearMapAt ℝ (α (r, u))
      (bq3 α r u)) =ᶠ[𝓝 s]
        (fun r => fQp e x (α (r, u)) (a r)) := by
    filter_upwards [dCw] with r hr
    exact (oZE e hr.2.1
      ((hA _ hr).comp u (mdifferentiableAt_const.prodMk mdifferentiableAt_id))).symm
  have vDf : (fun v => e.continuousLinearMapAt ℝ (α (s, v))
      (bfR α s v)) =ᶠ[𝓝 u]
        (fun v => fQp e x (α (s, v)) (b v)) := by
    filter_upwards [b0m] with v hv
    exact (oZE e hv.2.1
      ((hA _ hv).comp s (mdifferentiableAt_id.prodMk mdifferentiableAt_const))).symm
  have gAc := oZT e ES (mem_of_mem_nhds hJ) he
    (uniqueDiffWithinAt_of_mem_nhds hJ) hsA.mdifferentiableWithinAt
  have gAd := oZT e EU (mem_of_mem_nhds hK) he
    (uniqueDiffWithinAt_of_mem_nhds hK) huA.mdifferentiableWithinAt
  rw [(lvL.congr_of_eventuallyEq vDe).hasDerivWithinAt.derivWithin
    (uniqueDiffWithinAt_of_mem_nhds hJ)] at gAc
  rw [(g7p.congr_of_eventuallyEq vDf).hasDerivWithinAt.derivWithin
    (uniqueDiffWithinAt_of_mem_nhds hK)] at gAd
  have ii1 : VectorField.oX (gI n) x (b u) x =
      mfderiv 𝓘(ℝ) (gI n) (fun r => α (r, u)) s (1 : ℝ) :=
    VectorField.lvD (gI n)
      (by simpa only [c, extChartAt_source] using hx) hsA
  have oZY : VectorField.oX (gI n) x (a s) x =
      mfderiv 𝓘(ℝ) (gI n) (fun v => α (s, v)) u (1 : ℝ) :=
    VectorField.lvD (gI n)
      (by simpa only [c, extChartAt_source] using hx) huA
  have b56 : bq3 α s u = eQT x (a s) x :=
    congrArg (G.e9.aou x) oZY.symm
  have aw6 : bfR α s u = eQT x (b u) x :=
    congrArg (G.e9.aou x) ii1.symm
  have ht := vCk e v8 hx he (a s) (b u)
  apply (e.continuousLinearEquivAt ℝ x he).injective
  simp only [e.coe_continuousLinearEquivAt_eq he]
  rw [gAc, gAd]
  simp only [mfderivWithin_of_mem_nhds hJ, mfderivWithin_of_mem_nhds hK]
  rw [b56, aw6, ← ii1, ← oZY]
  have hsum := congrArg (fun v => v + fQp e x x k) ht
  convert! hsum using 1 <;> abel
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Topology
open scoped Manifold ContDiff Bundle
noncomputable section
namespace PoincareMT.oY
variable {n : ℕ} {M : Type*} [Qb M]
  [Qg (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {a b : ℝ}
theorem ck1 {F : bY n M (Set.Icc a b)}
    {circumference : ℝ} (P : ac5 F circumference) :
    kWf P := by
  let := P.charts.chartedSpace
  let E := Qa ℝ (Fin n)
  have hzero (p : M) : PoincareMT.aaE.Variation.Geometry.aaf p (0 : E) = 0 := by
    funext y
    simp only [PoincareMT.aaE.Variation.Geometry.aaf, VectorField.mpullback, map_zero]
    rfl
  have aaL (p : M) : P.charts.aHO p 0 1 = P.charts.aWi := by
    funext q
    simp only [bqh.aHO, hzero, Pi.zero_apply, one_smul,
      bqh.aWi]
  have hsplit (q : P.charts.Point) :
      P.charts.split q (P.charts.aWi q) = (0, P.circle.frame q.2) :=
    (P.charts.split q).apply_symm_apply _
  have m5 (t : ℝ) (q : P.charts.Point) (V W : Qc (𝓡 (n + 1)) q) :=
    ep1 (F.metric t) (F.connection t) P.circle P.charts
      (P.flow.metric t) (P.flow.connection t) (P.ahN t) q V W
  refine {
    d47 := d47 P.circle
    c8V := ?_
    hP8 := ?_
    fHz := ?_
    jrE := ?_
    okU := fun t => h3P (F.metric t) (F.connection t)
      P.circle P.charts (P.flow.metric t) (P.flow.connection t) (P.ahN t)
    e4_split := m5
    e4_derivative_split := fun t => yLa (F.metric t)
      (F.connection t) P.circle P.charts (P.flow.metric t) (P.flow.connection t) (P.ahN t)
  }
  · intro q
    have hfst : Qp (𝓡 (n + 1)) (𝓡 n) ∞ (Prod.fst : P.charts.Point → M) :=
      contMDiff_fst.comp P.charts.aI7
    have hopen : IsOpen {z : P.charts.Point | z.1 ∈ (chartAt E q.1).source} :=
      (chartAt E q.1).open_source.preimage hfst.continuous
    rw [← aaL q.1]
    exact (P.charts.c9p q.1 0 1).contMDiffAt
      (hopen.mem_nhds (mem_chart_source E q.1))
  · intro t q
    rw [P.ahN, hsplit]
    simp only [map_zero, zero_add, (d47 P.circle).gq3]
  · intro t q V
    have hp : q.1 ∈ (chartAt E q.1).source := mem_chart_source E q.1
    obtain ⟨v, r, hv⟩ := P.charts.dy7 q.1 q hp V
    have h := fHI (F.metric t) (F.connection t) P.circle
      P.charts (P.flow.metric t) (P.flow.connection t) (P.ahN t) q.1 v 0 r 1 q hp
    rw [aaL, hv, hzero] at h
    simp only [CovariantDerivative.zero, Pi.zero_apply, zero_apply] at h
    apply (P.charts.split q).injective
    rw [map_zero]
    change P.charts.split q ((P.flow.connection t).connection P.charts.aWi q V) = (0, 0)
    exact h
  · intro t q V
    rw [m5, hsplit]
    obtain ⟨A, hA⟩ := (aaH.isSmoothCovariantTensor_ricciEvaluation (F.connection t)).1 q.1
    change (F.connection t).v9 q.1 ![(P.charts.split q V).1, 0] = 0
    rw [hA]
    exact A.map_coord_zero 1 rfl
end PoincareMT.oY
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  [Qv M] [T3Space M] [SecondCountableTopology M]
theorem yYj {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T iE : ℝ) {a₀ c b : ℝ}
    (ha₀ : 0 ≤ a₀) (iEV : a₀ < c) (hcb : c < b) (hcm : c ^ 2 < iE)
    (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T))
    (htime : ∀ s ∈ Ioo 0 b, T - s ^ 2 ∈ interior J) (α₀ : ℝ → M)
    (hα₀ : bf7 F T α₀ (Ioo a₀ b)) :
    ∃ β : ℝ → M, bf7 F T β (Ioo 0 b) ∧
      ContMDiffWithinAt (𝓘(ℝ, ℝ)) (𝓡 n) ∞ β (Ici 0) 0 ∧
      EqOn β α₀ (Ioo c b) := by
  have hc : 0 < c := ha₀.trans_lt iEV
  obtain ⟨a, ha, hac, α, hα, qcr, hmin⟩ := yYo F jo T
    ha₀ iEV hcb (fun s hs ↦ interior_subset (htime s hs)) α₀ hα₀
  have qcs (s : ℝ) (hs : s ∈ Ioo a b) : T - s ^ 2 ∈ interior J :=
    htime s ⟨ha.trans_lt hs.1, hs.2⟩
  obtain ⟨E, hE⟩ := qcp F jo T isOpen_Ioo hα qcs
  obtain ⟨D, hD, hbound⟩ := yYp
    F jo T iE c hc hcm ko acn
  let L := D * (fpV F T α (Ioo a b) c + 1)
  have hL : 0 ≤ L := mul_nonneg hD.le
    (by linarith [qct F T α (Ioo a b) c])
  have oM (s : ℝ) (hs : s ∈ Ioc a c) : apu (F.metric T) α s ≤ L :=
    hbound a b α ha hac hcb hα.smooth (fun r hr ↦ interior_subset (qcs r hr)) E hE s hs
  have hg : mC (F.metric T) := acn.1 T
    ⟨sub_le_self T ((sq_nonneg c).trans_lt hcm).le, le_rfl⟩
  have iA5 (s : ℝ) (hs : s ∈ Icc a c) : T - s ^ 2 ∈ J := by
    apply ko
    have hs0 : 0 ≤ s := ha.trans hs.1
    have hs2 : s ^ 2 ≤ c ^ 2 := (sq_le_sq₀ hs0 hc.le).mpr hs.2
    exact ⟨by linarith, sub_le_self T (sq_nonneg s)⟩
  obtain ⟨β, d, aGI, hβc, hβα, esk, had, hdc, hsrc, gIw,
      boN, zW⟩ := yYq F jo T (F.metric T) hg
        hac hcb hL α hα oM iA5
  have ha0 : a = 0 := by
    by_contra hne
    have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm hne)
    obtain ⟨e, he, hea, δ, hδ, hδα⟩ := yYr
      F jo T ha' had (hdc.trans hcb) htime α β hα hβα (β a) hsrc aGI zW
    have yYs : EqOn δ α₀ (Ioo c b) := by
      intro r hr
      exact (hδα ⟨hac.trans hr.1, hr.2⟩).trans (qcr hr)
    exact (not_le_of_gt hea) (hmin e he (hea.trans hac) δ hδ yYs)
  subst a
  refine ⟨β, hα.congr isOpen_Ioo (fun s hs ↦ hβα hs.1), ?_, ?_⟩
  · exact (esk 0 ⟨le_rfl, hc.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hc)
  · intro s hs
    exact (hβα (hc.trans hs.1)).trans (qcr hs)
end PoincareMT.acL
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
def aIn {J C : Set ℝ} (F : bY n M J) (T : ℝ)
    {α : ℝ → M} {Y W : ∀ s, Qc (𝓡 n) (α s)}
    (EY : agB C α Y)
    (EW : agB C α W) (s : ℝ) : ℝ :=
  cKz F T α C s (Y s) (W s)
    (ajM F (fun r ↦ T - r ^ 2) α Y C EY s)
    (ajM F (fun r ↦ T - r ^ 2) α W C EW s)
def cA2 {J C : Set ℝ} (F : bY n M J) (T : ℝ)
    {α : ℝ → M} {Y : ∀ s, Qc (𝓡 n) (α s)}
    (EY : agB C α Y)
    (W : ∀ s, Qc (𝓡 n) (α s)) (s : ℝ) : ℝ :=
  (F.metric (T - s ^ 2)).inner (α s)
    (ajM F (fun r ↦ T - r ^ 2) α Y C EY s) (W s)
def eXv {J C : Set ℝ} (F : bY n M J) (T : ℝ)
    {α : ℝ → M} {Y : ∀ s, Qc (𝓡 n) (α s)}
    (EY : agB C α Y)
    (EDY : agB C α
      (ajM F (fun r ↦ T - r ^ 2) α Y C EY))
    (W : ∀ s, Qc (𝓡 n) (α s)) (s : ℝ) : ℝ :=
  cvF F T α C s (Y s)
    (ajM F (fun r ↦ T - r ^ 2) α Y C EY s)
    (ajM F (fun r ↦ T - r ^ 2) α
      (ajM F (fun r ↦ T - r ^ 2) α Y C EY) C EDY s) (W s)
theorem yZT {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) {a b : ℝ} (hab : a < b)
    (htime : ∀ r ∈ Icc a b, T - r ^ 2 ∈ J)
    {U : Set ℝ} (hU : IsOpen U) (hCU : Icc a b ⊆ U)
    (α : ℝ → M) (hα : Qe (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α U)
    (Y W : ∀ s, Qc (𝓡 n) (α s))
    (EY : agB (Icc a b) α Y)
    (EDY : agB (Icc a b) α
      (ajM F (fun r ↦ T - r ^ 2) α Y (Icc a b) EY))
    (EW : agB (Icc a b) α W)
    {s : ℝ} (hs : s ∈ Ioo a b) :
    Qm (cA2 F T EY W)
      (aIn F T EY EW s + eXv F T EY EDY W s) s := by
  have h := yZG F jo T hab htime hU hCU α hα
    (ajM F (fun r ↦ T - r ^ 2) α Y (Icc a b) EY) W EDY EW hs
  have hid := yZB (C := Icc a b) F jo T α s (Y s) (W s)
    (ajM F (fun r ↦ T - r ^ 2) α Y (Icc a b) EY s)
    (ajM F (fun r ↦ T - r ^ 2) α W (Icc a b) EW s)
    (ajM F (fun r ↦ T - r ^ 2) α
      (ajM F (fun r ↦ T - r ^ 2) α Y (Icc a b) EY) (Icc a b) EDY s)
  exact hid.symm ▸ h
theorem fPQ {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) {a b : ℝ} (hab : a < b)
    (htime : ∀ r ∈ Icc a b, T - r ^ 2 ∈ J)
    {U : Set ℝ} (hU : IsOpen U) (hCU : Icc a b ⊆ U)
    (α : ℝ → M) (hα : Qe (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α U)
    (Y W : ∀ s, Qc (𝓡 n) (α s))
    (EY : agB (Icc a b) α Y)
    (EW : agB (Icc a b) α W) :
    Qh ℝ ∞ (aIn F T EY EW) (Icc a b) := by
  exact yZy F jo T hab htime hU hCU α hα Y W _ _
    (eXu EY (hα.mono hCU))
    (eXu EW (hα.mono hCU))
    (j15 F T hab htime hU hCU α hα Y EY)
    (j15 F T hab htime hU hCU α hα W EW)
theorem qcU {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) {a b : ℝ} (hab : a < b)
    (htime : ∀ r ∈ Icc a b, T - r ^ 2 ∈ J)
    {U : Set ℝ} (hU : IsOpen U) (hCU : Icc a b ⊆ U)
    (α : ℝ → M) (hα : Qe (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α U)
    (Y W : ∀ s, Qc (𝓡 n) (α s))
    (EY : agB (Icc a b) α Y)
    (EDY : agB (Icc a b) α
      (ajM F (fun r ↦ T - r ^ 2) α Y (Icc a b) EY))
    (EW : agB (Icc a b) α W) :
    Qh ℝ ∞ (eXv F T EY EDY W) (Icc a b) := by
  exact qcS F jo T hab htime hU hCU α hα Y _ _ W
    (eXu EY (hα.mono hCU))
    (eXu EDY (hα.mono hCU))
    (j15 F T hab htime hU hCU α hα _ EDY)
    (eXu EW (hα.mono hCU))
theorem fh3 {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) {a b : ℝ} (hab : a < b)
    (htime : ∀ r ∈ Icc a b, T - r ^ 2 ∈ J)
    {U : Set ℝ} (hU : IsOpen U) (hCU : Icc a b ⊆ U)
    (α : ℝ → M) (hα : Qe (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α U)
    (Y W : ∀ s, Qc (𝓡 n) (α s))
    (EY : agB (Icc a b) α Y)
    (EDY : agB (Icc a b) α
      (ajM F (fun r ↦ T - r ^ 2) α Y (Icc a b) EY))
    (EW : agB (Icc a b) α W) :
    (∫ s in a..b, aIn F T EY EW s) =
      cA2 F T EY W b - cA2 F T EY W a -
        ∫ s in a..b, eXv F T EY EDY W s := by
  have hB := yZI F T htime α (hα.mono hCU)
    (ajM F (fun r ↦ T - r ^ 2) α Y (Icc a b) EY) W EDY EW
  have hI : Ql (aIn F T EY EW) volume a b :=
    (fPQ F jo T hab htime hU hCU α hα Y W
      EY EW).continuousOn.intervalIntegrable_of_Icc hab.le
  have hR : Ql (eXv F T EY EDY W) volume a b :=
    (qcU F jo T hab htime hU hCU α hα Y W
      EY EDY EW).continuousOn.intervalIntegrable_of_Icc hab.le
  have avp := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hB.continuousOn
    (fun s hs ↦ yZT F jo T hab htime hU hCU α hα Y W
      EY EDY EW hs) (hI.add hR)
  rw [intervalIntegral.integral_add hI hR] at avp
  dsimp only [cA2]
  linarith
end PoincareMT.acL
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
theorem qbI {C U : Set ℝ}
    (hU : IsOpen U) (hCU : C ⊆ U) (α : ℝ → M)
    (hα : Qe (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α U)
    (x : M) (η : ℝ → Qa ℝ (Fin n)) (hη : Je ℝ ∞ η)
    (hsrc : ∀ s ∈ C, s ∈ tsupport η →
      α s ∈ (chartAt (Qa ℝ (Fin n)) x).source) :
    Qe (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (α s)
        (oX x (η s) (α s))) C := by
  intro s hs
  by_cases hsupport : s ∈ tsupport η
  · let N := U ∩ α ⁻¹' (chartAt (Qa ℝ (Fin n)) x).source
    have hN : IsOpen N := hα.continuousOn.isOpen_inter_preimage hU
      (chartAt (Qa ℝ (Fin n)) x).open_source
    have hsN : s ∈ N := ⟨hCU hs, hsrc s hs hsupport⟩
    have aaL := iEp x α η
      (hα.mono (show C ∩ N ⊆ U from inter_subset_right.trans inter_subset_left))
      hη.contDiffOn (show MapsTo α (C ∩ N)
        (chartAt (Qa ℝ (Fin n)) x).source from fun _ hr ↦ hr.2.2)
    exact (contMDiffWithinAt_inter (hN.mem_nhds hsN)).mp (aaL s ⟨hs, hsN⟩)
  · let N := (tsupport η)ᶜ
    have hN : IsOpen N := (isClosed_tsupport η).isOpen_compl
    have hzero : Qe (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
        (fun r ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (α r)
          (0 : Qc (𝓡 n) (α r))) (C ∩ N) :=
      (Bundle.contMDiff_zeroSection ℝ (Qc (𝓡 n))).comp_contMDiffOn
        (hα.mono (inter_subset_left.trans hCU))
    have aaL : Qe (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
        (fun r ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (α r)
          (oX x (η r) (α r))) (C ∩ N) := by
      apply hzero.congr
      intro r hr
      simp only [image_eq_zero_of_notMem_tsupport hr.2, oX, map_zero]
    exact (contMDiffWithinAt_inter (hN.mem_nhds hsupport)).mp (aaL s ⟨hs, hsupport⟩)
theorem yZL {C U : Set ℝ}
    (hU : IsOpen U) (hCU : C ⊆ U) (α : ℝ → M)
    (hα : Qe (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α U)
    {s : ℝ} (hs : s ∈ C) (W : Qc (𝓡 n) (α s)) :
    ∃ x : M, ∃ η : ℝ → Qa ℝ (Fin n), Je ℝ ∞ η ∧
      (∀ r ∈ C, r ∈ tsupport η →
        α r ∈ (chartAt (Qa ℝ (Fin n)) x).source) ∧
      oX x (η s) (α s) = W := by
  let x := α s
  let N := U ∩ α ⁻¹' (chartAt (Qa ℝ (Fin n)) x).source
  have hN : IsOpen N := hα.continuousOn.isOpen_inter_preimage hU
    (chartAt (Qa ℝ (Fin n)) x).open_source
  have hsN : s ∈ N := ⟨hCU hs, mem_chart_source _ _⟩
  obtain ⟨ζ, hζs, _, hζ, _, hζone⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (hN.mem_nhds hsN)
  let w := (trivializationAt (Qa ℝ (Fin n)) (Qc (𝓡 n)) x
    (Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (α s) W)).2
  refine ⟨x, fun r ↦ ζ r • w, hζ.smul contDiff_const, ?_, ?_⟩
  · intro r hr hsupport
    exact (hζs (tsupport_smul_subset_left ζ (fun _ ↦ w) hsupport)).2
  · change oX x (ζ s • w) (α s) = W
    rw [hζone, one_smul]
    exact eXt (mem_chart_source _ _) W
theorem yZM {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) {a b : ℝ} (hab : a < b)
    (htime : ∀ r ∈ Icc a b, T - r ^ 2 ∈ J) (α : ℝ → M)
    {s : ℝ} (hs : s ∈ Icc a b)
    (hα : Qo (𝓘(ℝ, ℝ)) (𝓡 n) α s)
    (Y P DP W : Qc (𝓡 n) (α s)) (c : ℝ) :
    cvF F T α (Icc a b) s Y P DP (c • W) =
      c * cvF F T α (Icc a b) s Y P DP W := by
  let x := α s
  let e := trivializationAt (Qa ℝ (Fin n)) (Qc (𝓡 n)) x
  let coord := fun V : Qc (𝓡 n) (α s) ↦
    (e (Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (α s) V)).2
  have hx : α s ∈ (chartAt (Qa ℝ (Fin n)) x).source := mem_chart_source _ _
  have hframe (V : Qc (𝓡 n) (α s)) : oX x (coord V) (α s) = V :=
    eXt hx V
  have hleft := gMq F jo T hab htime x α hs hx hα
    (coord Y) (coord P) (coord DP) (c • coord W)
  have hright := gMq F jo T hab htime x α hs hx hα
    (coord Y) (coord P) (coord DP) (coord W)
  simp only [show oX x (c • coord W) (α s) = c • W by
    rw [oX, map_smul]; exact congrArg (c • ·) (hframe W), hframe] at hleft
  simp only [hframe] at hright
  rw [hleft, hright]
  simp only [map_smul, smul_eq_mul]
  ring
end PoincareMT.acL
end
end
section
open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
theorem iEl {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} (jo : kD.{u})
    {p : adA F T τ₁ τ₂} (V : aqx F T τ₁ τ₂ p)
    (D : aHY V) (R : bGh p) :
    Qm (fun u ↦ deriv (brw V) u)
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
  have hC : Qr ℝ C := uniqueDiffOn_Icc hab
  have hzero : (0 : ℝ) ∈ V.afZ := ⟨neg_neg_of_pos V.radius_pos, V.radius_pos⟩
  have z8 : Qf raw C :=
    (b0C hC isOpen_Ioo _
      (b0C hC isOpen_Ioo _
        (b6e jo V))).continuousOn.comp
          (continuousOn_id.prodMk continuousOn_const) (fun s hs ↦ ⟨hs, hzero⟩)
  have hB : Qh ℝ ∞ B C := gzS V D
  have hdB : ContinuousOn dB C := (hB.derivWithin hC (m := ∞) (by simp)).continuousOn
  have dCu : Ql raw volume a b := z8.intervalIntegrable_of_Icc hab.le
  have b1E : Ql dB volume a b := hdB.intervalIntegrable_of_Icc hab.le
  have hid (s : ℝ) (hs : s ∈ Ioo a b) : raw s = dB s + idx s :=
    j1Y jo V D R hs
  have mip : Ql idx volume a b := by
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
  have h := yWD jo V hzero
  change HasDerivAt (fun u ↦ deriv (brw V) u) (∫ s in a..b, raw s) 0 at h
  rwa [hvalue] at h
theorem yVH {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} (jo : kD.{u})
    {p : adA F T τ₁ τ₂} (V : aqx F T τ₁ τ₂ p)
    (R : bGh p) :
    ∃ D : aHY V, ∃ q : ℝ,
      Qm (fun u ↦ deriv (brw V) u) q 0 ∧
        q = cKx V D + by1 V D := by
  obtain ⟨D⟩ := cgG V
  exact ⟨D, _, iEl jo V D R, rfl⟩
end PoincareMT.acL
end
section
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M]
  [Qi (𝓡 n) ∞ M]
set_option backward.isDefEq.respectTransparency false in
theorem dEu {J : Set ℝ} (F : bY n M J)
    (T a b : ℝ) (hab : a ≤ b) (γ δ : ℝ → M)
    (heq : Set.EqOn γ δ (Set.Ioo a b)) :
    ag4 F T a b γ = ag4 F T a b δ := by
  unfold ag4
  apply intervalIntegral.integral_congr_Ioo_of_le hab
  intro t ht
  have hlocal : γ =ᶠ[nhds t] δ := Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) heq
  have hderiv := hlocal.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 n)
  have hv : (jV (n := n) γ t : Qa ℝ (Fin n)) =
      jV (n := n) δ t :=
    congrArg (fun L : ℝ →L[ℝ] Qa ℝ (Fin n) ↦ L 1) hderiv
  have zW : (⟨γ t, jV (n := n) γ t⟩ : Qt (𝓡 n) M) =
      ⟨δ t, jV (n := n) δ t⟩ :=
    Bundle.TotalSpace.ext (heq ht) (heq_of_eq hv)
  have hvalue := congrArg (fun q : Qt (𝓡 n) M ↦
    Real.sqrt t * ((F.connection (T - t)).aF q.1 +
      (F.metric (T - t)).inner q.1 q.2 q.2)) zW
  exact hvalue
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M]
  [Qi (𝓡 n) ∞ M]
set_option backward.isDefEq.respectTransparency false in
theorem qf9 {J : Set ℝ}
    (F : bY n M J) (jo : kD.{u})
    (T iE : ℝ) (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (α : ℝ → M) (D : Set ℝ) (hD : IsOpen D)
    (hα : Qe (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α D)
    (htime : D ⊆ Set.Ioo (-Real.sqrt iE) (Real.sqrt iE)) :
    Qh ℝ ∞ (fun s ↦ (F.connection (T - s ^ 2)).aF (α s)) D ∧
      Qh ℝ ∞ (blb F T α) D := by
  have hbase : Qe (𝓘(ℝ, ℝ)) ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ∞
      (fun s ↦ (s, α s)) D := contMDiffOn_id.prodMk hα
  have hg := (j2P F T iE aaJ ko).comp hbase
    (fun s hs ↦ ⟨htime hs, Set.mem_univ _⟩)
  have zW := f16 α D hD hα
  have heval : Qe (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓘(ℝ, ℝ))) ∞
      (fun s ↦ (⟨α s, blb F T α s⟩ :
        Bundle.TotalSpace ℝ (Bundle.Trivial M ℝ))) D :=
    hg.clm_bundle_apply₂ zW zW
  have zQ : Qe (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) ∞
      (blb F T α) D := by
    intro s hs
    exact (Bundle.contMDiffWithinAt_totalSpace.mp (heval s hs)).2
  exact ⟨((eXA F jo T iE aaJ ko).comp hbase
    (fun s hs ↦ ⟨htime hs, Set.mem_univ _⟩)).contDiffOn, zQ.contDiffOn⟩
theorem fND {J : Set ℝ}
    (F : bY n M J) (jo : kD.{u})
    (T iE : ℝ) (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (b : ℝ) (hb : 0 < b) (hmax : b < iE)
    (α : ℝ → M) (D : Set ℝ) (hD : IsOpen D)
    (hI : Set.Icc 0 (Real.sqrt b) ⊆ D)
    (hα : Qe (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α D) :
    ∃ P : adA F T 0 b,
      P.curve = (fun τ ↦ α (Real.sqrt τ)) ∧
      ag4 F T 0 b P.curve =
        ∫ s in 0..Real.sqrt b,
          2 * s ^ 2 * (F.connection (T - s ^ 2)).aF (α s) +
            (1 / 2 : ℝ) * blb F T α s := by
  let U := D ∩ Set.Ioo (-Real.sqrt iE) (Real.sqrt iE)
  have hU : IsOpen U := hD.inter isOpen_Ioo
  have hIU : Set.Icc 0 (Real.sqrt b) ⊆ U := by
    intro s hs
    exact ⟨hI hs, (neg_lt_zero.mpr (Real.sqrt_pos.mpr aaJ)).trans_le hs.1,
      hs.2.trans_lt (Real.sqrt_lt_sqrt hb.le hmax)⟩
  have hαU := hα.mono (show U ⊆ D from Set.inter_subset_left)
  obtain ⟨hR, hE⟩ := qf9 F jo T iE aaJ ko
    α U hU hαU Set.inter_subset_right
  have hαd : ∀ s ∈ Set.Ioo 0 (Real.sqrt b),
      Qo (𝓘(ℝ, ℝ)) (𝓡 n) α s := by
    intro s hs
    exact (hαU.contMDiffAt (hU.mem_nhds (hIU (Set.Ioo_subset_Icc_self hs)))).mdifferentiableAt
      (by simp)
  have hi := qgc F T b hb α hαd
    (hR.continuousOn.mono hIU) (hE.continuousOn.mono hIU)
  have hmap : Set.MapsTo Real.sqrt (Set.Icc 0 b) U := by
    intro τ hτ
    exact hIU ⟨Real.sqrt_nonneg τ, Real.sqrt_le_sqrt hτ.2⟩
  have yT : Qe (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) ∞ Real.sqrt (Set.Ioo 0 b) := by
    intro τ hτ
    exact (Real.contDiffAt_sqrt hτ.1.ne').contMDiffAt.contMDiffWithinAt
  let P : adA F T 0 b := {
    curve := fun τ ↦ α (Real.sqrt τ)
    nonnegative := le_rfl
    ordered := hb
    bhj := ko ⟨by linarith, le_rfl⟩
    agF := fun τ hτ ↦ ko ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    continuous := hαU.continuousOn.comp Real.continuous_sqrt.continuousOn hmap
    regular := (hαU.comp yT (fun τ hτ ↦ hmap (Set.Ioo_subset_Icc_self hτ))).of_le (by simp)
    a1G := hi
  }
  exact ⟨P, rfl, j3j F T b hb α hαd⟩
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M]
  [Qi (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
set_option backward.isDefEq.respectTransparency false in
theorem eTZ (A : apa F T iE p)
    (Z : Qc (𝓡 n) p) :
    Qe (𝓘(ℝ, ℝ)) (𝓡 n) ∞ (A.wJ Z)
      ((fun s : ℝ ↦ (Z, s)) ⁻¹' A.awH) := by
  letI : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let E := Qc (𝓡 n) p
  have hf : Qe (𝓘(ℝ, E × ℝ)) (𝓡 n) ∞
      (fun z ↦ A.wJ z.1 z.2) A.awH := by
    convert! A.azM using 1 <;>
      simp only [E, modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  have hi : Qp (𝓘(ℝ, ℝ)) (𝓘(ℝ, E × ℝ)) ∞ (fun s : ℝ ↦ (Z, s)) :=
    (contDiff_const.prodMk contDiff_id).contMDiff
  exact hf.comp hi.contMDiffOn (fun s hs ↦ hs)
theorem y9y
    (jo : kD.{u}) (aaJ : 0 < iE)
    (ko : Set.Icc (T - iE) T ⊆ J) (A : apa F T iE p)
    (Z : Qc (𝓡 n) p) (b : ℝ) (hb : 0 < b) (hmax : b < iE)
    (s : ℝ) (hs : s ∈ abF 0 b) :
    dc2 F T (A.wJ Z) s := by
  let R := A.cKE Z b hb hmax
  let K := abF 0 b
  let U := (fun r : ℝ ↦ (Z, r)) ⁻¹' A.awH
  have hK : K = Set.Icc 0 (Real.sqrt b) := by simp [K, abF]
  have hKd : Qr ℝ K := hK ▸ uniqueDiffOn_Icc (Real.sqrt_pos.mpr hb)
  have hU : IsOpen U := A.aKW.preimage (continuous_const.prodMk continuous_id)
  have hKU : K ⊆ U := by
    intro r hr
    have hr0 : 0 ≤ r := by simpa only [abF, Real.sqrt_zero] using hr.1
    exact A.aA2 ⟨Set.mem_univ _, hr0,
      hr.2.trans_lt (Real.sqrt_lt_sqrt hb.le hmax)⟩
  have htime : s ∈ Set.Ioo (-Real.sqrt iE) (Real.sqrt iE) := by
    have hs0 : 0 ≤ s := by simpa only [abF, Real.sqrt_zero] using hs.1
    exact ⟨(neg_lt_zero.mpr (Real.sqrt_pos.mpr aaJ)).trans_le hs0,
      hs.2.trans_lt (Real.sqrt_lt_sqrt hb.le hmax)⟩
  have heq := (f17 F jo T iE aaJ ko
    R.path.curve R.path.domain K R.path.acq R.path.adn hKd
    R.path.smooth R.aNZ s hs htime).mp (R.equation s hs)
  exact heq.congr_of_eqOn K R.path.domain U R.path.acq hU
    R.path.adn hKU R.path.smooth (eTZ A Z)
    hKd (mkn A Z b hb hmax) hs
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M] [T2Space M]
local notation "Q" => EuclideanSpace ℝ (Fin n)
theorem y6y {J : Set ℝ} {F : bY n M J}
    (jo : kD.{u}) {T iE : ℝ}
    (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    {p : M} (A : apa F T iE p) (Z W : Qc (𝓡 n) p)
    (b : ℝ) (hb : 0 < b) (hmax : b < iE) (c : ℝ) (hc : c ∈ Set.Icc 0 (Real.sqrt b))
    (zW : aQr (n := n) (A.wJ Z) c = aQr (n := n) (A.wJ W) c) : Z = W := by
  let K := abF 0 b
  have hK : K = Set.Icc 0 (Real.sqrt b) := by simp only [K, abF, Real.sqrt_zero]
  have chz : Qr ℝ K := hK ▸ uniqueDiffOn_Icc (Real.sqrt_pos.mpr hb)
  have a89 : IsPreconnected K := hK ▸ isPreconnected_Icc
  have htime : K ⊆ Set.Ioo (-Real.sqrt iE) (Real.sqrt iE) := by
    intro s hs
    rw [hK] at hs
    exact ⟨(neg_lt_zero.mpr (Real.sqrt_pos.mpr aaJ)).trans_le hs.1,
      hs.2.trans_lt (Real.sqrt_lt_sqrt hb.le hmax)⟩
  have qgy (Y : Qc (𝓡 n) p) (s : ℝ) (hs : s ∈ K) :
      aQr (n := n) (A.cKE Y b hb hmax).path.curve s =
        aQr (n := n) (A.wJ Y) s := by
    let R := A.cKE Y b hb hmax
    have heq := mkn A Y b hb hmax
    have hdR := (R.path.smooth.contMDiffAt
      (R.path.acq.mem_nhds (R.path.adn hs))).mdifferentiableAt (by simp)
    have hs0 : 0 ≤ s := by simpa only [abF, Real.sqrt_zero] using hs.1
    have hdA := (dCA A Y s
      ⟨hs0, hs.2.trans_lt (Real.sqrt_lt_sqrt hb.le hmax)⟩).mdifferentiableAt (by simp)
    have hv := j2V heq hs (chz s hs) hdR hdA
    exact Bundle.TotalSpace.ext (heq hs) (heq_of_eq hv)
  let RZ := A.cKE Z b hb hmax
  let RW := A.cKE W b hb hmax
  let U := RZ.path.domain ∩ RW.path.domain
  have hU : IsOpen U := RZ.path.acq.inter RW.path.acq
  have hKU : K ⊆ U := fun s hs ↦ ⟨RZ.path.adn hs, RW.path.adn hs⟩
  have hcK : c ∈ K := hK ▸ hc
  have y9Q : aQr (n := n) RZ.path.curve c = aQr (n := n) RW.path.curve c :=
    (qgy Z c hcK).trans (zW.trans (qgy W c hcK).symm)
  have heq := qfh F jo T iE aaJ ko
    RZ.path.curve RW.path.curve U K hU hKU chz a89 htime
    (RZ.path.smooth.mono Set.inter_subset_left) (RW.path.smooth.mono Set.inter_subset_right)
    RZ.aNZ RW.aNZ RZ.equation RW.equation c hcK y9Q
  have h0K : (0 : ℝ) ∈ K := by rw [hK]; exact ⟨le_rfl, Real.sqrt_nonneg b⟩
  have h0 := heq h0K
  change aQr (n := n) (A.cKE Z b hb hmax).path.curve 0 =
    aQr (n := n) (A.cKE W b hb hmax).path.curve 0 at h0
  rw [mko A Z b hb hmax,
    mko A W b hb hmax] at h0
  have hv : (2 : ℝ) • Z = (2 : ℝ) • W :=
    congrArg (fun v : Qt (𝓡 n) M ↦ (v.2 : Q)) h0
  exact (smul_right_injective (M := TangentSpace (𝓡 n) p) (by norm_num : (2 : ℝ) ≠ 0)) hv
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M]
  [Qi (𝓡 n) ∞ M] [T2Space M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
local notation "V" => EuclideanSpace ℝ (Fin n)
set_option backward.isDefEq.respectTransparency false in
theorem y6q
    (jo : kD.{u}) (aaJ : 0 < iE)
    (ko : Set.Icc (T - iE) T ⊆ J) (A : apa F T iE p)
    (b : ℝ) (hb : 0 < b) (hmax : b < iE) (q : adA F T 0 b)
    (hq : q.curve 0 = p) (R : bGh q) :
    ∃! Z : Qc (𝓡 n) p, Set.EqOn q.curve (A.gamma Z) (Set.Icc 0 b) := by
  let K := abF 0 b
  have hK : K = Set.Icc 0 (Real.sqrt b) := by simp [K, abF]
  have hroot : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hzero : (0 : ℝ) ∈ K := by rw [hK]; exact ⟨le_rfl, hroot.le⟩
  have chz : Qr ℝ K := hK ▸ uniqueDiffOn_Icc hroot
  have hconn : IsPreconnected K := hK ▸ isPreconnected_Icc
  have hx : R.path.curve 0 = p := by
    simpa only [zero_pow (by decide : 2 ≠ 0)] using (R.path.agrees 0 hzero).trans
      (show q.curve ((0 : ℝ) ^ 2) = p by simpa using hq)
  let Z : Qc (𝓡 n) p := (1 / 2 : ℝ) • (jV (n := n) R.path.curve 0 : V)
  have hv : (jV (n := n) R.path.curve 0 : V) = (2 : ℝ) • Z := by
    simp only [Z, smul_smul]
    norm_num
  have zW : aQr (n := n) R.path.curve 0 = Bundle.TotalSpace.mk' V p ((2 : ℝ) • Z) :=
    Bundle.TotalSpace.ext hx (heq_of_eq hv)
  let Ra := A.cKE Z b hb hmax
  let U := R.path.domain ∩ Ra.path.domain
  have hU : IsOpen U := R.path.acq.inter Ra.path.acq
  have hKU : K ⊆ U := fun s hs ↦ ⟨R.path.adn hs, Ra.path.adn hs⟩
  have htime : K ⊆ Set.Ioo (-Real.sqrt iE) (Real.sqrt iE) := by
    intro s hs
    rw [hK] at hs
    exact ⟨(neg_lt_zero.mpr (Real.sqrt_pos.mpr aaJ)).trans_le hs.1,
      hs.2.trans_lt (Real.sqrt_lt_sqrt hb.le hmax)⟩
  have heq := qfh F jo T iE aaJ ko
    R.path.curve Ra.path.curve U K hU hKU chz hconn htime
    (R.path.smooth.mono Set.inter_subset_left) (Ra.path.smooth.mono Set.inter_subset_right)
    R.aNZ Ra.aNZ R.equation Ra.equation 0 hzero
    (zW.trans (mko A Z b hb hmax).symm)
  have hZ : Set.EqOn q.curve (A.gamma Z) (Set.Icc 0 b) := by
    intro τ hτ
    have hs : Real.sqrt τ ∈ K := by
      rw [hK]
      exact ⟨Real.sqrt_nonneg τ, Real.sqrt_le_sqrt hτ.2⟩
    have hpos := congrArg Bundle.TotalSpace.proj (heq hs)
    have hR := R.path.agrees (Real.sqrt τ) hs
    have hRa := Ra.path.agrees (Real.sqrt τ) hs
    rw [Real.sq_sqrt hτ.1] at hR hRa
    exact hR.symm.trans (hpos.trans (hRa.trans (congrFun (A.aFA Z b hb hmax) τ)))
  refine ⟨Z, hZ, ?_⟩
  intro W hW
  exact j2W A W Z b hb hmax
    (fun τ hτ ↦ (hW hτ).symm.trans (hZ hτ))
theorem gMK [Qv M]
    (jo : kD.{u}) (hL : an6 F T iE)
    (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (A : apa F T iE p)
    (b : ℝ) (hb : 0 < b) (hmax : b < iE) (q : adA F T 0 b)
    (hq : q.curve 0 = p) (hmin : aEx F T 0 b q) :
    ∃! Z : Qc (𝓡 n) p, Set.EqOn q.curve (A.gamma Z) (Set.Icc 0 b) := by
  have aCz := hL.d7X 0 b le_rfl hb hmax.le q hmin
  obtain ⟨R⟩ := hL.fNH 0 b le_rfl hb hmax.le q aCz
  exact y6q jo aaJ ko A b hb hmax q hq R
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
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M]
  [Qi (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem zbo {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (x : M) (γ : ℝ → M) {a b s₀ : ℝ} (hs₀ : s₀ ∈ Ioo a b)
    (hγ : Qe 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ (Ioo a b))
    (lC : ∀ s ∈ Ioo a b, γ s ∈ (chartAt E x).source)
    (htime : ∀ s ∈ Ioo a b, s ∈ interior ((fun r : ℝ ↦ T - r ^ 2) ⁻¹' J))
    (v₀ : Qc (𝓡 n) (γ s₀)) :
    ∃ P : ∀ s, Qc (𝓡 n) (γ s),
      P s₀ = v₀ ∧ aL5 F T γ P (Ioo a b) := by
  let y : ℝ → E := fun s ↦ extChartAt (𝓡 n) x (γ s)
  have hy : Qh ℝ ∞ y (Ioo a b) := by
    apply ContMDiffOn.contDiffOn
    exact (contMDiffOn_extChartAt (I := 𝓡 n) (x := x)).comp hγ (fun s hs ↦ by
      simpa only [extChartAt_source, mem_preimage] using lC s hs)
  have r7 (s : ℝ) (hs : s ∈ Ioo a b) : (s, y s) ∈ aVU F T x :=
    ⟨htime s hs, (extChartAt (𝓡 n) x).map_source (by
      simpa only [extChartAt_source] using lC s hs)⟩
  let e := trivializationAt E (Qc (𝓡 n)) x
  let w₀ := e.continuousLinearMapAt ℝ (γ s₀) v₀
  obtain ⟨v, hv, hv₀, hd, _⟩ := zbf
    (ac9 F T x) (aVU F T x)
    (aTO F T x) (bhO F T x)
    (fun z hz ↦ drD F T x hz)
    (fun z hz ↦ eXr F T x hz) y hs₀ hy r7 (fun _ : Unit ↦ w₀)
  let P : ∀ s, Qc (𝓡 n) (γ s) := fun s ↦ oX x (v () s) (γ s)
  have hP := qgP x γ (v ()) (Ioo a b) hγ (hv ()) lC
  let H : agB (Ioo a b) γ P :=
    eec isOpen_Ioo Subset.rfl x γ (v ()) (hv ())
      (fun s hs ↦ lC s hs) P (fun _ _ ↦ rfl)
  refine ⟨P, ?_, hP, ?_⟩
  · change oX x (v () s₀) (γ s₀) = v₀
    rw [hv₀ ()]
    exact e.symmL_continuousLinearMapAt (lC s₀ hs₀) v₀
  · intro s hs
    have hγs := ((hγ s hs).contMDiffAt (isOpen_Ioo.mem_nhds hs)).mdifferentiableAt (by simp)
    apply mkF F T γ P H isOpen_Ioo hγ hP
      hs hs (isOpen_Ioo.uniqueDiffOn s hs) (htime s hs)
    intro Z
    rw [iEg F (fun r ↦ T - r ^ 2)
      isOpen_Ioo Subset.rfl x γ (v ()) (hv ()) (fun s hs ↦ lC s hs) P
      (fun _ _ ↦ rfl) H hs (isOpen_Ioo.uniqueDiffOn s hs) hγs, (hd () s hs).deriv]
    exact ml9 F T s x (γ s)
      (lC s hs) (htime s hs) (deriv y s) (v () s) Z
theorem iFn {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (γ : ℝ → M) (U : Set ℝ) (hU : IsOpen U)
    (htime : ∀ s ∈ U, s ∈ interior ((fun r : ℝ ↦ T - r ^ 2) ⁻¹' J))
    (hγ : Qe 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ U) (s₀ : ℝ) (hs₀ : s₀ ∈ U) :
    ∃ (W : Set ℝ) (d : ℝ), IsOpen W ∧ s₀ ∈ W ∧ W ⊆ U ∧ 0 < d ∧
      ∀ t₀ ∈ W, ∀ v₀ : Qc (𝓡 n) (γ t₀),
        ∃ P : ∀ s, Qc (𝓡 n) (γ s),
          Ioo (t₀ - d) (t₀ + d) ⊆ U ∧ P t₀ = v₀ ∧
            aL5 F T γ P (Ioo (t₀ - d) (t₀ + d)) := by
  let x := γ s₀
  let D := U ∩ γ ⁻¹' (chartAt E x).source
  have hD : IsOpen D := hγ.continuousOn.isOpen_inter_preimage hU (chartAt E x).open_source
  have hsD : s₀ ∈ D := ⟨hs₀, mem_chart_source E x⟩
  obtain ⟨l, r, hlr, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hD.mem_nhds hsD)
  let d := min (s₀ - l) (r - s₀) / 4
  have hd : 0 < d := div_pos (lt_min (sub_pos.mpr hlr.1) (sub_pos.mpr hlr.2)) (by norm_num)
  have hleft : 4 * d ≤ s₀ - l := by
    dsimp only [d]
    linarith only [min_le_left (s₀ - l) (r - s₀)]
  have hright : 4 * d ≤ r - s₀ := by
    dsimp only [d]
    linarith only [min_le_right (s₀ - l) (r - s₀)]
  let W := Ioo (s₀ - d) (s₀ + d)
  have hWD : W ⊆ D := by
    intro t ht
    apply hsub
    constructor <;> linarith [ht.1, ht.2]
  refine ⟨W, d, isOpen_Ioo, ⟨by linarith, by linarith⟩,
    hWD.trans inter_subset_left, hd, ?_⟩
  intro t₀ ht₀ v₀
  have hID : Ioo (t₀ - d) (t₀ + d) ⊆ D := by
    intro t ht
    apply hsub
    constructor <;> linarith [ht₀.1, ht₀.2, ht.1, ht.2]
  have hIU : Ioo (t₀ - d) (t₀ + d) ⊆ U := hID.trans inter_subset_left
  obtain ⟨P, hP₀, hP⟩ := zbo F T x γ
    (show t₀ ∈ Ioo (t₀ - d) (t₀ + d) from ⟨by linarith, by linarith⟩)
    (hγ.mono hIU) (fun _ ht ↦ (hID ht).2) (fun _ ht ↦ htime _ (hIU ht)) v₀
  exact ⟨P, hIU, hP₀, hP⟩
end PoincareMT.aaE.Variation.Frame
end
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
private theorem zbn {E : Type*}
    [Qd E] [Qj ℝ E]
    (A : ℝ → E →L[ℝ] E) (f g : ℝ → E) (s : ℝ)
    (hA : ContDiffAt ℝ 1 A s)
    (hf : ∀ᶠ t in 𝓝 s, Qm f (A t (f t)) t)
    (hg : ∀ᶠ t in 𝓝 s, Qm g (A t (g t)) t)
    (heq : f s = g s) : f =ᶠ[𝓝 s] g := by
  let V : ℝ × E → ℝ × E := fun z ↦ (1, A z.1 z.2)
  have hV : ContDiffAt ℝ 1 V (s, f s) :=
    contDiffAt_const.prodMk ((hA.comp _ contDiffAt_fst).clm_apply contDiffAt_snd)
  have hf' : ∀ᶠ t in 𝓝 s,
      Qm (fun r ↦ (r, f r)) (V (t, f t)) t :=
    hf.mono (fun t ht ↦ (hasDerivAt_id t).prodMk ht)
  have hg' : ∀ᶠ t in 𝓝 s,
      Qm (fun r ↦ (r, g r)) (V (t, g t)) t :=
    hg.mono (fun t ht ↦ (hasDerivAt_id t).prodMk ht)
  have h := Poincare.ODE.qg3 hV hf' hg'
    (congrArg (fun v ↦ (s, v)) heq)
  exact h.mono (fun _ ht ↦ congrArg Prod.snd ht)
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M]
  [Qi (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem mkO {J : Set ℝ} (F : bY n M J) (T : ℝ)
    (γ : ℝ → M) (P Q : ∀ t, Qc (𝓡 n) (γ t))
    (U : Set ℝ) (hU : IsOpen U)
    (htime : ∀ s ∈ U, s ∈ interior ((fun r : ℝ ↦ T - r ^ 2) ⁻¹' J))
    (hγ : Qe 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ U)
    (hP : aL5 F T γ P U) (hQ : aL5 F T γ Q U)
    (s₀ : ℝ) (hs₀ : s₀ ∈ U) (heq : P s₀ = Q s₀) :
    ∀ᶠ t in 𝓝 s₀, P t = Q t := by
  let x := γ s₀
  let D := U ∩ γ ⁻¹' (chartAt E x).source
  have hD : IsOpen D := hγ.continuousOn.isOpen_inter_preimage hU (chartAt E x).open_source
  have hsD : s₀ ∈ D := ⟨hs₀, mem_chart_source E x⟩
  let y : ℝ → E := fun t ↦ extChartAt (𝓡 n) x (γ t)
  have hy : Qh ℝ ∞ y D := by
    apply ContMDiffOn.contDiffOn
    exact (contMDiffOn_extChartAt (I := 𝓡 n) (x := x)).comp
      (hγ.mono inter_subset_left) (fun s hs ↦ by
        simpa only [extChartAt_source, mem_preimage] using hs.2)
  have hdy : ContDiffOn ℝ ∞ (deriv y) D := hy.deriv_of_isOpen hD (by simp)
  let A : ℝ → E →L[ℝ] E := fun t ↦
    dVZ (ac9 F T x) (t, y t) (deriv y t)
  have hA : Qh ℝ ∞ A D :=
    (qg1 (ac9 F T x) (aVU F T x)
      (aTO F T x) (bhO F T x)
      (fun z hz ↦ drD F T x hz)).comp
      (f := fun t : ℝ ↦ ((t, y t), deriv y t))
      ((contDiffOn_id.prodMk hy).prodMk hdy) (fun t ht ↦
        ⟨⟨htime t ht.1, (extChartAt (𝓡 n) x).map_source (by
          simpa only [extChartAt_source, mem_preimage] using ht.2)⟩, mem_univ _⟩)
  have hv : ∀ᶠ t in 𝓝 s₀, Qm (b2F x γ P)
      (A t (b2F x γ P t)) t := by
    filter_upwards [hD.mem_nhds hsD] with t ht
    exact hP.equation t ht.1 x ht.2
  have hw : ∀ᶠ t in 𝓝 s₀, Qm (b2F x γ Q)
      (A t (b2F x γ Q t)) t := by
    filter_upwards [hD.mem_nhds hsD] with t ht
    exact hQ.equation t ht.1 x ht.2
  have h₀ : b2F x γ P s₀ = b2F x γ Q s₀ := by
    simp only [b2F, heq]
  have aap := zbn A (b2F x γ P)
    (b2F x γ Q) s₀
    (((hA s₀ hsD).contDiffAt (hD.mem_nhds hsD)).of_le (by simp)) hv hw h₀
  filter_upwards [hD.mem_nhds hsD, aap] with t ht htw
  rw [← fqe x γ P ht.2, htw,
    fqe x γ Q ht.2]
theorem iFo {J : Set ℝ} (F : bY n M J) (T : ℝ)
    (γ : ℝ → M) (P Q : ∀ t, Qc (𝓡 n) (γ t))
    (U : Set ℝ) (hU : IsOpen U) (hconn : IsPreconnected U)
    (htime : ∀ s ∈ U, s ∈ interior ((fun r : ℝ ↦ T - r ^ 2) ⁻¹' J))
    (hγ : Qe 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ U)
    (hP : aL5 F T γ P U) (hQ : aL5 F T γ Q U)
    (s₀ : ℝ) (hs₀ : s₀ ∈ U) (heq : P s₀ = Q s₀) : ∀ t ∈ U, P t = Q t := by
  let G : Set ℝ := {s | ∀ᶠ t in 𝓝 s, P t = Q t}
  have hopen : IsOpen G := isOpen_setOfPred_eventually_nhds
  have hlocal (t : ℝ) (ht : t ∈ U) (he : P t = Q t) : t ∈ G :=
    mkO F T γ P Q U hU htime hγ hP hQ t ht he
  have hclosed : closure G ∩ U ⊆ G := by
    intro t ht
    let x := γ t
    let V := U ∩ γ ⁻¹' (chartAt E x).source
    have hV : IsOpen V := hγ.continuousOn.isOpen_inter_preimage hU (chartAt E x).open_source
    have htV : t ∈ V := ⟨ht.2, mem_chart_source E x⟩
    have hPc := j3w x γ P V (hP.smooth.mono inter_subset_left)
      (fun _ hr ↦ hr.2)
    have hQc := j3w x γ Q V (hQ.smooth.mono inter_subset_left)
      (fun _ hr ↦ hr.2)
    have hfreq : ∃ᶠ r in 𝓝 t, b2F x γ P r =
        b2F x γ Q r :=
      (mem_closure_iff_frequently.mp ht.1).mono (fun r hr ↦ by
        simp only [b2F, hr.self_of_nhds])
    have hc := tendsto_nhds_unique_of_frequently_eq
      ((hPc t htV).contDiffAt (hV.mem_nhds htV)).continuousAt
      ((hQc t htV).contDiffAt (hV.mem_nhds htV)).continuousAt hfreq
    apply hlocal t ht.2
    rw [← fqe x γ P htV.2, hc,
      fqe x γ Q htV.2]
  have hall := hconn.subset_of_closure_inter_subset hopen ⟨s₀, hs₀, hlocal s₀ hs₀ heq⟩ hclosed
  exact fun t ht ↦ (hall ht).self_of_nhds
end PoincareMT.aaE.Variation.Frame
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
namespace PoincareMT.aaE.Variation.Frame
open Geometry
variable {n : ℕ} {M : Type*} [Qb M]
  [Qg (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
theorem zaL (g : RiemannianMetric n M) (x : M)
    (P : Fin n → TangentSpace (𝓡 n) x)
    (hP : ∀ i j, g.inner x (P i) (P j) = if i = j then 1 else 0) :
    ∃ e : letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) x), ∀ i, e i = P i := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  have hon : Orthonormal ℝ P := orthonormal_iff_ite.mpr hP
  have hcard : Fintype.card (Fin n) = Module.finrank ℝ (TangentSpace (𝓡 n) x) := by
    exact (Fintype.card_fin n).trans (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm
  let e := OrthonormalBasis.mk hon
    (hon.linearIndependent.span_eq_top_of_card_eq_finrank' hcard).ge
  exact ⟨e, fun i ↦ congrFun (OrthonormalBasis.coe_mk hon _) i⟩
theorem zaI {U : Set ℝ} {α : ℝ → M}
    {P : ∀ s, Qc (𝓡 n) (α s)}
    (E : agB U α P)
    (hα : Qe (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α U) :
    Qe (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (α s) (P s)) U := by
  have h := E.smooth.comp (contMDiffOn_id.prodMk hα) (fun s hs ↦ E.arY s hs)
  apply h.congr
  intro s hs
  dsimp only [Function.comp_def, id_eq]
  rw [E.agrees s hs]
end PoincareMT.aaE.Variation.Frame
namespace PoincareMT.aaE.Variation.Frame
open Geometry
variable {M : Type*} [Qb M]
  [Qg (Qa ℝ (Fin 2)) M] [Qi (𝓡 2) ∞ M]
theorem za7 {J C U : Set ℝ} (F : bY 2 M J)
    (T : ℝ) (α : ℝ → M) (P : ∀ s, Qc (𝓡 2) (α s))
    (E : agB C α P) (hU : IsOpen U)
    (hα : Qe (𝓘(ℝ, ℝ)) (𝓡 2) ∞ α U)
    (hP : aL5 F T α P U) {s : ℝ} (hs : s ∈ C) (hsU : s ∈ U)
    (hC : UniqueDiffWithinAt ℝ C s)
    (htime : s ∈ interior ((fun r : ℝ ↦ T - r ^ 2) ⁻¹' J)) :
    ajM F (fun r ↦ T - r ^ 2) α P C E s =
      (-(s * (F.connection (T - s ^ 2)).aF (α s))) • P s := by
  let g := F.metric (T - s ^ 2)
  let Q := ajM F (fun r ↦ T - r ^ 2) α P C E s
  let a := -(s * (F.connection (T - s ^ 2)).aF (α s))
  have hpair (Z : Qc (𝓡 2) (α s)) : g.inner (α s) Q Z = g.inner (α s) (a • P s) Z := by
    have h := mkx F T α P E hU hα hP.smooth
      hs hsU hC htime (hP.equation s hsU) Z
    rw [(F.connection (T - s ^ 2)).dcv] at h
    dsimp only [g, Q, a]
    rw [h]
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  have hz : g.inner (α s) (Q - a • P s) (Q - a • P s) = 0 := by
    rw [(g.inner (α s)).map_sub, sub_apply, hpair, sub_self]
  have heq : Q - a • P s = 0 := by
    by_contra hn
    exact (ne_of_gt (g.pos (α s) _ hn)) hz
  exact sub_eq_zero.mp heq
theorem zaK {J C U : Set ℝ} (F : bY 2 M J)
    (T : ℝ) (α : ℝ → M) (P : ∀ s, Qc (𝓡 2) (α s))
    (E : agB C α P) (c : ℝ)
    (H : agB C α (fun s ↦ (s / c) • P s))
    (hU : IsOpen U) (hα : Qe (𝓘(ℝ, ℝ)) (𝓡 2) ∞ α U)
    (hP : aL5 F T α P U) {s : ℝ} (hs : s ∈ C) (hsU : s ∈ U)
    (hC : UniqueDiffWithinAt ℝ C s)
    (htime : s ∈ interior ((fun r : ℝ ↦ T - r ^ 2) ⁻¹' J)) :
    ajM F (fun r ↦ T - r ^ 2) α
        (fun r ↦ (r / c) • P r) C H s =
      (1 / c - s * (s / c) * (F.connection (T - s ^ 2)).aF (α s)) • P s := by
  have hd : deriv (fun r : ℝ ↦ r / c) s = 1 / c := by
    simpa only [id_eq] using ((hasDerivAt_id s).div_const c).deriv
  rw [mkw F (fun r ↦ T - r ^ 2) E
    (fun r ↦ r / c) (contDiff_id.div_const c) H hs hC
    (((hα s hsU).contMDiffAt (hU.mem_nhds hsU)).mdifferentiableAt (by simp)),
    hd,
    za7 F T α P E hU hα hP hs hsU hC htime,
    smul_smul, ← add_smul]
  congr 1
  ring
end PoincareMT.aaE.Variation.Frame
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aaE.Variation.Geometry
open aaE.aun
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
def b6f {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) (D : aHY V) (s : ℝ) :
    Qc (𝓡 n) (V.ac1 s) := by
  classical
  exact if hs : s ∈ abF τ₁ τ₂ then
    cCU V D s hs else 0
theorem c1q {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) (D : aHY V)
    {s : ℝ} (hs : s ∈ abF τ₁ τ₂) :
    b6f V D s = cCU V D s hs := by
  simp only [b6f, dif_pos hs]
set_option maxHeartbeats 2000000 in
theorem mik {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) (D : aHY V)
    (lB : ∀ s ∈ abF τ₁ τ₂,
      s ∈ interior ((fun r : ℝ => T - r ^ 2) ⁻¹' J)) :
    Qe (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
        (V.ac1 s) (b6f V D s))
      (abF τ₁ τ₂) := by
  let C := abF τ₁ τ₂
  have hC : Qr ℝ C := uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.nonnegative p.ordered)
  have hzero : (0 : ℝ) ∈ V.afZ := ⟨neg_neg_of_pos V.radius_pos, V.radius_pos⟩
  have htime (r : ℝ) (hr : r ∈ C) : T - r ^ 2 ∈ J := by
    apply p.agF
    have hr0 : 0 ≤ r := (Real.sqrt_nonneg τ₁).trans hr.1
    constructor
    · nlinarith [Real.sq_sqrt p.nonnegative, Real.sqrt_nonneg τ₁, hr.1]
    · nlinarith [Real.sq_sqrt (p.nonnegative.trans p.ordered.le), Real.sqrt_nonneg τ₂, hr.2]
  intro s hs
  let x := V.ac1 s
  let Ω := bUq V x
  let N := (fun r : ℝ ↦ (r, (0 : ℝ))) ⁻¹' Ω
  let q := aDu V x
  let y := fun r : ℝ ↦ apJ q (r, 0)
  let z := fun r : ℝ ↦ apJ (apJ q) (r, 0) +
    Frame.bly (ac9 F T x) (r, q (r, 0)) (y r) (y r)
  have hΩ : IsOpen Ω := cn5 V x
  have hN : IsOpen N := hΩ.preimage (continuous_id.prodMk continuous_const)
  have hsN : s ∈ N := ⟨V.aA2 ⟨hs, hzero⟩, mem_chart_source _ _⟩
  have hq : Qh ℝ ∞ q Ω := cCX V x
  have hqU := b5a hΩ q hq
  have mil := b5a hΩ _ hqU
  have sO : MapsTo (fun r : ℝ ↦ (r, (0 : ℝ))) N Ω := fun r hr ↦ hr
  have hqN : Qh ℝ ∞ (fun r : ℝ ↦ q (r, 0)) N :=
    hq.comp (contDiffOn_id.prodMk contDiffOn_const) sO
  have hy : Qh ℝ ∞ y N :=
    hqU.comp (contDiffOn_id.prodMk contDiffOn_const) sO
  have hz₀ : Qh ℝ ∞ (fun r : ℝ ↦ apJ (apJ q) (r, 0)) N :=
    mil.comp (contDiffOn_id.prodMk contDiffOn_const) sO
  have hsrc : MapsTo V.ac1 (C ∩ N)
      (chartAt (Qa ℝ (Fin n)) x).source := fun r hr ↦ hr.2.2
  have hmap : MapsTo (fun r : ℝ ↦ ((r, q (r, 0)), (y r, y r))) (C ∩ N)
      {q : (ℝ × Qa ℝ (Fin n)) ×
        Qa ℝ (Fin n) × Qa ℝ (Fin n) |
        q.1 ∈ aVU F T x} := by
    intro r hr
    refine ⟨lB r hr.1, ?_⟩
    exact (extChartAt (𝓡 n) x).map_source (by
      simpa only [extChartAt_source, aqx.ac1] using hsrc hr)
  have hk : Qh ℝ ∞
      (fun r : ℝ ↦ ((r, q (r, 0)), (y r, y r))) (C ∩ N) :=
    (contDiffOn_id.prodMk (hqN.mono inter_subset_right)).prodMk
      ((hy.mono inter_subset_right).prodMk (hy.mono inter_subset_right))
  have hΓ := (Frame.qgO (ac9 F T x)
    (aVU F T x) (aTO F T x)
    (bhO F T x) (fun z hz => drD F T x hz)).comp hk hmap
  have hz : Qh ℝ ∞ z (C ∩ N) := (hz₀.mono inter_subset_right).add hΓ
  have hα : Qe (𝓘(ℝ, ℝ)) (𝓡 n) ∞ V.ac1 (C ∩ N) :=
    V.azM.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
      (fun r hr ↦ hr.2.1)
  have aaL := qgP x V.ac1 z (C ∩ N) hα hz (fun r hr => hsrc hr)
  have adD : Qe (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun r ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
        (V.ac1 r) (b6f V D r)) (C ∩ N) := by
    apply aaL.congr
    intro r hr
    congr 1
    rw [c1q V D hr.1]
    exact f1r V D hr.1 (hsrc hr) (lB r hr.1)
  exact (contMDiffWithinAt_inter (hN.mem_nhds hsN)).mp (adD s ⟨hs, hsN⟩)
def bC0 {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) (D : aHY V) (s : ℝ) : ℝ :=
  (F.metric (T - s ^ 2)).inner (V.ac1 s)
    (acy (n := n) V.ac1 (abF τ₁ τ₂) s)
    (b6f V D s)
set_option maxHeartbeats 1000000 in
theorem gzS {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) (D : aHY V)
    (lB : ∀ s ∈ abF τ₁ τ₂,
      s ∈ interior ((fun r : ℝ => T - r ^ 2) ⁻¹' J)) :
    Qh ℝ ∞ (bC0 V D) (abF τ₁ τ₂) := by
  let C := abF τ₁ τ₂
  let U := (fun s : ℝ ↦ (s, (0 : ℝ))) ⁻¹' V.awH
  have hU : IsOpen U := V.aKW.preimage (continuous_id.prodMk continuous_const)
  have hCU : C ⊆ U := fun s hs ↦
    V.aA2 ⟨hs, neg_neg_of_pos V.radius_pos, V.radius_pos⟩
  have hC : Qr ℝ C := uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.nonnegative p.ordered)
  have hα : Qe (𝓘(ℝ, ℝ)) (𝓡 n) ∞ V.ac1 U :=
    V.azM.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn (fun s hs ↦ hs)
  have hA : Qe (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (V.ac1 s)
        (acy (n := n) V.ac1 C s)) C := by
    apply ((drB hU V.ac1 hα (1 : ℝ)).mono hCU).congr
    intro s hs
    apply congrArg (fun w : Qc (𝓡 n) (V.ac1 s) ↦
      Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (V.ac1 s) w)
    unfold acy
    rw [mfderivWithin_eq_mfderiv (hC.uniqueMDiffOn s hs)
      (((hα s (hCU hs)).contMDiffAt (hU.mem_nhds (hCU hs))).mdifferentiableAt (by simp))]
  have ht : Qe (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) ∞ (fun s : ℝ ↦ T - s ^ 2) C :=
    (contDiff_const.sub (contDiff_id.pow 2)).contMDiff.contMDiffOn
  have hmem : MapsTo (fun s : ℝ ↦ T - s ^ 2) C J := by
    intro s hs
    apply p.agF
    have hs0 : 0 ≤ s := (Real.sqrt_nonneg τ₁).trans hs.1
    constructor
    · nlinarith [Real.sq_sqrt p.nonnegative, Real.sqrt_nonneg τ₁, hs.1]
    · nlinarith [Real.sq_sqrt (p.nonnegative.trans p.ordered.le), Real.sqrt_nonneg τ₂, hs.2]
  exact (drA F (fun s : ℝ ↦ T - s ^ 2) V.ac1
    (acy (n := n) V.ac1 C) (b6f V D)
    ht (hα.mono hCU) hA (mik V D lB) hmem).contDiffOn
theorem iiC {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) (D : aHY V) :
    cKx V D =
      bC0 V D (Real.sqrt τ₂) -
        bC0 V D (Real.sqrt τ₁) := by
  have hleft : Real.sqrt τ₁ ∈ abF τ₁ τ₂ :=
    ⟨le_rfl, Real.sqrt_le_sqrt p.ordered.le⟩
  have hright : Real.sqrt τ₂ ∈ abF τ₁ τ₂ :=
    ⟨Real.sqrt_le_sqrt p.ordered.le, le_rfl⟩
  simp only [cKx, bC0,
    c1q V D hleft, c1q V D hright]
end PoincareMT.aaE.Variation.Geometry
end
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M]
  [Qi (𝓡 n) ∞ M] [Qv M] [T3Space M] [SecondCountableTopology M]
theorem y7t {J : Set ℝ}
    (F : bY n M J) (jo : kD.{u})
    (T iE : ℝ) (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (acn : azg F (Set.Icc (T - iE) T))
    (p : M) (b deM : ℝ) (hb : 0 < b) (hbmax : b < iE) (fqb : 0 ≤ deM) :
    ∃ K : Set (ℝ × Qt (𝓡 n) M), Qs K ∧
      ∀ (γ : ℝ → M) (U : Set ℝ) (h : ℝ),
      0 ≤ h → h < Real.sqrt b → IsOpen U → Set.Icc 0 h ⊆ U →
      Qe (𝓘(ℝ, ℝ)) (𝓡 n) ∞ γ U → γ 0 = p →
      ∀ E : agB (n := n) (Set.Icc 0 h) γ
        (acy (n := n) γ (Set.Icc 0 h)),
      (∀ s ∈ Set.Icc 0 h, aTN F T γ (Set.Icc 0 h) E s) →
      blb F T γ 0 ≤ deM →
      ∀ s ∈ Set.Icc 0 h, (s, aQr (n := n) γ s) ∈ K := by
  obtain ⟨C, hC, oM⟩ := y7u F jo T iE
    aaJ ko acn b deM hb hbmax fqb
  let g := F.metric T
  letI : MetricSpace M := btR g
  letI : ProperSpace M := fVd g
    (acn.1 T ⟨by linarith, le_rfl⟩)
  let B : Set M := Metric.closedBall p (C * Real.sqrt b)
  let D : Set (Qt (𝓡 n) M) :=
    {z | z.proj ∈ B ∧ g.inner z.proj z.2 z.2 ≤ C ^ 2}
  have hDc : Qs D := y7v g B (isCompact_closedBall _ _)
    (C ^ 2) (sq_nonneg C)
  refine ⟨Set.Icc 0 (Real.sqrt b) ×ˢ D, isCompact_Icc.prod hDc, ?_⟩
  intro γ U h hh hhb hU hIU hγ hstart E heq hE s hs
  have hv := oM γ U h hh hhb hU hIU hγ E heq hE
  have hsub : Set.Icc 0 s ⊆ Set.Icc 0 h := Set.Icc_subset_Icc le_rfl hs.2
  have hdist := jQO g γ 0 s C hs.1 hC.le
    ((hγ.of_le (by simp)).mono (hsub.trans hIU)) (fun t ht ↦ hv t (hsub ht))
  have yT : s ≤ Real.sqrt b := hs.2.trans hhb.le
  have hbase : γ s ∈ B := by
    change dist (γ s) p ≤ C * Real.sqrt b
    rw [dist_comm, ← hstart]
    exact hdist.trans (by simpa only [sub_zero] using mul_le_mul_of_nonneg_left yT hC.le)
  have hnonneg : 0 ≤ g.inner (γ s) (jV γ s) (jV γ s) := by
    rcases eq_or_ne (jV (n := n) γ s) 0 with hz | hz
    · simp [hz]
    · exact (g.pos (γ s) (jV γ s) hz).le
  have aek : (g.cV (γ s) (jV γ s)) ^ 2 =
      g.inner (γ s) (jV γ s) (jV γ s) := Real.sq_sqrt hnonneg
  have baf : g.inner (γ s) (jV γ s) (jV γ s) ≤ C ^ 2 := by
    have hnorm := hv s hs
    have hn : 0 ≤ g.cV (γ s) (jV γ s) := Real.sqrt_nonneg _
    nlinarith
  exact ⟨⟨hs.1, yT⟩, hbase, baf⟩
end PoincareMT.xT
end
section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M]
  [Qi (𝓡 n) ∞ M]
structure cC1 {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (γ : ℝ → M) (U : Set ℝ) : Prop where
  smooth : Qe (𝓘(ℝ, ℝ)) (𝓡 n) ∞ γ U
  equation : ∀ s ∈ U, dc2 F T γ s
theorem cC1.mono {J : Set ℝ} {F : bY n M J}
    {T : ℝ} {γ : ℝ → M} {U V : Set ℝ} (h : cC1 F T γ U)
    (hVU : V ⊆ U) : cC1 F T γ V :=
  ⟨h.smooth.mono hVU, fun s hs ↦ h.equation s (hVU hs)⟩
theorem cC1.fp8 {J : Set ℝ} {F : bY n M J}
    {T : ℝ} {γ : ℝ → M} {U : Set ℝ}
    (h : ∀ s ∈ U, ∃ (δ : ℝ → M) (V : Set ℝ), IsOpen V ∧ s ∈ V ∧
      cC1 F T δ V ∧ γ =ᶠ[𝓝 s] δ) :
    cC1 F T γ U := by
  have hp : ∀ s ∈ U, ContMDiffAt (𝓘(ℝ, ℝ)) (𝓡 n) ∞ γ s ∧
      dc2 F T γ s := by
    intro s hs
    obtain ⟨δ, V, hV, hsV, hδ, heq⟩ := h s hs
    exact ⟨(hδ.smooth.contMDiffAt (hV.mem_nhds hsV)).congr_of_eventuallyEq heq,
      (hδ.equation s hsV).congr heq.symm⟩
  exact ⟨fun s hs ↦ (hp s hs).1.contMDiffWithinAt, fun s hs ↦ (hp s hs).2⟩
theorem y7l {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T b : ℝ) (hb : 0 < b)
    (ko : Set.Icc (T - b) T ⊆ J) (γ δ : ℝ → M)
    (U : Set ℝ) (hU : IsOpen U) (htime : U ⊆ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (hγ : cC1 F T γ U) (hδ : cC1 F T δ U)
    (s0 : ℝ) (hs0 : s0 ∈ U)
    (zW : aQr (n := n) γ s0 = aQr (n := n) δ s0) :
    γ =ᶠ[𝓝 s0] δ := by
  obtain ⟨a, c, _, c79, hKU⟩ := exists_Icc_mem_subset_of_mem_nhds (hU.mem_nhds hs0)
  have hsI : s0 ∈ Set.Ioo a c := Icc_mem_nhds_iff.mp c79
  have hK : Qr ℝ (Set.Icc a c) := uniqueDiffOn_Icc (hsI.1.trans hsI.2)
  have hIU : Set.Ioo a c ⊆ U := Set.Ioo_subset_Icc_self.trans hKU
  obtain ⟨Eγ, heγ⟩ := j3f F jo T b hb ko γ
    U (Set.Icc a c) hU hKU isCompact_Icc hK (hKU.trans htime) hγ.smooth
    (fun s hs ↦ hγ.equation s (hKU hs))
  obtain ⟨Eδ, heδ⟩ := j3f F jo T b hb ko δ
    U (Set.Icc a c) hU hKU isCompact_Icc hK (hKU.trans htime) hδ.smooth
    (fun s hs ↦ hδ.equation s (hKU hs))
  have hγd : ∀ s ∈ Set.Icc a c, Qo (𝓘(ℝ, ℝ)) (𝓡 n) γ s :=
    fun s hs ↦ (hγ.smooth.contMDiffAt (hU.mem_nhds (hKU hs))).mdifferentiableAt (by simp)
  have hδd : ∀ s ∈ Set.Icc a c, Qo (𝓘(ℝ, ℝ)) (𝓡 n) δ s :=
    fun s hs ↦ (hδ.smooth.contMDiffAt (hU.mem_nhds (hKU hs))).mdifferentiableAt (by simp)
  let EγI := eXI γ (Set.Icc a c) (Set.Ioo a c)
    Set.Ioo_subset_Icc_self hK isOpen_Ioo.uniqueDiffOn hγd Eγ
  let EδI := eXI δ (Set.Icc a c) (Set.Ioo a c)
    Set.Ioo_subset_Icc_self hK isOpen_Ioo.uniqueDiffOn hδd Eδ
  exact y7o F jo T b hb ko γ δ (Set.Ioo a c) isOpen_Ioo
    (hIU.trans htime) (hγ.smooth.mono hIU) (hδ.smooth.mono hIU) EγI EδI
    (fun s hs ↦ iFA F T γ (Set.Icc a c) (Set.Ioo a c)
      Set.Ioo_subset_Icc_self hK isOpen_Ioo.uniqueDiffOn hγd Eγ s hs
      (heγ s (Set.Ioo_subset_Icc_self hs)))
    (fun s hs ↦ iFA F T δ (Set.Icc a c) (Set.Ioo a c)
      Set.Ioo_subset_Icc_self hK isOpen_Ioo.uniqueDiffOn hδd Eδ s hs
      (heδ s (Set.Ioo_subset_Icc_self hs))) s0 hsI zW
theorem mlq {J : Set ℝ} [T2Space M] (F : bY n M J)
    (jo : kD.{u}) (T b : ℝ) (hb : 0 < b)
    (ko : Set.Icc (T - b) T ⊆ J) (γ δ : ℝ → M)
    (U : Set ℝ) (hU : IsOpen U) (hconn : IsPreconnected U)
    (htime : U ⊆ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (hγ : cC1 F T γ U) (hδ : cC1 F T δ U)
    (s0 : ℝ) (hs0 : s0 ∈ U)
    (zW : aQr (n := n) γ s0 = aQr (n := n) δ s0) :
    Set.EqOn (aQr (n := n) γ) (aQr (n := n) δ) U := by
  let : T2Space (Qt (𝓡 n) M) := h5a
  let : Qw U := isPreconnected_iff_preconnectedSpace.mp hconn
  let A : Set U := {s | aQr (n := n) γ s = aQr (n := n) δ s}
  have hclosed : IsClosed A := isClosed_eq
    (f16 γ U hU hγ.smooth).continuousOn.domRestrict
    (f16 δ U hU hδ.smooth).continuousOn.domRestrict
  have hopen : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have hlocal := y7l F jo T b hb ko γ δ U hU
      htime hγ hδ t t.property ht
    exact continuousAt_subtype_val.preimage_mem_nhds (mlf hlocal)
  have bFk : A = Set.univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨⟨s0, hs0⟩, zW⟩
  intro t ht
  have hm : (⟨t, ht⟩ : U) ∈ A := by rw [bFk]; trivial
  exact hm
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M]
  [Qi (𝓡 n) ∞ M] {g : RiemannianMetric n M}
theorem luV (jo : kD.{u})
    (D : aO g) (p : M)
    (hB : ∀ a u v w z : Qc (𝓡 n) p,
      D.j7 D.wX p ![a, u, v, w, z] +
        D.j7 D.wX p ![u, v, a, w, z] +
        D.j7 D.wX p ![v, a, u, w, z] = 0)
    (X : Qc (𝓡 n) p) :
    mvfderiv (𝓡 n) D.aF p X =
      2 * ∑ i, aOD D p (g.orthonormalBasis p i) X
        (g.orthonormalBasis p i) := by
  let e := g.orthonormalBasis p
  let R := fun a u v w z ↦
    D.j7 D.wX p ![a, u, v, w, z]
  have kJ : (∑ i, ∑ j, R (e i) (e j) X (e i) (e j)) =
      -(∑ i, ∑ j, R (e i) X (e j) (e i) (e j)) := by
    calc
      _ = ∑ i, ∑ j, -R (e i) X (e j) (e i) (e j) :=
        Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦
          zct jo D p (e i) (e j) X (e i) (e j)))
      _ = _ := by simp only [Finset.sum_neg_distrib]
  have apq : (∑ i, ∑ j, R (e j) X (e i) (e i) (e j)) =
      -(∑ i, ∑ j, R (e i) X (e j) (e i) (e j)) := by
    calc
      _ = ∑ i, ∑ j, R (e i) X (e j) (e j) (e i) := Finset.sum_comm
      _ = ∑ i, ∑ j, -R (e i) X (e j) (e i) (e j) :=
        Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦
          zcu jo D p (e i) X (e j) (e j) (e i)))
      _ = _ := by simp only [Finset.sum_neg_distrib]
  have hb : (∑ i, ∑ j, (R X (e i) (e j) (e i) (e j) +
      R (e i) (e j) X (e i) (e j) + R (e j) X (e i) (e i) (e j))) = 0 :=
    Finset.sum_eq_zero (fun i _ ↦ Finset.sum_eq_zero (fun j _ ↦ hB X (e i) (e j) (e i) (e j)))
  simp only [Finset.sum_add_distrib] at hb
  rw [kJ, apq] at hb
  rw [qgj jo D]
  simp only [aOD, qhr jo D]
  change (∑ i, ∑ j, R X (e i) (e j) (e i) (e j)) =
    2 * ∑ i, ∑ j, R (e i) X (e j) (e i) (e j)
  linarith
theorem zcg
    {J : Set ℝ} (F : bY n M J) (jo : kD.{u})
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (p : M) (s : ℝ) (hs : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (X : TangentSpace (𝓡 n) p) :
    let D := F.connection (T - s ^ 2)
    mvfderiv (𝓡 n) D.aF p X =
      2 * ∑ i, aOD D p ((F.metric (T - s ^ 2)).orthonormalBasis p i)
        X ((F.metric (T - s ^ 2)).orthonormalBasis p i) :=
  luV jo (F.connection (T - s ^ 2)) p
    (zcv F jo T b hb ko p s hs) X
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M]
  [Qi (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem kYY {g : RiemannianMetric n M} (D : aO g)
    (f : M → ℝ) (p q : M) (hq : q ∈ (chartAt E p).source)
    (O : Set M) (hO : IsOpen O) (hqO : q ∈ O)
    (hf : ContMDiffOn (𝓡 n) (𝓘(ℝ, ℝ)) ∞ f O)
    (u v : E) (A : E →L[ℝ] E)
    (hA : ∀ w : E, D.connection (aaf p w) q (aaf p u q) =
      aaf p (A w) q) :
    let φ : E → ℝ := fun y ↦ f ((chartAt E p).symm y)
    D.k8 f q (aaf p u q) (aaf p v q) =
      fderiv ℝ (fderiv ℝ φ) ((chartAt E p) q) u v -
        fderiv ℝ φ ((chartAt E p) q) (A v) := by
  dsimp only
  let e := chartAt E p
  let U := O ∩ e.source
  let V := e.target ∩ e.symm ⁻¹' O
  have hU : IsOpen U := hO.inter e.open_source
  have hqU : q ∈ U := ⟨hqO, hq⟩
  have he : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target := contMDiffOn_chart_symm
  have hV : IsOpen V := he.continuousOn.isOpen_inter_preimage e.open_target hO
  have hqV : e q ∈ V := ⟨e.map_source hq, by
    change e.symm (e q) ∈ O
    rwa [e.left_inv hq]⟩
  let φ : E → ℝ := fun y ↦ f (e.symm y)
  let P : M → E →L[ℝ] ℝ := fun x ↦ fderiv ℝ φ (e x)
  let X := aaf p u q
  let Vq := aaf p v q
  let c := ey8 p q Vq
  have hφ : ContDiffOn ℝ ∞ φ V :=
    (hf.comp (he.mono Set.inter_subset_left) (fun y hy ↦ hy.2)).contDiffOn
  have hDφ := hφ.fderiv_of_isOpen hV (m := ∞) (by simp)
  have hP : ContMDiffOn (𝓡 n) (𝓘(ℝ, E →L[ℝ] ℝ)) ∞ P U :=
    hDφ.contMDiffOn.comp (contMDiffOn_chart.mono Set.inter_subset_right) (by
      intro x hx
      exact ⟨e.map_source hx.2, by
        change e.symm (e x) ∈ O
        rw [e.left_inv hx.2]
        exact hx.1⟩)
  have hPd := (hP.contMDiffAt (hU.mem_nhds hqU)).mdifferentiableAt (by simp)
  have hcd := (iFv p q hq Vq).mdifferentiableAt (by simp)
  have hcv : c q = v := iFx p q hq v
  have fO (x : M) (hx : x ∈ U) (w : E) :
      mvfderiv (𝓡 n) f x (aaf p w x) = P x w := by
    have hfx : MDifferentiableAt (𝓡 n) (𝓘(ℝ, ℝ)) f (e.symm (e x)) := by
      rw [e.left_inv hx.2]
      exact (hf.contMDiffAt (hO.mem_nhds hx.1)).mdifferentiableAt (by simp)
    have h := gMD p f (e x) w (e.map_source hx.2) hfx
    rwa [e.left_inv hx.2] at h
  have heq : (fun x ↦ mvfderiv (𝓡 n) f x (FiberBundle.extend E Vq x)) =ᶠ[𝓝 q]
      (fun x ↦ P x (c x)) := by
    filter_upwards [hU.mem_nhds hqU] with x hx
    rw [← iFw p q x Vq hx.2]
    exact fO x hx (c x)
  have hder : mvfderiv (𝓡 n)
      (fun x ↦ mvfderiv (𝓡 n) f x (FiberBundle.extend E Vq x)) q X =
        P q (mvfderiv (𝓡 n) c q X) + mvfderiv (𝓡 n) P q X v := by
    rw [mvfderiv, heq.mfderiv_eq]
    change mvfderiv (𝓡 n) (fun x ↦ P x (c x)) q X = _
    rw [j3z P c q hPd hcd X, hcv]
  have eL3 : mvfderiv (𝓡 n) P q X = fderiv ℝ (fderiv ℝ φ) (e q) u := by
    have h8o : MDifferentiableAt (𝓡 n) (𝓘(ℝ, E →L[ℝ] ℝ)) P (e.symm (e q)) := by
      rwa [e.left_inv hq]
    have h := gMD p P (e q) u (e.map_source hq) h8o
    rw [e.left_inv hq] at h
    have acP : (fun y ↦ P (e.symm y)) =ᶠ[𝓝 (e q)] fderiv ℝ φ := by
      filter_upwards [e.open_target.mem_nhds (e.map_source hq)] with y hy
      exact congrArg (fderiv ℝ φ) (e.right_inv hy)
    exact h.trans (congrArg (fun L : E →L[ℝ] E →L[ℝ] ℝ ↦ L u)
      (acP.fderiv_eq (𝕜 := ℝ)))
  change mvfderiv (𝓡 n)
      (fun x ↦ mvfderiv (𝓡 n) f x (FiberBundle.extend E Vq x)) q
      (FiberBundle.extend E X q) -
      mvfderiv (𝓡 n) f q (D.connection (FiberBundle.extend E Vq)
        q (FiberBundle.extend E X q)) = _
  rw [FiberBundle.extend_apply_self, hder,
    j3b D p q hq X A hA v, fO q hqU, map_add, eL3]
  ring
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
set_option backward.isDefEq.respectTransparency false in
theorem y8h {J : Set ℝ} (F : bY n M J)
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (p : M) (s : ℝ) (hs : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (f : M → ℝ) (O : Set M) (hO : IsOpen O) (hpO : p ∈ O)
    (hf : Qe (𝓡 n) (𝓘(ℝ, ℝ)) ∞ f O)
    (v w : Qc (𝓡 n) p) :
    (F.connection (T - s ^ 2)).k8 f p v w =
      (F.connection (T - s ^ 2)).k8 f p w v := by
  let e := chartAt E p
  let φ : E → ℝ := fun y ↦ f (e.symm y)
  let V := e.target ∩ e.symm ⁻¹' O
  have he : Qe (𝓡 n) (𝓡 n) ∞ e.symm e.target := contMDiffOn_chart_symm
  have hV : IsOpen V := he.continuousOn.isOpen_inter_preimage e.open_target hO
  have hy : e p ∈ V := ⟨e.map_source (mem_chart_source E p), by
    change e.symm (e p) ∈ O
    rwa [e.left_inv (mem_chart_source E p)]⟩
  have hφ : ContDiffAt ℝ ∞ φ (e p) :=
    ((hf.comp (he.mono Set.inter_subset_left) (fun y hy ↦ hy.2)).contDiffOn).contDiffAt
      (hV.mem_nhds hy)
  have hD := ((hφ.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
  have hd (u z : E) : fderiv ℝ (fun y ↦ fderiv ℝ φ y z) (e p) u =
      fderiv ℝ (fderiv ℝ φ) (e p) u z := by
    have h := hD.hasFDerivAt.clm_apply (hasFDerivAt_const z (e p))
    simpa using congrArg (fun L : E →L[ℝ] ℝ ↦ L u) h.fderiv
  have hG : DifferentiableAt ℝ (aqy F T p) (s, e p) :=
    ((bGy F T b hb ko p).contDiffAt
      ((isOpen_Ioo.prod e.open_target).mem_nhds ⟨hs, e.map_source (mem_chart_source E p)⟩)).differentiableAt
        (by simp)
  have hconn := fQv (aqy F T p) (s, e p) hG
    (Filter.Eventually.of_forall fun z ↦ f1Z F T p z) v w
  rw [gAk (F.connection (T - s ^ 2)) f p O hO hpO hf v w,
    gAk (F.connection (T - s ^ 2)) f p O hO hpO hf w v]
  change fderiv ℝ (fun y ↦ fderiv ℝ φ y w) (e p) v - _ =
    fderiv ℝ (fun y ↦ fderiv ℝ φ y v) (e p) w - _
  rw [hd v w, hd w v, ← eXD F T b hb ko p s hs v w,
    ← eXD F T b hb ko p s hs w v, hconn]
  congr 1
  have htwo : (2 : ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl 2
  exact hφ.isSymmSndFDerivAt (by simpa using htwo) v w
end PoincareMT.xT
end
section
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M]
  [Qi (𝓡 n) ∞ M]
structure aL5 {J : Set ℝ} (F : bY n M J) (T : ℝ)
    (γ : ℝ → M) (P : ∀ t, Qc (𝓡 n) (γ t)) (U : Set ℝ) : Prop where
  smooth : Qe (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
    (fun t ↦ (⟨γ t, P t⟩ : Qt (𝓡 n) M)) U
  equation : ∀ s ∈ U, deJ F T γ P s
theorem aL5.mono {J : Set ℝ} {F : bY n M J} {T : ℝ}
    {γ : ℝ → M} {P : ∀ t, Qc (𝓡 n) (γ t)} {U V : Set ℝ}
    (h : aL5 F T γ P U) (hVU : V ⊆ U) : aL5 F T γ P V :=
  ⟨h.smooth.mono hVU, fun s hs ↦ h.equation s (hVU hs)⟩
theorem aL5.fp8 {J : Set ℝ} {F : bY n M J} {T : ℝ}
    {γ : ℝ → M} {P : ∀ t, Qc (𝓡 n) (γ t)} {U : Set ℝ}
    (h : ∀ s ∈ U, ∃ (Q : ∀ t, Qc (𝓡 n) (γ t)) (V : Set ℝ),
      IsOpen V ∧ s ∈ V ∧ aL5 F T γ Q V ∧
        ∀ᶠ t in 𝓝 s, P t = Q t) : aL5 F T γ P U := by
  have hp : ∀ s ∈ U,
      ContMDiffAt (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
        (fun t ↦ (⟨γ t, P t⟩ : Qt (𝓡 n) M)) s ∧
      deJ F T γ P s := by
    intro s hs
    obtain ⟨Q, V, hV, hsV, hQ, heq⟩ := h s hs
    have he : (fun t ↦ (⟨γ t, P t⟩ : Qt (𝓡 n) M)) =ᶠ[𝓝 s]
        (fun t ↦ (⟨γ t, Q t⟩ : Qt (𝓡 n) M)) := by
      filter_upwards [heq] with t ht
      rw [ht]
    exact ⟨(hQ.smooth.contMDiffAt (hV.mem_nhds hsV)).congr_of_eventuallyEq he,
      (hQ.equation s hsV).congr (heq.mono (fun _ ht ↦ ht.symm))⟩
  exact ⟨fun s hs ↦ (hp s hs).1.contMDiffWithinAt, fun s hs ↦ (hp s hs).2⟩
theorem iFn {J : Set ℝ} (F : bY n M J)
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (γ : ℝ → M) (U : Set ℝ) (hU : IsOpen U)
    (htime : U ⊆ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (hγ : Qe (𝓘(ℝ, ℝ)) (𝓡 n) ∞ γ U) (s0 : ℝ) (hs0 : s0 ∈ U) :
    ∃ (W : Set ℝ) (d : ℝ), IsOpen W ∧ s0 ∈ W ∧ W ⊆ U ∧ 0 < d ∧
      ∀ t0 ∈ W, ∀ v0 : Qc (𝓡 n) (γ t0),
        ∃ P : ∀ t, Qc (𝓡 n) (γ t),
          Set.Ioo (t0 - d) (t0 + d) ⊆ U ∧ P t0 = v0 ∧
            aL5 F T γ P (Set.Ioo (t0 - d) (t0 + d)) := by
  obtain ⟨W, d, hW, hsW, hWU, hd, dCK⟩ :=
    y54 F T b hb ko γ U hU htime hγ s0 hs0
  refine ⟨W, d, hW, hsW, hWU, hd, ?_⟩
  intro t0 ht0 v0
  obtain ⟨P, hIU, hP0, hP, H, heq⟩ := dCK t0 ht0 v0
  refine ⟨P, hIU, hP0, hP, ?_⟩
  intro s hs
  exact mkF F T b hb ko γ P _ _ H
    isOpen_Ioo (hγ.mono hIU) hP s hs hs (isOpen_Ioo.uniqueDiffOn s hs)
    (htime (hIU hs)) (heq s hs)
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M]
  [Qi (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
set_option backward.isDefEq.respectTransparency false in
theorem y5u {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u})
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (p : M) (x Y : ℝ → E) (s : ℝ)
    (hs : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (cm1 : x s = (chartAt E p) p)
    (hx : DifferentiableAt ℝ x s) (hx2 : DifferentiableAt ℝ (deriv x) s)
    (hY : DifferentiableAt ℝ Y s) (hY2 : DifferentiableAt ℝ (deriv Y) s)
    (zW : deriv (deriv x) s =
      (aWu (aqy F T p) (a3n F T p)
        (s, (x s, deriv x s))).2)
    (aj7 : deriv (deriv Y) s =
      (fderiv ℝ (aWu (aqy F T p)
        (a3n F T p)) (s, (x s, deriv x s)) (0, (Y s, deriv Y s))).2)
    (W : E) :
    let C := a36 (aqy F T p)
    let d : ℝ → E := fun r ↦ deriv Y r + C (r, x r) (deriv x r) (Y r)
    let D := F.connection (T - s ^ 2)
    (F.metric (T - s ^ 2)).inner p (deriv d s + C (s, x s) (deriv x s) (d s)) W +
      D.jW p (Y s) (deriv x s) W (deriv x s) -
      2 * s * cuc D p (deriv x s) (Y s) W -
      2 * s ^ 2 * D.k8 D.aF p (Y s) W +
      4 * s * aOD D p (Y s) (deriv x s) W +
      4 * s * D.e4 p (d s) W = 0 := by
  let G := aqy F T p
  let R := a3n F T p
  let C := a36 G
  let Ω := Set.Ioo (-Real.sqrt b) (Real.sqrt b) ×ˢ (chartAt E p).target
  have hΩ : IsOpen Ω := isOpen_Ioo.prod (chartAt E p).open_target
  have hz : (s, x s) ∈ Ω := by
    rw [cm1]
    exact ⟨hs, (chartAt E p).map_source (mem_chart_source E p)⟩
  have hG := bGy F T b hb ko p
  have hR := dGm F jo T b hb ko p
  have hpos : ∀ z ∈ Ω, ∀ v : E, v ≠ 0 → 0 < G z v v :=
    fun z hz v hv ↦ bUs F T p z hz.2 v hv
  have hC : DifferentiableAt ℝ C (s, x s) :=
    ((dCx G Ω hΩ hG hpos).contDiffAt
      (hΩ.mem_nhds hz)).differentiableAt (by simp)
  have hCs : ∀ᶠ z in 𝓝 (s, x s), ∀ v w, C z v w = C z w v := by
    filter_upwards [hΩ.mem_nhds hz] with z hz'
    exact fun v w ↦ fQv G z
      ((hG.contDiffAt (hΩ.mem_nhds hz')).differentiableAt (by simp))
      (Eventually.of_forall (fun z v w ↦ f1Z F T p z v w)) v w
  have hcomm := lv4 C x Y s hC hCs hx hx2 hY hY2
  dsimp only at hcomm
  rw [zW, aj7] at hcomm
  have hlin := lv5 G R Ω hΩ hG hR hpos
    (fun z _ v w ↦ f1Z F T p z v w) s (x s) hz
    (deriv x s) (Y s) (deriv Y s) W
  dsimp only at hlin
  rw [← hcomm, cm1] at hlin
  have kq := y5W F jo T b hb ko p s hs
    (Y s) (deriv x s) (deriv x s)
  dsimp only at kq
  rw [← kq] at hlin
  rw [y5T F jo T b hb ko p s hs,
    y5V F jo T b hb ko p s hs,
    j22 F T b hb ko p s hs] at hlin
  simp only [map_add, map_sub, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply] at hlin
  rw [y5Y F jo T b hb ko p s hs] at hlin
  simp only [G, y5S] at hlin
  dsimp only
  rw [cm1]
  simpa only [aO.jW, C, map_add, add_apply,
    inner_add_left, add_assoc] using hlin
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M]
  [Qi (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem y4Z {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u})
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (p : M) (s : ℝ) (hs : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (y : E) (hy : y ∈ (chartAt E p).target) (v w : E) :
    mkd (aqy F T p) (a3n F T p) (s, y) v w =
      (F.connection (T - s ^ 2)).k8 (F.connection (T - s ^ 2)).aF
        ((chartAt E p).symm y) (aaf p v ((chartAt E p).symm y))
        (aaf p w ((chartAt E p).symm y)) := by
  let e := chartAt E p
  let q := e.symm y
  let Ω := Set.Ioo (-Real.sqrt b) (Real.sqrt b) ×ˢ e.target
  have hΩ : IsOpen Ω := isOpen_Ioo.prod e.open_target
  have hz : (s, y) ∈ Ω := ⟨hs, hy⟩
  let R := a3n F T p
  let Q := j2Q R
  let C := a36 (aqy F T p)
  have hR := dGm F jo T b hb ko p
  have hQ : Qh ℝ ∞ Q Ω :=
    (hR.fderiv_of_isOpen hΩ (by simp)).clm_comp contDiffOn_const
  have hscalar : Qe (𝓡 n) (𝓘(ℝ, ℝ)) ∞
      (F.connection (T - s ^ 2)).aF e.source :=
    (b1D jo (F.connection (T - s ^ 2))).contMDiffOn
  have hconn (a : E) : (F.connection (T - s ^ 2)).connection (aaf p a) q
      (aaf p v q) = aaf p (C (s, y) v a) q :=
    (een F T b hb ko p s hs y hy v a).symm
  have hh := y40 (F.connection (T - s ^ 2))
    (F.connection (T - s ^ 2)).aF p q (e.map_target hy) hscalar v w (C (s, y) v) hconn
  dsimp only at hh
  rw [e.right_inv hy] at hh
  let φ : E → ℝ := fun z ↦ R (s, z)
  have acP : (fun z ↦ Q (s, z)) =ᶠ[𝓝 y] fderiv ℝ φ := by
    filter_upwards [e.open_target.mem_nhds hy] with z hz'
    exact (b4S R s z
      ((hR.contDiffAt (hΩ.mem_nhds ⟨hs, hz'⟩)).differentiableAt (by simp))).symm
  have hQd := (hQ.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
  have kJ : fderiv ℝ Q (s, y) (0, v) w = fderiv ℝ (fderiv ℝ φ) y v w := by
    have h := congrArg (fun L : E →L[ℝ] E →L[ℝ] ℝ ↦ L v w) acP.fderiv_eq
    rw [b4S Q s y hQd] at h
    exact h
  change fderiv ℝ Q (s, y) (0, v) w - Q (s, y) (C (s, y) v w) = _
  rw [kJ, acP.eq_of_nhds, hh]
  rfl
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem qeH {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u})
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (p : M) (s : ℝ) (hs : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (y : E) (hy : y ∈ (chartAt E p).target) (u v w : E) :
    j2S (aqy F T p) (s, y) u v w =
      4 * s * aOD (F.connection (T - s ^ 2)) ((chartAt E p).symm y)
        (aaf p u ((chartAt E p).symm y))
        (aaf p v ((chartAt E p).symm y))
        (aaf p w ((chartAt E p).symm y)) := by
  let e := chartAt E p
  let q := e.symm y
  let D := F.connection (T - s ^ 2)
  let Ω := Set.Ioo (-Real.sqrt b) (Real.sqrt b) ×ˢ e.target
  have hΩ : IsOpen Ω := isOpen_Ioo.prod e.open_target
  let C := a36 (aqy F T p)
  let H := mkc (aqy F T p)
  have m5 := (jo.acO n M (F.metric (T - s ^ 2)) D).2.1
  let B := eXB D.v9 m5 p
  have hB := qeI D.v9 m5 p
  have hBs : Qh ℝ ∞ (fun z ↦ B (e.symm z)) e.target :=
    (hB.comp contMDiffOn_chart_symm (fun z hz ↦ e.map_target hz)).contDiffOn
  have y41 := (hBs.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)
  have hH : Qh ℝ ∞ H Ω :=
    ((bGy F T b hb ko p).fderiv_of_isOpen hΩ
      (by simp)).clm_apply contDiffOn_const
  have cCZ (z : E) (hz : z ∈ e.target) : H (s, z) = (4 * s) • B (e.symm z) := by
    ext a c
    change H (s, z) a c = (4 * s) * eXB D.v9 m5 p (e.symm z) a c
    rw [iFg]
    change fderiv ℝ (aqy F T p) (s, z) (1, 0) a c =
      (4 * s) * D.e4 (e.symm z) (aaf p a (e.symm z))
        (aaf p c (e.symm z))
    rw [gMC F T b hb ko p s hs z a c hz,
      aUn p a z hz, aUn p c z hz]
  have y42 : (fun z ↦ H (s, z)) =ᶠ[𝓝 y] (fun z ↦ (4 * s) • B (e.symm z)) := by
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    exact cCZ z hz
  have ife : fderiv ℝ H (s, y) (0, u) v w =
      (4 * s) * (fderiv ℝ (fun z ↦ B (e.symm z)) y u v w) := by
    have h := (y41.hasFDerivAt.const_smul (4 * s)).fderiv
    change fderiv ℝ (fun z ↦ (4 * s) • B (e.symm z)) y =
      (4 * s) • fderiv ℝ (fun z ↦ B (e.symm z)) y at h
    rw [← y42.fderiv_eq (𝕜 := ℝ), b4S H s y
      ((hH.contDiffAt (hΩ.mem_nhds ⟨hs, hy⟩)).differentiableAt (by simp))] at h
    exact congrArg (fun L : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ ↦ L u v w) h
  have hconn (a : E) : D.connection (aaf p a) q (aaf p u q) =
      aaf p (C (s, y) u a) q :=
    (een F T b hb ko p s hs y hy u a).symm
  have hcov := y43 D D.v9 m5 p q
    (e.map_target hy) (aaf p u q) (C (s, y) u) hconn v w
  have hchain := gMD p B y u hy
    ((hB.contMDiffAt (e.open_source.mem_nhds (e.map_target hy))).mdifferentiableAt (by simp))
  change aOD D q (aaf p u q) (aaf p v q)
      (aaf p w q) = mvfderiv (𝓡 n) B q (aaf p u q) v w -
        B q (C (s, y) u v) w - B q v (C (s, y) u w) at hcov
  rw [hchain] at hcov
  change fderiv ℝ H (s, y) (0, u) v w - H (s, y) (C (s, y) u v) w -
      H (s, y) v (C (s, y) u w) = _
  rw [ife, cCZ y hy, hcov]
  simp only [smul_apply, smul_eq_mul]
  ring
end PoincareMT.xT
end
section
set_option synthInstance.maxSize 2048
open Set Filter MeasureTheory
open scoped ContDiff Topology intervalIntegral
namespace PoincareMT.M08
export PoincareMT.acL (f0i)
end PoincareMT.M08
namespace PoincareMT.M08
export PoincareMT.acL (iBl)
end PoincareMT.M08
namespace PoincareMT.Proofs.wI
variable {E : Type*} [Qd E] [Qj ℝ E]
  [FiniteDimensional ℝ E] [Jb E]
private noncomputable local instance : Qd (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance : Qj ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private noncomputable local instance : Qd (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance : Qj ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private noncomputable local instance : Qd (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance : Qj ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem mah {Y A B C : Type*} [Qb Y]
    [Qd A] [Qd B] [Qd C]
    {K : Set Y} (hK : Qs K) (f : Y → A) (g : Y → B) (h : Y → C)
    (hf : Qf f K) (hg : Qf g K) (hh : Qf h K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ z ∈ K, ‖f z‖ ≤ D ∧ ‖g z‖ ≤ D ∧ ‖h z‖ ≤ D := by
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn (hf.norm.add hg.norm |>.add hh.norm)
  refine ⟨|D|, abs_nonneg _, ?_⟩
  intro z hz
  have hv := hD z hz
  simp only [Pi.add_apply] at hv
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hv
  exact ⟨by linarith [norm_nonneg (g z), norm_nonneg (h z), le_abs_self D],
    by linarith [norm_nonneg (f z), norm_nonneg (h z), le_abs_self D],
    by linarith [norm_nonneg (f z), norm_nonneg (g z), le_abs_self D]⟩
theorem yoq {a b : ℝ} (hab : a ≤ b)
    {S : Set E} (hS : IsOpen S)
    (B : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (V : ℝ × E → ℝ)
    (DB : ℝ × E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (DV : ℝ × E → E →L[ℝ] ℝ)
    (hB : Qf B (Icc a b ×ˢ S)) (hV : Qf V (Icc a b ×ˢ S))
    (hDB : Qf DB (Icc a b ×ˢ S)) (hDV : Qf DV (Icc a b ×ˢ S))
    (hBd : ∀ z ∈ Icc a b ×ˢ S, HasFDerivAt (fun x => B (z.1, x)) (DB z) z.2)
    (hVd : ∀ z ∈ Icc a b ×ˢ S, HasFDerivAt (fun x => V (z.1, x)) (DV z) z.2)
    (hsym : ∀ z ∈ Icc a b ×ˢ S, ∀ v w : E, B z v w = B z w v)
    (u w : ℝ → E) (hu : Qf u (Icc a b)) (hmem : MapsTo u (Icc a b) S)
    (hw : MemLp w 2 (volume.restrict (Icc a b)))
    (eta nu : ℝ → E) (jh : Qf eta (Icc a b))
    (hnu : Qf nu (Icc a b))
    (hmin : IsLocalMin (fun e : ℝ => ∫ s in a..b,
      B (s, u s + e • eta s) (w s + e • nu s) (w s + e • nu s) / 2 +
        V (s, u s + e • eta s)) 0) :
    (∫ s in a..b, DB (s, u s) (eta s) (w s) (w s) / 2 +
      B (s, u s) (w s) (nu s) + DV (s, u s) (eta s)) = 0 := by
  obtain ⟨K, hK, huK, hKS⟩ := exists_compact_between
    (isCompact_Icc.image_of_continuousOn hu) hS hmem.image_subset
  obtain ⟨delta, hdelta, bov, hshift⟩ :=
    M08.f0i u eta hu jh huK
  have hsub : Icc a b ×ˢ K ⊆ Icc a b ×ˢ S := prod_mono_right hKS
  obtain ⟨C, hC, hcoeff⟩ := mah (isCompact_Icc.prod hK)
    B DB DV (hB.mono hsub) (hDB.mono hsub) (hDV.mono hsub)
  obtain ⟨D, hD, hdir⟩ := mah isCompact_Icc eta nu nu jh hnu hnu
  have hd := M08.iBl hab hdelta bov hC hD K u w eta nu
    hu hw jh hnu (fun s x => B (s, x)) (fun s x => V (s, x))
    (fun s x => DB (s, x)) (fun s x => DV (s, x))
    (hB.mono hsub) (hV.mono hsub) (hDB.mono hsub) (hDV.mono hsub)
    (fun e he s hs => hshift e (abs_lt.mpr he) hs)
    (fun s hs x hx => hBd (s, x) ⟨hs, hKS hx⟩)
    (fun s hs x hx => hVd (s, x) ⟨hs, hKS hx⟩)
    (fun s hs x hx => hsym (s, x) ⟨hs, hKS hx⟩)
    (fun s hs x hx => hcoeff (s, x) ⟨hs, hx⟩)
    (fun s hs => ⟨(hdir s hs).1, (hdir s hs).2.1⟩)
  exact hmin.hasDerivAt_eq_zero hd.2
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Manifold ContDiff Topology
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
  {C : l5.{u}} {a q : ℝ} {J : mO}
  {U : TopologicalSpace.Opens C.carrier}
  (e : abI F C a q J.domain U)
  (hI : (ap5 a q e.iO J).domain ⊆ F.interval)
include hI in
theorem yjH
    (aMI : RiemannianMetric 3 C.carrier) (mu : ℝ)
    (hbound : ∀ (s : ℝ) (hs : s ∈ J.domain) (x : U)
      (v : Qc (𝓡 3) x.val),
      q * (mu * aMI.inner x.val v v) ≤ e.abL s hs x.val v v)
    (theta : ℝ → (G.realization.oZ.interval
      (ap5 a q e.iO J)).Point)
    (z : ℝ → U) {r : ℝ}
    (lX : Qo 𝓘(ℝ, ℝ) (𝓡∂ 1) theta r)
    (hz : Qo 𝓘(ℝ, ℝ) (𝓡 3) z r) :
    mu * M08.apu aMI (fun t => (z t).val) r ≤
      dre G.realization (ato G.realization e (theta r, z r))
        (mfderiv 𝓘(ℝ, ℝ) (gI 3)
          (fun t => ato G.realization e (theta t, z t)) r 1)
        (mfderiv 𝓘(ℝ, ℝ) (gI 3)
          (fun t => ato G.realization e (theta t, z t)) r 1) := by
  let M := eO3 G.realization e hI
  let s := bCH a q e.iO J (theta r)
  have lB : a + s.val / q = (theta r).val :=
    caW q e.iO a (theta r).val
  have aev := k6.lxS (G := G.toacL)
    (e := clZ G.realization e hI) (g := M) theta z lX hz
  change k6.aEb G.toacL
      (fun t => ato G.realization e (theta t, z t)) r =
    M.abS (theta r) (z r) (jV z r) at aev
  change mu * M08.apu aMI (fun t => (z t).val) r ≤
    G.toacL.e9.q8.inner
      (ato G.realization e (theta r, z r))
      (k6.aEb G.toacL
        (fun t => ato G.realization e (theta t, z t)) r)
      (k6.aEb G.toacL
        (fun t => ato G.realization e (theta t, z t)) r)
  rw [aev]
  change mu * M08.apu aMI (fun t => (z t).val) r ≤
    G.realization.e9.q8.inner
      ((clZ G.realization e hI).tol9 (theta r, z r))
      (M.abS (theta r) (z r) (jV z r))
      (M.abS (theta r) (z r) (jV z r))
  rw [← M.ahN]
  have hm := eO4 G.realization e hI M s
    (G.ag2 (a + s.val / q)) (z r) (jV z r) (jV z r)
  rw [lB] at hm
  rw [hm]
  have hv : jV (fun t => (z t).val) r =
      mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) (z r) (jV z r) :=
    mfderiv_comp_apply r
      ((contMDiff_subtype_val (n := ∞) (z r)).mdifferentiableAt (by simp)) hz 1
  unfold M08.apu
  rw [hv]
  exact (le_div_iff₀ e.iO).mpr (by
    simpa only [mul_comm] using hbound s.val s.property (z r)
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) (z r) (jV z r)))
theorem yjI
    {gamma eta : ℝ → G.realization.e9.Point} {r : ℝ}
    (h : gamma =ᶠ[𝓝 r] eta) :
    dre G.realization (gamma r)
        (mfderiv 𝓘(ℝ, ℝ) (gI 3) gamma r 1)
        (mfderiv 𝓘(ℝ, ℝ) (gI 3) gamma r 1) =
      dre G.realization (eta r)
        (mfderiv 𝓘(ℝ, ℝ) (gI 3) eta r 1)
        (mfderiv 𝓘(ℝ, ℝ) (gI 3) eta r 1) := by
  rw [h.mfderiv_eq, h.eq_of_nhds]
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT.M08
export PoincareMT.acL (apu)
end PoincareMT.M08
namespace PoincareMT.M08
export PoincareMT.acL (drd)
end PoincareMT.M08
namespace PoincareMT.M08
export PoincareMT.acL (bX3)
end PoincareMT.M08
namespace PoincareMT.Proofs.wI
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M] [T3Space M]
theorem yjX (g : RiemannianMetric n M)
    {gamma : ℝ → M} {a b C : ℝ} (hab : a < b) (hC : 0 < C)
    (kN : Qf gamma (Icc a b))
    (l7 : Qe 𝓘(ℝ, ℝ) (𝓡 n) 1 gamma (Ioo a b))
    (zQ : Ql (M08.apu g gamma) volume a b) :
    g.edist (gamma a) (gamma b) ≤ ENNReal.ofReal
      (((∫ t in a..b, M08.apu g gamma t) + (b - a) * C ^ 2) / (2 * C)) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let bound :=
    ((∫ t in a..b, M08.apu g gamma t) + (b - a) * C ^ 2) / (2 * C)
  have aj4 (s t : ℝ) (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) (hst : s ≤ t) :
      g.edist (gamma s) (gamma t) ≤ ENNReal.ofReal bound := by
    have hsub : Icc s t ⊆ Ioo a b := Icc_subset_Ioo hs.1 ht.2
    have oM : Qf (fun r =>
        g.cV (gamma r) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) gamma r 1)) (Icc s t) :=
      Real.continuous_sqrt.comp_continuousOn
        ((M08.drd g isOpen_Ioo l7).mono hsub)
    have uj := g.kU2 hst hC (l7.mono hsub) oM
    have hsq (r : ℝ) :
        (g.cV (gamma r) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) gamma r 1)) ^ 2 =
          M08.apu g gamma r :=
      Real.sq_sqrt (M08.bX3 g gamma r)
    simp only [hsq] at uj
    apply uj.trans (ENNReal.ofReal_le_ofReal ?_)
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply add_le_add
    · exact intervalIntegral.integral_mono_interval hs.1.le hst ht.2.le
        (ae_of_all _ (M08.bX3 g gamma)) zQ
    · exact mul_le_mul_of_nonneg_right (by linarith [hs.1, ht.2]) (sq_nonneg C)
  have hopen (s : ℝ) (hs : s ∈ Ioo a b) (t : ℝ) (ht : t ∈ Ioo a b) :
      edist (gamma s) (gamma t) ≤ ENNReal.ofReal bound := by
    rcases le_total s t with hst | hts
    · exact aj4 s t hs ht hst
    · rw [edist_comm]
      exact aj4 t s ht hs hts
  have hleft (s : ℝ) (hs : s ∈ Icc a b) (t : ℝ) (ht : t ∈ Ioo a b) :
      edist (gamma s) (gamma t) ≤ ENNReal.ofReal bound := by
    apply le_on_closure (fun r hr => hopen r hr t ht)
    · simpa only [closure_Ioo hab.ne, Function.comp_def] using
        continuous_edist.comp_continuousOn (kN.prodMk continuousOn_const)
    · exact continuousOn_const
    · simpa only [closure_Ioo hab.ne] using hs
  change edist (gamma a) (gamma b) ≤ ENNReal.ofReal bound
  apply le_on_closure (fun r hr => hleft a ⟨le_rfl, hab.le⟩ r hr)
  · simpa only [closure_Ioo hab.ne, Function.comp_def] using
      continuous_edist.comp_continuousOn (continuousOn_const.prodMk kN)
  · exact continuousOn_const
  · simp only [closure_Ioo hab.ne, mem_Icc, le_refl, and_true]
    exact hab.le
theorem pYD (g : RiemannianMetric n M)
    {gamma : ℝ → M} {a b d : ℝ} (hab : a < b) (hd : 0 < d)
    (kN : Qf gamma (Icc a b))
    (l7 : Qe 𝓘(ℝ, ℝ) (𝓡 n) 1 gamma (Ioo a b))
    (zQ : Ql (M08.apu g gamma) volume a b)
    (azo : ENNReal.ofReal d ≤ g.edist (gamma a) (gamma b)) :
    d ^ 2 ≤ (b - a) * ∫ t in a..b, M08.apu g gamma t := by
  have a1V : 0 < b - a := sub_pos.mpr hab
  have hE : 0 ≤ ∫ t in a..b, M08.apu g gamma t :=
    intervalIntegral.integral_nonneg hab.le (fun t _ => M08.bX3 g gamma t)
  have hC : 0 < d / (b - a) := div_pos hd a1V
  have hbound := azo.trans
    (yjX g hab hC kN l7 zQ)
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity :
    0 ≤ ((∫ t in a..b, M08.apu g gamma t) +
      (b - a) * (d / (b - a)) ^ 2) / (2 * (d / (b - a))))).mp hbound
  have h := (le_div_iff₀ (by positivity : 0 < 2 * (d / (b - a)))).mp hreal
  have hm := mul_le_mul_of_nonneg_left h a1V.le
  field_simp [a1V.ne'] at hm
  nlinarith
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Bundle
open scoped Topology Manifold ContDiff
universe u
namespace PoincareMT.M08
export PoincareMT.acL (aGl)
end PoincareMT.M08
namespace PoincareMT.M08
export PoincareMT.acL (btE)
end PoincareMT.M08
namespace PoincareMT.Proofs.wI
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  (b : G.jN.index)
theorem yih {U : Set G.Point}
    (lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
      G.jN.wA b)
    (hlift : Qe (gI n) (gI n) ∞ lift U)
    (hrec : ∀ q ∈ U, (G.jN.cylinder b).tol9 (lift q) = q) :
    ∃ v : TotalSpace (Qa ℝ (Fin n)) G.Horizontal → Qa ℝ (Fin n),
      Qf v {z | z.proj ∈ U} ∧
      ∀ z, z.proj ∈ U →
        HEq z.2 ((G.jN.metric b).abS
          (lift z.proj).1 (lift z.proj).2 (v z)) := by
  classical
  let S : Set (TotalSpace (Qa ℝ (Fin n)) G.Horizontal) := {z | z.proj ∈ U}
  let beta := fun z : TotalSpace (Qa ℝ (Fin n)) G.Horizontal => lift z.proj
  let v := fun z : TotalSpace (Qa ℝ (Fin n)) G.Horizontal =>
    ((G.jN.metric b).abS (beta z).1 (beta z).2).symm
      (if hz : z.proj ∈ U then (hrec z.proj hz).symm ▸ z.2 else 0)
  have aaL (z : TotalSpace (Qa ℝ (Fin n)) G.Horizontal)
      (hz : z ∈ S) :
      HEq z.2 ((G.jN.metric b).abS (beta z).1 (beta z).2 (v z)) := by
    change z.proj ∈ U at hz
    dsimp only [v]
    rw [ContinuousLinearEquiv.apply_symm_apply, dif_pos hz]
    exact (eqRec_heq _ _).symm
  have aam : Qe ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (gI n) ∞ beta S :=
    hlift.comp (Bundle.contMDiff_proj G.Horizontal).contMDiffOn (fun _ hz => hz)
  let Y := fun z => (G.jN.metric b).abS (beta z).1 (beta z).2 (v z)
  have hY : Qe ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun z => TotalSpace.mk' (Qa ℝ (Fin n))
        ((G.jN.cylinder b).tol9 (beta z)) (Y z)) S :=
    contMDiffOn_id.congr (fun z hz => TotalSpace.ext (hrec z.proj hz) (aaL z hz).symm)
  have hv : Qe ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (𝓡 n) ∞ v S := by
    intro z hz
    have hp := k6.lvq
      (G.jN.cylinder b).toaFv
      (G.jN.metric b).toaX3 (aam z hz) (hY z hz)
    have hi := (G.jN.wA b).lvF
    have hc := hi.contMDiffAt.comp_contMDiffWithinAt z hp
    apply hc.congr
    · intro w _
      exact (((G.jN.metric b).abS (beta w).1 (beta w).2).symm_apply_apply
        (v w)).symm
    · exact (((G.jN.metric b).abS (beta z).1 (beta z).2).symm_apply_apply
        (v z)).symm
  exact ⟨v, hv.continuousOn, aaL⟩
theorem yii
    (W : aZN G.wC (G.jN.cylinder b) (G.jN.metric b))
    {U : Set G.Point}
    (lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
      G.jN.wA b)
    (hlift : Qe (gI n) (gI n) ∞ lift U)
    (v : TotalSpace (Qa ℝ (Fin n)) G.Horizontal → Qa ℝ (Fin n))
    (hv : Qf v {z | z.proj ∈ U}) (T : ℝ) (x₀ : G.jN.wA b)
    {C : Set ℝ} (htime : ∀ s ∈ C, T - s ^ 2 ∈ (G.jN.interval b).domain) :
    Qf (fun z : ℝ × TotalSpace (Qa ℝ (Fin n)) G.Horizontal =>
      ((lift z.2.proj).2.val,
        M08.aGl W.flow T x₀ (z.1, (lift z.2.proj).2.val) (v z.2)))
      (C ×ˢ {z | z.proj ∈ U}) := by
  have hq : Qf
      (fun z : TotalSpace (Qa ℝ (Fin n)) G.Horizontal => (lift z.proj).2.val)
      {z | z.proj ∈ U} :=
    continuous_subtype_val.comp_continuousOn
      ((hlift.continuousOn.comp (FiberBundle.continuous_proj _ _).continuousOn
        (fun _ hz => hz)).snd)
  have hm : Qh ℝ ∞ (M08.aGl W.flow T x₀)
      (C ×ˢ (extChartAt (𝓡 n) x₀).target) := by
    unfold M08.aGl InnerProductSpace.continuousLinearMapOfBilin
    exact contDiffOn_const.clm_comp (M08.btE W.flow T x₀ htime)
  have htarget (q : G.Point) : (lift q).2.val ∈ (extChartAt (𝓡 n) x₀).target := by
    have heq : extChartAt (𝓡 n) x₀ (lift q).2 = (lift q).2.val := by rw [extChartAt_coe]; rfl
    rw [← heq]
    apply (extChartAt (𝓡 n) x₀).map_source
    rw [extChartAt_source, (G.jN.wA b).bAE]
    exact mem_univ _
  have hqs : Qf
      (fun z : ℝ × TotalSpace (Qa ℝ (Fin n)) G.Horizontal => (lift z.2.proj).2.val)
      (C ×ˢ {z | z.proj ∈ U}) :=
    hq.comp continuous_snd.continuousOn (fun _ hz => hz.2)
  have hvs : Qf
      (fun z : ℝ × TotalSpace (Qa ℝ (Fin n)) G.Horizontal => v z.2)
      (C ×ˢ {z | z.proj ∈ U}) :=
    hv.comp continuous_snd.continuousOn (fun _ hz => hz.2)
  exact hqs.prodMk ((hm.continuousOn.comp (continuous_fst.continuousOn.prodMk hqs)
    (fun z hz => ⟨hz.1, htarget z.2.proj⟩)).clm_apply hvs)
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
namespace PoincareMT.Proofs.wI
noncomputable def bwj (epsilon c r : ℝ) : ℝ :=
  min 1 (r * min 1 c / (8 * epsilon))
theorem gIh {epsilon c r : ℝ}
    (he : 0 < epsilon) (hc : 0 < c) (hr : 0 < r) :
    0 < bwj epsilon c r := by
  unfold bwj
  exact lt_min zero_lt_one (div_pos (mul_pos hr (lt_min zero_lt_one hc))
    (mul_pos (by norm_num) he))
theorem ixg
    (F : kW) {t c r : ℝ} (ht : 0 ≤ t) (hc : 0 < c) (hr : 0 < r)
    (hdelta : F.parameters.delta t ≤ bwj F.parameters.epsilon c r) :
    4 * r⁻¹ ^ 2 < c / (2 * (F.parameters.h t) ^ 2) := by
  let m := min 1 c
  have a2D : 0 < m := lt_min zero_lt_one hc
  have l9F : m ≤ 1 := min_le_left _ _
  have hmc : m ≤ c := min_le_right _ _
  have ylG := F.parameters.avI t ht
  have b9Q : F.parameters.delta t ≤ 1 := hdelta.trans (min_le_left _ _)
  have aGb : F.parameters.delta t ≤ r * m / (8 * F.parameters.epsilon) :=
    hdelta.trans (min_le_right _ _)
  have ecr : F.parameters.delta t ^ 2 ≤ F.parameters.delta t := by
    nlinarith [mul_nonneg ylG.le (sub_nonneg.mpr b9Q)]
  have hhe : F.parameters.h t ≤ F.parameters.delta t * F.parameters.epsilon := by
    exact ((F.parameters.h_le t ht).trans
      (mul_le_mul_of_nonneg_left (F.parameters.bd5 t ht) (sq_nonneg _))).trans
        (mul_le_mul_of_nonneg_right ecr F.parameters.epsilon_pos.le)
  have jg := (le_div_iff₀
    (mul_pos (by norm_num : (0 : ℝ) < 8) F.parameters.epsilon_pos)).mp aGb
  have ju : 8 * F.parameters.h t ≤ r * m := by nlinarith
  have ylH := F.parameters.h_pos t ht
  have aek : 64 * (F.parameters.h t) ^ 2 ≤ r ^ 2 * m ^ 2 := by
    have h := mul_nonneg (sub_nonneg.mpr ju)
      (by positivity : 0 ≤ r * m + 8 * F.parameters.h t)
    nlinarith
  have ylI : m ^ 2 ≤ c := by
    nlinarith [mul_nonneg a2D.le (sub_nonneg.mpr l9F)]
  have hbound := mul_le_mul_of_nonneg_left ylI (sq_nonneg r)
  have hstrict : 8 * (F.parameters.h t) ^ 2 < c * r ^ 2 := by
    nlinarith [mul_pos hc (sq_pos_of_pos hr)]
  apply (lt_div_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos ylH))).mpr
  apply (mul_lt_mul_iff_of_pos_right (sq_pos_of_pos hr)).mp
  calc
    (4 * r⁻¹ ^ 2 * (2 * (F.parameters.h t) ^ 2)) * r ^ 2 =
        8 * (F.parameters.h t) ^ 2 := by field_simp [hr.ne']; norm_num
    _ < c * r ^ 2 := hstrict
end PoincareMT.Proofs.wI
end
section
open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal intervalIntegral
namespace PoincareMT.M08
export PoincareMT.acL (bJE)
end PoincareMT.M08
namespace PoincareMT.M08
export PoincareMT.acL (axc)
end PoincareMT.M08
namespace PoincareMT.Proofs.wI
variable {E : Type*} [Qd E] [Jd ℝ E] [Jb E]
omit [Jb E] in
theorem pZL {a b : ℝ} {f : ℝ → E}
    (hab : a ≤ b) (hf : Qh ℝ 1 f (Icc a b)) :
    MemLp (deriv f) 2 (volume.restrict (Icc a b)) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  have hcont := (hf.derivWithin (m := 0) (uniqueDiffOn_Icc hab) (by simp)).continuousOn
  have hLp : MemLp (derivWithin f (Icc a b)) 2 (volume.restrict (Icc a b)) :=
    (M08.bJE hcont).mono_exponent le_top
  apply (memLp_congr_ae ?_).mp hLp
  rw [← restrict_Ioo_eq_restrict_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)
theorem l9K {a c b : ℝ} {f : ℝ → E}
    (hac : a ≤ c) (hcb : c ≤ b)
    (hleft : Qh ℝ 1 f (Icc a c))
    (hright : Qh ℝ 1 f (Icc c b)) :
    ∃ v : M08.axc E a b,
      (v : ℝ → E) =ᵐ[volume.restrict (Icc a b)] deriv f ∧
      ∀ t ∈ Icc a b, f t = f a + ∫ s in a..t, v s := by
  have hL := pZL hac hleft
  have hR := pZL hcb hright
  have hmeas : AEStronglyMeasurable (deriv f) (volume.restrict (Icc a b)) := by
    rw [← Icc_union_Icc_eq_Icc hac hcb, aestronglyMeasurable_union_iff]
    exact ⟨hL.aestronglyMeasurable, hR.aestronglyMeasurable⟩
  have hLp : MemLp (deriv f) 2 (volume.restrict (Icc a b)) := by
    apply (memLp_two_iff_integrable_sq_norm hmeas).mpr
    rw [← Icc_union_Icc_eq_Icc hac hcb]
    exact IntegrableOn.union
      ((memLp_two_iff_integrable_sq_norm hL.aestronglyMeasurable).mp hL)
      ((memLp_two_iff_integrable_sq_norm hR.aestronglyMeasurable).mp hR)
  refine ⟨hLp.toLp (deriv f), hLp.coeFn_toLp, ?_⟩
  intro t ht
  have hint : Ql (deriv f) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (hac.trans hcb)).mpr
      (hLp.integrable (by norm_num))
  have heq : (∫ s in a..t, hLp.toLp (deriv f) s) = ∫ s in a..t, deriv f s := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le ht.1]
    exact ae_mono (Measure.restrict_mono
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) le_rfl) hLp.coeFn_toLp
  rw [heq]
  have avp : (∫ s in a..t, deriv f s) = f t - f a := by
    by_cases htc : t ≤ c
    · exact intervalIntegral.integral_deriv_of_contDiffOn_Icc
        (hleft.mono (Icc_subset_Icc_right htc)) ht.1
    · have hct : c ≤ t := (lt_of_not_ge htc).le
      have ymi := hint.mono_set (by
        rw [uIcc_of_le hac, uIcc_of_le (hac.trans hcb)]
        exact Icc_subset_Icc_right hcb)
      have ymj := hint.mono_set (by
        rw [uIcc_of_le hct, uIcc_of_le (hac.trans hcb)]
        exact Icc_subset_Icc hac ht.2)
      rw [← intervalIntegral.integral_add_adjacent_intervals ymi ymj,
        intervalIntegral.integral_deriv_of_contDiffOn_Icc hleft hac,
        intervalIntegral.integral_deriv_of_contDiffOn_Icc
          (hright.mono (Icc_subset_Icc_right ht.2)) hct]
      abel
  rw [avp]
  abel
theorem ymk {a b c : ℝ} {f : ℝ → E}
    (hab : a ≤ b)
    (hleft : Qh ℝ 1 f (Icc a b ∩ Iic c))
    (hright : Qh ℝ 1 f (Icc a b ∩ Ici c)) :
    ∃ v : M08.axc E a b,
      (v : ℝ → E) =ᵐ[volume.restrict (Icc a b)] deriv f ∧
      ∀ t ∈ Icc a b, f t = f a + ∫ s in a..t, v s := by
  by_cases hca : c ≤ a
  · have kL := hright.mono (fun _ hs => ⟨hs, hca.trans hs.1⟩)
    exact l9K (le_refl a) hab
      (kL.mono (Icc_subset_Icc_right hab)) kL
  by_cases hbc : b ≤ c
  · have kL := hleft.mono (fun _ hs => ⟨hs, hs.2.trans hbc⟩)
    exact l9K hab (le_refl b) kL
      (kL.mono (Icc_subset_Icc_left hab))
  have hac := (lt_of_not_ge hca).le
  have hcb := (lt_of_not_ge hbc).le
  apply l9K hac hcb
  · exact hleft.mono (fun _ hs => ⟨⟨hs.1, hs.2.trans hcb⟩, hs.2⟩)
  · exact hright.mono (fun _ hs => ⟨⟨hac.trans hs.1, hs.2⟩, hs.1⟩)
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.M04
export PoincareMT.aaH (aPt)
end PoincareMT.M04
namespace PoincareMT.M04
export PoincareMT.aaH (cGn)
end PoincareMT.M04
namespace PoincareMT.M08
export PoincareMT.acL (apu)
end PoincareMT.M08
namespace PoincareMT.M08
export PoincareMT.acL (bX3)
end PoincareMT.M08
namespace PoincareMT.Proofs.wI
variable {n : ℕ} {M : Type*} [Qb M]
  [Qg (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
omit [Qi (𝓡 n) ∞ M] in
theorem ymt {gamma : ℝ → M} {tau d s : ℝ}
    (kN : Qo 𝓘(ℝ, ℝ) (𝓡 n) gamma ((s ^ 2 - tau) / d)) :
    jV (n := n) (fun z => gamma ((z ^ 2 - tau) / d)) s =
      (2 * s / d) • jV (n := n) gamma ((s ^ 2 - tau) / d) := by
  have hq : Qm (fun z : ℝ => (z ^ 2 - tau) / d) (2 * s / d) s := by
    simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using
      ((hasDerivAt_pow 2 s).sub_const tau).div_const d
  have hqm : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun z => (z ^ 2 - tau) / d) s 1 =
      (2 * s / d) • (1 : ℝ) := by
    have h := congrArg (fun L : Qc 𝓘(ℝ, ℝ) s →L[ℝ]
      Qc 𝓘(ℝ, ℝ) ((s ^ 2 - tau) / d) => L 1)
      hq.hasFDerivAt.hasMFDerivAt.mfderiv
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun z => (z ^ 2 - tau) / d) s (1 : ℝ) =
      (ContinuousLinearMap.toSpanSingleton ℝ (2 * s / d)) (1 : ℝ) at h
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul, smul_eq_mul,
      mul_one, one_mul] using h
  have hchain := mfderiv_comp_apply s (f := fun z : ℝ => (z ^ 2 - tau) / d)
    (g := gamma) kN hq.differentiableAt.mdifferentiableAt 1
  rw [hqm, map_smul] at hchain
  exact hchain
theorem ymu (g : RiemannianMetric n M)
    {gamma : ℝ → M} (kN : Qp 𝓘(ℝ, ℝ) (𝓡 n) 1 gamma)
    {rho tau d s : ℝ} (jD : 0 ≤ rho)
    (hunit : (s ^ 2 - tau) / d ∈ Icc (0 : ℝ) 1)
    (oM : ∀ z ∈ Icc (0 : ℝ) 1, M04.aPt g gamma z ≤ 2 * rho) :
    M08.apu g (fun z => gamma ((z ^ 2 - tau) / d)) s ≤
      16 * rho ^ 2 * s ^ 2 / d ^ 2 := by
  have abx := ymt
    ((kN _).mdifferentiableAt (by simp)) (tau := tau) (d := d) (s := s)
  have hnonneg := M08.bX3 g gamma ((s ^ 2 - tau) / d)
  have hnorm : M04.aPt g gamma ((s ^ 2 - tau) / d) ^ 2 =
      M08.apu g gamma ((s ^ 2 - tau) / d) := Real.sq_sqrt hnonneg
  have hsource : M08.apu g gamma ((s ^ 2 - tau) / d) ≤ 4 * rho ^ 2 := by
    have h := oM _ hunit
    have hp := M04.cGn g gamma ((s ^ 2 - tau) / d)
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hsource (sq_nonneg (2 * s / d))
  dsimp only [M08.apu] at hmul
  unfold M08.apu
  simp only [abx, map_smul, smul_apply, smul_eq_mul]
  change (2 * s / d) * ((2 * s / d) *
      g.inner (gamma ((s ^ 2 - tau) / d))
        (jV (n := n) gamma ((s ^ 2 - tau) / d))
        (jV (n := n) gamma ((s ^ 2 - tau) / d))) ≤ _
  calc
    _ = (2 * s / d) ^ 2 * g.inner (gamma ((s ^ 2 - tau) / d))
        (jV (n := n) gamma ((s ^ 2 - tau) / d))
        (jV (n := n) gamma ((s ^ 2 - tau) / d)) := by ring
    _ ≤ (2 * s / d) ^ 2 * (4 * rho ^ 2) := hmul
    _ = _ := by ring
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
namespace PoincareMT.nD
theorem wNt (P : byI)
    (g0 : k5) :
    ∃ F : anL g0,
      ∀ t ∈ Ico 0 F.base.lifetime, mC (F.metric t) := by
  obtain ⟨E0⟩ := jO0 g0
  obtain ⟨F0, _hcomplete, _hbound⟩ := w0i P g0
  obtain ⟨F⟩ := w0P F0
    (wZU P.curvature E0)
  exact ⟨F, fun _ ht => eTQ F.base P.curvature ht⟩
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
theorem wZF
    (P : byI) {g0 : k5}
    (E0 : aHV g0) (F : ao0 g0)
    {B : ℝ} (hB : 0 < B)
    (kL : ∀ t ∈ Ico 0 F.lifetime, ∀ x : cZ,
      (F.flow.connection t).iQ x ≤ B) :
    ∃ T : ℝ, Nonempty (iqc F T) := by
  obtain ⟨L⟩ := wZG P.curvature E0 F
    F.ayl le_rfl hB kL
  let gS := L.metric P.curvature E0 F.ayl le_rfl hB kL
  obtain ⟨τ, K, hτ, _hK, H, oC, _hD, _hcomplete, kq⟩ :=
    L.wZH P E0 F.ayl le_rfl hB kL gS.a6k
  let G := L.fl9 P.curvature E0 F.ayl le_rfl hB kL
  have hmatch : H.metric 0 = G.metric F.lifetime :=
    oC.trans (L.pwH P.curvature E0 F.ayl le_rfl hB kL).symm
  let J := fVq.flow G H F.ayl hτ hmatch
  have hpair (t : ℝ) (ht : t < F.lifetime) :
      (⟨J.metric t, J.connection t⟩ :
        Σ g : RiemannianMetric 3 cZ, aO g) =
      ⟨F.flow.metric t, F.flow.connection t⟩ := by
    change fVq.cPa G H t = ⟨F.flow.metric t, F.flow.connection t⟩
    exact (fVq.ptm G H ht).trans
      (L.lP3 P.curvature E0 F.ayl le_rfl hB kL ht)
  have hG : ∀ t ∈ Icc 0 F.lifetime, ∀ x : cZ,
      |(G.connection t).iQ x| ≤ B := by
    intro t ht x
    rw [abs_of_nonneg (show 0 ≤ (G.connection t).iQ x from Real.sqrt_nonneg _)]
    exact L.wZI P.curvature E0
      F.ayl le_rfl hB kL ht x
  have hbound : ∀ t ∈ Ico 0 (F.lifetime + τ), ∀ x : cZ,
      |(J.connection t).iQ x| ≤ max B K :=
    fun _ ht x => fVq.wQ6 G H F.ayl hτ hmatch hG kq ht x
  refine ⟨F.lifetime + τ, ⟨{
    iqd := lt_add_of_pos_right F.lifetime hτ
    flow := J
    aPW := ?_
    b6J := ?_
    lKE := ?_
    lKF := ?_
    bf1 := ?_ }⟩⟩
  · exact (Sigma.mk.inj_iff.mp (hpair 0 F.ayl)).1.trans F.aPW
  · exact (Sigma.mk.inj_iff.mp (hpair 0 F.ayl)).2.trans F.b6J
  · exact fun _ ht => (Sigma.mk.inj_iff.mp (hpair _ ht.2)).1
  · exact fun _ ht => (Sigma.mk.inj_iff.mp (hpair _ ht.2)).2
  · intro T _hT dbj
    refine ⟨max B K, hB.le.trans (le_max_left _ _), ?_⟩
    exact fun t ht x => hbound t ⟨ht.1, ht.2.trans_lt dbj⟩ x
theorem wZJ (P : byI)
    {g0 : k5} (E0 : aHV g0)
    (F : anL g0) (B : ℝ) :
    ∃ t ∈ Ico 0 F.base.lifetime, ∃ x : cZ,
      B < (F.connection t).iQ x := by
  by_contra hnot
  push Not at hnot
  have hpos : 0 < max B 0 + 1 := by positivity
  obtain ⟨T, hE⟩ := wZF P E0 F.base hpos
    (fun t ht x => (hnot t ht x).trans
      ((le_max_left B 0).trans (by linarith)))
  exact F.maximal T hE
theorem wOg (P : byI)
    {g0 : k5} (E0 : aHV g0)
    (F : anL g0) {t0 : ℝ} (ht0 : t0 ∈ Ico 0 F.base.lifetime)
    (B : ℝ) :
    ∃ t ∈ Ioo t0 F.base.lifetime, ∃ x : cZ,
      B < (F.connection t).iQ x := by
  obtain ⟨K, _hK, hbound⟩ := F.base.bf1 t0 ht0.1 ht0.2
  obtain ⟨t, ht, x, aPA⟩ := wZJ P E0 F (max B K)
  have aIB : t0 < t := by
    by_contra hnt
    have hle := (le_abs_self _).trans (hbound t ⟨ht.1, not_lt.mp hnt⟩ x)
    exact (not_lt_of_ge (hle.trans (le_max_right B K))) aPA
  exact ⟨t, ⟨aIB, ht.2⟩, x, (le_max_left B K).trans_lt aPA⟩
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.nD
open aDt
theorem wQD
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
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {J J' : Set ℝ}
      (F : bY n U J) (F' : bY n U J') (p : U) {t : ℝ},
      t ∈ interior (J ∩ J') →
      let B0 := (F.metric t).c7 (extChartAt (𝓡 n) p).symm
      let B1 := (F'.metric t).c7 (extChartAt (𝓡 n) p).symm
      (∀ x ∈ tsupport φ, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j B0 x‖ ≤ M) →
      (∀ x ∈ tsupport φ, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j B1 x‖ ≤ M) →
      (∀ x ∈ tsupport φ, ∀ v, a * ‖v‖ ^ 2 ≤ B0 x v v) →
      (∀ x ∈ tsupport φ, ∀ v, a * ‖v‖ ^ 2 ≤ B1 x v v) →
      deriv (cJE U hU qH qA qS φ F F' p) t ≤
        C * ∫ x in tsupport φ, bP1 U hU qH qA qS F F' p t x := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  let : MeasurableSpace (V n) := borel _
  let : BorelSpace (V n) := ⟨rfl⟩
  obtain ⟨lambda, C, aaY, hC, hbound⟩ :=
    wQF U hU qH qA qS hφ hφc hφU ha M
  refine ⟨C, hC, ?_⟩
  intro J J' F F' p t ht B0 B1 hj0 hj1 he0 he1
  let r := (extChartAt (𝓡 n) p).symm
  let H : ℝ × V n → FH n := fun z => (F.metric z.1).inner (r z.2) -
    (F'.metric z.1).inner (r z.2)
  let A : ℝ × V n → FA n := fun z => CovariantDerivative.difference
    (F.connection z.1).connection (F'.connection z.1).connection (r z.2)
  let S : ℝ × V n → FS n := fun z => bcE (F.connection z.1) (r z.2) -
    bcE (F'.connection z.1) (r z.2)
  let E : ℝ → ℝ := fun s => (∑ i, ∫ x, (φ x * qH (H (s, x)) i) ^ 2) +
    (∑ i, ∫ x, (φ x * qA (A (s, x)) i) ^ 2) +
    (∑ i, ∫ x, (φ x * qS (S (s, x)) i) ^ 2)
  have heq : cJE U hU qH qA qS φ F F' p =ᶠ[𝓝 t] E := by
    filter_upwards [mem_interior_iff_mem_nhds.mp ht] with s hs
    exact irO U hU qH qA qS
      hφ.continuous hφc hφU F F' p hs
  have hr := hbound F F' (fun s x => bcE (F.connection s) x)
    (fun s x => bcE (F'.connection s) x)
    (fun s x u v w => cuT (F.connection s) x u v w)
    (fun s x u v w => cuT (F'.connection s) x u v w)
    p t ht hj0 hj1 he0 he1
  rw [heq.deriv_eq]
  apply hr.trans
  apply sub_le_self
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg (fun _ _ => integral_nonneg (fun x =>
    mul_nonneg (sq_nonneg (φ x)) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))))
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
open aaI
local notation "E" => EuclideanSpace ℝ (Fin 3)
noncomputable local instance afa5 :
    Qd (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afa6 :
    Qj ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
noncomputable local instance afa7 :
    Qd (afh 3) := Prod.normedAddCommGroup
noncomputable local instance afa8 :
    Qj ℝ (afh 3) := Prod.normedSpace
theorem wJV (P : aqZ.{u})
    (C0 : ℝ) (u v : E) {model : Set (afh 3)} (oq : Qs model)
    (aby : model ⊆ bk6 C0 u v)
    {M K0 cni H r alpha beta Z : ℝ} (hM : 0 < M) (hK0 : 0 < K0)
    (hH : 0 < H) (hr : 0 < r) (aal : 0 < alpha) (aam : 0 ≤ beta) (hZ : 1 ≤ Z) :
    ∃ delta tau : ℝ, 0 < delta ∧ 0 < tau ∧
      ∀ (F : kW.{u}) (C : l5.{u})
        {origin scale B a T : ℝ} {U : Set C.carrier}
        (e : rJ F C origin scale (Ico 0 B) U),
      IsOpen U → scale⁻¹ ≤ 1 →
      ∀ f : Qz (𝓡 3) (𝓡 3) E C.carrier ∞,
      f.target ⊆ U → IsPreconnected f.target →
      ∀ G : a6X e f, 0 ≤ a → a < T → T < B → T ≤ H → T - a ≤ tau →
      ∀ {q : ℝ}, q ≤ M →
      (∀ s ∈ Ico a T, ∀ y : (⟨f.target, f.open_target⟩ : Opens C.carrier),
        q ≤ (G.flow.connection s).aF y →
        ∀ hs : s ∈ Ico 0 B,
          ajR F (origin + s / scale) (a4x e f s hs y)
            F.parameters.epsilon C0) →
      (∀ y, (G.flow.connection a).aF y ≤ M) →
      (∀ s ∈ Icc (0 : ℝ) a, ∀ y, (G.flow.connection s).iQ y ≤ cni) →
      ai7 F →
      ∀ chart : Qz (𝓡 3) (𝓡 3) E
        (⟨f.target, f.open_target⟩ : Opens C.carrier) ∞,
      (∀ j ≤ 2, ∀ y ∈ chart.target,
        (G.flow.connection 0).aah j y ≤ K0) →
      ∀ {V : Set E}, IsOpen V → V ⊆ chart.source →
      (∀ y ∈ V, Qs (closure ((G.flow.metric 0).ball (chart y) r))) →
      (∀ y ∈ V, closure ((G.flow.metric 0).ball (chart y) r) ⊆ chart.target) →
      (∀ y ∈ V, ∀ w,
        alpha * ‖w‖ ^ 2 ≤ (G.flow.metric 0).c7 chart y w w) →
      (∀ y ∈ V, ∀ w,
        (G.flow.metric 0).c7 chart y w w ≤ beta * ‖w‖ ^ 2) →
      (∀ y ∈ V, ∀ j ≤ 2,
        ‖iteratedFDeriv ℝ j ((G.flow.metric 0).c7 chart) y‖ ≤ Z) →
      ∀ x ∈ V, ∀ J ∈ model,
      ‖aax ((G.flow.metric a).c7 chart) x - J‖ ≤ delta →
      (∀ s ∈ Icc a T,
        aax ((G.flow.metric s).c7 chart) x ∈
          bk6 C0 u v) ∧
      (∀ s ∈ Icc a T, ∀ y,
        (G.flow.connection s).aF y ≤ 2 * M ∧
        (G.flow.connection s).iQ y ≤ 13 * max (2 * M) (Real.exp 4)) := by
  obtain ⟨L, hL, hbound⟩ := wJU P C0
  let K1 := max cni (max K0 (13 * max (2 * M) (Real.exp 4))) + 1
  have wJW : cni ≤ K1 :=
    (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have b9V : K0 ≤ K1 :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_add_of_nonneg_right zero_le_one)
  have hBK : 13 * max (2 * M) (Real.exp 4) ≤ K1 :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨delta, tau, hdelta, kB, hstop⟩ :=
    wJK P C0 u v oq aby
      (hK0.trans_le b9V) hH hr aal aam hZ
  have hden : 0 < 8 * L * M := by positivity
  refine ⟨delta, min tau (1 / (8 * L * M)), hdelta,
    lt_min kB (div_pos zero_lt_one hden), ?_⟩
  intro F C origin scale B a T U e hU cQ f hmap hconnected G ha haT hTB hTH b2c
    q hq ae8 hscalar aya ab5 chart z5 V hV hsub hcompact lU
    jG j4 qO x hx J hJ iJ
  have tO : 8 * L * M * (T - a) ≤ 1 := by
    have h := (le_div_iff₀ hden).mp (b2c.trans (min_le_right _ _))
    simpa only [mul_comm] using h
  let Gc := Poincare.Geometry.bY.ad8.asr G.flow
    (show Icc (0 : ℝ) T ⊆ Ico 0 B from fun _ hs => ⟨hs.1, hs.2.trans_lt hTB⟩)
    ordConnected_Icc (Icc_infinite (ha.trans_lt haT)).nontrivial
  have dcT (c : ℝ) (hc : c ∈ Ioc a T)
      (bFZ : ∀ s ∈ Ico a c, ∃ p q : Qc (𝓡 3) (chart x),
        aO.afl (Gc.metric s) (chart x) p q ∧
        (Gc.connection s).oH (chart x) p q <
          C0⁻¹ * (Gc.connection s).aF (chart x)) :
      ∀ s ∈ Icc (0 : ℝ) c, ∀ y ∈ chart.target,
        (Gc.connection s).iQ y ≤ K1 := by
    have hb := hbound F C e hU cQ f hmap hconnected G ha hc.1
      (hc.2.trans_lt hTB) hM hq
      (fun s hs y tW hsI => ae8 s ⟨hs.1, hs.2.trans_le hc.2⟩ y tW hsI)
      hscalar (fun s hs => by
        obtain ⟨p, q, horth, adH⟩ := bFZ s hs
        exact ⟨chart x, p, q, horth, adH⟩)
      ((mul_le_mul_of_nonneg_left (sub_le_sub_right hc.2 a) hden.le).trans tO) ab5
    intro s hs y _hy
    rcases le_total s a with hsa | has
    · exact (aya s ⟨hs.1, hsa⟩ y).trans wJW
    · exact (hb s ⟨has, hs.2⟩ y).2.trans hBK
  obtain ⟨aas, _⟩ := hstop (⟨f.target, f.open_target⟩ : Opens C.carrier)
    ha haT hTH (b2c.trans (min_le_left _ _)) Gc chart
    (fun j hj y hy => (z5 j hj y hy).trans b9V) hV hsub hcompact lU
    jG j4 qO x hx J hJ iJ dcT
  refine ⟨aas, ?_⟩
  apply hbound F C e hU cQ f hmap hconnected G ha haT hTB hM hq ae8 hscalar
    _ tO ab5
  intro s hs
  refine ⟨chart x, ?_⟩
  apply jOy (G.flow.metric s) (G.flow.connection s)
    chart.open_source chart.contMDiffOn _ (hsub hx) C0 u v (aas s ⟨hs.1, hs.2.le⟩)
  intro y hy
  exact ⟨(chart.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ hy).mfderivToContinuousLinearEquiv
    (by simp), rfl⟩
end PoincareMT.rH
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
theorem lK7
    (g₀ : k5) (K : agd)
    {tolerance : ℝ} (bgT : 0 < tolerance) :
    ∃ aKn : ℝ, 0 < aKn ∧
      ∀ (F : kW.{u}), F.n5 = g₀ →
        F.aj5 = K →
        ∀ (t : ℝ) (hT : t ∈ F.lG)
          [Nonempty (F.slice t).carrier], F.parameters.delta t ≤ aKn →
          ∀ i : Fin (F.event t hT).w6,
            ∃ Q : azy F.n5
              ((F.event t hT).ah7 i).output
              ((F.event t hT).ah7 i).metric
              ((F.event t hT).ah7 i).tip
              (((F.event t hT).vP i).b9.scale) tolerance,
              ((F.event t hT).vP i).b9.epsilon ≤
                F.aj5.cBN tolerance ∧
              ∀ r : ℝ, 0 < r → r ≤ tolerance⁻¹ →
                Q.map '' F.n5.metric.ball 0 r =
                  ((F.event t hT).ah7 i).metric.ball
                    ((F.event t hT).ah7 i).tip
                    (((F.event t hT).vP i).b9.scale * r) := by
  obtain ⟨delta, hdelta, dpR⟩ :=
    rH.wJI.{u} g₀ bgT
  refine ⟨min (K.cBN delta) (K.cBN tolerance),
    lt_min (K.iq3 delta hdelta)
      (K.iq3 tolerance bgT), ?_⟩
  intro F hg₀ hK t hT _ cQ i
  have anc : ((F.event t hT).vP i).b9.epsilon ≤
      F.aj5.cBN delta := by
    rw [(F.event t hT).bTL i, hK]
    exact cQ.trans (min_le_left _ _)
  have eRn : ((F.event t hT).vP i).b9.epsilon ≤
      F.aj5.cBN tolerance := by
    rw [(F.event t hT).bTL i, hK]
    exact cQ.trans (min_le_right _ _)
  obtain ⟨Q⟩ := ((F.event t hT).ah7 i).jOw delta hdelta anc
  rw [← hg₀] at dpR
  obtain ⟨Q', ahJ⟩ := dpR _ _ _ _ delta Q le_rfl
  exact ⟨Q', eRn, ahJ⟩
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology ENNReal BigOperators
universe u
namespace PoincareMT.rH
local notation "E" => cZ
theorem wF1
    (g : RiemannianMetric 3 E) (D : aO g)
    {B C : r6 3 E 2} {x : E}
    (hBC : ∀ᶠ y in 𝓝 x, B y = C y) (m : ℕ) :
    aYV g D B m x = aYV g D C m x := by
  have hdiff : ∀ᶠ y in 𝓝 x,
      (fun v => B y v - g.inner y (v 0) (v 1)) =
        (fun v => C y v - g.inner y (v 0) (v 1)) := by
    filter_upwards [hBC] with y hy
    rw [hy]
  unfold aYV
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  unfold RiemannianMetric.acp
  rw [(M36.eTz D hdiff j).self_of_nhds]
theorem wF2
    (F : kW.{u}) (t : ℝ) (hT : t ∈ F.lG)
    [Nonempty (F.slice t).carrier] (i : Fin (F.event t hT).w6)
    {A R zeta : ℝ} (hA : 0 < A) (hAR : A ≤ R) (jNT : R < zeta⁻¹)
    (Q : azy F.n5
      ((F.event t hT).ah7 i).output ((F.event t hT).ah7 i).metric
      ((F.event t hT).ah7 i).tip (((F.event t hT).vP i).b9.scale) zeta)
    (ace : ((F.event t hT).vP i).b9.epsilon ≤
      F.aj5.cBN zeta)
    (hball : Q.map '' F.n5.metric.ball 0 A =
      ((F.event t hT).ah7 i).metric.ball ((F.event t hT).ah7 i).tip
        (((F.event t hT).vP i).b9.scale * A))
    (f : Qz (𝓡 3) (𝓡 3) E (F.slice t).carrier ∞)
    (bq6 : f.source = F.n5.metric.ball 0 R)
    (aEP : ∀ x, f x = (F.event t hT).atJ i (Q.map x)) :
    ∃ initial : asT F t hT i A,
      EqOn initial.chart f (F.n5.metric.ball 0 A) ∧
      initial.chart '' F.n5.metric.ball 0 A =
        (F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t) := by
  classical
  let B := F.n5.metric.ball 0 A
  have hsub : B ⊆ f.source := by
    rw [bq6]
    exact fun _ hx => hx.trans_le (ENNReal.ofReal_le_ofReal hAR)
  have hzero : (0 : E) ∈ B := by
    change (0 : E) ∈ F.n5.metric.ball 0 A
    rw [M36.bf2 F.n5 hA]
    exact Metric.mem_ball_self ((M36.bPU F.n5 A).mpr hA)
  let chart : E → (F.slice t).carrier := fun x => if x ∈ B then f x else f 0
  have lC (x : E) (hx : x ∈ B) : chart x = f x := if_pos hx
  have hrange : range chart = f '' B := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hx : x ∈ B
      · exact ⟨x, hx, (lC x hx).symm⟩
      · exact ⟨0, hzero, (if_neg hx).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, lC x hx⟩
  have htarget : range chart ⊆ f.target := by
    rw [hrange]
    rintro _ ⟨x, hx, rfl⟩
    exact f.map_source (hsub hx)
  have wF3 : A < zeta⁻¹ := hAR.trans_lt jNT
  have himage : f '' B =
      (F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t) := by
    have hcompact := Q.isCompact_closure_image_ball hA wF3
    rw [hball] at hcompact
    calc
      _ = (fun x => (F.event t hT).atJ i (Q.map x)) '' B :=
        image_congr (fun x _ => aEP x)
      _ = (F.event t hT).atJ i '' (Q.map '' B) := (image_image _ _ _).symm
      _ = (F.event t hT).atJ i ''
          ((F.event t hT).ah7 i).metric.ball ((F.event t hT).ah7 i).tip
            (((F.event t hT).vP i).b9.scale * A) := congrArg _ hball
      _ = (F.metric t).ball ((F.event t hT).caps i).tip
          (((F.event t hT).vP i).b9.scale * A) :=
        poM F t hT i (mul_pos Q.iO hA) hcompact
      _ = _ := by rw [(F.event t hT).chg i, mul_comm]
  refine ⟨{
    A_pos := hA
    chart := chart
    inverse := f.symm
    a4n := (f.contMDiffOn.mono hsub).congr lC
    yF := f.symm.contMDiffOn.mono htarget
    tA := ?_
    z7 := ?_
    dEb := ?_
    fk7 := ?_ }, lC, ?_⟩
  · intro x hx
    rw [lC x hx]
    exact f.left_inv (hsub hx)
  · intro y hy
    rw [hrange] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact (congrArg chart (f.left_inv (hsub hx))).trans (lC x hx)
  · rw [lC 0 hzero, aEP, Q.cuI, (F.event t hT).cSN i]
  · refine ⟨zeta, Q.aIP, Q, ace, ?_, ?_⟩
    · intro x hx
      exact hx.trans_le (ENNReal.ofReal_le_ofReal (by linarith : A ≤ zeta⁻¹ + 1))
    · intro x hx
      exact (lC x hx).trans (aEP x)
  · exact (image_congr lC).trans himage
theorem wFY
    (F : kW.{u}) (O : adG F)
    (t : ℝ) (hT : t ∈ F.lG) [Nonempty (F.slice t).carrier]
    (i : Fin (F.event t hT).w6) {A R eta theta c zeta : ℝ}
    (hA : 0 < A) (hAR : A ≤ R) (jNT : R < zeta⁻¹) (lX : theta < 1)
    (hc : 0 < c) (hcB : c ≤ bXI t O.H (F.parameters.h t) theta)
    (outer : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) (Ico 0 c)
      ((F.metric t).ball ((F.event t hT).caps i).tip (F.parameters.h t * R)))
    (z5 : ∀ hs x,
      x ∈ (F.metric t).ball ((F.event t hT).caps i).tip (F.parameters.h t * R) →
        HEq (outer.forward 0 hs x) x)
    (Q : azy F.n5
      ((F.event t hT).ah7 i).output ((F.event t hT).ah7 i).metric
      ((F.event t hT).ah7 i).tip (((F.event t hT).vP i).b9.scale) zeta)
    (ace : ((F.event t hT).vP i).b9.epsilon ≤
      F.aj5.cBN zeta)
    (ahJ : ∀ r : ℝ, 0 < r → r ≤ zeta⁻¹ →
      Q.map '' F.n5.metric.ball 0 r =
        ((F.event t hT).ah7 i).metric.ball ((F.event t hT).ah7 i).tip
          (((F.event t hT).vP i).b9.scale * r))
    (f : Qz (𝓡 3) (𝓡 3) E (F.slice t).carrier ∞)
    (bq6 : f.source = F.n5.metric.ball 0 R)
    (aEP : ∀ x, f x = (F.event t hT).atJ i (Q.map x))
    (bcr : O.anT.base.lifetime = 1)
    (qO : ∃ bound : ℝ, bound < eta ^ 2 ∧
      ∀ s (hs : s ∈ Ico (0 : ℝ) c), ∀ x ∈ F.n5.metric.ball 0 A,
        aYV (O.anT.metric s) (O.anT.connection s)
          (fun y v => outer.abL s hs (f y)
            (mfderiv (𝓡 3) (𝓡 3) f y (v 0))
            (mfderiv (𝓡 3) (𝓡 3) f y (v 1))) ⌊eta⁻¹⌋₊ x ≤ bound)
    (hstop : c = bXI t O.H (F.parameters.h t) theta ∨
      t + c / ((F.parameters.h t)⁻¹ ^ 2) ∈ F.lG ∧
      dcM F outer (t + c / ((F.parameters.h t)⁻¹ ^ 2))) :
    bJn F O t hT i A eta theta := by
  have hh := F.parameters.h_pos t (F.ao7 (F.aiI hT))
  have cQ : (F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t) ⊆
      (F.metric t).ball ((F.event t hT).caps i).tip (F.parameters.h t * R) := by
    intro x hx
    apply hx.trans_le (ENNReal.ofReal_le_ofReal _)
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hAR hh.le
  let small := gEO outer cQ
  have poN : ∀ hs x,
      x ∈ (F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t) →
        HEq (small.forward 0 hs x) x := fun hs x hx => z5 hs x (cQ hx)
  obtain ⟨initial, lC, himage⟩ := wF2
    F t hT i hA hAR jNT Q ace (ahJ A hA (hAR.trans jNT.le)) f bq6 aEP
  have hopen : IsOpen (F.n5.metric.ball 0 A) := by
    rw [M36.bf2 F.n5 hA]
    exact Metric.isOpen_ball
  obtain ⟨bound, hbound, nQ⟩ := qO
  have mK : atT F O.anT A eta small initial.chart := by
    refine ⟨bound, hbound, bcr, ?_, himage, ?_⟩
    · intro s hs
      rw [bcr]
      exact wEU hh lX ⟨hs.1, hs.2.trans_le hcB⟩
    · intro s hs x hx
      have heq : initial.chart =ᶠ[𝓝 x] f := eventually_of_mem (hopen.mem_nhds hx) lC
      have aaL : ∀ᶠ y in 𝓝 x,
          (fun (v : Fin 2 → Qc (𝓡 3) y) =>
          small.abL s hs (initial.chart y)
          (mfderiv (𝓡 3) (𝓡 3) initial.chart y (v 0))
          (mfderiv (𝓡 3) (𝓡 3) initial.chart y (v 1))) =
          (fun (v : Fin 2 → Qc (𝓡 3) y) => outer.abL s hs (f y)
            (mfderiv (𝓡 3) (𝓡 3) f y (v 0))
            (mfderiv (𝓡 3) (𝓡 3) f y (v 1))) := by
        filter_upwards [heq.eventuallyEq_nhds] with y hy
        funext v
        rw [hy.mfderiv_eq, hy.self_of_nhds]
        rfl
      rw [wF1 _ _ aaL]
      exact nQ s hs x hx
  by_cases bK1 : c = bXI t O.H (F.parameters.h t) theta
  · subst c
    exact Or.inl ⟨small, initial, mK, poN⟩
  · have jNU : c < bXI t O.H (F.parameters.h t) theta :=
      lt_of_le_of_ne hcB bK1
    obtain ⟨bMx, hremove⟩ := hstop.resolve_left bK1
    let aKV := t + c / ((F.parameters.h t)⁻¹ ^ 2)
    have fhI : t < aKV := lt_add_of_pos_right t (div_pos hc outer.iO)
    have aeP : aKV < fk8 t O.H (F.parameters.h t) theta :=
      (poh hh ⟨hc.le, jNU⟩).2
    have a1V : (aKV - t) / (F.parameters.h t) ^ 2 = c := by
      dsimp only [aKV]
      rw [dTP]
      field_simp [hh.ne']
      ring
    refine Or.inr ⟨aKV, fhI, bMx, aeP, ?_⟩
    rw [a1V]
    exact ⟨small, initial, mK, poN, poK hremove cQ⟩
end PoincareMT.rH
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.rH
local notation "E" => cZ
theorem jNK
    (F : kW.{u}) (t : ℝ) (hT : t ∈ F.lG)
    [Nonempty (F.slice t).carrier] (i : Fin (F.event t hT).w6)
    {R eta : ℝ} (hR : 0 < R) (b2b : R < eta⁻¹)
    (Q : azy F.n5
      ((F.event t hT).ah7 i).output ((F.event t hT).ah7 i).metric
      ((F.event t hT).ah7 i).tip (((F.event t hT).vP i).b9.scale) eta)
    (hball : Q.map '' F.n5.metric.ball 0 R =
      ((F.event t hT).ah7 i).metric.ball ((F.event t hT).ah7 i).tip
        (((F.event t hT).vP i).b9.scale * R)) :
    ∃ e : Qz (𝓡 3) (𝓡 3) E (F.slice t).carrier ∞,
      e.source = F.n5.metric.ball 0 R ∧
      (∀ x, e x = (F.event t hT).atJ i (Q.map x)) ∧
      e.target = (F.metric t).ball ((F.event t hT).caps i).tip (F.parameters.h t * R) ∧
      IsPreconnected e.target := by
  let f : E → (F.slice t).carrier := fun x => (F.event t hT).atJ i (Q.map x)
  let B := F.n5.metric.ball 0 R
  have hB : IsOpen B := by
    dsimp only [B]
    rw [M36.bf2 F.n5 hR]
    exact Metric.isOpen_ball
  have hsub : B ⊆ Q.toPartialDiffeomorph.source := by
    intro x hx
    exact hx.trans_le (ENNReal.ofReal_le_ofReal b2b.le)
  have hf : Qe (𝓡 3) (𝓡 3) ∞ f B :=
    ((F.event t hT).bJh i).comp_contMDiffOn (Q.agA.mono hsub)
  have hinj : InjOn f B := by
    intro x hx y hy heq
    exact Q.tA.injOn (hsub hx) (hsub hy)
      ((F.event t hT).cJq i heq)
  have hD (x : E) (hx : x ∈ B) : Function.Bijective (mfderiv (𝓡 3) (𝓡 3) f x) := by
    have hQ := Poincare.lLM
      Q.toPartialDiffeomorph.open_source Q.agA Q.yF Q.tA (hsub hx)
    have hL := ((F.event t hT).ah7 i).metric.aXJ
      (F.metric t) (Q.map x) ((F.event t hT).chj i (Q.map x))
    have fPd := Q.toPartialDiffeomorph.mdifferentiableAt (by simp) (hsub hx)
    have lMx := ((F.event t hT).bJh i).mdifferentiable (by simp) (Q.map x)
    change Function.Bijective (mfderiv (𝓡 3) (𝓡 3)
      ((F.event t hT).atJ i ∘ Q.map) x)
    rw [mfderiv_comp x lMx fPd]
    exact hL.comp hQ
  let e := Poincare.eTJ f B hB hf hinj hD
  have hcompact := Q.isCompact_closure_image_ball hR b2b
  rw [hball] at hcompact
  have himage : f '' B =
      (F.metric t).ball ((F.event t hT).caps i).tip (F.parameters.h t * R) := by
    calc
      _ = (F.event t hT).atJ i '' (Q.map '' B) :=
        (image_image ((F.event t hT).atJ i) Q.map B).symm
      _ = (F.event t hT).atJ i ''
          ((F.event t hT).ah7 i).metric.ball ((F.event t hT).ah7 i).tip
            (((F.event t hT).vP i).b9.scale * R) := congrArg _ hball
      _ = (F.metric t).ball ((F.event t hT).caps i).tip
          (((F.event t hT).vP i).b9.scale * R) :=
        poM F t hT i (mul_pos Q.iO hR) hcompact
      _ = _ := congrArg (fun h => (F.metric t).ball ((F.event t hT).caps i).tip (h * R))
        ((F.event t hT).chg i)
  have hconnected : IsPreconnected B := by
    dsimp only [B]
    rw [M36.bf2 F.n5 hR]
    exact (convex_ball (0 : E) _).isPreconnected
  exact ⟨e, rfl, fun _ => rfl, himage, hconnected.image f hf.continuousOn⟩
theorem gEY
    (F : kW.{u}) (t : ℝ) (hT : t ∈ F.lG)
    [Nonempty (F.slice t).carrier] (i : Fin (F.event t hT).w6)
    {eta : ℝ}
    (Q : azy F.n5
      ((F.event t hT).ah7 i).output ((F.event t hT).ah7 i).metric
      ((F.event t hT).ah7 i).tip (((F.event t hT).vP i).b9.scale) eta)
    (g : RiemannianMetric 3 (F.slice t).carrier)
    (hg : ∀ y v w, g.inner y v w = (F.parameters.h t)⁻¹ ^ 2 * (F.metric t).inner y v w)
    {f : E → (F.slice t).carrier} {U : Set E} (hU : IsOpen U)
    (hsub : U ⊆ F.n5.metric.ball 0 eta⁻¹)
    (hf : ∀ x ∈ U, f x = (F.event t hT).atJ i (Q.map x)) :
    EqOn (g.c7 f) Q.a0U U := by
  intro x hx
  have hfg : f =ᶠ[𝓝 x] (F.event t hT).atJ i ∘ Q.map :=
    eventually_of_mem (hU.mem_nhds hx) hf
  have fPd := Q.toPartialDiffeomorph.mdifferentiableAt (by simp) (hsub hx)
  have lMx := ((F.event t hT).bJh i).mdifferentiable (by simp) (Q.map x)
  have hderiv := mfderiv_comp x lMx fPd
  ext v w
  change g.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v)
    (mfderiv (𝓡 3) (𝓡 3) f x w) = _
  rw [hg, hfg.mfderiv_eq, hderiv]
  change (F.parameters.h t)⁻¹ ^ 2 *
    (F.metric t).inner (f x)
      (mfderiv (𝓡 3) (𝓡 3) ((F.event t hT).atJ i) (Q.map x)
        (mfderiv (𝓡 3) (𝓡 3) Q.map x v))
      (mfderiv (𝓡 3) (𝓡 3) ((F.event t hT).atJ i) (Q.map x)
        (mfderiv (𝓡 3) (𝓡 3) Q.map x w)) = _
  rw [hf x hx, (F.event t hT).chj]
  rw [Q.lMu]
  exact congrArg (fun h : ℝ => h⁻¹ ^ 2 *
    ((F.event t hT).ah7 i).metric.inner (Q.map x)
      (mfderiv (𝓡 3) (𝓡 3) Q.map x v) (mfderiv (𝓡 3) (𝓡 3) Q.map x w))
    ((F.event t hT).chg i).symm
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
open Set TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal ContinuousMap
universe u
namespace PoincareMT.rH
open aaI
local notation "E" => cZ
noncomputable local instance ae92 : Qd
    (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance ae93 : Qj ℝ
    (aaT 3) := ContinuousLinearMap.toNormedSpace
noncomputable local instance ae94 : Qd
    (afh 3) := Prod.normedAddCommGroup
noncomputable local instance ae95 : Qj ℝ
    (afh 3) := Prod.normedSpace
noncomputable def wIE
    (g0 : k5) (R K H Z : ℝ) : ℝ :=
  2 * Real.sqrt (Real.exp (6 * K * H) * Z) * M36.auy g0 R
theorem gE1
    (g0 : k5) {R K H Z : ℝ} (hR : 0 < R) (hZ : 0 < Z) :
    0 < wIE g0 R K H Z := by
  have jD := (M36.bPU g0 R).mpr hR
  have yT := Real.sqrt_pos.mpr (mul_pos (Real.exp_pos (6 * K * H)) hZ)
  exact mul_pos (mul_pos (by norm_num) yT) jD
noncomputable def iqy
    (g0 : k5) {R K H Z k : ℝ}
    (hR : 0 < R) (hK : 0 < K) (hZ : 0 < Z) (hk : 0 < k) : ℝ :=
  flv.{u} (mul_pos (by norm_num : (0 : ℝ) < 9) hK)
    (gE1 g0 (K := K) (H := H) hR hZ) hk
theorem lK8
    (g0 : k5) {R K H Z k : ℝ}
    (hR : 0 < R) (hK : 0 < K) (hZ : 0 < Z) (hk : 0 < k) :
    0 < iqy.{u} g0 (H := H) hR hK hZ hk :=
  pqa.{u} (mul_pos (by norm_num : (0 : ℝ) < 9) hK)
    (gE1 g0 (K := K) (H := H) hR hZ) hk
theorem lLb
    (P : aqZ.{u})
    {g0 : k5} {R K H Z k : ℝ}
    (hR : 0 < R) (hK : 0 < K) (hZ : 0 < Z) (hk : 0 < k)
    {F : kW.{u}} (ab5 : ai7 F)
    (O : adG F)
    {constants : agd} (setup : a76 constants)
    {start nO aKn : ℝ}
    (aSb : cbR setup F O start nO aKn)
    (hdelta : aKn ≤ iqy.{u} g0 (H := H) hR hK hZ hk)
    {origin h c B : ℝ} {U : Set (F.slice origin).carrier} (hh : 0 < h)
    (e : rJ F (F.slice origin) origin (h⁻¹ ^ 2) (Ico 0 c) U)
    (hc : 0 < c) (hcB : c < B) (hcH : c ≤ H)
    (lB : ∀ s ∈ Ico 0 B,
      origin + s / (h⁻¹ ^ 2) ∈ abg O ∩ Ici start)
    (z5 : ∀ hs x, x ∈ U → HEq (e.forward 0 hs x) x)
    (hstop : ∀ d : ℝ, c < d → d ≤ B →
      ¬ ∃ e' : rJ F (F.slice origin) origin (h⁻¹ ^ 2) (Ico 0 d) U,
        ∀ hs x, x ∈ U → HEq (e'.forward 0 hs x) x)
    (f : Qz (𝓡 3) (𝓡 3) E (F.slice origin).carrier ∞)
    (hsource : f.source = g0.metric.ball 0 R) (htarget : f.target = U)
    (G : a6X e f)
    (p : (⟨f.target, f.open_target⟩ : Opens (F.slice origin).carrier))
    (kq : ∀ s ∈ Ico (0 : ℝ) c, ∀ y, (G.flow.connection s).iQ y ≤ K)
    (ahL : ∀ x ∈ f.source,
      ‖(G.flow.metric 0).c7 (atK f p) x‖ ≤ Z)
    {length : ℝ} {center : E} (N : ah5 length center)
    (hball : ∀ z : aZ,
      ah5.azv N z ∈ g0.metric.ball 0 R)
    (J : aZ → afh 3) {d s0 : ℝ} (hs0 : s0 < c)
    (aby : ∀ z J', ‖J' - J z‖ ≤ d →
      (z, J') ∈ dpQ (ah5.azv N) k)
    (iJ : ∀ s ∈ Ico (0 : ℝ) c, s0 ≤ s → ∀ z : aZ,
      ‖aax ((G.flow.metric s).c7 (atK f p))
        (ah5.azv N z) - J z‖ ≤ d) :
    origin + c / (h⁻¹ ^ 2) ∈ F.lG ∧
      dcM F e (origin + c / (h⁻¹ ^ 2)) := by
  classical
  have hU : IsOpen U := htarget ▸ f.open_target
  have htime : ∀ s ∈ Ico 0 B, origin + s / (h⁻¹ ^ 2) ∈ F.vO :=
    fun s hs => O.adn (lB s hs).1
  have hT := wEZ e hU hc hcB htime z5 hstop
  refine ⟨hT, ?_⟩
  by_cases hn : Nonempty (F.slice (origin + c / (h⁻¹ ^ 2))).carrier
  · let := hn
    have hconnected : IsPreconnected U := by
      have hpre : IsPreconnected f.source :=
        hsource.symm ▸ g0.metric.isPreconnected_ball 0 R
      have himage := hpre.image f f.contMDiffOn.continuousOn
      rw [f.toPartialEquiv.image_source_eq_target, htarget] at himage
      exact himage
    have wIF (s : ℝ) (hs : s ∈ Ico (0 : ℝ) c) (y) :
        (G.flow.connection s).aF y ≤ 9 * K := by
      calc
        _ ≤ |(G.flow.connection s).aF y| := le_abs_self _
        _ ≤ 9 * (G.flow.connection s).iQ y := by
          have hb := iqZ (G.flow.connection s) y
          norm_num at hb
          exact hb
        _ ≤ 9 * K := mul_le_mul_of_nonneg_left (kq s hs y) (by norm_num)
    have hscalar (s : ℝ) (hs : s ∈ Ico (0 : ℝ) c) (x) (hx : x ∈ U) :
        (F.connection (origin + s / (h⁻¹ ^ 2))).aF (e.forward s hs x) ≤
          (9 * K) / h ^ 2 :=
      G.wIG hU htarget hs (wIF s hs) hx
    have w8 : ∀ x ∈ U, ∃ L : ℝ, ∀ s (hs : s ∈ Ico (0 : ℝ) c),
        (F.connection (origin + s / (h⁻¹ ^ 2))).aF (e.forward s hs x) ≤ L :=
      fun x hx => ⟨(9 * K) / h ^ 2, fun s hs => hscalar s hs x hx⟩
    obtain ⟨r, hr, hr'⟩ := gEF e.iO hc
      (F.event (origin + c / (h⁻¹ ^ 2)) hT).ag9
    have b6K := wE0 P ab5 e hU hc hcB
      htime z5 hstop hT
    apply wIH P
      (mul_pos (by norm_num : (0 : ℝ) < 9) hK)
      (gE1 g0 (K := K) (H := H) hR hZ) hk
      ab5 O setup aSb hdelta e hU hconnected hT (lB c ⟨hc.le, hcB⟩)
      r hr hr' z5 b6K g0 hR hh
      (ah5.iqX N g0 R hball)
      (flu P ab5 e hU hT r hr hr' f hsource htarget w8)
      (pp7 P ab5 e hU hT r hr hr'
        f hsource htarget w8) hscalar
    · exact pp3 P ab5 e hU hT r hr hr'
        f hR hsource htarget w8 G p hK.le hcH hZ hh rfl kq ahL
    · exact pp8 P ab5 e hU hT r hr hr'
        f hsource htarget w8 N hball
    · exact pp9 P ab5 e hU hT r hr hr'
        f hsource htarget w8 N hball
    · intro z u v
      simpa only [div_eq_mul_inv, inv_pow] using
        pp4 P ab5 e hU hT r hr hr'
          f hR hsource htarget w8 G p N hball J hs0 aby iJ z u v
  · exact Or.inl ⟨fun x => hn ⟨x⟩⟩
end PoincareMT.rH
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal NNReal Topology
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qg (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  [Qw M] {g : RiemannianMetric n M}
theorem n7G (D : aO g)
    (hcomplete : mC g) (O : M) {f : M → ℝ}
    (hf : Qp (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (akM : ∀ x, |f x - (g.edist O x).toReal| ≤ 1)
    (oR : ∀ x, g.cV x (D.gradient f x) ≤ 2) :
    ∃ u : ℕ → M → ℝ,
      (∀ j, Qp (𝓡 n) 𝓘(ℝ, ℝ) ∞ (u j)) ∧
      (∀ j, Jc (u j)) ∧
      (∀ j x, |u j x| ≤ |f x|) ∧
      (∀ j x, g.cV x (D.gradient (u j) x) ≤ 2 + 6 * bOC) ∧
      (∀ x, ∀ᶠ j in atTop, u j =ᶠ[𝓝 x] f) := by
  classical
  have j8 (j : ℕ) := D.n7A hcomplete O hf akM oR
    (R := (j : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) j])
  choose η hη hcompact a1o bbM dN1 hx9 using j8
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  refine ⟨fun j x ↦ η j x * f x, fun j ↦ (hη j).mul hf,
    fun j ↦ (hcompact j).mul_right, ?_, ?_, ?_⟩
  · intro j x
    rw [abs_mul, abs_of_nonneg (a1o j x).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (a1o j x).2
  · intro j x
    rw [D.biq ((hη j x).mdifferentiableAt (by simp))
      ((hf x).mdifferentiableAt (by simp))]
    change ‖η j x • D.gradient f x + f x • D.gradient (η j) x‖ ≤ _
    have fO : ‖η j x • D.gradient f x‖ ≤ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (a1o j x).1]
      exact (mul_le_mul (a1o j x).2 (oR x) (Real.sqrt_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    have kJ : ‖f x • D.gradient (η j) x‖ ≤ 6 * bOC := by
      by_cases hx : x ∈ tsupport (η j)
      · have hfx : |f x| ≤ 6 * ((j : ℝ) + 1) := by
          have habs := abs_add_le (f x - (g.edist O x).toReal) (g.edist O x).toReal
          rw [sub_add_cancel, abs_of_nonneg ENNReal.toReal_nonneg] at habs
          have hs := dN1 j hx
          change (g.edist O x).toReal ≤ 5 * ((j : ℝ) + 1) at hs
          have ha := akM x
          linarith [show (0 : ℝ) ≤ j from Nat.cast_nonneg j]
        rw [norm_smul, Real.norm_eq_abs]
        calc
          _ ≤ (6 * ((j : ℝ) + 1)) * (bOC / ((j : ℝ) + 1)) :=
            mul_le_mul hfx (hx9 j x) (Real.sqrt_nonneg _) (by positivity)
          _ = 6 * bOC := by field_simp
      · rw [D.bVB hx, smul_zero, norm_zero]
        exact mul_nonneg (by norm_num) gpV.le
    exact (norm_add_le _ _).trans (add_le_add fO kJ)
  · intro x
    obtain ⟨N, hN⟩ := exists_nat_gt ((g.edist O x).toReal + 1)
    filter_upwards [eventually_ge_atTop N] with j hj
    have hU : {y | (g.edist O y).toReal < (g.edist O x).toReal + 1} ∈ 𝓝 x :=
      (g.aSv O).continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (by linarith))
    filter_upwards [hU] with y hy
    rw [bbM j y (by
      have hj' : (N : ℝ) ≤ j := by exact_mod_cast hj
      linarith), one_mul]
end PoincareMT.aO
namespace PoincareMT.RiemannianMetric.bke
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qq M] [Qx M]
  [Qg (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem thW
    (H : bke g) {f : M → ℝ} (hf : Qy f)
    {L : ℝ} (zO : ∀ x y, |f y - f x| ≤ L * (g.edist x y).toReal)
    {u : ℕ → M → ℝ} (hu : ∀ j, Qy (u j))
    (hbound : ∀ j x, |u j x| ≤ |f x|)
    (hlim : ∀ x, Tendsto (fun j ↦ u j x) atTop (𝓝 (f x)))
    (x : M) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun j ↦ ∫ y, |u j y - f y| * H.kernel x y t ∂g.e6)
      atTop (𝓝 0) := by
  have hk := H.fGv x ht
  have hi := H.fGw hf zO x ht
  have arJ : Integrable (fun y ↦ 2 * |f y * H.kernel x y t|) g.e6 :=
    hi.norm.const_mul 2
  have h := tendsto_integral_of_dominated_convergence (f := fun _ ↦ (0 : ℝ))
    (fun y ↦ 2 * |f y * H.kernel x y t|)
    (fun j ↦ ((hu j).sub hf).abs.aestronglyMeasurable.mul hk.aestronglyMeasurable)
    arJ ?_ ?_
  · simpa using h
  · intro j
    filter_upwards [] with y
    change ‖|u j y - f y| * H.kernel x y t‖ ≤ 2 * |f y * H.kernel x y t|
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_mul, abs_of_pos (H.positive x y t ht)]
    have he : |u j y - f y| ≤ 2 * |f y| := by
      calc
        _ ≤ |u j y| + |f y| := abs_sub _ _
        _ ≤ 2 * |f y| := by linarith [hbound j y]
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_right he (H.positive x y t ht).le
  · filter_upwards [] with y
    simpa using ((hlim y).sub_const (f y)).abs.mul_const (H.kernel x y t)
end PoincareMT.RiemannianMetric.bke
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.RiemannianMetric
open aO
variable {m : ℕ} {M : Type u} [Qb M] [T3Space M]
  [Qq M] [Qx M]
  [Qg (Qa ℝ (Fin (m + 1))) M]
  [Qi (𝓡 (m + 1)) ∞ M] [Qw M]
  {g : RiemannianMetric (m + 1) M}
def eJ9
    (D : aO g) (hm : 0 < m) (hc : mC g)
    {K : ℝ} (hK : 0 ≤ K)
    (m5 : ∀ x (v : Qc (𝓡 (m + 1)) x),
      -(m : ℝ) * K * g.inner x v v ≤ D.e4 x v v)
    {Ω : ℕ → Set M} (S : ∀ j, Poincare.Manifold.auB (m + 1) (Ω j))
    (amW : Monotone Ω) (hcover : (⋃ j, Ω j) = univ) :
    bke g := by
  let F := fun j => Dirichlet.aC1 D (S j)
  have hy5 : ∀ j, Dirichlet.ckS D (Ω j) (F j) :=
    fun j => Dirichlet.crM D (S j)
  have hmono := fun (t : ℝ) (ht : 0 < t) x y =>
    D.dlb S amW ht x y
  have hk : 0 ≤ (m : ℝ) * K := mul_nonneg (Nat.cast_nonneg _) hK
  have cPw : ∀ x (v : Qc (𝓡 (m + 1)) x),
      -((m : ℝ) * K) * g.inner x v v ≤ D.e4 x v v := by
    simpa only [neg_mul] using m5
  have hbdd (t : ℝ) (ht : 0 < t) (x y : M) :
      BddAbove (range (fun j => F j t x y)) :=
    D.eKa (Nat.succ_pos _) hc hk cPw
      S amW hcover ht x y
  have hsmooth := Dirichlet.fbQ
    D hc hk cPw S amW hcover
  have alz := Dirichlet.n7L
    D hc hk cPw S amW hcover
  let C := Classical.choose (hy6 m K hm hK)
  have hC := (Classical.choose_spec
    (hy6 m K hm hK)).1
  have b0k := (Classical.choose_spec
    (hy6 m K hm hK)).2
  have gpX := b0k M g hc D m5 Ω S amW hcover
  exact {
    connection := D
    kernel := fun x y t => aDy F t x y
    positive := fun x y t ht => b40.positive
      hy5 hbdd amW hcover ht x y
    smooth := fun x y t ht => by
      have hmap : Qp (𝓡 (m + 1))
          ((𝓘(ℝ, ℝ).prod (𝓡 (m + 1))).prod (𝓡 (m + 1))) ∞
          (fun z : M => ((t, z), y)) :=
        (contMDiff_const.prodMk contMDiff_id).prodMk contMDiff_const
      exact (contMDiffOn_univ.mp (hsmooth.comp hmap.contMDiffOn
        (s := univ) (fun z _ => ⟨⟨ht, mem_univ z⟩, mem_univ y⟩))).contMDiffAt
    tik := fun x y t ht => (alz x y ht).differentiableAt
    jmw := fun x t ht => D.til
      hm hc hK m5 S amW hcover ht x
    initial := fun φ hφ hφc x => tim
      hy5 hcover hmono hbdd hφ hφc x
    aKK_equation := fun x y t ht => (alz x y ht).deriv
    kSk := fun x t ht =>
      D.tin
        hm hc hK m5 S amW hcover ht x
    n7l := ⟨C, hC, fun x t ht ht1 => (gpX.1 x t ht ht1).2⟩
    n7m := gpX.2 }
@[simp] theorem aeZv
    (D : aO g) (hm : 0 < m) (hc : mC g)
    {K : ℝ} (hK : 0 ≤ K)
    (m5 : ∀ x (v : Qc (𝓡 (m + 1)) x),
      -(m : ℝ) * K * g.inner x v v ≤ D.e4 x v v)
    {Ω : ℕ → Set M} (S : ∀ j, Poincare.Manifold.auB (m + 1) (Ω j))
    (amW : Monotone Ω) (hcover : (⋃ j, Ω j) = univ) :
    (eJ9 D hm hc hK m5 S amW hcover).connection = D := rfl
@[simp] theorem aeZw
    (D : aO g) (hm : 0 < m) (hc : mC g)
    {K : ℝ} (hK : 0 ≤ K)
    (m5 : ∀ x (v : Qc (𝓡 (m + 1)) x),
      -(m : ℝ) * K * g.inner x v v ≤ D.e4 x v v)
    {Ω : ℕ → Set M} (S : ∀ j, Poincare.Manifold.auB (m + 1) (Ω j))
    (amW : Monotone Ω) (hcover : (⋃ j, Ω j) = univ) (x y : M) (t : ℝ) :
    (eJ9 D hm hc hK m5 S amW hcover).kernel x y t =
      aDy (fun j => Dirichlet.aC1 D (S j))
        t x y := rfl
theorem tio
    (m : ℕ) (K : ℝ) (hm : 0 < m) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : Type u) [TopologicalSpace M] [T3Space M]
        [MeasurableSpace M] [BorelSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M]
        [IsManifold (𝓡 (m + 1)) ∞ M] [PreconnectedSpace M]
        (g : RiemannianMetric (m + 1) M) (hc : mC g)
        (D : aO g)
        (m5 : ∀ x (v : TangentSpace (𝓡 (m + 1)) x),
          -(m : ℝ) * K * g.inner x v v ≤ D.e4 x v v)
        (Ω : ℕ → Set M) (S : ∀ j, Poincare.Manifold.auB (m + 1) (Ω j))
        (amW : Monotone Ω) (hcover : (⋃ j, Ω j) = univ)
        (f : M → ℝ), ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ f →
        (∀ x, g.cV x (D.gradient f x) ≤ 2) →
        let H := eJ9 D hm hc hK m5 S amW hcover
        (∀ t, 0 < t → ∀ x,
          Integrable (fun y => f y * H.kernel x y t) g.e6) ∧
        TendstoUniformly (fun t x => ∫ y, f y * H.kernel x y t ∂g.e6)
          f (𝓝[>] 0) ∧
        (∀ t ∈ Ioc 0 1, ∀ x,
          |(∫ y, f y * H.kernel x y t ∂g.e6) - f x| ≤ C) := by
  obtain ⟨C, hC, b0k⟩ :=
    hy6 m K hm hK
  refine ⟨2 * C, by positivity, ?_⟩
  intro M _ _ _ _ _ _ _ g hc D m5 Ω S amW hcover f hf oR
  let H := eJ9 D hm hc hK m5 S amW hcover
  have zO : ∀ x y, |f y - f x| ≤ 2 * (g.edist x y).toReal := by
    intro x y
    rw [abs_sub_comm]
    exact g.dyE
      (hf.of_le (by simp)) (K := 2) (by norm_num)
      (fun z => (D.cq9 f z (by norm_num)).mp (oR z)) x y
  refine ⟨fun t ht x => H.fGw hf.continuous zO x ht,
    H.n7k hf.continuous (by norm_num) zO, ?_⟩
  intro t ht x
  exact H.tgX hf.continuous (by norm_num) zO
    (fun z s hs hs1 => (b0k M g hc D m5 Ω S amW hcover).1 z s hs hs1 |>.2)
    ht.1 ht.2
end PoincareMT.RiemannianMetric
end
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric.bke
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qq M] [Qx M]
  [Qg (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
  {E : Type*} [Qd E] [Qj ℝ E]
theorem tiq
    (H : bke g) {f : M → ℝ} (hf : Qy f)
    {L : ℝ} (zO : ∀ x y, |f y - f x| ≤ L * (g.edist x y).toReal)
    {U : Set E} (hU : IsOpen U) {k : E → M → ℝ}
    (hk : ∀ y, Qh ℝ ∞ (fun z ↦ k z y) U)
    (hmeas : ∀ m z, z ∈ U → AEStronglyMeasurable
      (fun y ↦ iteratedFDeriv ℝ m (fun w ↦ k w y) z) g.e6)
    (hbound : ∀ z ∈ U, ∀ m : ℕ, ∃ V ∈ 𝓝 z, ∃ C : ℝ, ∃ x : M, ∃ t : ℝ,
      0 < t ∧ ∀ y w, w ∈ V ∩ U →
        ‖iteratedFDeriv ℝ m (fun p ↦ k p y) w‖ ≤ C * H.kernel x y t) :
    Qh ℝ ∞ (fun z ↦ ∫ y, f y * k z y ∂g.e6) U ∧
      ∀ m z, z ∈ U →
        iteratedFDeriv ℝ m (fun w ↦ ∫ y, f y * k w y ∂g.e6) z =
          ∫ y, f y • iteratedFDeriv ℝ m (fun w ↦ k w y) z ∂g.e6 := by
  have hderiv (m : ℕ) (z : E) (hz : z ∈ U) (y : M) :
      iteratedFDeriv ℝ m (fun w ↦ f y * k w y) z =
        f y • iteratedFDeriv ℝ m (fun w ↦ k w y) z := by
    exact iteratedFDeriv_const_smul_apply (a := f y)
      (((hk y).contDiffAt (hU.mem_nhds hz)).of_le (by
        exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤)))
  have h := Poincare.Analysis.bkf.n7J
    (μ := g.e6) (f := fun z y ↦ f y * k z y) hU
    (ae_of_all _ (fun y ↦ (hk y).const_smul (f y))) ?_ ?_
  · refine ⟨h.1, fun m z hz ↦ (h.2 m z hz).trans ?_⟩
    apply integral_congr_ae
    exact ae_of_all _ (hderiv m z hz)
  · intro m z hz
    simp_rw [hderiv m z hz]
    exact hf.aestronglyMeasurable.smul (hmeas m z hz)
  · intro z hz m
    obtain ⟨V, hV, C, x, t, ht, hb⟩ := hbound z hz m
    refine ⟨V ∩ U, inter_mem hV (hU.mem_nhds hz),
      fun y ↦ C * |f y * H.kernel x y t|,
      (H.fGw hf zO x ht).norm.const_mul C, ?_⟩
    filter_upwards [] with y
    intro w hw
    rw [hderiv m w hw.2, norm_smul, Real.norm_eq_abs,
      abs_mul, abs_of_pos (H.positive x y t ht)]
    simpa only [mul_left_comm] using
      mul_le_mul_of_nonneg_left (hb y w hw) (abs_nonneg (f y))
end PoincareMT.RiemannianMetric.bke
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.RiemannianMetric.ceD
open aO Poincare.acI.Interior
variable {n : ℕ} [NeZero n] {M : Type*} [Qb M] [T3Space M]
  [Qq M] [Qx M]
  [Qg (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  [Qw M] {g : RiemannianMetric n M}
local notation "E" => EuclideanSpace ℝ (Fin n)
omit [NeZero n] [T3Space M] [Qq M] [Qx M] [Qw M] in
theorem tje
    {O : M} {r C A : ℝ} (F : ceD g O r C A) (hC : 0 < C)
    {x : E} (hx : x ∈ Metric.ball 0 (2 * r)) (v : E) :
    (1 / C) * ‖v‖ ^ 2 ≤ inner ℝ v (F.h.bCa x v) ∧
      inner ℝ v (F.h.bCa x v) ≤ C * ‖v‖ ^ 2 := by
  simpa only [one_div, inv_inv] using
    F.h.nZr x (inv_pos.mpr hC) hC
      (fun v => (F.aBS x hx v).1) (fun v => (F.aBS x hx v).2) v
omit [NeZero n] [T3Space M] [Qq M] [Qx M] [Qw M] in
theorem tjf
    {O : M} {r C A : ℝ} (F : ceD g O r C A)
    (hC : 0 < C) (hA : 0 ≤ A)
    {x y : E} (hx : x ∈ Metric.ball 0 (2 * r)) (hy : y ∈ Metric.ball 0 (2 * r)) :
    ‖F.h.bCa x - F.h.bCa y‖ ≤
      (A * Real.sqrt (2 * (2 * r)) / (C⁻¹) ^ 2) * ‖x - y‖ ^ (1 / 2 : ℝ) :=
  F.h.nZs (inv_pos.mpr hC) hA
    (fun z hz v => (F.aBS z hz v).1) F.hderiv hx hy
theorem tjg
    {O : M} {r C A : ℝ} (F : ceD g O r C A)
    (D : aO g) (hc : mC g) {k : ℝ} (hk : 0 ≤ k)
    (m5 : ∀ x (v : TangentSpace (𝓡 n) x),
      -k * g.inner x v v ≤ D.e4 x v v)
    {Ω : ℕ → Set M} (S : ∀ q, Poincare.Manifold.auB n (Ω q))
    (amW : Monotone Ω) (hcover : (⋃ q, Ω q) = univ)
    (y : M) {x : E} (hx : x ∈ Metric.ball 0 (2 * r)) {t : ℝ} (ht : 0 < t) :
    let f := fun p : E × ℝ => aDy
      (fun q => Dirichlet.aC1 D (S q)) p.2 (F.e p.1) y
    azY f (x, t) = Kernel.a0t (a8R (F.h.bCa x))
      (ajI (ajI f) (x, t)) := by
  intro f
  have hf : ContDiffOn ℝ ∞ f (Metric.ball 0 (2 * r) ×ˢ Ioi 0) :=
    F.kSB D hc hk m5 S amW hcover y
  have hU : IsOpen (Metric.ball (0 : E) (2 * r) ×ˢ Ioi (0 : ℝ)) :=
    Metric.isOpen_ball.prod isOpen_Ioi
  have hp : (x, t) ∈ Metric.ball 0 (2 * r) ×ˢ Ioi 0 := ⟨hx, ht⟩
  have hfd := (hf.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  have hdt : HasDerivAt (fun s => f (x, s)) (azY f (x, t)) t :=
    hfd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  obtain ⟨f', hf', _, heq⟩ := cYK
    (isCompact_singleton (x := (x, t))) hU (singleton_subset_iff.mpr hp) hf
  have heq' := heq (x, t) (by simp)
  have aze := jmF heq'
  rw [cY3 hf',
    tjm heq'] at aze
  have alz := F.tiT D hc hk m5 S amW hcover y hx ht
  have he := hdt.unique alz
  rw [jmC]
  simp only [F.h.nZt, smul_eq_mul]
  rw [aze]
  exact he
end PoincareMT.RiemannianMetric.ceD
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Topology
open scoped Topology Manifold ContDiff
noncomputable section
universe u
namespace PoincareMT.q6
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local instance aeXz : Qd (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance aeXA : Qj ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private theorem nTJ
    (g : RiemannianMetric n M) {d : ℕ} (e : M → Qa ℝ (Fin d))
    (he : Qp (𝓡 n) (𝓡 d) 1 e) (p : M)
    (L : Qa ℝ (Fin d) →L[ℝ] E)
    (f : aW → M) (hf : Qp (𝓡 2) (𝓡 n) 1 f) (z : aW)
    (hz : f z ∈ (extChartAt (𝓡 n) p).source)
    (yA : (fun q => L (e q)) =ᶠ[𝓝 (f z)] (extChartAt (𝓡 n) p)) (i j : Fin 2) :
    xZ g f z i j =
      g.c7 (extChartAt (𝓡 n) p).symm (L (e (f z)))
        (L (fderiv ℝ (e ∘ f) z (b i))) (L (fderiv ℝ (e ∘ f) z (b j))) := by
  let c := extChartAt (𝓡 n) p
  have hc : Qo (𝓡 n) (𝓡 n) c (f z) :=
    (contMDiffAt_extChartAt' (n := ∞)
      (by simpa only [extChartAt_source] using hz)).mdifferentiableAt (by simp)
  have hd := mfderiv_comp z hc (hf.mdifferentiable (by simp) z)
  rw [mfderiv_eq_fderiv] at hd
  have hcol (v : aW) : fderiv ℝ (c ∘ f) z v =
      mfderiv (𝓡 n) (𝓡 n) c (f z) (mfderiv (𝓡 2) (𝓡 n) f z v) :=
    congrArg (fun A => A v) hd
  have auN : DifferentiableAt ℝ (e ∘ f) z :=
    ((contMDiff_iff_contDiff.mp (he.comp hf)).differentiable_one z)
  have hfun : (fun y => L (e (f y))) =ᶠ[𝓝 z] c ∘ f :=
    yA.comp_tendsto hf.continuous.continuousAt
  have hdr : fderiv ℝ (c ∘ f) z = L.comp (fderiv ℝ (e ∘ f) z) :=
    hfun.fderiv_eq.symm.trans (L.hasFDerivAt.comp z auN.hasFDerivAt).fderiv
  have hpair := aRH.c7J g p hz
    (mfderiv (𝓡 2) (𝓡 n) f z (b i)) (mfderiv (𝓡 2) (𝓡 n) f z (b j))
  rw [← hcol (b i), ← hcol (b j), hdr] at hpair
  change g.c7 c.symm (c (f z))
    (L (fderiv ℝ (e ∘ f) z (b i))) (L (fderiv ℝ (e ∘ f) z (b j))) =
      xZ g f z i j at hpair
  rw [← yA.self_of_nhds] at hpair
  exact hpair.symm
theorem kLs
    (g : RiemannianMetric n M) {d : ℕ} (e : M → Qa ℝ (Fin d))
    (he : Qp (𝓡 n) (𝓡 d) 1 e) (hei : IsClosedEmbedding e)
    (yA : aKE (n := n) e)
    (f : ℕ → aW → M) (f0 : aW → M)
    (hf : ∀ j, Qp (𝓡 2) (𝓡 n) 1 (f j))
    (hf0 : Qp (𝓡 2) (𝓡 n) 1 f0) (z : aW)
    (hv : Tendsto (fun j => e (f j z)) atTop (𝓝 (e (f0 z))))
    (hd : Tendsto (fun j => fderiv ℝ (e ∘ f j) z) atTop (𝓝 (fderiv ℝ (e ∘ f0) z))) :
    Tendsto (fun j => abV g (f j) z) atTop (𝓝 (abV g f0 z)) ∧
      Tendsto (fun j => agl g (f j) z) atTop (𝓝 (agl g f0 z)) := by
  obtain ⟨p, hp, L, hL⟩ := yA (f0 z)
  let c := extChartAt (𝓡 n) p
  let G := g.c7 c.symm
  have hval : Tendsto (fun j => f j z) atTop (𝓝 (f0 z)) :=
    hei.isEmbedding.tendsto_nhds_iff.mpr hv
  have lC : ∀ᶠ j in atTop, f j z ∈ c.source :=
    hval ((isOpen_extChartAt_source p).mem_nhds hp)
  have htail : ∀ᶠ j in atTop, (fun q => L (e q)) =ᶠ[𝓝 (f j z)] c :=
    hval hL.eventually_nhds
  let J := Qa ℝ (Fin d) × (aW →L[ℝ] Qa ℝ (Fin d))
  let j0 : J := (e (f0 z), fderiv ℝ (e ∘ f0) z)
  have hL0 : L (e (f0 z)) = c (f0 z) := hL.self_of_nhds
  have hG : ContinuousAt G (L (e (f0 z))) := by
    rw [hL0]
    exact ((g.apf p).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds (c.map_source hp))).continuousAt
  have hLj : ContinuousAt (fun j : J => L j.1) j0 :=
    (L.continuous.comp (continuous_fst : Qy (fun j : J => j.1))).continuousAt
  have hGj : ContinuousAt (fun j : J => G (L j.1)) j0 :=
    hG.comp_of_eq hLj rfl
  have hVj (i : Fin 2) : ContinuousAt (fun j : J => L (j.2 (b i))) j0 :=
    L.continuous.continuousAt.comp (continuousAt_snd.clm_apply continuousAt_const)
  have acN (i j : Fin 2) :
      Tendsto (fun k => xZ g (f k) z i j) atTop (𝓝 (xZ g f0 z i j)) := by
    have hh := ((hGj.clm_apply (hVj i)).clm_apply (hVj j)).tendsto.comp (hv.prodMk_nhds hd)
    change Tendsto (fun k => G (L (e (f k z)))
      (L (fderiv ℝ (e ∘ f k) z (b i))) (L (fderiv ℝ (e ∘ f k) z (b j)))) atTop
      (𝓝 (G (L (e (f0 z)))
        (L (fderiv ℝ (e ∘ f0) z (b i))) (L (fderiv ℝ (e ∘ f0) z (b j))))) at hh
    rw [← nTJ g e he p L f0 hf0 z hp hL i j] at hh
    apply hh.congr'
    filter_upwards [lC, htail] with k hk hkr
    exact (nTJ g e he p L (f k) (hf k) z hk hkr i j).symm
  constructor
  · have hh := ((acN 0 0).mul (acN 1 1)).sub ((acN 0 1).mul (acN 1 0))
    simpa only [abV, Matrix.det_fin_two, Function.comp_def] using
      Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_const_nhds.max hh)
  · simpa only [agl, Matrix.trace_fin_two] using
      ((acN 0 0).add (acN 1 1)).const_mul (1 / 2 : ℝ)
theorem sK2
    (g : RiemannianMetric n M) {d : ℕ} (e : M → Qa ℝ (Fin d))
    (he : Qp (𝓡 n) (𝓡 d) 1 e) (hei : IsClosedEmbedding e)
    (yA : aKE (n := n) e)
    (f : ℕ → aW → M) (f0 : aW → M)
    (hf : ∀ j, Qp (𝓡 2) (𝓡 n) 1 (f j))
    (hf0 : Qp (𝓡 2) (𝓡 n) 1 f0)
    (hv : Ja (fun j => e ∘ f j) (e ∘ f0) atTop)
    (hd : Ja (fun j => fderiv ℝ (e ∘ f j)) (fderiv ℝ (e ∘ f0)) atTop)
    {B : ℝ} (hbound : ∀ j z, agl g (f j) z ≤ B)
    (center : aW) (R : ℝ) :
    Tendsto (fun j => ∫ z in Metric.ball center R, abV g (f j) z) atTop
        (𝓝 (∫ z in Metric.ball center R, abV g f0 z)) ∧
      Tendsto (fun j => ∫ z in Metric.ball center R, agl g (f j) z) atTop
        (𝓝 (∫ z in Metric.ball center R, agl g f0 z)) := by
  let mu := volume.restrict (Metric.ball center R)
  let : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
  have ht (z : aW) := kLs g e he hei yA f f0 hf hf0 z
    (hv.tendstoLocallyUniformlyOn.tendsto_at (mem_univ z))
    (hd.tendstoLocallyUniformlyOn.tendsto_at (mem_univ z))
  constructor
  · apply tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun j => (fDR g (hf j)).aestronglyMeasurable) (integrable_const _)
    · intro j
      filter_upwards [] with z
      rw [Real.norm_of_nonneg (ckn g (f j) z)]
      exact (fDD g (f j) z).trans (hbound j z)
    · exact Eventually.of_forall fun z => (ht z).1
  · apply tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun j => (gmx g (hf j)).aestronglyMeasurable) (integrable_const _)
    · intro j
      filter_upwards [] with z
      rw [Real.norm_of_nonneg (ckr g (f j) z)]
      exact hbound j z
    · exact Eventually.of_forall fun z => (ht z).2
theorem nTK
    (g : RiemannianMetric n M) {d : ℕ} (e : M → Qa ℝ (Fin d))
    (he : Qp (𝓡 n) (𝓡 d) 1 e) (hei : IsClosedEmbedding e)
    (yA : aKE (n := n) e)
    (f : ℕ → aW → M) (f0 : aW → M)
    (hf : ∀ j, Qp (𝓡 2) (𝓡 n) 1 (f j))
    (hf0 : Qp (𝓡 2) (𝓡 n) 1 f0)
    (hv : Ja (fun j => e ∘ f j) (e ∘ f0) atTop)
    (hd : Ja (fun j => fderiv ℝ (e ∘ f j)) (fderiv ℝ (e ∘ f0)) atTop)
    (hi : ∀ j, Integrable (agl g (f j))) {I : ℝ}
    (zQ : Tendsto (fun j => ∫ z, agl g (f j) z) atTop (𝓝 I)) :
    Integrable (agl g f0) ∧ (∫ z, agl g f0 z) ≤ I := by
  have hp (z : aW) := (kLs g e he hei yA f f0 hf hf0 z
    (hv.tendstoLocallyUniformlyOn.tendsto_at (mem_univ z))
    (hd.tendstoLocallyUniformlyOn.tendsto_at (mem_univ z))).2
  have hn (j : ℕ) : (∫⁻ z, ‖agl g (f j) z‖ₑ) =
      ENNReal.ofReal (∫ z, agl g (f j) z) := by
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hi j)]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun z => Real.norm_of_nonneg (ckr g (f j) z)
  have ht : Tendsto (fun j => ∫⁻ z, ‖agl g (f j) z‖ₑ) atTop
      (𝓝 (ENNReal.ofReal I)) := by
    simpa only [hn, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp zQ
  have hfat : (∫⁻ z, ‖agl g f0 z‖ₑ) ≤ ENNReal.ofReal I := by
    calc
      _ = ∫⁻ z, liminf (fun j => ‖agl g (f j) z‖ₑ) atTop :=
        lintegral_congr fun z => (hp z).enorm.liminf_eq.symm
      _ ≤ liminf (fun j => ∫⁻ z, ‖agl g (f j) z‖ₑ) atTop :=
        lintegral_liminf_le' (fun j => (hi j).aestronglyMeasurable.aemeasurable.enorm)
      _ = ENNReal.ofReal I := ht.liminf_eq
  have h0 : Integrable (agl g f0) :=
    ⟨(gmx g hf0).aestronglyMeasurable,
      hasFiniteIntegral_iff_enorm.mpr (hfat.trans_lt ENNReal.ofReal_lt_top)⟩
  have hI : 0 ≤ I := ge_of_tendsto zQ (Eventually.of_forall fun j =>
    integral_nonneg (ckr g (f j)))
  rw [← ofReal_integral_norm_eq_lintegral_enorm h0] at hfat
  have hnorm : (∫ z, ‖agl g f0 z‖) = ∫ z, agl g f0 z :=
    integral_congr_ae (Eventually.of_forall fun z =>
      Real.norm_of_nonneg (ckr g f0 z))
  rw [hnorm] at hfat
  exact ⟨h0, (ENNReal.ofReal_le_ofReal_iff hI).mp hfat⟩
end PoincareMT.q6
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
open Poincare.Analysis.Sobolev.Weak
noncomputable section
universe u
namespace PoincareMT.q6
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
theorem sKZ
    (g : RiemannianMetric n M) (p : M) (u : aW → E)
    (hu : Je ℝ 1 u) (center : aW) {R : ℝ} (hR : 0 < R)
    (hrange : MapsTo u (Metric.closedBall center R) (extChartAt (𝓡 n) p).target)
    (aRK : ∀ phi : aW → E, Je ℝ ∞ phi → Jc phi →
      tsupport phi ⊆ Metric.ball center R →
      IntegrableOn (a6l g p 1 u
        (fun i y => fderiv ℝ u y (b i)) phi) (Metric.ball center R) ∧
      (∫ z in Metric.ball center R, a6l g p 1 u
        (fun i y => fderiv ℝ u y (b i)) phi z) = 0) :
    aRJ g p 1 u (fun i y => fderiv ℝ u y (b i)) center R := by
  let mu := volume.restrict (Metric.ball center R)
  let : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
  have hm (f : aW → E) (hf : Qy f) : MemLp f 2 mu := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall center R).exists_bound_of_continuousOn hf.continuousOn
    apply MemLp.of_bound hf.aestronglyMeasurable C
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
    exact hC z (Metric.ball_subset_closedBall hz)
  have aPw (i : Fin 2) : Qy (fun y => fderiv ℝ u y (b i)) :=
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  refine ⟨hR, hrange, hu.continuous.continuousOn, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [mul_one, ENNReal.ofReal_ofNat] using hm u hu.continuous
  · intro i
    simpa only [mul_one, ENNReal.ofReal_ofNat] using hm _ (aPw i)
  · intro i a
    let L : E →L[ℝ] ℝ := EuclideanSpace.proj a
    have hc : Je ℝ 1 (fun y => u y a) := L.contDiff.comp hu
    have hd : (fun z => fderiv ℝ (fun y => u y a) z (EuclideanSpace.single i 1)) =
        fun z => (fderiv ℝ u z (b i)) a := by
      funext z
      change fderiv ℝ (L ∘ u) z (EuclideanSpace.single i 1) = L (fderiv ℝ u z (b i))
      rw [(L.hasFDerivAt.comp z (hu.differentiable_one z).hasFDerivAt).fderiv]
      simp only [ContinuousLinearMap.comp_apply, EuclideanSpace.basisFun_apply]
    have hw := aaK.of_contDiff (i := i) (Ω := Metric.ball center R)
      Metric.isOpen_ball hc
    rw [hd] at hw
    exact hw
  · intro phi hp hc hs
    exact (aRK phi hp hc hs).1
  · intro phi hp hc hs
    exact (aRK phi hp hc hs).2
end PoincareMT.q6
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Topology Manifold ContDiff
noncomputable section
universe u
namespace PoincareMT.q6
theorem sM4 {X Y : Type*} [Qb X]
    [PseudoMetricSpace Y] (F : ℕ → X → Y) (a : X) (N : ℕ)
    (hF : ∀ j, ContinuousAt (F j) a)
    (htail : EquicontinuousAt (fun j => F (j + N)) a) : EquicontinuousAt F a := by
  have hhead : EquicontinuousAt (fun j : Fin N => F j) a :=
    equicontinuousAt_finite.mpr fun j => hF j
  apply Metric.equicontinuousAt_iff_right.mpr
  intro epsilon hepsilon
  filter_upwards [Metric.equicontinuousAt_iff_right.mp hhead epsilon hepsilon,
    Metric.equicontinuousAt_iff_right.mp htail epsilon hepsilon] with x hx ht
  intro j
  by_cases hj : N ≤ j
  · simpa only [Nat.sub_add_cancel hj] using ht (j - N)
  · exact hx ⟨j, Nat.lt_of_not_ge hj⟩
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
set_option maxHeartbeats 2400000 in
theorem sM5
    {d : ℕ} (e : M → EuclideanSpace ℝ (Fin d))
    (he : ContMDiff (𝓡 n) (𝓡 d) ∞ e)
    (f : ℕ → aW → M) (hf : ∀ j, ContMDiff (𝓡 2) (𝓡 n) ∞ (f j))
    (p : M) (L : EuclideanSpace ℝ (Fin d) →L[ℝ] E)
    {K : Set E} (hK : IsCompact K) (hKt : K ⊆ (extChartAt (𝓡 n) p).target)
    (a : aW) {R C H : ℝ} (hR : 0 < R) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (lC : ∀ j z, z ∈ Metric.closedBall a R →
      f j z ∈ (extChartAt (𝓡 n) p).source ∧ (extChartAt (𝓡 n) p) (f j z) ∈ K ∧
      (fun q => L (e q)) =ᶠ[𝓝 (f j z)] extChartAt (𝓡 n) p)
    (oR : ∀ j z, ‖fderiv ℝ (e ∘ f j) z‖ ≤ C)
    (hmod : let u := fun j z => L (e (f j z))
      ∀ j z, z ∈ Metric.closedBall a R → ∀ i : Fin 2,
        ‖fderiv ℝ (u j) z (b i) - fderiv ℝ (u j) a (b i)‖ ≤
          H * Real.sqrt (Real.sqrt (dist z a))) :
    EquicontinuousAt (fun j z => (e (f j z), fderiv ℝ (e ∘ f j) z)) a := by
  let u := fun j z => L (e (f j z))
  let B := ‖L‖ * C
  have hB : 0 ≤ B := mul_nonneg (norm_nonneg _) hC
  have hu (j : ℕ) : ContDiff ℝ ∞ (u j) :=
    L.contDiff.comp (contMDiff_iff_contDiff.mp (he.comp (hf j)))
  have hdu (j : ℕ) (z : aW) :
      fderiv ℝ (u j) z = L.comp (fderiv ℝ (e ∘ f j) z) :=
    (L.hasFDerivAt.comp z
      ((contMDiff_iff_contDiff.mp (he.comp (hf j))).differentiable (by simp) z).hasFDerivAt).fderiv
  have nUp (j : ℕ) (z : aW) : ‖fderiv ℝ (u j) z‖ ≤ B := by
    rw [hdu]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (oR j z) (norm_nonneg _))
  have zO (j : ℕ) : LipschitzWith ⟨B, hB⟩ (u j) :=
    lipschitzWith_of_nnnorm_fderiv_le ((hu j).differentiable (by simp)) (nUp j)
  have hderiv (j : ℕ) (z : aW) (hz : z ∈ Metric.closedBall a R) :
      ‖fderiv ℝ (u j) z - fderiv ℝ (u j) a‖ ≤
        2 * H * Real.sqrt (Real.sqrt (dist z a)) := by
    let T := fderiv ℝ (u j) z - fderiv ℝ (u j) a
    let q := Real.sqrt (Real.sqrt (dist z a))
    have hq : 0 ≤ q := Real.sqrt_nonneg _
    have hcol (i : Fin 2) : ‖T (b i)‖ ≤ H * q := hmod j z hz i
    have h0 := (sq_le_sq₀ (norm_nonneg (T (b 0))) (mul_nonneg hH hq)).mpr (hcol 0)
    have h1 := (sq_le_sq₀ (norm_nonneg (T (b 1))) (mul_nonneg hH hq)).mpr (hcol 1)
    have hsq := jhx T
    have hpos : 0 ≤ 2 * H * q := by positivity
    nlinarith [norm_nonneg T]
  let J := fun j z => (u j z, fderiv ℝ (u j) z)
  have hJ : EquicontinuousAt J a := by
    let w := fun z => B * dist z a + 2 * H * Real.sqrt (Real.sqrt (dist z a))
    have hw : Continuous w := by dsimp only [w]; fun_prop
    have hwt : Tendsto w (𝓝 a) (𝓝 0) := by
      simpa only [w, dist_self, Real.sqrt_zero, mul_zero, add_zero] using hw.tendsto a
    apply Metric.equicontinuousAt_of_continuity_modulus w hwt J
    filter_upwards [Metric.closedBall_mem_nhds a hR] with z hz
    intro j
    have hv := (zO j).dist_le_mul a z
    have hd : dist (fderiv ℝ (u j) a) (fderiv ℝ (u j) z) ≤
        2 * H * Real.sqrt (Real.sqrt (dist z a)) := by
      rw [dist_eq_norm, norm_sub_rev]
      exact hderiv j z hz
    change max (dist (u j a) (u j z))
      (dist (fderiv ℝ (u j) a) (fderiv ℝ (u j) z)) ≤ w z
    dsimp only [w]
    rw [dist_comm a z] at hv
    exact max_le (hv.trans (le_add_of_nonneg_right (by positivity)))
      (hd.trans (le_add_of_nonneg_left (mul_nonneg hB (dist_nonneg : 0 ≤ dist z a))))
  let F := e ∘ (extChartAt (𝓡 n) p).symm
  have hF (y : E) (hy : y ∈ K) : ContDiffAt ℝ ∞ F y := by
    have hc := (contMDiffOn_extChartAt_symm (n := ∞) p).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds (hKt hy))
    exact contMDiffAt_iff_contDiffAt.mp ((he _).comp y hc)
  let S := K ×ˢ Metric.closedBall (0 : aW →L[ℝ] E) B
  let dQ := fun q : E × (aW →L[ℝ] E) => (F q.1, (fderiv ℝ F q.1).comp q.2)
  have aaV : ContinuousOn dQ S := by
    intro q hq
    have hv : ContinuousAt (fun q : E × (aW →L[ℝ] E) => F q.1) q :=
      (hF q.1 hq.1).continuousAt.comp_of_eq continuousAt_fst rfl
    have hd : ContinuousAt (fun q : E × (aW →L[ℝ] E) => fderiv ℝ F q.1) q :=
      ((hF q.1 hq.1).fderiv_right (m := ∞) (by simp)).continuousAt.comp_of_eq
        continuousAt_fst rfl
    exact (hv.prodMk (hd.clm_comp continuousAt_snd)).continuousWithinAt
  have sM6 : UniformContinuousOn dQ S :=
    (hK.prod (isCompact_closedBall _ _)).uniformContinuousOn_of_continuous aaV
  have fai (j : ℕ) (z : aW) (hz : z ∈ Metric.closedBall a R) : J j z ∈ S := by
    have hh := lC j z hz
    have heq : L (e (f j z)) = (extChartAt (𝓡 n) p) (f j z) := hh.2.2.self_of_nhds
    refine ⟨?_, ?_⟩
    · change L (e (f j z)) ∈ K
      rw [heq]
      exact hh.2.1
    · simpa only [Metric.mem_closedBall, dist_zero_right] using nUp j z
  have nUq (j : ℕ) (z : aW) (hz : z ∈ Metric.closedBall a R) :
      dQ (J j z) = (e (f j z), fderiv ℝ (e ∘ f j) z) := by
    have hh := lC j z hz
    have hg : F ∘ u j =ᶠ[𝓝 z] e ∘ f j := by
      filter_upwards [hh.2.2.comp_tendsto (hf j).continuous.continuousAt,
        (hf j).continuous.continuousAt ((isOpen_extChartAt_source p).mem_nhds hh.1)]
        with x hx hxs
      change e ((extChartAt (𝓡 n) p).symm (L (e (f j x)))) = e (f j x)
      change L (e (f j x)) = (extChartAt (𝓡 n) p) (f j x) at hx
      rw [hx, (extChartAt (𝓡 n) p).left_inv hxs]
    apply Prod.ext
    · exact hg.self_of_nhds
    · have hd := hg.fderiv_eq (𝕜 := ℝ)
      rw [fderiv_comp z ((hF _ (fai j z hz).1).differentiableAt (by simp))
        ((hu j).differentiable (by simp) z)] at hd
      exact hd
  apply Metric.equicontinuousAt_iff_right.mpr
  intro epsilon hepsilon
  obtain ⟨delta, hdelta, dMR⟩ := Metric.uniformContinuousOn_iff.mp sM6 epsilon hepsilon
  filter_upwards [Metric.closedBall_mem_nhds a hR,
    Metric.equicontinuousAt_iff_right.mp hJ delta hdelta] with z hz hJz
  intro j
  have haR : a ∈ Metric.closedBall a R := Metric.mem_closedBall_self hR.le
  have hh := dMR (J j a) (fai j a haR) (J j z) (fai j z hz) (hJz j)
  rwa [nUq j a haR, nUq j z hz] at hh
end PoincareMT.q6
end
end
section
open Set Filter
open scoped Topology
noncomputable section
namespace PoincareMT.q6
theorem sJw {X E : Type*} [MetricSpace X]
    [Qd E] [Jb E] {S : Set X}
    {v : ℕ → X → E} {C : ℝ} (hC : 0 ≤ C)
    (hcont : ∀ j, Qf (v j) S)
    (hstep : ∀ j x, x ∈ S → dist (v j x) (v (j + 1) x) ≤ C * (1 / 2 : ℝ) ^ j)
    (hlip : ∀ j x, x ∈ S → ∀ y, y ∈ S →
      dist (v j x) (v j y) ≤ C * (8 : ℝ) ^ j * dist x y) :
    ∃ V : X → E, TendstoUniformlyOn v V atTop S ∧ Qf V S ∧
      (∀ j x, x ∈ S → dist (v j x) (V x) ≤ 2 * C * (1 / 2 : ℝ) ^ j) ∧
      ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1 →
        dist (V x) (V y) ≤ 10 * C * Real.sqrt (Real.sqrt (dist x y)) := by
  let V : X → E := fun x => limUnder atTop (fun j => v j x)
  have ht (x : X) (hx : x ∈ S) : Tendsto (fun j => v j x) atTop (𝓝 (V x)) :=
    (cauchySeq_of_le_geometric (1 / 2) C (by norm_num) (fun j => hstep j x hx)).tendsto_limUnder
  have zL (j : ℕ) (x : X) (hx : x ∈ S) :
      dist (v j x) (V x) ≤ 2 * C * (1 / 2 : ℝ) ^ j := by
    have h := dist_le_of_le_geometric_of_tendsto (1 / 2) C (by norm_num)
      (fun k => hstep k x hx) (ht x hx) j
    exact h.trans_eq (by ring)
  have hlim : Tendsto (fun j : ℕ => 2 * C * (1 / 2 : ℝ) ^ j) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (2 * C)
  have hunif : TendstoUniformlyOn v V atTop S := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hlim.eventually_lt_const hε] with j hj x hx
    have hh : dist (V x) (v j x) ≤ 2 * C * (1 / 2 : ℝ) ^ j := by
      simpa only [dist_comm] using zL j x hx
    exact hh.trans_lt hj
  refine ⟨V, hunif, hunif.continuousOn (Eventually.of_forall hcont).frequently, zL, ?_⟩
  intro x hx y hy hxy1
  by_cases hxy : x = y
  · subst y
    simp
  have hd : 0 < dist x y := dist_pos.mpr hxy
  obtain ⟨j, cku, cGq⟩ := exists_nat_pow_near_of_lt_one hd hxy1
    (by norm_num : (0 : ℝ) < 1 / 16) (by norm_num : (1 / 16 : ℝ) < 1)
  have hpow : (8 : ℝ) ^ j * (1 / 16 : ℝ) ^ j = (1 / 2 : ℝ) ^ j := by
    rw [← mul_pow]
    norm_num
  have hbound : dist (V x) (V y) ≤ 5 * C * (1 / 2 : ℝ) ^ j := by
    have htri := dist_triangle4 (V x) (v j x) (v j y) (V y)
    have he1 := zL j x hx
    have he2 := zL j y hy
    have hl := (hlip j x hx y hy).trans
      (mul_le_mul_of_nonneg_left cGq (by positivity : 0 ≤ C * (8 : ℝ) ^ j))
    rw [mul_assoc, hpow] at hl
    rw [dist_comm (V x) (v j x)] at htri
    linarith
  have hroot : (1 / 2 : ℝ) ^ (j + 1) < Real.sqrt (Real.sqrt (dist x y)) := by
    apply Real.lt_sqrt_of_sq_lt
    apply Real.lt_sqrt_of_sq_lt
    have heq : (((1 / 2 : ℝ) ^ (j + 1)) ^ 2) ^ 2 = (1 / 16 : ℝ) ^ (j + 1) := by
      calc
        _ = ((1 / 2 : ℝ) ^ 4) ^ (j + 1) := by
          simp only [← pow_mul]
          congr 1
          omega
        _ = _ := by norm_num
    exact heq.trans_lt cku
  have hlast : 5 * C * (1 / 2 : ℝ) ^ j ≤
      10 * C * Real.sqrt (Real.sqrt (dist x y)) := by
    have hh := mul_le_mul_of_nonneg_left hroot.le (show 0 ≤ 10 * C by positivity)
    rw [pow_succ] at hh
    nlinarith
  exact hbound.trans hlast
end PoincareMT.q6
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped ContDiff Topology
noncomputable section
namespace PoincareMT.q6
open Poincare.Analysis.Sobolev.Weak
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
theorem sJ3 :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ (m : ℕ) (χ : Plane → ℝ) (N : ℝ),
      0 ≤ N → Je ℝ ∞ χ → Jc χ →
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) →
      tsupport χ ⊆ Metric.ball (0 : Plane) (3 / 2) →
      (∀ x ∈ Metric.ball (0 : Plane) 1, χ x = 1) →
      (∀ i : Fin 2, ∀ x, ‖fderiv ℝ χ x (EuclideanSpace.single i 1)‖ ≤ N) →
      (∀ i j : Fin 2, ∀ x,
        ‖fderiv ℝ (fun y => fderiv ℝ χ y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single j 1)‖ ≤ N) →
      ∀ {u : Plane → Qa ℝ (Fin m)}
        {p : Fin 2 → Plane → Qa ℝ (Fin m)}
        {H : Fin 2 → Fin 2 → Plane → Qa ℝ (Fin m)}
        {f : Plane → Qa ℝ (Fin m)},
      MemLp u 2 (volume.restrict (Metric.ball 0 2)) →
      (∀ i, MemLp (p i) 2 (volume.restrict (Metric.ball 0 2))) →
      (∀ i b, aaK i (fun x => p i x b) (fun x => u x b)
        (Metric.ball 0 2)) →
      (∀ i j, MemLp (H i j) 2 (volume.restrict (Metric.ball 0 2))) →
      (∀ i j b, aaK j (fun x => H i j x b) (fun x => p i x b)
        (Metric.ball 0 2)) →
      MemLp f 2 (volume.restrict (Metric.ball 0 2)) →
      (∀ᵐ x ∂volume.restrict (Metric.ball 0 2),
        ‖(∑ i : Fin 2, H i i x) - f x‖ ≤
          δ * Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, ‖H i j x‖ ^ 2)) →
      aJ5 H (Metric.ball 0 1) ≤ C * (1 + N ^ 2) *
        ((∫ x in Metric.ball 0 2, ∑ i : Fin 2, ‖p i x‖ ^ 2) +
          (∫ x in Metric.ball 0 2, ‖u x‖ ^ 2) + ∫ x in Metric.ball 0 2, ‖f x‖ ^ 2) := by
  obtain ⟨A, hA, hbound⟩ := sJ4
  let δ := 1 / (16 * (A + 1))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδ1 : δ ≤ 1 := by
    dsimp only [δ]
    apply (div_le_one (by positivity : 0 < 16 * (A + 1))).mpr
    linarith
  have cQ : 8 * A * δ ^ 2 ≤ 1 / 2 := by
    have he : 16 * (A + 1) * δ = 1 := by
      dsimp only [δ]
      exact mul_one_div_cancel (by positivity : 16 * (A + 1) ≠ 0)
    have he' := congrArg (fun t : ℝ => t * δ) he
    nlinarith [sq_nonneg δ]
  refine ⟨δ, 304 * (A + 1), hδ, by positivity, ?_⟩
  intro m χ N hN hχ hc hrange hs hone hd hdd u p H f hu hp hw hH hwH hf hres
  let O : Set Plane := Metric.ball 0 2
  have hO : MeasurableSet O := Metric.isOpen_ball.measurableSet
  have hsO : tsupport χ ⊆ O := hs.trans (Metric.ball_subset_ball (by norm_num))
  let u0 : Plane → Qa ℝ (Fin m) := fun x => χ x • u x
  let p0 := fDV χ u p
  let H0 := eIk χ u p H
  obtain ⟨hu0, hp0, hw0, hH0, sJ5⟩ := sJ6 hu hp hw hH hwH hχ hc hsO
  have hzero (x : Plane) (hx : x ∉ O) : χ x = 0 ∧
      ∀ i : Fin 2, fderiv ℝ χ x (EuclideanSpace.single i 1) = 0 := by
    refine ⟨image_eq_zero_of_notMem_tsupport (fun h => hx (hsO h)), ?_⟩
    intro i
    exact image_eq_zero_of_notMem_tsupport
      (f := fun y => fderiv ℝ χ y (EuclideanSpace.single i 1))
      (fun h => hx (hsO (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1) h)))
  have hb := hbound m hu0 hp0 hw0 hH0 sJ5 (fun i j x hx =>
    nTk χ u p H i j x (fun h => hx (hs h)))
  let P := ∫ x in O, ∑ i : Fin 2, ‖p i x‖ ^ 2
  let U := ∫ x in O, ‖u x‖ ^ 2
  let F := ∫ x in O, ‖f x‖ ^ 2
  let E := aJ5 H0 univ
  have hP : 0 ≤ P := integral_nonneg fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hU : 0 ≤ U := integral_nonneg fun x => sq_nonneg _
  have hF : 0 ≤ F := integral_nonneg fun x => sq_nonneg _
  have hE : 0 ≤ E := integral_nonneg fun x =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hPi : Integrable (fun x => ∑ i : Fin 2, ‖p i x‖ ^ 2) (volume.restrict O) :=
    integrable_finsetSum _ (fun i _ => (hp i).norm.integrable_sq)
  have hUi : Integrable (fun x => ‖u x‖ ^ 2) (volume.restrict O) := hu.norm.integrable_sq
  have hFi : Integrable (fun x => ‖f x‖ ^ 2) (volume.restrict O) := hf.norm.integrable_sq
  have hEi : Integrable (fun x => ∑ i : Fin 2, ∑ j : Fin 2, ‖H0 i j x‖ ^ 2) volume :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _
      (fun j _ => (hH0 i j).norm.integrable_sq))
  have nTl (x : Plane) : ‖χ x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hrange x).1]
    exact (hrange x).2
  have hUb : (∫ x, ‖u0 x‖ ^ 2) ≤ U := by
    calc
      _ ≤ ∫ x, O.indicator (fun y => ‖u y‖ ^ 2) x := by
        apply integral_mono hu0.norm.integrable_sq ((integrable_indicator_iff hO).mpr hUi)
        intro x
        by_cases hx : x ∈ O
        · rw [indicator_of_mem hx]
          have h := mul_le_mul_of_nonneg_right (nTl x) (norm_nonneg (u x))
          have h' : ‖u0 x‖ ≤ ‖u x‖ := by simpa only [u0, norm_smul, one_mul] using h
          exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h'
        · simp [(hzero x hx).1, hx]
      _ = U := integral_indicator hO
  have hPb : (∫ x, ∑ i : Fin 2, ‖p0 i x‖ ^ 2) ≤ 2 * P + 4 * N ^ 2 * U := by
    have hint := (hPi.const_mul 2).add (hUi.const_mul (4 * N ^ 2))
    calc
      _ ≤ ∫ x, O.indicator (fun y =>
          2 * (∑ i : Fin 2, ‖p i y‖ ^ 2) + 4 * N ^ 2 * ‖u y‖ ^ 2) x := by
        apply integral_mono (integrable_finsetSum _ (fun i _ => (hp0 i).norm.integrable_sq))
          ((integrable_indicator_iff hO).mpr hint)
        intro x
        by_cases hx : x ∈ O
        · rw [indicator_of_mem hx]
          exact sJ7 χ u p hN x (nTl x) (fun i => hd i x)
        · simp [fDV, (hzero x hx).1, (hzero x hx).2, hx]
      _ = _ := by
        rw [integral_indicator hO, integral_add (hPi.const_mul 2)
          (hUi.const_mul (4 * N ^ 2)), integral_const_mul, integral_const_mul]
  have hTi := (memLp_finsetSum Finset.univ (fun i _ => hH0 i i)).norm.integrable_sq
  have hTb : (∫ x, ‖∑ i : Fin 2, H0 i i x‖ ^ 2) ≤
      8 * δ ^ 2 * E + 144 * N ^ 2 * (P + U) + 4 * F := by
    let k : Plane → ℝ := fun x =>
      144 * N ^ 2 * ((∑ i : Fin 2, ‖p i x‖ ^ 2) + ‖u x‖ ^ 2) + 4 * ‖f x‖ ^ 2
    have hk : Integrable k (volume.restrict O) :=
      ((hPi.add hUi).const_mul (144 * N ^ 2)).add (hFi.const_mul 4)
    have hpoint : ∀ᵐ x ∂volume, ‖∑ i : Fin 2, H0 i i x‖ ^ 2 ≤
        8 * δ ^ 2 * (∑ i : Fin 2, ∑ j : Fin 2, ‖H0 i j x‖ ^ 2) + O.indicator k x := by
      have fDW := (ae_restrict_iff' hO).mp hres
      filter_upwards [fDW] with x hx
      by_cases xQ : x ∈ O
      · rw [indicator_of_mem xQ]
        have h := sJ8 (fun i j => H i j x)
          (fun i j => H0 i j x) (fun i j => gmE χ u p i j x) (f x)
          (hrange x).1 (hrange x).2 hδ.le hδ1
          (fun i j => sJ9 χ u p H i j x) (hx xQ)
        have hR := sKa χ u p hN x (fun i => hd i x)
          (fun i j => hdd i j x)
        dsimp only [k]
        nlinarith
      · have hz (i j : Fin 2) : H0 i j x = 0 :=
          nTk χ u p H i j x (fun h => xQ (hsO h))
        simp [hz, xQ]
    have hi := integral_mono_ae hTi
      ((hEi.const_mul (8 * δ ^ 2)).add ((integrable_indicator_iff hO).mpr hk)) hpoint
    simp only [Pi.add_apply] at hi
    rw [integral_add (hEi.const_mul (8 * δ ^ 2))
      ((integrable_indicator_iff hO).mpr hk), integral_const_mul, integral_indicator hO] at hi
    have aCY : (∫ x in O, k x) = 144 * N ^ 2 * (P + U) + 4 * F := by
      have hPU : Integrable (fun x => (∑ i : Fin 2, ‖p i x‖ ^ 2) + ‖u x‖ ^ 2)
          (volume.restrict O) := hPi.add hUi
      dsimp only [k]
      rw [integral_add (hPU.const_mul (144 * N ^ 2)) (hFi.const_mul 4),
        integral_const_mul, integral_const_mul, integral_add hPi hUi]
    rw [aCY] at hi
    simpa only [E, aJ5, Measure.restrict_univ, add_assoc] using hi
  have b4C : E ≤ 304 * (A + 1) * (1 + N ^ 2) * (P + U + F) := by
    have hb' : E ≤ A * (8 * δ ^ 2 * E +
        (2 + 144 * N ^ 2) * P + (1 + 148 * N ^ 2) * U + 4 * F) := by
      have h := hb.trans (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add hPb hUb) hTb) hA)
      convert h using 1 <;> first | rfl | ring
    have hs := mul_le_mul_of_nonneg_right cQ hE
    have hNP := mul_nonneg (sq_nonneg N) hP
    have hNU := mul_nonneg (sq_nonneg N) hU
    have hNF := mul_nonneg (sq_nonneg N) hF
    have hAP := mul_nonneg hA hP
    have hAU := mul_nonneg hA hU
    have hAF := mul_nonneg hA hF
    have hANP := mul_nonneg hA hNP
    have hANU := mul_nonneg hA hNU
    have hANF := mul_nonneg hA hNF
    nlinarith
  have hinner : aJ5 H (Metric.ball (0 : Plane) 1) ≤ E := by
    have heq : aJ5 H (Metric.ball (0 : Plane) 1) =
        aJ5 H0 (Metric.ball 0 1) := by
      apply setIntegral_congr_fun Metric.isOpen_ball.measurableSet
      intro x hx
      simp only [H0, sKb χ u p H Metric.isOpen_ball hone _ _ x hx]
    rw [heq]
    exact g8S (subset_univ _)
      (fun i j => by simpa only [Measure.restrict_univ] using hH0 i j)
  exact hinner.trans b4C
end PoincareMT.q6
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric.bpZ
variable {M : Type*} [Qb M] [T3Space M] [Qw M]
  [Qg (Qa ℝ (Fin 3)) M] [Qi (𝓡 3) ∞ M]
  [Qq M] [Qx M]
  {g : RiemannianMetric 3 M} {p : M}
theorem nQA
    (H : bpZ g p) (hc : mC g)
    (N : d9 g) (hN : N.epsilon ≤ buV)
    {A : Set M} (hA : IsOpen A) (hcompact : Qs (closure A))
    (cW : frontier A = N.lK)
    (kF : N.region (-N.epsilon⁻¹) 0 ⊆ A ∨ N.region 0 N.epsilon⁻¹ ⊆ A) :
    p ∈ A := by
  have hinv := inv_pos.mpr N.epsilon_pos
  have cGh : ∃ x ∈ A, ∀ y ∈ N.lK,
      (2 * Real.pi) * N.scale < (g.edist x y).toReal := by
    rcases kF with hneg | hpos
    · obtain ⟨x, hx, mJ, ahb⟩ :=
        N.nQB hN (-1) (by norm_num)
      have heq : (-1 : ℝ) / (2 * N.epsilon) = -N.epsilon⁻¹ / 2 := by
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      rw [heq] at mJ
      exact ⟨x, hneg ⟨hx, by rw [mJ]; linarith, by rw [mJ]; linarith⟩, ahb⟩
    · obtain ⟨x, hx, mJ, ahb⟩ :=
        N.nQB hN 1 (by norm_num)
      have heq : (1 : ℝ) / (2 * N.epsilon) = N.epsilon⁻¹ / 2 := by
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      rw [heq] at mJ
      exact ⟨x, hpos ⟨hx, by rw [mJ]; linarith, by rw [mJ]; linarith⟩, ahb⟩
  obtain ⟨x, hx, ahb⟩ := cGh
  by_contra hp
  have hdiam : ∀ y ∈ frontier A, ∀ z ∈ frontier A,
      (g.edist y z).toReal ≤ (2 * Real.pi) * N.scale := by
    intro y hy z hz
    rw [cW] at hy hz
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (N.bR1 hy hz)
    rwa [ENNReal.toReal_ofReal (mul_nonneg (by positivity) N.iO.le)] at h
  obtain ⟨y, hy, hxy⟩ := H.sDc hc hA hcompact hp hdiam hx
  rw [cW] at hy
  exact (not_lt_of_ge hxy) (ahb y hy)
end PoincareMT.RiemannianMetric.bpZ
namespace PoincareMT.RiemannianMetric
variable {M : Type*} [Qb M] [T3Space M]
  [Qv M] [Nonempty M] [NoncompactSpace M]
  [Qg (Qa ℝ (Fin 3)) M] [Qi (𝓡 3) ∞ M]
  [Qq M] [Qx M] {g : RiemannianMetric 3 M}
theorem aHG.g7W
    (P : aHG g) (hc : mC g)
    (N : d9 g) (hN : N.epsilon ≤ buV) :
    ∃ A B : Set M,
      IsOpen A ∧ IsOpen B ∧ IsConnected A ∧ IsConnected B ∧
      Disjoint A B ∧ A ∪ B = N.lKᶜ ∧
      frontier A = N.lK ∧ frontier B = N.lK ∧
      Qs (closure A) ∧ P.center ∈ A ∧
      ¬Bornology.IsBounded (P.euclidean.symm.toHomeomorph '' B) ∧
      ((N.region (-N.epsilon⁻¹) 0 ⊆ A ∧ N.region 0 N.epsilon⁻¹ ⊆ B) ∨
        (N.region (-N.epsilon⁻¹) 0 ⊆ B ∧ N.region 0 N.epsilon⁻¹ ⊆ A)) := by
  obtain ⟨A, B, hA, hB, hAc, hBc, hdisj, hcover, hfA, hfB, hneg, hpos,
      kH, _, _⟩ := sDn P N
  rcases kH with ⟨hcompact, aFo⟩ | ⟨hcompact, aFo⟩
  · exact ⟨A, B, hA, hB, hAc, hBc, hdisj, hcover, hfA, hfB, hcompact,
      P.radial.nQA hc N hN hA hcompact hfA (Or.inl hneg),
      aFo, Or.inl ⟨hneg, hpos⟩⟩
  · exact ⟨B, A, hB, hA, hBc, hAc, hdisj.symm,
      (union_comm B A).trans hcover, hfB, hfA, hcompact,
      P.radial.nQA hc N hN hB hcompact hfB (Or.inr hpos),
      aFo, Or.inr ⟨hneg, hpos⟩⟩
end PoincareMT.RiemannianMetric
universe u
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf Poincare.Topology.Plane.Triangles
namespace PoincareMT.Topology.Surface
variable {S : Type*} [Qb S]
  [Qg Plane S] [Qi (𝓡 2) ∞ S]
omit [Qi (𝓡 2) ∞ S] in
private theorem n46
    (C : Qk Plane S)
    (hC : Qe (𝓡 2) (𝓡 2) ∞ C C.source)
    (a d : Plane) (ha : a ∈ C.source) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun t : ℝ => C (a + t • d)) 0 1 =
      mfderiv (𝓡 2) (𝓡 2) C a d := by
  have hCa := (hC.contMDiffAt (C.open_source.mem_nhds ha)).mdifferentiableAt (by simp)
  have hd : Qm (fun t : ℝ => a + t • d) d 0 := by
    convert! ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add a using 1
    simp
  have h := congrArg (fun L => L 1) (mfderiv_comp (0 : ℝ)
    (by simpa using hCa) hd.differentiableAt.mdifferentiableAt)
  dsimp only [TangentSpace] at h ⊢
  simp only [ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h
  rw [show a + (0 : ℝ) • d = a by simp] at h
  exact h
namespace aeO.aqm
variable {r : S → ℝ} {p : S} {P : aeO r p}
  {x : Bool × Bool → S} (B : aqm P x)
theorem jle (i j : Bool) :
    B.akN i ∈ (chartAt Plane (x (i, j))).source := by
  rw [← B.dNK i j]
  exact B.eoP _ ((B.coordinates _).map_source
    (B.aVt _ (subset_convexHull ℝ _ (mem_range_self 1))))
theorem jlf (i j : Bool) :
    B.akO i ∈ (chartAt Plane (x (j, i))).source := by
  rw [← B.dNL i j]
  exact B.eoP _ ((B.coordinates _).map_source
    (B.aVt _ (subset_convexHull ℝ _ (mem_range_self 2))))
theorem tbD (i j : Bool) :
    B.crB i j =
      mfderiv (𝓡 2) (𝓡 2) (chartAt Plane (x (i, j))).symm
        (chartAt Plane (x (i, j)) (B.akN i))
        (chartAt Plane (x (i, j)) (B.akO j) -
          chartAt Plane (x (i, j)) (B.akN i)) := by
  let C := (chartAt Plane (x (i, j))).symm
  have he : (fun t : ℝ => B.coordinates (i, j)
      (AffineMap.lineMap (afS B.iO 1) (afS B.iO 2) t)) =
      fun t : ℝ => C (B.bzZ (i, j) false + t • B.bsH (i, j) false) := by
    funext t
    rw [B.eJV, B.amf]
    congr 1
    simp [adz, Fin.succAbove, AffineMap.lineMap_apply, add_comm]
  have ha : B.bzZ (i, j) false ∈ C.source := by
    have h := B.jlH (i, j) false (by simp : (0 : ℝ) ∈ Icc 0 1)
    rw [zero_smul, add_zero] at h
    exact h
  have h := n46 C (contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞))
    (B.bzZ (i, j) false) (B.bsH (i, j) false) ha
  dsimp only [TangentSpace] at h ⊢
  have ha0 : B.bzZ (i, j) false = chartAt Plane (x (i, j)) (B.akN i) := by
    simp only [bzZ, Bool.false_eq_true, if_false,
      B.dyp _ _ ⟨B.iO.le, le_rfl⟩, B.dyi]
  have hd0 : B.bsH (i, j) false =
      chartAt Plane (x (i, j)) (B.akO j) - chartAt Plane (x (i, j)) (B.akN i) := by
    simp only [bsH, Bool.false_eq_true, if_false,
      B.dyp _ _ ⟨B.iO.le, le_rfl⟩,
      B.dyq _ _ ⟨B.iO.le, le_rfl⟩, B.dyi, B.dyj]
  have aak := congrArg (fun f : ℝ → S => (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) f 0 : ℝ →L[ℝ] Plane) 1) he
  have heq := aak.trans h
  let A : Plane → (Plane →L[ℝ] Plane) := fun z => mfderiv (𝓡 2) (𝓡 2) C z
  have hpoint := congrArg (fun L : Plane →L[ℝ] Plane => L (B.bsH (i, j) false))
    (congrArg A ha0)
  have hout := heq.trans hpoint
  rw [hd0] at hout
  exact hout
theorem tbE (i j : Bool) :
    B.crC i j =
      mfderiv (𝓡 2) (𝓡 2) (chartAt Plane (x (j, i))).symm
        (chartAt Plane (x (j, i)) (B.akO i))
        (chartAt Plane (x (j, i)) (B.akN j) -
          chartAt Plane (x (j, i)) (B.akO i)) := by
  let C := (chartAt Plane (x (j, i))).symm
  have he : (fun t : ℝ => B.coordinates (j, i)
      (AffineMap.lineMap (afS B.iO 2) (afS B.iO 1) t)) =
      fun t : ℝ => C (B.bzZ (j, i) true + t • B.bsH (j, i) true) := by
    funext t
    rw [B.eJV, B.amf]
    change B.coordinates (j, i) (AffineMap.lineMap _ _ t) =
      B.coordinates (j, i) (adz _ _ (1 - t))
    congr 1
    simp [adz, Fin.succAbove, AffineMap.lineMap_apply, sub_smul]
    module
  have ha : B.bzZ (j, i) true ∈ C.source := by
    have h := B.jlH (j, i) true (by simp : (0 : ℝ) ∈ Icc 0 1)
    rw [zero_smul, add_zero] at h
    exact h
  have h := n46 C (contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞))
    (B.bzZ (j, i) true) (B.bsH (j, i) true) ha
  dsimp only [TangentSpace] at h ⊢
  have ha0 : B.bzZ (j, i) true = chartAt Plane (x (j, i)) (B.akO i) := by
    simp only [bzZ, if_true,
      B.dyq _ _ ⟨B.iO.le, le_rfl⟩, B.dyj]
  have hd0 : B.bsH (j, i) true =
      chartAt Plane (x (j, i)) (B.akN j) - chartAt Plane (x (j, i)) (B.akO i) := by
    simp only [bsH, if_true,
      B.dyp _ _ ⟨B.iO.le, le_rfl⟩,
      B.dyq _ _ ⟨B.iO.le, le_rfl⟩, B.dyi, B.dyj]
  have aak := congrArg (fun f : ℝ → S => (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) f 0 : ℝ →L[ℝ] Plane) 1) he
  have heq := aak.trans h
  let A : Plane → (Plane →L[ℝ] Plane) := fun z => mfderiv (𝓡 2) (𝓡 2) C z
  have hpoint := congrArg (fun L : Plane →L[ℝ] Plane => L (B.bsH (j, i) true))
    (congrArg A ha0)
  have hout := heq.trans hpoint
  rw [hd0] at hout
  exact hout
noncomputable def bOu (i : Bool) (v : S) : Plane :=
  mfderiv (𝓡 2) (𝓡 2) (chartAt Plane v) (B.akN i) (B.cyS i)
noncomputable def bOv (i : Bool) (v : S) : Plane :=
  mfderiv (𝓡 2) (𝓡 2) (chartAt Plane v) (B.akO i) (B.cyT i)
theorem kQA (i : Bool) (v : S)
    (hv : B.akN i ∈ (chartAt Plane v).source) :
    B.cyS i =
      mfderiv (𝓡 2) (𝓡 2) (chartAt Plane v).symm
        (chartAt Plane v (B.akN i)) (B.bOu i v) := by
  have h := congrArg (fun L : Plane →L[ℝ] Plane => L (B.cyS i))
    ((mdifferentiable_chart (I := 𝓡 2) v).symm_comp_deriv hv)
  exact h.symm
theorem kQB (i : Bool) (v : S)
    (hv : B.akO i ∈ (chartAt Plane v).source) :
    B.cyT i =
      mfderiv (𝓡 2) (𝓡 2) (chartAt Plane v).symm
        (chartAt Plane v (B.akO i)) (B.bOv i v) := by
  have h := congrArg (fun L : Plane →L[ℝ] Plane => L (B.cyT i))
    ((mdifferentiable_chart (I := 𝓡 2) v).symm_comp_deriv hv)
  exact h.symm
theorem n27 (i : Bool) : B.cyS i ≠ 0 := by
  apply neg_ne_zero.mpr
  exact cPg (B.coordinates (i, true))
    (afS B.iO) (B.bLd _) (B.cYR _)
    (B.aVt _) (by decide : (1 : Fin 3) ≠ 0)
theorem n28 (i : Bool) : B.cyT i ≠ 0 := by
  apply neg_ne_zero.mpr
  exact cPg (B.coordinates (true, i))
    (afS B.iO) (B.bLd _) (B.cYR _)
    (B.aVt _) (by decide : (2 : Fin 3) ≠ 0)
theorem go6 (i : Bool) (v : S)
    (lC : ∀ j, x (i, j) = v) (j : Bool) :
    B.crB i j =
      mfderiv (𝓡 2) (𝓡 2) (chartAt Plane v).symm
        (chartAt Plane v (B.akN i))
        (chartAt Plane v (B.akO j) - chartAt Plane v (B.akN i)) := by
  let D : S → Plane := fun w =>
    mfderiv (𝓡 2) (𝓡 2) (chartAt Plane w).symm (chartAt Plane w (B.akN i))
      (chartAt Plane w (B.akO j) - chartAt Plane w (B.akN i))
  exact (B.tbD i j).trans (congrArg D (lC j))
theorem go7 (i : Bool) (v : S)
    (lC : ∀ j, x (j, i) = v) (j : Bool) :
    B.crC i j =
      mfderiv (𝓡 2) (𝓡 2) (chartAt Plane v).symm
        (chartAt Plane v (B.akO i))
        (chartAt Plane v (B.akN j) - chartAt Plane v (B.akO i)) := by
  let D : S → Plane := fun w =>
    mfderiv (𝓡 2) (𝓡 2) (chartAt Plane w).symm (chartAt Plane w (B.akO i))
      (chartAt Plane w (B.akN j) - chartAt Plane w (B.akO i))
  exact (B.tbE i j).trans (congrArg D (lC j))
theorem s71
    (g : RiemannianMetric 2 S) (i : Bool) (v : S) (lC : ∀ j, x (i, j) = v) :
    (∑ j : Bool, g.agT (B.akN i) (B.cyS i) (B.crB i j)) =
      ∑ j : Bool, g.agT (B.akN i)
        ((mfderiv (𝓡 2) (𝓡 2) (chartAt Plane v).symm (chartAt Plane v (B.akN i)))
          (B.bOu i v))
        ((mfderiv (𝓡 2) (𝓡 2) (chartAt Plane v).symm (chartAt Plane v (B.akN i)))
          (chartAt Plane v (B.akO j) - chartAt Plane v (B.akN i))) := by
  have hv : B.akN i ∈ (chartAt Plane v).source := by
    simpa only [lC] using B.jle i true
  apply Finset.sum_congr rfl
  intro j _
  rw [← B.kQA i v hv,
    ← B.go6 i v lC j]
theorem s72
    (g : RiemannianMetric 2 S) (i : Bool) (v : S) (lC : ∀ j, x (j, i) = v) :
    (∑ j : Bool, g.agT (B.akO i) (B.cyT i) (B.crC i j)) =
      ∑ j : Bool, g.agT (B.akO i)
        ((mfderiv (𝓡 2) (𝓡 2) (chartAt Plane v).symm (chartAt Plane v (B.akO i)))
          (B.bOv i v))
        ((mfderiv (𝓡 2) (𝓡 2) (chartAt Plane v).symm (chartAt Plane v (B.akO i)))
          (chartAt Plane v (B.akN j) - chartAt Plane v (B.akO i))) := by
  have hv : B.akO i ∈ (chartAt Plane v).source := by
    simpa only [lC] using B.jlf i true
  apply Finset.sum_congr rfl
  intro j _
  rw [← B.kQB i v hv,
    ← B.go7 i v lC j]
end aeO.aqm
end PoincareMT.Topology.Surface
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface
theorem n6c (M : vE)
    (l m : Plane →ᵃ[ℝ] ℝ) :
    (M.amV (fun t => M.azs t ⊆
      {z | 0 ≤ l z ∧ 0 ≤ m z})).tobzA.support ⊆
        {z | 0 ≤ l z ∧ 0 ≤ m z} := by
  intro z hz
  rw [vE.toPlaneComplex_support] at hz
  obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.mp hz
  exact ((M.bOy _).mp ht).2 hzt
theorem kRH (M : vE)
    (l m : Plane →ᵃ[ℝ] ℝ) (hl : M.aFJ l) (hm : M.aFJ m)
    {v : Plane} (hlv : 0 < l.linear v) (hmv : 0 < m.linear v)
    {q : Plane} (hq : q ∈ interior M.tobzA.support)
    (hql : 0 ≤ l q) (hqm : 0 ≤ m q) :
    q ∈ (M.amV (fun t => M.azs t ⊆
      {z | 0 ≤ l z ∧ 0 ≤ m z})).tobzA.support := by
  let N := M.amV (fun t => M.azs t ⊆
    {z | 0 ≤ l z ∧ 0 ≤ m z})
  have hstrict {z : Plane} (hz : z ∈ M.tobzA.support)
      (hzl : 0 < l z) (hzm : 0 < m z) : z ∈ N.tobzA.support := by
    rw [vE.toPlaneComplex_support] at hz ⊢
    obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.mp hz
    refine mem_iUnion₂.mpr ⟨t, (M.bOy _).mpr ⟨ht, ?_⟩, hzt⟩
    have bsA : M.azs t ⊆ {z | 0 ≤ l z} := by
      rcases hl.d4w M ⟨t, ht⟩ with hpos | hneg
      · exact hpos
      · exact False.elim (not_lt_of_ge (hneg z hzt) hzl)
    have a2D : M.azs t ⊆ {z | 0 ≤ m z} := by
      rcases hm.d4w M ⟨t, ht⟩ with hpos | hneg
      · exact hpos
      · exact False.elim (not_lt_of_ge (hneg z hzt) hzm)
    exact fun w hw => ⟨bsA hw, a2D hw⟩
  let path : ℝ → Plane := fun t => q + t • v
  have hp : Continuous path := by dsimp [path]; fun_prop
  have hp0 : path 0 = q := by simp [path]
  have iJ : ∀ᶠ t in 𝓝 (0 : ℝ), path t ∈ interior M.tobzA.support :=
    hp.continuousAt.eventually (isOpen_interior.mem_nhds (hp0 ▸ hq))
  have tdK : ∀ᶠ t in 𝓝[>] (0 : ℝ), path t ∈ N.tobzA.support := by
    filter_upwards [iJ.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with t ht htpos
    apply hstrict (interior_subset ht)
    · have he : l (path t) = t * l.linear v + l q := by
        simpa only [path, vadd_eq_add, add_comm, map_smul, smul_eq_mul] using l.map_vadd q (t • v)
      rw [he]
      exact add_pos_of_pos_of_nonneg (mul_pos htpos hlv) hql
    · have he : m (path t) = t * m.linear v + m q := by
        simpa only [path, vadd_eq_add, add_comm, map_smul, smul_eq_mul] using m.map_vadd q (t • v)
      rw [he]
      exact add_pos_of_pos_of_nonneg (mul_pos htpos hmv) hqm
  have hpq : Tendsto path (𝓝[>] (0 : ℝ)) (𝓝 q) :=
    hp0 ▸ hp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact N.tobzA.fbC.isClosed.mem_of_tendsto hpq tdK
theorem tdL (M : vE)
    (l m : Plane →ᵃ[ℝ] ℝ) (hl : M.aFJ l) (hm : M.aFJ m)
    {v : Plane} (hlv : 0 < l.linear v) (hmv : 0 < m.linear v)
    {q : Plane} (hq : q ∈ interior M.tobzA.support) :
    (M.amV (fun t => M.azs t ⊆
      {z | 0 ≤ l z ∧ 0 ≤ m z})).tobzA.support =ᶠ[𝓝 q]
        {z | 0 ≤ l z ∧ 0 ≤ m z} := by
  filter_upwards [isOpen_interior.mem_nhds hq] with z hz
  apply propext
  exact ⟨fun h => n6c M l m h,
    fun h => kRH M l m hl hm hlv hmv hz h.1 h.2⟩
theorem tdM
    (M : vE) (l m : Plane →ᵃ[ℝ] ℝ)
    (hl : M.aFJ l) (hm : M.aFJ m)
    (t : (M.amV (fun s => M.azs s ⊆
      {z | 0 ≤ l z ∧ 0 ≤ m z})).Triangle)
    {a b : M.Vertex} (ha : a ∈ t.1) (hb : b ∈ t.1) (hab : a ≠ b)
    (aRV : M.position a ∈ interior M.tobzA.support)
    (hal : l (M.position a) = 0) (ham : m (M.position a) = 0)
    (hbl : 0 < l (M.position b)) (hbm : 0 < m (M.position b)) :
    ∃ u : (M.amV (fun s => M.azs s ⊆
      {z | 0 ≤ l z ∧ 0 ≤ m z})).Triangle,
      u ≠ t ∧ a ∈ u.1 ∧ b ∈ u.1 := by
  let N := M.amV (fun s => M.azs s ⊆
    {z | 0 ≤ l z ∧ 0 ≤ m z})
  let v := M.position b - M.position a
  have hlv : 0 < l.linear v := by
    change 0 < l.linear (M.position b -ᵥ M.position a)
    rw [l.linearMap_vsub, vsub_eq_sub, hal, sub_zero]
    exact hbl
  have hmv : 0 < m.linear v := by
    change 0 < m.linear (M.position b -ᵥ M.position a)
    rw [m.linearMap_vsub, vsub_eq_sub, ham, sub_zero]
    exact hbm
  let path : ℝ → Plane := AffineMap.lineMap (M.position a) (M.position b)
  have hp : Continuous path := by dsimp [path]; fun_prop
  have hint : ∀ᶠ s in 𝓝 (0 : ℝ), path s ∈ interior M.tobzA.support :=
    hp.continuousAt.eventually (isOpen_interior.mem_nhds
      (by simpa only [path, AffineMap.lineMap_apply_zero] using aRV))
  have iJ : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      0 < s ∧ s < 1 ∧ path s ∈ interior M.tobzA.support := by
    have hlt : ∀ᶠ s in 𝓝 (0 : ℝ), s < 1 := Iio_mem_nhds (by norm_num)
    filter_upwards [hint.filter_mono nhdsWithin_le_nhds,
      hlt.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with s hs hslt agR
    exact ⟨agR, hslt, hs⟩
  obtain ⟨s, agR, hslt, hsint⟩ := iJ.exists
  have hsl : 0 < l (path s) := by
    simp only [path, AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring,
      hal, mul_zero, zero_add]
    exact mul_pos agR hbl
  have hsm : 0 < m (path s) := by
    simp only [path, AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring,
      ham, mul_zero, zero_add]
    exact mul_pos agR hbm
  have hN : path s ∈ interior N.tobzA.support := by
    apply (isOpen_interior.inter ((isOpen_Ioi.preimage l.continuous_of_finiteDimensional).inter
      (isOpen_Ioi.preimage m.continuous_of_finiteDimensional))).subset_interior_iff.mpr
      (show interior M.tobzA.support ∩ (l ⁻¹' Ioi (0 : ℝ) ∩ m ⁻¹' Ioi (0 : ℝ)) ⊆
        N.tobzA.support from fun z hz =>
          kRH M l m hl hm hlv hmv hz.1 hz.2.1.le hz.2.2.le)
    exact ⟨hsint, hsl, hsm⟩
  exact kRo N t ha hb hab
    (by rw [openSegment_eq_image_lineMap]; exact ⟨s, ⟨agR, hslt⟩, rfl⟩) hN
theorem n6d (M : vE)
    (t u : M.Triangle) {a b c : M.Vertex}
    (ha : a ∈ t.1) (hb : b ∈ t.1) (hab : a ≠ b) (hc : c ∈ u.1) :
    M.position c ∉ openSegment ℝ (M.position a) (M.position b) := by
  intro acW
  have hct : c ∈ t.1 := gpA M t u hc
    ((convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ (by rw [aJD]; exact ⟨a, ha, rfl⟩))
      (subset_convexHull ℝ _ (by rw [aJD]; exact ⟨b, hb, rfl⟩))
      (openSegment_subset_segment ℝ _ _ acW))
  obtain ⟨d, hd0, hd1, hdr⟩ := cYZ M t ha hb hab
  have hcr : M.position c ∈ range d := by
    rw [hdr, aJD]
    exact ⟨c, hct, rfl⟩
  obtain ⟨k, hk⟩ := hcr
  have hbad := n6b d 2 k
  apply hbad
  simpa only [show (2 : Fin 3).succAbove 0 = 0 from rfl,
    show (2 : Fin 3).succAbove 1 = 1 from rfl, hd0, hd1, hk] using acW
theorem tdN (M : vE)
    (t u : M.Triangle) {a b c : M.Vertex}
    (hat : a ∈ t.1) (hbt : b ∈ t.1) (hab : a ≠ b)
    (hau : a ∈ u.1) (hcu : c ∈ u.1) (hac : a ≠ c)
    {r : Plane} {s v : ℝ} (hs : 0 < s) (hv : 0 < v)
    (hb : M.position b - M.position a = s • r)
    (hc : M.position c - M.position a = v • r) : b = c := by
  have aAb {b c : M.Vertex} {s v : ℝ} (hs : 0 < s) (hsv : s < v)
      (hb : M.position b - M.position a = s • r)
      (hc : M.position c - M.position a = v • r) :
      M.position b ∈ openSegment ℝ (M.position a) (M.position c) := by
    rw [openSegment_eq_image_lineMap]
    have hv : 0 < v := hs.trans hsv
    refine ⟨s / v, ⟨div_pos hs hv, (div_lt_one hv).mpr hsv⟩, ?_⟩
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, hc, smul_smul,
      div_mul_cancel₀ s hv.ne', ← hb]
    abel
  rcases lt_trichotomy s v with hlt | heq | hgt
  · exact False.elim (n6d M u t hau hcu hac hbt
      (aAb hs hlt hb hc))
  · apply M.be9
    have he := hb.trans ((congrArg (fun w : ℝ => w • r) heq).trans hc.symm)
    exact sub_left_injective he
  · exact False.elim (n6d M t u hat hbt hab hcu
      (aAb hv hgt hc hb))
theorem tdO (M : vE)
    (l : Plane →ᵃ[ℝ] ℝ) (hl : Function.Surjective l)
    (hM : M.tobzA.support ⊆ {z | 0 ≤ l z})
    (t u : M.Triangle) {a b : M.Vertex}
    (ha : a ∈ t.1) (hb : b ∈ t.1) (hau : a ∈ u.1) (hbu : b ∈ u.1)
    (hab : a ≠ b) (hal : l (M.position a) = 0) (hbl : l (M.position b) = 0) :
    t = u := by
  by_contra htu
  obtain ⟨d, hd0, hd1, hdr⟩ := cYZ M t ha hb hab
  obtain ⟨e, he0, he1, her⟩ := cYZ M u hau hbu hab
  have hdisj : Disjoint (interior (convexHull ℝ (range d)))
      (interior (convexHull ℝ (range e))) := by
    rw [hdr, her]
    exact fGf M t u htu hab ha hb hau hbu
  let q := AffineMap.lineMap (M.position a) (M.position b) (1 / 2 : ℝ)
  have ce7 : q ∈ openSegment ℝ (d 0) (d 1) := by
    rw [openSegment_eq_image_lineMap, hd0, hd1]
    exact ⟨1 / 2, by norm_num, rfl⟩
  have hint := kRw d e
    (hd0.trans he0.symm) (hd1.trans he1.symm)
    (fGc d e (hd0.trans he0.symm)
      (hd1.trans he1.symm) hdisj) ce7
  have aEo : q ∈ interior M.tobzA.support := interior_mono
    (union_subset (by rw [hdr]; exact aMZ M t)
      (by rw [her]; exact aMZ M u)) hint
  have h := interior_mono hM aEo
  change q ∈ interior (l ⁻¹' Ici (0 : ℝ)) at h
  rw [← (l.isOpenMap l.continuous_of_finiteDimensional hl).preimage_interior_eq_interior_preimage
    l.continuous_of_finiteDimensional, interior_Ici] at h
  have ajO : l q = 0 := by
    simp [q, AffineMap.apply_lineMap, hal, hbl]
  exact (ne_of_gt h) ajO
section tdP
variable {V : Type*} [Qd V] [Jd ℝ V]
  [Fact (Module.finrank ℝ V = 2)]
theorem tdQ
    (M : vE) (c : AffineBasis (Fin 3) ℝ Plane)
    (o : Orientation ℝ V (Fin 2)) (L : Plane →ₗ[ℝ] V)
    (hM : M.tobzA.support ⊆ {z | 0 ≤ c.coord 1 z ∧ 0 ≤ c.coord 2 z})
    (t : M.Triangle) {a b : M.Vertex} (ha : a ∈ t.1) (hb : b ∈ t.1)
    (hab : a ≠ b) (ha0 : M.position a = c 0)
    (hb1 : c.coord 1 (M.position b) = 0) (hb2 : 0 < c.coord 2 (M.position b)) :
    bOx M o L a b t =
      -((o.oangle (L (c 1 - c 0)) (L (c 2 - c 0))).sign : ℤ) := by
  let D := eJY M t a b ha hb hab
  have hD0 : D 0 = c 0 := (fGd M t a b ha hb hab).trans ha0
  have hD1 : D 1 = M.position b := gpy M t a b ha hb hab
  have hD2 : D 2 ∈ M.tobzA.support := by
    apply aMZ M t
    rw [← gpz M t a b ha hb hab]
    exact subset_convexHull ℝ _ (mem_range_self 2)
  have tdR := (hM hD2).1
  have h2pos : 0 < c.coord 1 (D 2) := by
    apply lt_of_le_of_ne tdR
    intro he
    have hzero : ∀ k : Fin 3, c.coord 1 (D k) = 0 := by
      intro k
      fin_cases k
      · rw [show D ⟨0, by decide⟩ = D 0 from rfl, hD0]
        simp
      · rw [show D ⟨1, by decide⟩ = D 1 from rfl, hD1]
        exact hb1
      · exact he.symm
    have heq : c.coord 1 = 0 := AffineMap.ext_on D.tot (by
      rintro z ⟨k, rfl⟩
      exact hzero k)
    have hh := congrArg (fun f : Plane →ᵃ[ℝ] ℝ => f (c 1)) heq
    simp at hh
  have hdir : M.position b - c 0 = c.coord 2 (M.position b) • (c 2 - c 0) := by
    rw [gpx c, hb1, zero_smul, zero_add]
  rw [kRr M o L t a b ha hb hab D (hD0.trans ha0.symm)
    (by exact hD1) (gpz M t a b ha hb hab)]
  rw [hD0, hD1, hdir, map_smul,
    o.oangle_smul_left_of_pos _ _ hb2, gpx c (D 2),
    map_add, map_smul, map_smul, add_comm,
    o.oangle_sign_smul_add_smul_right, sign_eq_one_iff.mpr h2pos, one_mul,
    o.oangle_rev, Real.Angle.sign_neg, SignType.coe_neg]
theorem tdS
    (M : vE) (c : AffineBasis (Fin 3) ℝ Plane)
    (h1 : M.aFJ (c.coord 1)) (h2 : M.aFJ (c.coord 2))
    (o : Orientation ℝ V (Fin 2)) (L : Plane →ₗ[ℝ] V) (a : M.Vertex)
    (aRV : M.position a ∈ interior M.tobzA.support)
    (ha0 : M.position a = c 0) :
    let N := M.amV (fun t => M.azs t ⊆
      {z | 0 ≤ c.coord 1 z ∧ 0 ≤ c.coord 2 z})
    let θ := o.oangle (L (c 1 - c 0)) (L (c 2 - c 0))
    let s := ∑ b : M.Vertex, ∑ t : N.Triangle,
      bOx N o L a b t •
        o.oangle (L (c 1 - c 0)) (L (M.position b - M.position a))
    s = 0 ∨ s = -((θ.sign : ℤ) • θ) := by
  let N := M.amV (fun t => M.azs t ⊆
    {z | 0 ≤ c.coord 1 z ∧ 0 ≤ c.coord 2 z})
  let θ := o.oangle (L (c 1 - c 0)) (L (c 2 - c 0))
  let φ : M.Vertex → Real.Angle := fun b =>
    o.oangle (L (c 1 - c 0)) (L (M.position b - M.position a))
  let edge : M.Vertex → Prop := fun b =>
    ∃ t : N.Triangle, a ∈ t.1 ∧ b ∈ t.1 ∧ a ≠ b ∧ c.coord 1 (M.position b) = 0
  have hN := n6c M (c.coord 1) (c.coord 2)
  have cGP (t : N.Triangle) {b : M.Vertex} (hb : b ∈ t.1) :
      0 ≤ c.coord 1 (M.position b) ∧ 0 ≤ c.coord 2 (M.position b) :=
    ((M.bOy _).mp t.2).2
      (subset_convexHull ℝ _ ⟨b, hb, rfl⟩)
  have fGk {b : M.Vertex} (hb1 : c.coord 1 (M.position b) = 0) :
      M.position b - M.position a = c.coord 2 (M.position b) • (c 2 - c 0) := by
    rw [ha0, gpx c, hb1, zero_smul, zero_add]
  have hbpos (t : N.Triangle) {b : M.Vertex} (hb : b ∈ t.1)
      (hab : a ≠ b) (hb1 : c.coord 1 (M.position b) = 0) :
      0 < c.coord 2 (M.position b) := by
    apply lt_of_le_of_ne (cGP t hb).2
    intro he
    have hh := fGk hb1
    rw [← he, zero_smul, sub_eq_zero] at hh
    exact hab (M.be9 hh.symm)
  have hsurj : Function.Surjective (c.coord 1) := by
    intro r
    refine ⟨AffineMap.lineMap (c 0) (c 1) r, ?_⟩
    simp [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring]
  have hunique {b d : M.Vertex} (hb : edge b) (hd : edge d) : b = d := by
    obtain ⟨t, hat, hbt, hab, hb1⟩ := hb
    obtain ⟨u, hau, hdu, had, hd1⟩ := hd
    exact tdN N t u hat hbt hab hau hdu had
      (hbpos t hbt hab hb1) (hbpos u hdu had hd1) (fGk hb1) (fGk hd1)
  have hterm {b : M.Vertex} (hb : edge b) :
      (∑ t : N.Triangle, bOx N o L a b t • φ b) =
        -((θ.sign : ℤ) • θ) := by
    obtain ⟨t, hat, hbt, hab, hb1⟩ := hb
    have hp := hbpos t hbt hab hb1
    have hφ : φ b = θ := by
      dsimp only [φ, θ]
      rw [fGk hb1, map_smul, o.oangle_smul_right_of_pos _ _ hp]
    rw [Finset.sum_eq_single t]
    · rw [tdQ N c o L hN t hat hbt hab ha0 hb1 hp,
        hφ, neg_smul]
    · intro u _ hut
      rw [bOx]
      split_ifs with h
      · exact False.elim (hut (tdO N (c.coord 1) hsurj
          (fun _ hz => (hN hz).1) u t h.1 h.2.1 hat hbt hab
          (by change c.coord 1 (M.position a) = 0; rw [ha0]; simp) hb1))
      · exact zero_smul _ _
    · exact fun ht => False.elim (ht (Finset.mem_univ t))
  have hzero {b : M.Vertex} (hb : ¬edge b) :
      (∑ t : N.Triangle, bOx N o L a b t • φ b) = 0 := by
    by_cases aXV : ∃ t : N.Triangle, a ∈ t.1 ∧ b ∈ t.1 ∧ a ≠ b
    · obtain ⟨t, hat, hbt, hab⟩ := aXV
      have hb1 : c.coord 1 (M.position b) ≠ 0 := fun h => hb ⟨t, hat, hbt, hab, h⟩
      by_cases hb2 : c.coord 2 (M.position b) = 0
      · have hφ : φ b = 0 := by
          dsimp only [φ]
          rw [ha0, gpx c (M.position b), hb2, zero_smul,
            add_zero, map_smul]
          exact o.oangle_smul_right_self_of_nonneg _ (cGP t hbt).1
        simp only [hφ, smul_zero, Finset.sum_const_zero]
      · obtain ⟨u, hut, hau, hbu⟩ := tdM
          M (c.coord 1) (c.coord 2) h1 h2 t hat hbt hab aRV
          (by rw [ha0]; simp) (by rw [ha0]; simp)
          (lt_of_le_of_ne (cGP t hbt).1 hb1.symm)
          (lt_of_le_of_ne (cGP t hbt).2 (Ne.symm hb2))
        rw [← Finset.sum_smul, n5F
          N o L hab t u hut.symm hat hbt hau hbu, zero_smul]
    · apply Finset.sum_eq_zero
      intro t _
      rw [bOx, dif_neg (fun h => aXV ⟨t, h⟩), zero_smul]
  change (∑ b : M.Vertex, ∑ t : N.Triangle, bOx N o L a b t • φ b) = 0 ∨
    (∑ b : M.Vertex, ∑ t : N.Triangle, bOx N o L a b t • φ b) =
      -((θ.sign : ℤ) • θ)
  by_cases hex : ∃ b, edge b
  · obtain ⟨b, hb⟩ := hex
    right
    rw [Finset.sum_eq_single b]
    · exact hterm hb
    · intro d _ hdb
      exact hzero (fun hd => hdb (hunique hd hb))
    · exact fun h => False.elim (h (Finset.mem_univ b))
  · left
    exact Finset.sum_eq_zero fun b _ => hzero (fun hb => hex ⟨b, hb⟩)
theorem tdT
    (M : vE) (c : AffineBasis (Fin 3) ℝ Plane)
    (h1 : M.aFJ (c.coord 1)) (h2 : M.aFJ (c.coord 2))
    (o : Orientation ℝ V (Fin 2)) (L : Plane →ₗ[ℝ] V) (hL : Function.Injective L)
    (a : M.Vertex) (aRV : M.position a ∈ interior M.tobzA.support)
    (ha0 : M.position a = c 0) :
    let N := M.amV (fun t => M.azs t ⊆
      {z | 0 ≤ c.coord 1 z ∧ 0 ≤ c.coord 2 z})
    ((∑ t : N.Triangle, crH N L a t : ℝ) : Real.Angle) = 0 ∨
      ((∑ t : N.Triangle, crH N L a t : ℝ) : Real.Angle) =
        (InnerProductGeometry.angle (L (c 1 - c 0)) (L (c 2 - c 0)) : Real.Angle) := by
  let N := M.amV (fun t => M.azs t ⊆
    {z | 0 ≤ c.coord 1 z ∧ 0 ≤ c.coord 2 z})
  have hne (i : Fin 3) (hi : i ≠ 0) : L (c i - c 0) ≠ 0 := by
    intro h
    have he := hL (h.trans (map_zero L).symm)
    exact hi (c.ind.injective (sub_eq_zero.mp he))
  have heq : ((∑ t : N.Triangle, crH N L a t : ℝ) : Real.Angle) =
      -(∑ b : M.Vertex, ∑ t : N.Triangle, bOx N o L a b t •
        o.oangle (L (c 1 - c 0)) (L (M.position b - M.position a))) := by
    have hcoe : ((∑ t : N.Triangle, crH N L a t : ℝ) : Real.Angle) =
        ∑ t : N.Triangle, (crH N L a t : Real.Angle) :=
      map_sum Real.Angle.coeHom _ _
    rw [hcoe]
    simp_rw [n5E N o L hL a _
      (L (c 1 - c 0)) (hne 1 (by decide))]
    rw [Finset.sum_neg_distrib, Finset.sum_comm]
    rfl
  have hangle := n5B o (hne 1 (by decide))
    (hne 2 (by decide)) (kRq L hL c)
  rcases tdS M c h1 h2 o L a aRV ha0
    with hz | hθ
  · exact Or.inl (heq.trans (by rw [hz, neg_zero]))
  · exact Or.inr (heq.trans (by rw [hθ, neg_neg, ← hangle]))
end tdP
section tdU
variable {S : Type*} [Qb S]
  [Qg (Qa ℝ (Fin 2)) S] [Qi (𝓡 2) ∞ S]
theorem tdV
    (M : vE) (c : AffineBasis (Fin 3) ℝ Plane)
    (h1 : M.aFJ (c.coord 1)) (h2 : M.aFJ (c.coord 2))
    {q : Plane} (hq : q ∈ interior M.tobzA.support) :
    (M.amV (fun t => M.azs t ⊆
      {z | 0 ≤ c.coord 1 z ∧ 0 ≤ c.coord 2 z})).tobzA.support =ᶠ[𝓝 q]
        {z | 0 ≤ c.coord 1 z ∧ 0 ≤ c.coord 2 z} := by
  let v := (c 1 - c 0) + (c 2 - c 0)
  have hv (i : Fin 3) (hi : i = 1 ∨ i = 2) : 0 < (c.coord i).linear v := by
    have he (k : Fin 3) : (c.coord i).linear (c k - c 0) =
        c.coord i (c k) - c.coord i (c 0) := (c.coord i).linearMap_vsub _ _
    dsimp only [v]
    rw [map_add, he 1, he 2]
    rcases hi with rfl | rfl <;> norm_num [AffineBasis.coord_apply, Fin.ext_iff]
  exact tdL M (c.coord 1) (c.coord 2)
    h1 h2 (hv 1 (Or.inl rfl)) (hv 2 (Or.inr rfl)) hq
theorem tdW
    (g : RiemannianMetric 2 S) (F : Qk Plane S)
    (M : vE) (P Q : Finset M.Vertex → Prop)
    [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ t ∈ M.triangles, P t → Q t) (x : S) :
    afF g F (M.amV P) x ≤
      afF g F (M.amV Q) x := by
  rw [fbB,
    fbB]
  apply Finset.sum_le_sum
  intro t _
  have hn : 0 ≤ ∑ k : Fin 3, if F (acE M t k) = x then
      au8 g F (acE M t) k else 0 := by
    apply Finset.sum_nonneg
    intro k _
    split_ifs
    · exact Real.arccos_nonneg _
    · rfl
  by_cases hp : P t.1
  · simp only [hp, hPQ t.1 t.2 hp, if_true, le_refl]
  · simp only [hp, if_false]
    split_ifs <;> first | exact hn | exact le_refl 0
theorem tdX
    (g : RiemannianMetric 2 S) (F : OpenPartialHomeomorph Plane S)
    (b c : AffineBasis (Fin 3) ℝ Plane) (lines : List (Plane →ᵃ[ℝ] ℝ))
    (h1 : ((vE.single b b.ind).ac7 lines).aFJ (c.coord 1))
    (h2 : ((vE.single b b.ind).ac7 lines).aFJ (c.coord 2))
    (hF : ContMDiffOn (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : ContMDiffOn (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hb : convexHull ℝ (range b) ⊆ F.source)
    (u : ((vE.single b b.ind).ac7 lines).Triangle)
    (a : ((vE.single b b.ind).ac7 lines).Vertex) (hau : a ∈ u.1)
    (aRV : ((vE.single b b.ind).ac7 lines).position a ∈
      interior (convexHull ℝ (range b)))
    (ha0 : ((vE.single b b.ind).ac7 lines).position a = c 0) :
    let M := (vE.single b b.ind).ac7 lines
    afF g F (M.amV (fun t => M.azs t ⊆
      {z | 0 ≤ c.coord 1 z ∧ 0 ≤ c.coord 2 z})) (F (M.position a)) =
      g.agT (F (M.position a))
        ((mfderiv (𝓡 2) (𝓡 2) F (M.position a)) (c 1 - c 0))
        ((mfderiv (𝓡 2) (𝓡 2) F (M.position a)) (c 2 - c 0)) := by
  let M := (vE.single b b.ind).ac7 lines
  let N := M.amV (fun t => M.azs t ⊆
    {z | 0 ≤ c.coord 1 z ∧ 0 ≤ c.coord 2 z})
  have hM : M.tobzA.support ⊆ F.source := by
    simpa only [M, vE.bxH, vE.bH4] using hb
  have hai : M.position a ∈ interior M.tobzA.support := by
    simpa only [M, vE.bxH, vE.bH4] using aRV
  have ha : M.position a ∈ F.source := hM (interior_subset hai)
  have hal : c.coord 1 (M.position a) = 0 := by rw [ha0]; simp
  have ham : c.coord 2 (M.position a) = 0 := by rw [ha0]; simp
  let v := (c 1 - c 0) + (c 2 - c 0)
  have hv (i : Fin 3) (hi : i = 1 ∨ i = 2) : 0 < (c.coord i).linear v := by
    have he (k : Fin 3) : (c.coord i).linear (c k - c 0) =
        c.coord i (c k) - c.coord i (c 0) := (c.coord i).linearMap_vsub _ _
    dsimp only [v]
    rw [map_add, he 1, he 2]
    rcases hi with rfl | rfl <;> norm_num [AffineBasis.coord_apply, Fin.ext_iff]
  have hmem := kRH M (c.coord 1) (c.coord 2)
    h1 h2 (hv 1 (Or.inl rfl)) (hv 2 (Or.inr rfl)) hai hal.ge ham.ge
  rw [vE.toPlaneComplex_support] at hmem
  obtain ⟨t, ht, hat⟩ := mem_iUnion₂.mp hmem
  let tM : M.Triangle := ⟨t, ((M.bOy _).mp ht).1⟩
  have tdY : a ∈ t := gpA M tM u hau
    (by rw [aJD]; exact hat)
  have hpos := kRt g F N a ⟨t, ht⟩ tdY
    hF hFi ((fGg M _).trans hM)
  have hsurj : Function.Surjective (c.coord 1) := by
    intro r
    exact ⟨AffineMap.lineMap (c 0) (c 1) r, by
      simp [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring]⟩
  have kF := n5J
    g F b lines (c.coord 1) hsurj h1 hF hFi hb u a hau aRV hal
  have hle : afF g F N (F (M.position a)) ≤ Real.pi := by
    rw [← kF]
    exact tdW g F M _ _
      (fun _ _ h _ hz => (h hz).1) _
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 2) : S → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let p := F (M.position a)
  let : Fact (Module.finrank ℝ (TangentSpace (𝓡 2) p) = 2) := ⟨finrank_euclideanSpace_fin⟩
  let o : Orientation ℝ (TangentSpace (𝓡 2) p) (Fin 2) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation
  let L : Plane →ₗ[ℝ] TangentSpace (𝓡 2) p :=
    (mfderiv (𝓡 2) (𝓡 2) F (M.position a)).toLinearMap
  have hL : Function.Injective L :=
    (show F.MDifferentiable (𝓡 2) (𝓡 2) from
      ⟨hF.mdifferentiableOn (by simp), hFi.mdifferentiableOn (by simp)⟩).mfderiv_injective ha
  have heq := n5G g F N a hF
    ((fGg M _).trans hM) ha
  change afF g F N (F (M.position a)) =
    ∑ t : N.Triangle, crH N L a t at heq
  have hcoe := tdT M c h1 h2 o L hL a hai ha0
  change ((∑ t : N.Triangle, crH N L a t : ℝ) : Real.Angle) = 0 ∨
    ((∑ t : N.Triangle, crH N L a t : ℝ) : Real.Angle) =
      (InnerProductGeometry.angle (L (c 1 - c 0)) (L (c 2 - c 0)) : Real.Angle) at hcoe
  rw [← heq] at hcoe
  change 0 < afF g F N (F (M.position a)) at hpos
  have azW := Real.Angle.toReal_coe_eq_self_iff.mpr
    (show -Real.pi < afF g F N (F (M.position a)) ∧
      afF g F N (F (M.position a)) ≤ Real.pi from
      ⟨(neg_lt_zero.mpr Real.pi_pos).trans hpos, hle⟩)
  have hθ := kRq L hL c
  have dk2 := Real.Angle.toReal_coe_eq_self_iff.mpr
    ⟨(neg_lt_zero.mpr Real.pi_pos).trans hθ.1, hθ.2.le⟩
  change afF g F N (F (M.position a)) = _
  rw [jl4]
  rcases hcoe with hz | he
  · have h := congrArg Real.Angle.toReal hz
    rw [azW, Real.Angle.toReal_zero] at h
    exact False.elim (hpos.ne' h)
  · have h := congrArg Real.Angle.toReal he
    rw [azW, dk2] at h
    exact h
theorem tdZ
    (g : RiemannianMetric 2 S) (F : OpenPartialHomeomorph Plane S)
    (b c : AffineBasis (Fin 3) ℝ Plane) (lines : List (Plane →ᵃ[ℝ] ℝ))
    (P : Finset ((vE.single b b.ind).ac7 lines).Vertex → Prop)
    (h1 : ((vE.single b b.ind).ac7 lines).aFJ (c.coord 1))
    (h2 : ((vE.single b b.ind).ac7 lines).aFJ (c.coord 2))
    (hF : ContMDiffOn (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : ContMDiffOn (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hb : convexHull ℝ (range b) ⊆ F.source)
    (u : ((vE.single b b.ind).ac7 lines).Triangle)
    (a : ((vE.single b b.ind).ac7 lines).Vertex) (hau : a ∈ u.1)
    (aRV : ((vE.single b b.ind).ac7 lines).position a ∈
      interior (convexHull ℝ (range b)))
    (ha0 : ((vE.single b b.ind).ac7 lines).position a = c 0)
    (hP : (((vE.single b b.ind).ac7 lines).amV P).tobzA.support
      =ᶠ[𝓝 (((vE.single b b.ind).ac7 lines).position a)]
        {z | 0 ≤ c.coord 1 z ∧ 0 ≤ c.coord 2 z}) :
    let M := (vE.single b b.ind).ac7 lines
    afF g F (M.amV P) (F (M.position a)) =
      g.agT (F (M.position a))
        ((mfderiv (𝓡 2) (𝓡 2) F (M.position a)) (c 1 - c 0))
        ((mfderiv (𝓡 2) (𝓡 2) F (M.position a)) (c 2 - c 0)) := by
  let M := (vE.single b b.ind).ac7 lines
  have hM : M.tobzA.support ⊆ F.source := by
    simpa only [M, vE.bxH, vE.bH4] using hb
  have hai : M.position a ∈ interior M.tobzA.support := by
    simpa only [M, vE.bxH, vE.bH4] using aRV
  have bOz := tdV M c h1 h2 hai
  have a7D := n5P
    g F M P (fun t => M.azs t ⊆ {z | 0 ≤ c.coord 1 z ∧ 0 ≤ c.coord 2 z})
    hM (hM (interior_subset hai)) (hP.trans bOz.symm)
  change afF g F (M.amV P) (F (M.position a)) = _
  rw [a7D]
  exact tdX
    g F b c lines h1 h2 hF hFi hb u a hau aRV ha0
theorem tcX
    (g : RiemannianMetric 2 S) (F : OpenPartialHomeomorph Plane S)
    (b c : AffineBasis (Fin 3) ℝ Plane) (lines : List (Plane →ᵃ[ℝ] ℝ))
    (P : Finset ((vE.single b b.ind).ac7 lines).Vertex → Prop)
    (h1 : ((vE.single b b.ind).ac7 lines).aFJ (c.coord 1))
    (h2 : ((vE.single b b.ind).ac7 lines).aFJ (c.coord 2))
    (hF : ContMDiffOn (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : ContMDiffOn (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hsource : (((vE.single b b.ind).ac7 lines).amV P).tobzA.support ⊆
      F.source)
    (u : (((vE.single b b.ind).ac7 lines).amV P).Triangle)
    (a : (((vE.single b b.ind).ac7 lines).amV P).Vertex)
    (hau : a ∈ u.1)
    (aRV : (((vE.single b b.ind).ac7 lines).amV P).position a ∈
      interior (convexHull ℝ (range b)))
    (ha0 : (((vE.single b b.ind).ac7 lines).amV P).position a = c 0)
    (hlocal : (((vE.single b b.ind).ac7 lines).amV P).tobzA.support
      =ᶠ[𝓝 ((((vE.single b b.ind).ac7 lines).amV P).position a)]
        {z | 0 ≤ c.coord 1 z ∧ 0 ≤ c.coord 2 z}) :
    let M := ((vE.single b b.ind).ac7 lines).amV P
    afF g F M (F (M.position a)) =
      g.agT (F (M.position a))
        ((mfderiv (𝓡 2) (𝓡 2) F (M.position a)) (c 1 - c 0))
        ((mfderiv (𝓡 2) (𝓡 2) F (M.position a)) (c 2 - c 0)) := by
  let M := (vE.single b b.ind).ac7 lines
  let q := (M.amV P).position a
  have hq : q ∈ F.source := by
    apply hsource
    apply aMZ (M.amV P) u
    rw [aJD]
    exact subset_convexHull ℝ _ ⟨a, hau, rfl⟩
  let G := fbD g F hF hFi q hq
  have ayv := tdZ
    G (OpenPartialHomeomorph.refl Plane) b c lines P h1 h2 contMDiffOn_id contMDiffOn_id
    (by simp) (gpG M P u).1 a hau aRV ha0 hlocal
  change afF g F (M.amV P) (F q) = _
  rw [gpI g F hF hFi q hq _ hsource]
  change afF G (OpenPartialHomeomorph.refl Plane)
    (M.amV P) q = _ at ayv
  rw [ayv]
  change G.agT q ((mfderiv (𝓡 2) (𝓡 2) id q) (c 1 - c 0))
    ((mfderiv (𝓡 2) (𝓡 2) id q) (c 2 - c 0)) = _
  rw [mfderiv_id]
  simp only [G, RiemannianMetric.agT,
    kRB, map_smul, smul_apply]
  rfl
end tdU
end PoincareMT.Topology.Surface
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface
theorem tdy (M : vE) (t : M.Triangle)
    {q : Plane} (hq : q ∈ frontier (convexHull ℝ (range (acE M t))))
    (hnew : q ∉ range (acE M t)) :
    ∃ a ∈ t.1, ∃ b ∈ t.1, a ≠ b ∧ q ∈ openSegment ℝ (M.position a) (M.position b) := by
  rw [dyu] at hq
  obtain ⟨k, hk⟩ := mem_iUnion.mp hq
  rw [affineSegment_eq_segment] at hk
  have hopen := mem_openSegment_of_ne_left_right
    (fun h => hnew ⟨k.succAbove 0, h⟩) (fun h => hnew ⟨k.succAbove 1, h⟩) hk
  obtain ⟨a, ha, hea⟩ : acE M t (k.succAbove 0) ∈ M.position '' (t.1 : Set M.Vertex) := by
    rw [← aJD]
    exact mem_range_self _
  obtain ⟨b, hb, heb⟩ : acE M t (k.succAbove 1) ∈ M.position '' (t.1 : Set M.Vertex) := by
    rw [← aJD]
    exact mem_range_self _
  refine ⟨a, ha, b, hb, ?_, ?_⟩
  · intro heq
    have hidx := (acE M t).ind.injective (hea.symm.trans (heq ▸ heb))
    have h01 : (0 : Fin 2) = 1 := Fin.succAbove_right_injective hidx
    norm_num at h01
  · simpa only [hea, heb] using hopen
theorem tdz (M : vE) (t : M.Triangle)
    {a b : M.Vertex} (ha : a ∈ t.1) (hb : b ∈ t.1) (hab : a ≠ b)
    {q : Plane} (hq : q ∈ openSegment ℝ (M.position a) (M.position b)) (u : M.Triangle) :
    q ∈ convexHull ℝ (range (acE M u)) ↔ a ∈ u.1 ∧ b ∈ u.1 := by
  constructor
  · exact jl2 M t u ha hb hab hq
  · rintro ⟨hau, hbu⟩
    apply (convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ ?_) (subset_convexHull ℝ _ ?_)
      (openSegment_subset_segment ℝ _ _ hq)
    · rw [aJD]
      exact ⟨a, hau, rfl⟩
    · rw [aJD]
      exact ⟨b, hbu, rfl⟩
theorem tdA
    (M : vE) (t u : M.Triangle) (htu : t ≠ u)
    {a b : M.Vertex} (ha : a ∈ t.1) (hb : b ∈ t.1) (hab : a ≠ b)
    (hau : a ∈ u.1) (hbu : b ∈ u.1) {q : Plane}
    (hq : q ∈ openSegment ℝ (M.position a) (M.position b)) :
    q ∈ interior M.tobzA.support := by
  obtain ⟨c, hc0, hc1, dyv⟩ := cYZ M t ha hb hab
  obtain ⟨d, hd0, hd1, ht8⟩ := cYZ M u hau hbu hab
  have h0 := hc0.trans hd0.symm
  have h1 := hc1.trans hd1.symm
  have hdisj : Disjoint (interior (convexHull ℝ (range c)))
      (interior (convexHull ℝ (range d))) := by
    rw [dyv, ht8]
    exact fGf M t u htu hab ha hb hau hbu
  apply interior_mono (union_subset ?_ ?_)
    (kRw c d h0 h1
      (fGc c d h0 h1 hdisj)
      (by simpa only [hc0, hc1] using hq))
  · rw [dyv]
    exact aMZ M t
  · rw [ht8]
    exact aMZ M u
theorem tdB (M : vE) (t : M.Triangle)
    {a b : M.Vertex} (ha : a ∈ t.1) (hb : b ∈ t.1) (hab : a ≠ b)
    {q : Plane} (hq : q ∈ openSegment ℝ (M.position a) (M.position b)) :
    (Finset.univ.filter fun u : M.Triangle =>
      q ∈ convexHull ℝ (range (acE M u))).card =
        if q ∈ interior M.tobzA.support then 2 else 1 := by
  simp only [tdz M t ha hb hab hq]
  split_ifs with hi
  · apply le_antisymm (kRs M hab)
    obtain ⟨u, hut, hau, hbu⟩ := kRo M t ha hb hab hq hi
    have hsub : ({t, u} : Finset M.Triangle) ⊆
        Finset.univ.filter (fun v : M.Triangle => a ∈ v.1 ∧ b ∈ v.1) := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hb⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hau, hbu⟩
    simpa only [Finset.card_pair hut.symm] using Finset.card_le_card hsub
  · have heq : Finset.univ.filter (fun u : M.Triangle => a ∈ u.1 ∧ b ∈ u.1) = {t} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hau, hbu⟩
        by_contra hut
        exact hi (tdA M t u (Ne.symm hut) ha hb hab hau hbu hq)
      · rintro rfl
        exact ⟨ha, hb⟩
    rw [heq, Finset.card_singleton]
variable {S : Type*} [Qb S]
  [Qg (Qa ℝ (Fin 2)) S] [Qi (𝓡 2) ∞ S]
theorem tdC
    (g : RiemannianMetric 2 S) (F : Qk Plane S)
    (M : vE) (hF : Qe (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qe (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hM : M.tobzA.support ⊆ F.source)
    (lines : M.Triangle → List (Plane →ᵃ[ℝ] ℝ)) (t : M.Triangle) {q : Plane}
    (hq : q ∈ interior (convexHull ℝ (range (acE M t))))
    (aTk : ∃ (u : ((vE.single (acE M t)
        (acE M t).ind).ac7 (lines t)).Triangle)
      (v : ((vE.single (acE M t)
        (acE M t).ind).ac7 (lines t)).Vertex),
      v ∈ u.1 ∧ ((vE.single (acE M t)
        (acE M t).ind).ac7 (lines t)).position v = q) :
    (∑ u : M.Triangle, afF g F
      ((vE.single (acE M u) (acE M u).ind).ac7 (lines u))
      (F q)) = 2 * Real.pi := by
  have aWh := hM (aMZ M t (interior_subset hq))
  rw [Finset.sum_eq_single t]
  · obtain ⟨u, v, hv, hpos⟩ := aTk
    rw [← hpos]
    apply gpv g F _ _ hF hFi
      ((aMZ M t).trans hM) u v hv
    simpa only [vE.bxH, vE.bH4, hpos] using hq
  · intro u _ hut
    apply kRE
    rintro ⟨z, hz, heq⟩
    have hzq := F.injOn (hM (aMZ M u hz)) aWh heq
    subst z
    exact (n58 M t u (Ne.symm hut) ⟨interior_subset hq, hz⟩).2 hq
  · simp
theorem n3m
    (g : RiemannianMetric 2 S) (F : Qk Plane S)
    (M : vE) (hF : Qe (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qe (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hM : M.tobzA.support ⊆ F.source)
    (lines : M.Triangle → List (Plane →ᵃ[ℝ] ℝ)) {q : Plane}
    (hq : q ∈ M.tobzA.support)
    (hnew : ∀ t : M.Triangle, q ∉ range (acE M t))
    (aTk : ∀ t : M.Triangle, q ∈ convexHull ℝ (range (acE M t)) →
      ∃ (u : ((vE.single (acE M t)
          (acE M t).ind).ac7 (lines t)).Triangle)
        (v : ((vE.single (acE M t)
          (acE M t).ind).ac7 (lines t)).Vertex),
        v ∈ u.1 ∧ ((vE.single (acE M t)
          (acE M t).ind).ac7 (lines t)).position v = q) :
    (∑ t : M.Triangle, afF g F
      ((vE.single (acE M t) (acE M t).ind).ac7 (lines t))
      (F q)) = if q ∈ interior M.tobzA.support then 2 * Real.pi else Real.pi := by
  by_cases hi : ∃ t : M.Triangle, q ∈ interior (convexHull ℝ (range (acE M t)))
  · obtain ⟨t, ht⟩ := hi
    rw [if_pos (interior_mono (aMZ M t) ht)]
    exact tdC g F M hF hFi hM lines t ht
      (aTk t (interior_subset ht))
  · have d4A (t : M.Triangle) : q ∉ interior (convexHull ℝ (range (acE M t))) :=
      fun ht => hi ⟨t, ht⟩
    have eJ2 (t : M.Triangle) : afF g F
        ((vE.single (acE M t) (acE M t).ind).ac7 (lines t))
        (F q) = if q ∈ convexHull ℝ (range (acE M t)) then Real.pi else 0 := by
      split_ifs with ht
      · obtain ⟨u, v, hv, hpos⟩ := aTk t ht
        rw [← hpos]
        exact jme g F _ _ hF hFi
          ((aMZ M t).trans hM) u v hv
          (hpos ▸ d4A t) (hpos ▸ hnew t)
      · apply kRE
        rintro ⟨z, hz, heq⟩
        exact ht (F.injOn (hM (aMZ M t hz)) (hM hq) heq ▸ hz)
    simp_rw [eJ2]
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [← dNN] at hq
    obtain ⟨t, ht⟩ := mem_iUnion.mp hq
    obtain ⟨a, ha, b, hb, hab, u6⟩ := tdy M t
      ⟨subset_closure ht, d4A t⟩ (hnew t)
    rw [tdB M t ha hb hab u6]
    split_ifs <;> norm_num
theorem tbS
    (g : RiemannianMetric 2 S) (F : Qk Plane S)
    (M : vE) (hF : Qe (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qe (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hM : M.tobzA.support ⊆ F.source)
    (lines : M.Triangle → List (Plane →ᵃ[ℝ] ℝ))
    (ayv : ∀ (t : M.Triangle) (v : M.Vertex), v ∈ t.1 →
      M.position v ∈ interior M.tobzA.support →
      afF g F M (F (M.position v)) = 2 * Real.pi)
    {q : Plane} (hq : q ∈ interior M.tobzA.support)
    (aTk : ∀ t : M.Triangle, q ∈ convexHull ℝ (range (acE M t)) →
      ∃ (u : ((vE.single (acE M t)
          (acE M t).ind).ac7 (lines t)).Triangle)
        (v : ((vE.single (acE M t)
          (acE M t).ind).ac7 (lines t)).Vertex),
        v ∈ u.1 ∧ ((vE.single (acE M t)
          (acE M t).ind).ac7 (lines t)).position v = q) :
    (∑ t : M.Triangle, afF g F
      ((vE.single (acE M t) (acE M t).ind).ac7 (lines t))
      (F q)) = 2 * Real.pi := by
  by_cases hold : ∃ t : M.Triangle, q ∈ range (acE M t)
  · obtain ⟨t, ht⟩ := hold
    rw [aJD] at ht
    obtain ⟨v, hv, rfl⟩ := ht
    rw [n5m g F M hF hFi hM lines t v hv]
    exact ayv t v hv hq
  · rw [n3m g F M hF hFi hM lines (interior_subset hq)
      (fun t ht => hold ⟨t, ht⟩) aTk, if_pos hq]
end PoincareMT.Topology.Surface
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf Poincare.Topology.Plane.Triangles
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface.awe
variable {S : Type*} [Qb S] [T2Space S]
  [Qg Plane S] [Qi (𝓡 2) ∞ S]
  (T : awe (M := S))
omit [T2Space S] in
theorem kQX (e : T.decomposition.ajr) (terminal : Bool) :
    (if terminal then 1 - T.cut e terminal else T.cut e terminal) ∈ Ioo (0 : ℝ) 1 := by
  have h := T.ceZ e terminal
  cases terminal <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    constructor <;> linarith [h.1, h.2]
omit [T2Space S] in
theorem n4o (e : T.decomposition.ajr) (terminal : Bool) :
    T.decomposition.ahk e terminal (T.cut e terminal) ∈
      acU T.decomposition.centers T.decomposition.radius := by
  rw [← T.decomposition.cGI]
  apply mem_iUnion.mpr
  exact ⟨e, mem_image_of_mem _ (Ioo_subset_Icc_self (T.kQX e terminal))⟩
omit [T2Space S] in
theorem tai (e : T.decomposition.ajr) (terminal : Bool)
    (p : T.decomposition.aoB) (i : Fin (T.graphs p).count)
    (hq : T.decomposition.ahk e terminal (T.cut e terminal) ∈
      (T.bands p i).faces.carrier) :
    p.1.2 = e ∧ (if terminal then i = (T.graphs p).asR else i = (T.graphs p).asn) := by
  have fq := T.n4o e terminal
  have sW : T.decomposition.ahk e terminal (T.cut e terminal) ∈
      (T.decomposition.edge p.1.2.1 p.1.2.2).map ''
        Icc ((T.graphs p).cut i.castSucc) ((T.graphs p).cut i.succ) := by
    rw [← T.rE_boundary p i]
    exact ⟨hq, fq⟩
  obtain ⟨t, ht, hte⟩ := sW
  have bCe := (T.graphs p).eJM i ht
  have he : p.1.2 = e := by
    by_contra hne
    have nZ := (T.decomposition.fbo p.1.2 e hne
      ⟨⟨t, Ioo_subset_Icc_self bCe, hte⟩,
        mem_image_of_mem _ (Ioo_subset_Icc_self (T.kQX e terminal))⟩).1
    rcases nZ with hzero | hone
    · have htz := T.decomposition.bzX p.1.2.1 p.1.2.2
        (Ioo_subset_Icc_self bCe) (by norm_num : (0 : ℝ) ∈ Icc 0 1) (hte.trans hzero)
      linarith [bCe.1]
    · have hto := T.decomposition.bzX p.1.2.1 p.1.2.2
        (Ioo_subset_Icc_self bCe) (by norm_num : (1 : ℝ) ∈ Icc 0 1) (hte.trans hone)
      linarith [bCe.2]
  refine ⟨he, ?_⟩
  subst e
  have b0g : t = if terminal then 1 - T.cut p.1.2 terminal else T.cut p.1.2 terminal :=
    T.decomposition.bzX p.1.2.1 p.1.2.2 (Ioo_subset_Icc_self bCe)
      (Ioo_subset_Icc_self (T.kQX p.1.2 terminal)) hte
  rw [b0g] at ht
  cases terminal
  · simp only [Bool.false_eq_true, ↓reduceIte] at ht ⊢
    have j8 : (T.graphs p).cut i.castSucc = (T.graphs p).cut 0 :=
      le_antisymm (by simpa only [(T.graphs p).aJ7] using ht.1)
        ((T.graphs p).aof.monotone (Fin.zero_le _))
    have hi := (T.graphs p).aof.injective j8
    apply Fin.ext
    simpa only [Fin.val_castSucc, Fin.val_zero,
      afO.aGE.asn] using congrArg Fin.val hi
  · simp only [↓reduceIte] at ht ⊢
    have j8 : (T.graphs p).cut i.succ = (T.graphs p).cut (Fin.last (T.graphs p).count) :=
      le_antisymm ((T.graphs p).aof.monotone (Fin.le_last _))
        (by simpa only [(T.graphs p).aId] using ht.2)
    have hi := (T.graphs p).aof.injective j8
    apply Fin.ext
    have hiv := congrArg Fin.val hi
    change i.val = (T.graphs p).count - 1
    simp only [Fin.val_succ, Fin.val_last] at hiv
    omega
omit [T2Space S] in
theorem taj (g : RiemannianMetric 2 S)
    (e : T.decomposition.ajr) (terminal : Bool) (R : T.decomposition.regions)
    (t : (T.refined.mesh R).Triangle) :
    afF g (T.a7z (.inr (.inr ⟨R, t⟩)))
      (T.refinement.mesh (.inr (.inr ⟨R, t⟩)))
      (T.decomposition.ahk e terminal (T.cut e terminal)) = 0 := by
  apply d4n
  rintro ⟨z, hz, hez⟩
  rw [(T.refinement.subdivision (.inr (.inr ⟨R, t⟩))).support] at hz
  have wD := T.refined.cYP R
    ⟨z, aMZ (T.refined.mesh R) t hz, hez⟩
  exact connectedComponentIn_subset _ _ wD (T.n4o e terminal)
omit [T2Space S] in
theorem n2N (e : T.decomposition.ajr) :
    Function.Injective (T.aTl e) := by
  intro a b h
  have hh := congrArg (fun p : T.decomposition.aoB => p.1.1) h
  cases a <;> cases b <;> simp_all [aTl, T.decomposition.eJU e,
    (T.decomposition.eJU e).symm]
omit [T2Space S] in
theorem n2O (e : T.decomposition.ajr)
    (p : T.decomposition.aoB) (he : p.1.2 = e) :
    ∃ side, T.aTl e side = p := by
  rcases p.2 with hleft | hright
  · refine ⟨true, Subtype.ext (Prod.ext ?_ he.symm)⟩
    simpa only [aTl, ↓reduceIte, he] using hleft.symm
  · refine ⟨false, Subtype.ext (Prod.ext ?_ he.symm)⟩
    simpa only [aTl, Bool.false_eq_true, ↓reduceIte, he] using hright.symm
theorem kQM (e : T.decomposition.ajr) (terminal : Bool) :
    ∃ s : Bool × Bool, T.decomposition.ahk e terminal (T.cut e terminal) ∈
      ((T.caps (T.decomposition.afi e terminal)).face s).carrier := by
  cases terminal
  · exact ⟨(T.aRS (T.aTl e false)).ab0,
      (T.aRS (T.aTl e false)).fbw⟩
  · exact ⟨(T.aRT (T.aTl e false)).ab0,
      (T.aRT (T.aTl e false)).fbw⟩
theorem tak (g : RiemannianMetric 2 S)
    (e : T.decomposition.ajr) (terminal : Bool) (p : T.decomposition.vertices)
    (hp : p ≠ T.decomposition.afi e terminal) (s : Bool × Bool) :
    afF g (T.a7z (.inl (p, s)))
      (T.refinement.mesh (.inl (p, s)))
      (T.decomposition.ahk e terminal (T.cut e terminal)) = 0 := by
  apply d4n
  intro hq
  rw [(T.refinement.subdivision (.inl (p, s))).support] at hq
  change T.decomposition.ahk e terminal (T.cut e terminal) ∈
    (T.caps p).coordinates s '' convexHull ℝ (range (afS (T.caps p).iO)) at hq
  rw [← (T.caps p).aCZ s] at hq
  obtain ⟨t, ht⟩ := T.kQM e terminal
  exact disjoint_left.mp (T.jlE p _ hp s t) hq ht
omit [T2Space S] in
theorem n4p (g : RiemannianMetric 2 S)
    (e : T.decomposition.ajr) (terminal : Bool)
    (p : T.decomposition.aoB) (i : Fin (T.graphs p).count)
    (hpi : ¬ (p.1.2 = e ∧
      (if terminal then i = (T.graphs p).asR else i = (T.graphs p).asn)))
    (s : Fin (T.bands p i).faces.interface.count × Bool) :
    afF g (T.a7z (.inr (.inl ⟨⟨p, i⟩, s⟩)))
      (T.refinement.mesh (.inr (.inl ⟨⟨p, i⟩, s⟩)))
      (T.decomposition.ahk e terminal (T.cut e terminal)) = 0 := by
  apply d4n
  intro hq
  rw [(T.refinement.subdivision (.inr (.inl ⟨⟨p, i⟩, s⟩))).support] at hq
  change T.decomposition.ahk e terminal (T.cut e terminal) ∈
    (T.bands p i).faces.adI s '' convexHull ℝ (range ((T.bands p i).faces.aa5 s)) at hq
  rw [← (T.bands p i).faces.aLP s] at hq
  exact hpi (T.tai e terminal p i (mem_iUnion.mpr ⟨s, hq⟩))
set_option maxHeartbeats 800000 in
theorem n3a (g : RiemannianMetric 2 S)
    (e : T.decomposition.ajr) (terminal : Bool) :
    avo g T.refinement.coordinates T.refinement.basis
      (T.decomposition.ahk e terminal (T.cut e terminal)) = 2 * Real.pi := by
  let q := T.decomposition.ahk e terminal (T.cut e terminal)
  let f : T.Parent → ℝ := fun i =>
    afF g (T.a7z i) (T.refinement.mesh i) q
  let j := fun p : T.decomposition.aoB =>
    if terminal then (T.graphs p).asR else (T.graphs p).asn
  let b := fun (p : T.decomposition.aoB) (i : Fin (T.graphs p).count) =>
    ∑ s : Fin (T.bands p i).faces.interface.count × Bool, f (.inr (.inl ⟨⟨p, i⟩, s⟩))
  have adJ : (∑ a : T.decomposition.vertices × (Bool × Bool), f (.inl a)) =
      ∑ s : Bool × Bool, f (.inl (T.decomposition.afi e terminal, s)) := by
    rw [Fintype.sum_prod_type]
    apply Fintype.sum_eq_single (T.decomposition.afi e terminal)
    intro p hp
    apply Finset.sum_eq_zero
    intro s _
    exact T.tak g e terminal p hp s
  have aqP (p : T.decomposition.aoB) :
      (∑ i : Fin (T.graphs p).count, b p i) = b p (j p) := by
    apply Fintype.sum_eq_single (j p)
    intro i hi
    apply Finset.sum_eq_zero
    intro s _
    apply T.n4p g e terminal p i _ s
    intro h
    apply hi
    cases terminal <;> simpa only [j, Bool.false_eq_true, ↓reduceIte] using h.2
  have aQl : (∑ side : Bool, b (T.aTl e side) (j (T.aTl e side))) =
      ∑ p : T.decomposition.aoB, ∑ i : Fin (T.graphs p).count, b p i := by
    apply Fintype.sum_of_injective (T.aTl e) (T.n2N e)
    · intro p hp
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro s _
      apply T.n4p g e terminal p i _ s
      intro h
      exact hp (T.n2O e p h.1)
    · intro side
      exact (aqP _).symm
  have bgX : (∑ a : Σ R : T.decomposition.regions, (T.refined.mesh R).Triangle,
      f (.inr (.inr a))) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    exact T.taj g e terminal a.1 a.2
  rw [T.cYO]
  change (∑ i : T.Parent, f i) = _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, bgX, add_zero, adJ]
  have kQv :
      (∑ a : Σ a : T.decomposition.aGD T.chart T.cut T.graphs,
        Fin (T.bands a.1 a.2).faces.interface.count × Bool, f (.inr (.inl a))) =
      ∑ side : Bool, b (T.aTl e side) (j (T.aTl e side)) := by
    rw [Fintype.sum_sigma]
    change (∑ a : T.decomposition.aGD T.chart T.cut T.graphs,
      b a.1 a.2) = _
    rw [Fintype.sum_sigma]
    exact aQl.symm
  rw [kQv, Fintype.sum_prod_type]
  cases terminal
  · exact T.tal g e
  · exact T.tam g e
end PoincareMT.Topology.Surface.awe
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle.af4.Closing
open Poincare.Geometry.Euclidean
private abbrev E3 := Qa Real (Fin 3)
theorem qx0
    {ι : Type*} [Finite ι] (hcard : Nat.card ι = 1 ∨ Nat.card ι = 2)
    {v : E3} (hv : ‖v‖ = 1) (b : Real)
    (A : ι → (Hemisphere.Plane v) ≃ₘ[Real] (Hemisphere.Plane v))
    (E M : ι → Set E3)
    (hEdis : Pairwise (fun i j => Disjoint (E i) (E j)))
    (efd : Pairwise (fun i j => Disjoint (M i) (M j)))
    (aRv : ∀ i, ∀ y ∈ E i, inner Real v y ≤ b)
    (eY8 : ∀ i, ∀ y ∈ M i, inner Real v y ≤ b)
    (a s : ι → Real) (ha : ∀ i, a i < b) (hs : ∀ i, s i < 0)
    (N P : ι → Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (Q : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hQ : ∀ y, inner Real v (Q y) = inner Real v y)
    (η : ι → Real) (hη : ∀ i, 0 < η i)
    (hN : ∀ i, EqOn (N i) Q {y | b - η i ≤ inner Real v y})
    (hP : ∀ i, EqOn (P i) Q {y | b - η i ≤ inner Real v y})
    (hNc : ∀ i, ∃ K : Set E3, Qs K ∧ ∀ y ∉ K, N i y = y)
    (hPc : ∀ i, ∃ K : Set E3, Qs K ∧ ∀ y ∉ K, P i y = y)
    (hNE : ∀ i, N i '' E i =
      agE hv (a i) (s i) (hs i).ne (A i) '' ah3 v ∪
        aYk (A i '' sphere (0 : Hemisphere.Plane v) 1) (a i) b)
    (hPM : ∀ i, P i '' M i =
      agE hv (a i) (s i) (hs i).ne (A i) '' ah3 v ∪
        aYk (A i '' sphere (0 : Hemisphere.Plane v) 1) (a i) b)
    {C : Set E3} (hC : IsClosed C) (b0Q : ∀ y ∈ C, b ≤ inner Real v y)
    (kO : ∀ i, (∀ j, j ≠ i →
      Disjoint (A i '' closedBall (0 : Hemisphere.Plane v) 1) (A j '' closedBall 0 1) ∨
        A i '' closedBall (0 : Hemisphere.Plane v) 1 ⊆ A j '' ball 0 1) →
      ∃ R : Real, 0 < R ∧ ∀ y ∈ C, inner Real v y ≤ b + 2 * R →
        (Hemisphere.Plane v).orthogonalProjectionOnto (Q y) ∉ A i '' ball 0 1) :
    ∃ K : Set E3, Qs K ∧
      ∃ G : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
        (∀ y ∉ K, G y = y) ∧ EqOn G id C ∧ ∀ i, G '' E i = M i := by
  classical
  rcases hcard with hone | htwo
  · obtain ⟨i, hi⟩ := Nat.card_eq_one_iff_exists.mp hone
    obtain ⟨KN, hKN, efa⟩ := hNc i
    obtain ⟨KP, hKP, ba3⟩ := hPc i
    refine ⟨KN ∪ KP, hKN.union hKP, (N i).trans (P i).symm, ?_, ?_, ?_⟩
    · intro y hy
      change (P i).symm (N i y) = y
      rw [efa y (fun h => hy (Or.inl h))]
      apply (P i).injective
      change P i ((P i).symm y) = P i y
      rw [(P i).apply_symm_apply, ba3 y (fun h => hy (Or.inr h))]
    · intro y hy
      change (P i).symm (N i y) = y
      have hh : b - η i ≤ inner Real v y := by linarith [b0Q y hy, hη i]
      rw [hN i hh, ← hP i hh, (P i).symm_apply_apply]
    · intro j
      rw [hi j]
      change ((P i).symm ∘ N i) '' E i = M i
      rw [image_comp, hNE, ← hPM, image_image]
      simp only [Diffeomorph.symm_apply_apply, image_id']
  · let := Fintype.ofFinite ι
    let σ : Fin 2 ≃ ι := (Fintype.equivFinOfCardEq
      (by simpa only [← Nat.card_eq_fintype_card] using htwo)).symm
    let ε := min (η (σ 0)) (η (σ 1))
    have hε : 0 < ε := lt_min (hη _) (hη _)
    have hεle (j : Fin 2) : ε ≤ η (σ j) := by
      fin_cases j
      · exact min_le_left _ _
      · exact min_le_right _ _
    obtain ⟨K, hK, G, dfn, hGC, b0u⟩ :=
      zPH hv b (A ∘ σ)
        (E ∘ σ) (M ∘ σ)
        (fun _ _ hij => hEdis (fun heq => hij (σ.injective heq)))
        (fun _ _ hij => efd (fun heq => hij (σ.injective heq)))
        (fun j => aRv (σ j)) (fun j => eY8 (σ j))
        (a ∘ σ) (a ∘ σ) (s ∘ σ) (s ∘ σ)
        (fun j => ha (σ j)) (fun j => ha (σ j))
        (fun j => hs (σ j)) (fun j => hs (σ j))
        (N ∘ σ) (P ∘ σ) Q hQ hε
        (fun j y hy => hN (σ j) (by change b - ε ≤ inner Real v y at hy; change b - η (σ j) ≤ inner Real v y; linarith [hεle j]))
        (fun j y hy => hP (σ j) (by change b - ε ≤ inner Real v y at hy; change b - η (σ j) ≤ inner Real v y; linarith [hεle j]))
        (fun j => hNc (σ j)) (fun j => hPc (σ j))
        (fun j => hNE (σ j)) (fun j => hPM (σ j)) hC b0Q
        (by
          intro j hj
          apply kO (σ j)
          intro k hk
          have hne : σ.symm k ≠ j := fun heq => hk (by rw [← σ.apply_symm_apply k, heq])
          simpa only [comp_apply, σ.apply_symm_apply] using hj (σ.symm k) hne)
    refine ⟨K, hK, G, dfn, hGC, fun i => ?_⟩
    simpa only [comp_apply, σ.apply_symm_apply] using b0u (σ.symm i)
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
open Poincare.Geometry.Euclidean
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
theorem zXw
    {v : E3} {g : S2 → E3}
    (hg : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ g)
    {B : Set Real} (D : adw v g B) (hs : D.scale < 0)
    (p : S2) (hp : p ∉ D.chart '' ball (0 : E2) 1)
    (aVM : D.center < inner Real v (g p))
    (hunique : ∀ q ∉ D.chart '' ball (0 : E2) 1,
      mfderiv (𝓡 2) 𝓘(Real, Real) (fun y => inner Real v (g y)) q = 0 → q = p)
    (χ : Qk E2 S2) (hχ0 : 0 ∈ χ.source) (hχp : χ 0 = p)
    (hχ : Qe (𝓡 2) (𝓡 2) ∞ χ χ.source)
    (hχi : Qe (𝓡 2) (𝓡 2) ∞ χ.symm χ.target)
    (f4f : χ.target ⊆ (D.chart '' ball (0 : E2) 1)ᶜ)
    (f4g : ∀ x ∈ χ.source,
      inner Real v (g (χ x)) = inner Real v (g p) - ‖x‖ ^ 2) :
    ∃ F : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
      F '' sphere (0 : E3) 1 = range g := by
  let R := arS D.avY
  let G : S2 → E3 := fun q => R (g q)
  have hG : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ G := by
    apply Poincare.Geometry.Manifold.bj0
      (R.contMDiff.comp hg.contMDiff) (R.injective.comp hg.isEmbedding.injective)
    intro q
    rw [mfderiv_comp q (R.contMDiff.mdifferentiable (by simp) _)
      (hg.contMDiff.mdifferentiable (by simp) q)]
    exact (R.mfderivToContinuousLinearEquiv (by simp) (g q)).injective.comp
      (ccE hg q)
  have ju (q : S2) : inner Real v (G q) = -inner Real v (g q) :=
    aWU D.avY _
  have huniq : ∀ q ∉ D.reflected.chart '' ball (0 : E2) 1,
      mfderiv (𝓡 2) 𝓘(Real, Real) (fun y => inner Real v (G y)) q = 0 → q = p := by
    intro q hq hc
    have heq : (fun y => inner Real v (G y)) = -(fun y => inner Real v (g y)) :=
      funext ju
    rw [heq, mfderiv_neg, neg_eq_zero] at hc
    exact hunique q hq hc
  obtain ⟨A, hA⟩ := qAG hG D.reflected
    (show 0 < D.reflected.scale from neg_pos.mpr hs) p hp
    (show inner Real v (G p) < D.reflected.center by rw [ju]; exact neg_lt_neg aVM)
    huniq χ hχ0 hχp hχ hχi f4f
    (fun x hx => by rw [ju, f4g x hx, ju]; ring)
  refine ⟨A.trans R, ?_⟩
  change (R ∘ A) '' sphere (0 : E3) 1 = _
  rw [image_comp, hA]
  change R '' range (R ∘ g) = _
  rw [range_comp, image_image]
  simp only [R, cF9, image_id']
namespace ama
variable {f : S2 → E3} (M : ama f)
theorem zXx {g : S2 → E3} (hg : g ∈ M.tree.leaves)
    (P : amr (M.v : E3) (fun p => M.D (f p)) g)
    (hP : P.aIS ((fun p => inner Real (M.v : E3) (M.D (f p))) ''
      {p | mfderiv (𝓡 2) 𝓘(Real, Real)
        (fun q => inner Real (M.v : E3) (M.D (f q))) p = 0}))
    {B : Set Real} (D : adw (M.v : E3) g B)
    (lP : P.core = (D.chart '' ball (0 : E2) 1)ᶜ) (hs : D.scale < 0) :
    ∃ F : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
      F '' sphere (0 : E3) 1 = range g := by
  obtain ⟨p, hp, aVM, _, hunique, χ, hχ0, hχp, hχ, hχi, f4f, f4g⟩ :=
    M.zXy hg P hP D lP hs
  apply zXw (M.tree.bhS hg) D hs
    p (by simpa only [lP, mem_compl_iff] using interior_subset hp) aVM
    (fun q hq hc => hunique q (by simpa only [lP, mem_compl_iff] using hq) hc)
    χ hχ0 hχp hχ hχi _ f4g
  intro q hq
  simpa only [lP] using interior_subset (f4f hq)
theorem qAf {g : S2 → E3} (hg : g ∈ M.tree.leaves)
    (P : amr (M.v : E3) (fun p => M.D (f p)) g)
    (hP : P.aIS ((fun p => inner Real (M.v : E3) (M.D (f p))) ''
      {p | mfderiv (𝓡 2) 𝓘(Real, Real)
        (fun q => inner Real (M.v : E3) (M.D (f q))) p = 0}))
    {B : Set Real} (D : adw (M.v : E3) g B)
    (lP : P.core = (D.chart '' ball (0 : E2) 1)ᶜ) :
    ∃ F : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
      F '' sphere (0 : E3) 1 = range g := by
  rcases lt_or_gt_of_ne D.aIq with hs | hs
  · exact M.zXx hg P hP D lP hs
  · exact M.zXz hg P hP D lP hs
end ama
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.adw
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
local notation "Iprod" => ModelWithCorners.prod (𝓡 1) 𝓘(Real, Real)
variable {v : E3} {g : S2 → E3} {B : Set Real}
structure aUX (D : adw v g B)
    (C : Set S2) (h : S2 → Real) (a b : Real) where
  delta : Real
  avI : 0 < delta
  chart : Qk (S1 × Real) S2
  source : chart.source = univ ×ˢ Ioo (a - delta) (b + delta)
  smooth : Qe Iprod (𝓡 2) ∞ chart chart.source
  bru : Qe (𝓡 2) Iprod ∞ chart.symm chart.target
  height : ∀ q t, t ∈ Ioo (a - delta) (b + delta) → h (chart (q, t)) = t
  boundary : range (fun q : S1 => chart (q, D.center)) = D.chart '' sphere (0 : E2) 1
  retained : chart '' (univ ×ˢ Icc D.center b) ⊆ C
  interior : chart '' (univ ×ˢ Ioo D.center b) ⊆ interior C
  by4 : ∀ q t, t ∈ Icc D.center b → inner Real v (g (chart (q, t))) = t
  component : ∀ p ∈ D.chart '' sphere (0 : E2) 1,
    chart '' (univ ×ˢ Icc a b) = connectedComponentIn (h ⁻¹' Icc a b) p
  b7p : D.scale < 0
theorem zWB
    (L : List (adw v g B))
    (hpair : L.Pairwise (fun D E => Disjoint
      (D.chart '' closedBall 0 1) (E.chart '' closedBall 0 1)))
    {C : Set S2} (lP : C = (⋃ D ∈ L, D.chart '' ball 0 1)ᶜ)
    (hC : IsPreconnected C) (hclosed : IsClosed C)
    {h : S2 → Real} (hh : Qp (𝓡 2) 𝓘(Real, Real) ∞ h)
    (acP : ∀ p ∈ C, h =ᶠ[𝓝 p] (fun q => inner Real v (g q)))
    {a b : Real} (hab : a < b)
    (jG : ∀ p ∈ C, a ≤ h p) (dTR : ∃ p ∈ C, b < h p)
    (l7 : ∀ p, h p ∈ Icc a b → mfderiv (𝓡 2) 𝓘(Real, Real) h p ≠ 0)
    (D : adw v g B) (hD : D ∈ L) (hDb : D.center < b) :
    Nonempty (aUX D C h a b) := by
  obtain ⟨hs, δ, hδ, F, hFs, hF, hFi, ju, agL, ana,
      hinterior, adD, xO⟩ :=
    zWy L hpair lP hC hclosed hh acP hab jG dTR
      l7 D hD hDb
  exact ⟨⟨δ, hδ, F, hFs, hF, hFi, ju, agL, ana,
    hinterior, adD, xO, hs⟩⟩
namespace aUX
variable {D E : adw v g B} {C : Set S2} {h : S2 → Real} {a b : Real}
def rE (A : aUX D C h a b) : Set S2 :=
  A.chart '' (univ ×ˢ Icc a b)
def region (A : aUX D C h a b) : Set S2 :=
  A.chart '' (univ ×ˢ Icc D.center b)
theorem zWC (A : aUX D C h a b) : A.rE ⊆ A.chart.target := by
  rintro p ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩
  apply A.chart.map_source
  rw [A.source]
  exact ⟨mem_univ _, by linarith [ht.1, A.avI], by linarith [ht.2, A.avI]⟩
theorem qAj (A : aUX D C h a b) (hDa : a ≤ D.center) :
    A.region ⊆ A.rE :=
  image_mono (prod_mono Subset.rfl (Icc_subset_Icc_left hDa))
theorem qAk (A : aUX D C h a b)
    (hDa : a ≤ D.center) (hDb : D.center ≤ b)
    {p : S2} (hp : p ∈ D.chart '' sphere (0 : E2) 1) : p ∈ A.rE := by
  rw [← A.boundary] at hp
  obtain ⟨q, rfl⟩ := hp
  exact mem_image_of_mem _ ⟨mem_univ _, hDa, hDb⟩
theorem zWD
    (L : List (adw v g B))
    (hpair : L.Pairwise (fun D E => Disjoint
      (D.chart '' closedBall 0 1) (E.chart '' closedBall 0 1)))
    (lP : C = (⋃ D ∈ L, D.chart '' ball 0 1)ᶜ)
    (hh : Qy h)
    (acP : ∀ p ∈ C, h =ᶠ[𝓝 p] (fun q => inner Real v (g q)))
    (A : aUX D C h a b) (hD : D ∈ L)
    (hDa : a ≤ D.center) (hDb : D.center < b)
    (hE : E ∈ L) (hEb : E.center < b)
    {p : S2} (hpE : p ∈ E.chart '' sphere (0 : E2) 1) (hpA : p ∈ A.rE) : D = E := by
  have fq (J : adw v g B) (hJ : J ∈ L) :
      J.chart '' sphere (0 : E2) 1 ⊆ C := fun y hy =>
    ((dr8 L hpair lP J hJ).superset hy).1
  have ju (J : adw v g B) (hJ : J ∈ L)
      (y : S2) (hy : y ∈ J.chart '' sphere (0 : E2) 1) : h y = J.center :=
    ((acP y (fq J hJ hy)).eq_of_nhds).trans (J.cv4 y hy)
  obtain ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩ := hpA
  have hts : t ∈ Ioo (a - A.delta) (b + A.delta) :=
    ⟨by linarith [ht.1, A.avI], by linarith [ht.2, A.avI]⟩
  have hte : t = E.center := (A.height q t hts).symm.trans (ju E hE _ hpE)
  obtain ⟨z, hzD⟩ := D.cvZ.nonempty
  have hzA := A.zWC (A.qAk hDa hDb.le hzD)
  have hdc : D.center ∈ Ioo (a - A.delta) (b + A.delta) :=
    ⟨by linarith [A.avI], by linarith [A.avI]⟩
  rcases lt_trichotomy t D.center with hlt | heq | hgt
  · have hcap := D.qAl A.b7p hh
      A.chart A.source A.height hdc (ju D hD) hzD hzA (acP z (fq D hD hzD))
    have hpD := hcap (mem_image_of_mem A.chart
      (show (q, t) ∈ univ ×ˢ Ioo (a - A.delta) D.center from ⟨mem_univ _, hts.1, hlt⟩))
    have hpC := lP.subset (fq E hE hpE)
    exact False.elim (hpC (mem_iUnion_of_mem D (mem_iUnion_of_mem hD hpD)))
  · have hpD : A.chart (q, t) ∈ D.chart '' sphere (0 : E2) 1 := by
      rw [← A.boundary, heq]
      exact mem_range_self q
    by_contra hne
    exact Set.disjoint_left.mp (hpair.forall hD hE hne)
      (image_mono sphere_subset_closedBall hpD) (image_mono sphere_subset_closedBall hpE)
  · have aMk := A.interior (mem_image_of_mem A.chart
      (show (q, t) ∈ univ ×ˢ Ioo D.center b from ⟨mem_univ _, hgt, hte ▸ hEb⟩))
    have ah0 : A.chart (q, t) ∈ frontier C := by
      rw [eZh L hpair lP]
      exact mem_iUnion_of_mem E (mem_iUnion_of_mem hE hpE)
    exact False.elim (ah0.2 aMk)
theorem zWE
    (L : List (adw v g B))
    (hpair : L.Pairwise (fun D E => Disjoint
      (D.chart '' closedBall 0 1) (E.chart '' closedBall 0 1)))
    (lP : C = (⋃ D ∈ L, D.chart '' ball 0 1)ᶜ)
    (hh : Qy h)
    (acP : ∀ p ∈ C, h =ᶠ[𝓝 p] (fun q => inner Real v (g q)))
    (A : aUX D C h a b) (AE : aUX E C h a b)
    (hD : D ∈ L) (hE : E ∈ L) (hDa : a ≤ D.center) (hEa : a ≤ E.center)
    (hDb : D.center < b) (hEb : E.center < b) (hne : D ≠ E) :
    Disjoint A.rE AE.rE := by
  apply Set.disjoint_left.mpr
  intro p hpA hpE
  obtain ⟨d, hd⟩ := D.cvZ.nonempty
  obtain ⟨e, he⟩ := E.cvZ.nonempty
  have hAd : A.rE = connectedComponentIn (h ⁻¹' Icc a b) d := A.component d hd
  have hEe : AE.rE = connectedComponentIn (h ⁻¹' Icc a b) e := AE.component e he
  have heq : A.rE = AE.rE := by
    rw [hAd, hEe]
    exact (connectedComponentIn_eq (hAd ▸ hpA)).trans
      (connectedComponentIn_eq (hEe ▸ hpE)).symm
  exact hne (A.zWD L hpair lP hh acP hD hDa hDb hE hEb he
    (heq ▸ AE.qAk hEa hEb.le he))
theorem zWF
    (L : List (adw v g B))
    (hpair : L.Pairwise (fun D E => Disjoint
      (D.chart '' closedBall 0 1) (E.chart '' closedBall 0 1)))
    (lP : C = (⋃ D ∈ L, D.chart '' ball 0 1)ᶜ)
    (hh : Qy h)
    (acP : ∀ p ∈ C, h =ᶠ[𝓝 p] (fun q => inner Real v (g q)))
    (A : aUX D C h a b) (AE : aUX E C h a b)
    (hD : D ∈ L) (hE : E ∈ L) (hDa : a ≤ D.center) (hEa : a ≤ E.center)
    (hDb : D.center < b) (hEb : E.center < b) (hne : D ≠ E) :
    Disjoint A.region AE.region :=
  (A.zWE L hpair lP hh acP AE hD hE hDa hEa hDb hEb hne).mono
    (A.qAj hDa) (AE.qAj hEa)
end aUX
end Poincare.Manifold.kG.adw
end
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
theorem abAt
    {E aJl X ι : Type*} [Qd E] [Qj ℝ E]
    [FiniteDimensional ℝ E] [Qd aJl] [Qj ℝ aJl]
    [FiniteDimensional ℝ aJl] [Qb X] [T2Space X]
    {e : ι → Qk X V3} {L U F : Set X} {j : V2 → X}
    (P : uY e L j) (hF : Qs F)
    (j8 : U ∩ frontier L = F)
    (cQ : MapsTo P.map (D ×ˢ Icc (-1 : ℝ) 1) U)
    (ahi : IsOpen ((Subtype.val : frontier L → X) ⁻¹'
      (P.map '' (Q ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2)))))
    (phi : X → E) (jw : Qy phi) (hinj : InjOn phi (F ∪ P.wR))
    (aDI : ∀ i, k7 (phi ∘ (e i).symm) (e i).target)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hFK : phi '' F ⊆ K.space) (hBK : phi '' P.wR ⊆ K.space)
    {n : ℕ} (Old : Fin n → SimplicialComplex ℝ aJl) (g : aJl → X)
    (aFd : ∀ i, (Old i).faces.Finite)
    (hg : ∀ i, e5 e g (Old i).space)
    (iXP : (⋃ i, g '' (Old i).space) = F) :
    ∃ aEh a2m : SimplicialComplex ℝ E,
      aEh.faces.Finite ∧ a2m.faces.Finite ∧
      aEh.space = phi '' F ∧
      a2m.space = phi '' ((F \ P.acw) ∪ P.agy) ∧
      a2m.aiu = aEh.aiu + 2 := by
  obtain ⟨R, aEh, a2m, b2y, Annulus, cMP, af4, Rims,
    hR, _, hAR, hNR, cWD, fxe, gWH, hAs, hNs, _, gWG, abAu,
    mVz, abAv, iyN, abAw, bnx, _, _⟩ :=
    P.abAx hF j8 cQ ahi phi jw hinj aDI
      K hK hFK hBK Old g aFd hg iXP
  have aT9 : Annulus.aiu = 0 := by
    apply P.abAy phi aDI hinj subset_union_right
      Annulus (hR.subset fxe)
    rw [gWG, P.iXI j8 cQ]
  have adJ : cMP.aiu = 2 := by
    apply P.abAd phi aDI hinj subset_union_right
      af4 cMP (fun b => hR.subset (bnx b).1) (fun b => (bnx b).2)
    · intro b s hs
      change s ∈ cMP.faces
      rw [abAw]
      cases b with
      | false => exact Or.inl hs
      | true => exact Or.inr hs
    · rw [abAu, (bnx false).2, (bnx true).2, ← image_union,
        P.aZb]
  have hold := b2y.dgO Annulus aEh
    (hR.subset cWD) (hR.subset fxe) mVz
  have hnew := b2y.dgO cMP a2m
    (hR.subset cWD) (hR.subset gWH) abAv
  rw [iyN] at hold
  exact ⟨aEh, a2m, hR.subset hAR, hR.subset hNR, hAs, hNs, by omega⟩
theorem rf5
    {aJl X ι : Type*} [Qd aJl] [Qj ℝ aJl]
    [FiniteDimensional ℝ aJl] [Qb X] [T2Space X]
    {e : ι → Qk X V3} {L U F N : Set X} {j : V2 → X}
    (P : uY e L j) (hF : Qs F)
    (j8 : U ∩ frontier L = F)
    (cQ : MapsTo P.map (D ×ˢ Icc (-1 : ℝ) 1) U)
    (ahi : IsOpen ((Subtype.val : frontier L → X) ⁻¹'
      (P.map '' (Q ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2)))))
    (hN : j3 e N) (hNc : Qs N) (aor : F ∪ P.wR ⊆ N)
    {n : ℕ} (Old : Fin n → SimplicialComplex ℝ aJl) (g : aJl → X)
    (aFd : ∀ i, (Old i).faces.Finite)
    (hg : ∀ i, e5 e g (Old i).space)
    (iXP : (⋃ i, g '' (Old i).space) = F) :
    ∃ (s : Finset N) (phi : X → (s → ℝ × V3))
      (aEh a2m : SimplicialComplex ℝ (s → ℝ × V3)),
      Qy phi ∧ InjOn phi N ∧
      (∀ i, k7 (phi ∘ (e i).symm) (e i).target) ∧
      aEh.faces.Finite ∧ a2m.faces.Finite ∧
      aEh.space = phi '' F ∧
      a2m.space = phi '' ((F \ P.acw) ∪ P.agy) ∧
      a2m.aiu = aEh.aiu + 2 := by
  have bg0 : N.Nonempty := by
    refine ⟨P.map (0, 0), aor (Or.inr ?_)⟩
    exact ⟨(0, 0), ⟨mem_closedBall_self zero_le_one, by norm_num⟩, rfl⟩
  obtain ⟨s, phi, K, A, H, gN, HB, jw, aDI, hK, _, _, _, hKs, _, hH, _⟩ :=
    hN.eiY hNc bg0
  have hinj : InjOn phi N := by
    intro x hx y hy hxy
    have hh : H ⟨x, hx⟩ = H ⟨y, hy⟩ :=
      Subtype.ext ((hH ⟨x, hx⟩).trans (hxy.trans (hH ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (H.injective hh)
  have hFK : phi '' F ⊆ K.space := by
    rw [hKs]
    exact image_mono (subset_union_left.trans aor)
  have hBK : phi '' P.wR ⊆ K.space := by
    rw [hKs]
    exact image_mono (subset_union_right.trans aor)
  obtain ⟨aEh, a2m, aKZ⟩ := P.abAt hF j8 cQ
    ahi phi jw (hinj.mono aor) aDI K hK hFK hBK Old g aFd hg iXP
  exact ⟨s, phi, aEh, a2m, jw, hinj, aDI, aKZ⟩
end PoincareMT.aY.uY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
variable {U V M ι : Type*} [Qd U] [Qj ℝ U]
  [Qd V] [Qj ℝ V] [FiniteDimensional ℝ V]
  [Qb M] {e : ι → Qk M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K : SimplicialComplex ℝ V} {j : V → t.Carrier} {R : Set M} {boundary : Set V}
namespace a9E
variable (D : a9E step K j R boundary)
def cMB : Set s.Carrier :=
  D.cw7 ∩ D.projected '' aac D.projected K.space
omit [FiniteDimensional ℝ V] in
theorem abe7 : D.cMB.Finite :=
  D.mWc.subset inter_subset_left
omit [FiniteDimensional ℝ V] in
theorem abe8 :
    D.cMB ⊆ interior (s.projection ⁻¹' R) := by
  rintro z ⟨_, x, ⟨hx, y, hy, hxy, hne⟩, rfl⟩
  exact D.kj5 hx hy hne hxy
omit [FiniteDimensional ℝ V] in
theorem iQW :
    ∃ (n : ℕ) (q : Fin n ≃ D.cMB)
      (w : Fin n → a3z (step.projection ∘ step.inclusion))
      (W : Fin n → Set s.Carrier),
      (∀ k, IsOpen (W k) ∧ (q k : s.Carrier) ∈ W k ∧
        Qs (closure (W k)) ∧
        closure (W k) ⊆ interior (s.projection ⁻¹' R) ∩ (w k).target ∧
        D.cMB ∩ closure (W k) = {(q k : s.Carrier)} ∧
        ∃ a b : K.space, a ≠ b ∧ D.projected a = (q k : s.Carrier) ∧
          D.projected b = (q k : s.Carrier) ∧
          D.endpoint a ∈ (w k).left.source ∧ D.endpoint b ∈ (w k).right.source) ∧
      Pairwise (fun k l ↦ Disjoint (closure (W k)) (closure (W l))) ∧
      Pairwise (fun k l ↦ Disjoint
        ((step.projection ∘ step.inclusion) ⁻¹' closure (W k))
        ((step.projection ∘ step.inclusion) ⁻¹' closure (W l))) ∧
      (∀ k a b,
        (t.charts a).symm.trans ((w k).left.trans (s.charts b)) ∈
          jz V3 ∧
        (t.charts a).symm.trans ((w k).right.trans (s.charts b)) ∈
          jz V3) ∧
      ∀ k, Disjoint (closure (W k)) (D.projected '' boundary) := by
  classical
  let p := step.projection ∘ step.inclusion
  have z4 (z : D.cMB) :
      ∃ (a b : K.space) (w : a3z p),
        a ≠ b ∧ D.projected a = (z : s.Carrier) ∧
        D.projected b = (z : s.Carrier) ∧
        D.endpoint a ∈ w.left.source ∧ D.endpoint b ∈ w.right.source := by
    obtain ⟨x, ⟨hx, y, hy, hxy, hne⟩, hxz⟩ := z.property.2
    obtain ⟨w, hxw, hyw⟩ := step.dt3.eCO
      (fun z ↦ (step.cc7 z).1)
      (fun z ↦ (step.cc7 z).2) hxy
      (fun h ↦ hne (congrArg Subtype.val (D.eDx.injective
        (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) h)))
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩, w, fun h ↦ hne (congrArg Subtype.val h),
      hxz, hxy.symm.trans hxz, hxw, hyw⟩
  choose a b w hab ha hb hal hbr using z4
  have hzW (z : D.cMB) :
      (z : s.Carrier) ∈ interior (s.projection ⁻¹' R) ∩ (w z).target := by
    refine ⟨D.abe8 z.property, ?_⟩
    rw [← ha z, ← (w z).dIL]
    change p (D.endpoint (a z)) ∈ (w z).left.target
    exact (congrFun (w z).aU2 _) ▸ (w z).left.map_source (hal z)
  obtain ⟨n, q, W, hW, hdis⟩ := mPW
    D.abe7
    (fun z ↦ interior (s.projection ⁻¹' R) ∩ (w z).target)
    (fun z ↦ isOpen_interior.inter (w z).open_target) hzW
  refine ⟨n, q, w ∘ q, W, ?_, hdis,
    mPX p W hdis, ?_, ?_⟩
  · intro k
    exact ⟨(hW k).1, (hW k).2.1, (hW k).2.2.1, (hW k).2.2.2.1,
      (hW k).2.2.2.2, a (q k), b (q k), hab _, ha _, hb _, hal _, hbr _⟩
  · intro k a b
    exact ⟨step.e2l (w (q k)).left
      (fun z _ ↦ congrFun (w (q k)).aU2 z) a b,
      step.e2l (w (q k)).right
      (fun z _ ↦ congrFun (w (q k)).arF z) a b⟩
  · intro k
    apply disjoint_left.mpr
    rintro z hz ⟨x, hx, rfl⟩
    have hxK := D.subdivision.aaN.subset
      (SimplicialComplex.zV D.iTU (D.gVb hx))
    exact ((D.e3c x hxK).mpr hx).2 ((hW k).2.2.2.1 hz).1
end a9E
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.dO.Annuli
variable {E : Type*} [Qd E] [Qj ℝ E]
  [FiniteDimensional ℝ E]
local notation "V2" => (Fin 2 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
theorem mMT (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (gamma : Q2 ≃ₜ K.space) (kN : gamma.f8) :
    K.aiu = 0 := by
  obtain ⟨Square, bPh, eh8⟩ := a2d (ι := Fin 2)
  obtain ⟨g, hg, hgv⟩ := kN
  have hf : fF g Square.space := eh8.symm ▸ hg
  have hinj : InjOn g Square.space := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (gamma.injective (Subtype.ext
      ((hgv ⟨x, eh8.subset hx⟩).trans
        (hxy.trans (hgv ⟨y, eh8.subset hy⟩).symm))))
  have himage : g '' Square.space = K.space := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hgv ⟨x, eh8.subset hx⟩) ▸ (gamma ⟨x, eh8.subset hx⟩).property
    · intro hy
      let x := gamma.symm ⟨y, hy⟩
      exact ⟨x, eh8.symm.subset x.property, (hgv x).symm.trans
        (congrArg Subtype.val (gamma.apply_symm_apply ⟨y, hy⟩))⟩
  have hdim : ∀ s ∈ Square.faces, s.card ≤ 3 := by
    intro s hs
    have h := (Square.indep hs).card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    simpa using h
  have htarget := hf.f7O bPh hdim K himage.symm.subset
  exact (hf.e1V bPh hK hdim htarget hinj himage).symm.trans
    (c5x.abdH Square bPh eh8)
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
open _root_.dO
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
def cMu : C3 ≃L[ℝ] C3 :=
  ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ)).prodCongr
    (ContinuousLinearEquiv.refl ℝ ℝ)
theorem kjb (z : C3) :
    cMu z = ((z.1.1, -z.1.2), z.2) := rfl
theorem abbf (k : Fin 2) (u t : ℝ) :
    cMu (a05 k u, t) = (a05 k.rev u, t) := by
  fin_cases k <;> simp [kjb, a05, Fin.rev]
theorem mTO (L d : ℝ) (z : C3) :
    cMu z ∈ aeU L d ↔ z ∈ aeU L d := by
  simp only [kjb, aeU, mem_prod, mem_Icc]
  constructor <;> rintro ⟨⟨h0, h1⟩, h2⟩ <;>
    exact ⟨⟨h0, by constructor <;> linarith [h1.1, h1.2]⟩, h2⟩
theorem abbg (L d : ℝ) :
    cMu '' aeU L d = aeU L d := by
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact (mTO L d z).mpr hz
  · intro z hz
    refine ⟨cMu z, (mTO L d z).mpr hz, ?_⟩
    simp only [kjb, neg_neg]
theorem abbh
    {F X ι : Type*} [Qd F] [Qj ℝ F]
    [FiniteDimensional ℝ F] [Qb X]
    (e : ι → Qk X F) {L d : ℝ} (hL : 0 < L) (hd : 0 < d)
    (τ : C3 → X) (hτ : e5 e τ (aeU L d))
    (abD : ∀ z ∈ aeU L d, ∀ w ∈ aeU L d,
      τ z = τ w ↔ z.1 = w.1 ∧
        (z.2 : Qu (4 * L)) = (w.2 : Qu (4 * L))) :
    e5 e (τ ∘ cMu) (aeU L d) ∧
      (τ ∘ cMu) '' aeU L d = τ '' aeU L d ∧
      ∀ z ∈ aeU L d, ∀ w ∈ aeU L d,
        (τ ∘ cMu) z = (τ ∘ cMu) w ↔
          z.1 = w.1 ∧ (z.2 : Qu (4 * L)) = (w.2 : Qu (4 * L)) := by
  have hmap : MapsTo cMu (aeU L d) (aeU L d) :=
    fun z hz ↦ (mTO L d z).mpr hz
  have hPL : e5 e (τ ∘ cMu) (aeU L d) := by
    have hI := aa2 (show -d < d by linarith)
    have agg := (hI.prod hI).prod (aa2 (show 0 < 4 * L by positivity))
    obtain ⟨_, _, _, _, _, c, hc, _⟩ := agg
    obtain ⟨_, ⟨K, hK, hKs, _⟩, _⟩ := hc
    have hp : fF cMu K.space :=
      ⟨K, hK, rfl, K.wY
        cMu.toContinuousLinearMap.toContinuousAffineMap⟩
    have hh := hτ.afH K hK hp
      (fun z hz ↦ hmap (hKs.subset hz))
    simpa only [aeU, hKs] using hh
  refine ⟨hPL, ?_, ?_⟩
  · rw [image_comp, abbg]
  · intro z hz w hw
    change τ (cMu z) = τ (cMu w) ↔ _
    rw [abD _ (hmap hz) _ (hmap hw)]
    simp only [kjb, Prod.mk.injEq, neg_inj]
    rw [← Prod.ext_iff]
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology Geometry.SimplicialComplex
namespace PoincareMT.aY.dO.Annuli
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
open Classical in
theorem anD.f9m
    {E X ι : Type*} [Qd E] [Qj ℝ E]
    [FiniteDimensional ℝ E] [Qb X] {S : Set E}
    {e : ι → Qk X V3} {f : E → X} {R : Set X}
    {old : asJ f S} {i : old.Index}
    (D : anD (e := e) (R := R) old i)
    (p : D.sample → ℝ × V3) (hp : p ∈ D.axis.vertices) :
    ∃ (x y : E) (C : arZ e f S R x y),
      MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.jZ p).space C.chart.source ∧
      (D.complex.jZ p).n9 (fun z ↦ C.chart (D.inverse z)) ∧
      (∀ z ∈ (D.complex.jZ p).space,
        z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
          C.chart (D.inverse z) 0 = 0 ∧ C.chart (D.inverse z) 1 = 0) ∧
      ∀ j : Fin 2,
        ((D.complex.jZ p).ayT
          {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}).space =
        (D.complex.jZ p).space ∩
          {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0} := by
  classical
  obtain ⟨q, hmap, n8⟩ := D.dJc p hp
  obtain ⟨x, y, C, _, hB, hBC⟩ := D.iTe q
  let K := D.complex.jZ p
  have hKD : K ≤ D.complex := fun _ hs => hs.1
  have hKs := SimplicialComplex.zV hKD
  have hKC : MapsTo (fun z ↦ (D.inverse z : X)) K.space C.chart.source :=
    fun _ hz => hBC (hmap hz)
  have e0H : K.n9 (fun z ↦ C.chart (D.inverse z)) := by
    simpa only [hB] using n8
  have eDp := D.complex.c4R D.dY7 K D.q54 hKD
  have iDS := D.complex.c4R D.axis K D.aKw hKD
  have kL : ∀ s ∈ K.faces,
      (∀ v ∈ s, v ∈ (D.dY7 ⊓ K).vertices) → s ∈ (D.dY7 ⊓ K).faces := by
    intro s hs hv
    exact ⟨D.q55 s (hKD hs) (fun v hvs => (hv v hvs).1), hs⟩
  have mJ (z : D.sample → ℝ × V3) (hz : z ∈ K.space) :
      z ∈ D.axis.space ↔ (D.inverse z : X) ∈ f '' old.pieces i := by
    rw [D.cw2]
    constructor
    · rintro ⟨a, ha, haz⟩
      refine ⟨a, ha, ?_⟩
      exact (D.bgq _ (D.inverse z).property _
        ((D.aTX z (hKs hz)).trans haz.symm)).symm
    · rintro ⟨a, ha, haz⟩
      refine ⟨a, ha, ?_⟩
      change D.graph (f a) = z
      rw [haz, D.aTX z (hKs hz)]
  have hCA (z : D.sample → ℝ × V3) (hz : z ∈ K.space) :
      z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
        C.chart (D.inverse z) 0 = 0 ∧ C.chart (D.inverse z) 1 = 0 := by
    rw [mJ z hz]
    simpa only [hB] using D.dJb q (D.inverse z) (hmap hz)
  refine ⟨x, y, C, hKC, e0H, hCA, fun j => ?_⟩
  apply q58 K (D.dY7 ⊓ K) (D.axis ⊓ K)
    (SimplicialComplex.bnr D.aJU p)
    inf_le_right inf_le_right kL e0H {z | (D.inverse z : X) ∈ R}
  · intro z hz
    rw [eDp, mem_inter_iff, and_iff_left hz, D.q5W z (hKs hz)]
    exact C.q5X _ (hKC hz)
  · intro z hz
    rw [iDS, mem_inter_iff, and_iff_left hz]
    exact hCA z hz
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
theorem mVd
    {E X : Type*} [Qd E] [Qj ℝ E]
    [FiniteDimensional ℝ E] {U : Set E} (f : E → X) (physical : P2 → X)
    {n : ℕ} (t : Fin (n + 3) → ℝ) (ht : StrictMono t)
    (bb7 : Fin (n + 2) → P2 → E)
    (hPL : ∀ k, fF (bb7 k)
      (Icc (-1 : ℝ) 1 ×ˢ Icc (t k.castSucc) (t k.succ)))
    (hD : ∀ k, MapsTo (bb7 k)
      (Icc (-1 : ℝ) 1 ×ˢ Icc (t k.castSucc) (t k.succ)) U)
    (hvalue : ∀ k z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t k.castSucc) (t k.succ) →
      f (bb7 k z) = physical z)
    (hunique : ∀ k z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t k.castSucc) (t k.succ) →
      z.1 ≠ 0 → ∀ w ∈ U, f w = physical z → w = bb7 k z) :
    ∃ phi : P2 → E,
      fF phi (Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2)))) ∧
      (∀ k z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t k.castSucc) (t k.succ) →
        phi z = bb7 k z) ∧
      MapsTo phi (Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2)))) U ∧
      ∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))),
        f (phi z) = physical z := by
  classical
  let S (k : Fin (n + 2)) := Icc (-1 : ℝ) 1 ×ˢ Icc (t k.castSucc) (t k.succ)
  have hagree (k l : Fin (n + 2)) (z : P2) (hk : z ∈ S k) (hl : z ∈ S l) :
      bb7 k z = bb7 l z := by
    have hc (v : Fin (n + 2)) (hv : z.2 ∈ Icc (t v.castSucc) (t v.succ)) :
        Qf (fun u : ℝ => bb7 v (u, z.2)) (Icc (-1 : ℝ) 1) :=
      (hPL v).continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hu => ⟨hu, hv⟩)
    have heq := kjJ (by norm_num : (0 : ℝ) < 1)
      (hc k hk.2) (hc l hl.2) (fun u hu hne =>
        hunique l (u, z.2) ⟨hu, hl.2⟩ hne (bb7 k (u, z.2))
          (hD k ⟨hu, hk.2⟩) (hvalue k _ ⟨hu, hk.2⟩))
    exact heq hk.1
  let phi : P2 → E := fun z => if hz : z ∈ ⋃ k, S k then
    bb7 (mem_iUnion.mp hz).choose z else 0
  have hval (k : Fin (n + 2)) (z : P2) (hz : z ∈ S k) : phi z = bb7 k z := by
    have hz' : z ∈ ⋃ k, S k := mem_iUnion.mpr ⟨k, hz⟩
    dsimp only [phi]
    rw [dif_pos hz']
    exact hagree _ k z (mem_iUnion.mp hz').choose_spec hz
  have hsource : (⋃ k, S k) = Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))) := by
    ext z
    constructor
    · intro hz
      obtain ⟨k, hk⟩ := mem_iUnion.mp hz
      exact ⟨hk.1, (ht.monotone (Fin.zero_le _)).trans hk.2.1,
        hk.2.2.trans (ht.monotone (Fin.le_last _))⟩
    · intro hz
      obtain ⟨k, hk⟩ := ht.monotone.bpv hz.2
      exact mem_iUnion.mpr ⟨k, hz.1, hk⟩
  have aDI : fF phi (⋃ k, S k) :=
    fF.iUnion (fun k => (hPL k).congr
      (fun z hz => (hval k z hz).symm))
  refine ⟨phi, hsource ▸ aDI, hval, ?_, ?_⟩
  · intro z hz
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hsource.symm.subset hz)
    rw [hval k z hk]
    exact hD k hk
  · intro z hz
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hsource.symm.subset hz)
    rw [hval k z hk]
    exact hvalue k z hk
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
universe v w z
open Set Metric Geometry
open PoincareMT.aY.dO
open PreAbstractSimplicialComplex.afK
namespace Geometry.aaU
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
variable {M : Type w} {ι : Type z} [Qb M]
  {E : Type v} [Qd E] [Qj ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E]
  {e : ι → Qk M V3}
  {S : SimplicialComplex ℝ (V1 × V2)} {f : (V1 × V2) → M}
  {r : M → ℝ} {C : Set M}
theorem Stage.abaM (st : Stage e S f r C)
    (hS : S.space = afx.source)
    (hinj : Function.Injective (fun u : Q2 => f (afx.endpoint false, u)))
    {N : Set st.Carrier} (hDN : st.af8 '' S.space ⊆ N)
    {a : C(N, N)}
    (H : (ContinuousMap.id N).HomotopyRel a
      (Subtype.val ⁻¹' (st.af8 '' S.space)))
    (ha : ∀ y, (a y : st.Carrier) ∈ st.af8 '' S.space)
    (K A : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hAK : A ≤ K)
    (J : N ≃ₜ K.space) (F : st.Carrier → E) (g : E → N)
    (hJF : ∀ x : N, (J x : E) = F x)
    (hg : ∀ z : K.space, (g z : st.Carrier) = (J.symm z : st.Carrier))
    (akw : ∀ i, k7 (F ∘ (st.charts i).symm) (st.charts i).target)
    (ac6 : ∀ p ∈ K.vertices, ∃ B : OpenPartialHomeomorph st.Carrier V3,
      MapsTo (fun z => (g z : st.Carrier)) (K.jZ p).space B.source ∧
      (K.jZ p).n9 (fun z => B (g z)) ∧
      (∀ k, (st.charts k).symm.trans B ∈ jz V3) ∧
      (B.source ⊆ N ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
        ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ N ↔ 0 ≤ ell (B y)))
    (yP : ∀ (Y : Type (max w v)) [TopologicalSpace Y]
      [T2Space Y] [ConnectedSpace Y] (p : Y → st.Carrier),
      IsCoveringMap p → (∀ x, (p ⁻¹' {x}).ncard = 2) →
      ∀ negative : C(Q2, Y),
        (∀ u, p (negative u) = st.af8 (afx.endpoint false, u)) → False) :
    ∃ (R B : SimplicialComplex ℝ E) (hR : R.faces.Finite) (JR : N ≃ₜ R.space),
      R.aqi K ∧ B ≤ R ∧ B.space = A.space ∧
      (∀ s ∈ R.faces, (∀ p ∈ s, p ∈ B.vertices) → s ∈ B.faces) ∧
      (∀ x : N, (JR x : E) = F x) ∧
      (∀ z : R.space, (g z : st.Carrier) = (JR.symm z : st.Carrier)) ∧
      (∀ p ∈ R.vertices, ∃ B : OpenPartialHomeomorph st.Carrier V3,
        MapsTo (fun z => (g z : st.Carrier)) (R.jZ p).space B.source ∧
        (R.jZ p).n9 (fun z => B (g z)) ∧
        (∀ k, (st.charts k).symm.trans B ∈ jz V3) ∧
        (B.source ⊆ N ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
          ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ N ↔ 0 ≤ ell (B y))) ∧
      (letI : Fintype R.vertices := (R.asy hR).fintype
       Module.finrank (ZMod 2)
           (LinearMap.ker (ak5 R.lJ.toPreAbstractSimplicialComplex)) ≤
         Module.finrank (ZMod 2) (LinearMap.range
           (apR R.lJ.toPreAbstractSimplicialComplex)) + 1) := by
  classical
  let γ := st.aRB hS false
  have hγD (u : Q2) : γ u ∈ st.af8 '' S.space :=
    st.fvw hS false (mem_range_self u)
  let Q := aK2.aSn a7i
  have hQ := aK2.bew a7i
  have hQs : Q.space = Q2 :=
    (aK2.a69 a7i).trans
      bD9
  have hγPL : fF (F ∘ st.ehT false) Q2 := by
    have h := (st.ki0 hS false)
    rw [← hQs] at h
    simpa only [hQs] using h.aQN Q hQ akw
  have hγN (u : Q2) : γ u ∈ N := hDN (hγD u)
  have cQW : InjOn (F ∘ st.ehT false) Q2 := by
    intro u hu v hv huv
    have hJu : J ⟨γ ⟨u, hu⟩, hγN _⟩ = J ⟨γ ⟨v, hv⟩, hγN _⟩ := by
      apply Subtype.ext
      rw [hJF, hJF]
      change F (st.ehT false u) = F (st.ehT false v)
      exact huv
    have hγuv := congrArg Subtype.val (J.injective hJu)
    exact congrArg Subtype.val
      ((st.q4J hS false hinj).injective hγuv)
  have hγK : MapsTo (F ∘ st.ehT false) Q2 K.space := by
    intro u hu
    have h := (J ⟨γ ⟨u, hu⟩, hγN _⟩).property
    rw [hJF] at h
    exact h
  obtain ⟨R, B, L, n, P, hR, hRK, hBR, hBs, dI0, hLR, hLs, q3b, hP, hPi, hPL⟩ :=
    K.abaw A hK hAK
      (F ∘ st.ehT false) hγPL cQW hγK
  let JR : N ≃ₜ R.space := J.trans (Homeomorph.setCongr hRK.aaN.symm)
  have hJR (x : N) : (JR x : E) = F x := hJF x
  have hgR (z : R.space) : (g z : st.Carrier) = (JR.symm z : st.Carrier) :=
    hg ⟨z, hRK.aaN.subset z.property⟩
  refine ⟨R, B, hR, JR, hRK, hBR, hBs, dI0, hJR, hgR, ?_, ?_⟩
  · intro p hp
    obtain ⟨v, hv, hsub, bG5⟩ := hRK.mTD (F := V3) hK hp
    obtain ⟨T, hT, aw1, abaV, fg1⟩ := ac6 v hv
    exact ⟨T, hT.mono_left hsub, bG5 _ aw1, abaV, fg1⟩
  · let : Fintype R.vertices := (R.asy hR).fintype
    let : Fintype L.vertices := (L.asy (hR.subset hLR)).fintype
    have j6 (x : st.Carrier) : st.endpoint x ∈ st.af8 '' S.space :=
      st.ci6.subset (mem_range_self x)
    apply R.q4V L (hR.subset hLR)
      hLR P hP hPi hPL hDN st.deformation j6 H ha JR γ hγD ?_ yP
    intro u
    rw [hJR, hLs]
    exact ⟨u, u.property, rfl⟩
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace dO
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
def gVG (j : Fin 2) : P2 ≃L[ℝ] P2 :=
  if j = 0 then
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ)
  else ContinuousLinearEquiv.refl ℝ P2
def cjd (j : Fin 2) : C3 ≃L[ℝ] C3 :=
  (gVG j).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
theorem kjt (j : Fin 2) (d s : ℝ) :
    cjd j ((-d, d), s) =
      (PoincareMT.aY.dO.a05 j (-d), s) ∧
    cjd j ((d, d), s) =
      (PoincareMT.aY.dO.a05 j.rev d, s) := by
  fin_cases j <;>
    simp [cjd, gVG, PoincareMT.aY.dO.a05]
theorem kjm (j : Fin 2) (L d : ℝ) (z : C3) :
    cjd j z ∈ aeU L d ↔ z ∈ aeU L d := by
  fin_cases j
  · change ((-d ≤ z.1.1 ∧ z.1.1 ≤ d) ∧ (-d ≤ -z.1.2 ∧ -z.1.2 ≤ d)) ∧
      z.2 ∈ Icc 0 (4 * L) ↔ _
    change _ ↔ ((-d ≤ z.1.1 ∧ z.1.1 ≤ d) ∧ (-d ≤ z.1.2 ∧ z.1.2 ≤ d)) ∧ _
    constructor <;> rintro ⟨⟨hx, hy⟩, ht⟩ <;>
      exact ⟨⟨hx, by constructor <;> linarith [hy.1, hy.2]⟩, ht⟩
  · rfl
theorem abkj (j : Fin 2) (L d : ℝ) :
    cjd j '' aeU L d = aeU L d := by
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact (kjm j L d z).mpr hz
  · intro z hz
    refine ⟨cjd j z, (kjm j L d z).mpr hz, ?_⟩
    fin_cases j <;> ext <;> simp [cjd, gVG]
theorem q5K
    {F X ι : Type*} [Qd F] [Qj ℝ F]
    [FiniteDimensional ℝ F] [Qb X]
    (e : ι → Qk X F) {L d : ℝ} (hL : 0 < L) (hd : 0 < d)
    (j : Fin 2) (τ : C3 → X) (hτ : e5 e τ (aeU L d))
    (abD : ∀ z ∈ aeU L d, ∀ w ∈ aeU L d,
      τ z = τ w ↔ z.1 = w.1 ∧
        (z.2 : Qu (4 * L)) = (w.2 : Qu (4 * L))) :
    e5 e (τ ∘ cjd j) (aeU L d) ∧
      (τ ∘ cjd j) '' aeU L d = τ '' aeU L d ∧
      ∀ z ∈ aeU L d, ∀ w ∈ aeU L d,
        (τ ∘ cjd j) z = (τ ∘ cjd j) w ↔
          z.1 = w.1 ∧ (z.2 : Qu (4 * L)) = (w.2 : Qu (4 * L)) := by
  have hmap : MapsTo (cjd j) (aeU L d) (aeU L d) :=
    fun z hz ↦ (kjm j L d z).mpr hz
  have hPL : e5 e (τ ∘ cjd j) (aeU L d) := by
    have hI := aa2 (show -d < d by linarith)
    have agg := (hI.prod hI).prod (aa2 (show 0 < 4 * L by positivity))
    obtain ⟨_, _, _, _, _, c, hc, _⟩ := agg
    obtain ⟨_, ⟨K, hK, hKs, _⟩, _⟩ := hc
    have hp : fF (cjd j) K.space :=
      ⟨K, hK, rfl, K.wY
        (cjd j).toContinuousLinearMap.toContinuousAffineMap⟩
    have hh := hτ.afH K hK hp
      (fun z hz ↦ hmap (hKs.subset hz))
    simpa only [aeU, hKs] using hh
  refine ⟨hPL, ?_, ?_⟩
  · rw [image_comp, abkj]
  · intro z hz w hw
    change τ (cjd j z) = τ (cjd j w) ↔ _
    rw [abD _ (hmap hz) _ (hmap hw)]
    change (gVG j z.1 = gVG j w.1 ∧ _) ↔ _
    rw [(gVG j).injective.eq_iff]
    rfl
end dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace dO
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
structure azb
    {E : Type*} [Qd E] [Qj ℝ E]
    (L d : ℝ) (A : Set E) where
  abkk : ℕ
  abkl : ℕ
  outer : Polygon E (abkk + 3)
  inner : Polygon E (abkl + 3)
  aN9 : outer.vH
  aOa : Function.Injective outer
  aGu : inner.vH
  aGv : Function.Injective inner
  nested : closure inner.inside ⊆ outer.inside
  carrier : A = closure outer.inside \ inner.inside
  chart : m9 L d ≃ₜ A
  bwT : chart.f8
  dug : ∀ p, (chart p : E) ∈ outer.boundary ℝ ↔ depth L p = -d
  beE : ∀ p, (chart p : E) ∈ inner.boundary ℝ ↔ depth L p = d
theorem q7z
    {E F X ι : Type*} [Qd E] [Qj ℝ E]
    [FiniteDimensional ℝ E] [Qd F] [Qj ℝ F]
    [FiniteDimensional ℝ F] [Qb X]
    (a : E ≃L[ℝ] P2) (e : ι → Qk X F)
    {L d : ℝ} (hd : 0 < d) (oT : 4 * d < L)
    (A : Fin 2 → Set E) (c : ∀ j, m9 L d ≃ₜ A j)
    (hc : ∀ j, (c j).f8) (f : E → X) (τ : C3 → X)
    (hτ : e5 e τ (aeU L d))
    (abD : ∀ z ∈ aeU L d, ∀ w ∈ aeU L d,
      τ z = τ w ↔ z.1 = w.1 ∧
        (z.2 : Qu (4 * L)) = (w.2 : Qu (4 * L)))
    (hvalue : ∀ (j : Fin 2) (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d),
      f (c j ⟨aen L (by linarith) ((s : Qu (4 * L)), u),
        ax1 hd oT _ u⟩) =
        τ (PoincareMT.aY.dO.a05 j u, s)) :
    ∃ (B : ∀ j, azb L d (A j)) (τ' : C3 → X),
      e5 e τ' (aeU L d) ∧
      τ' '' aeU L d = τ '' aeU L d ∧
      (∀ z ∈ aeU L d, ∀ w ∈ aeU L d,
        τ' z = τ' w ↔ z.1 = w.1 ∧
          (z.2 : Qu (4 * L)) = (w.2 : Qu (4 * L))) ∧
      (∀ j p, depth L ((c j).symm ((B j).chart p)) = 0 ↔ depth L p = 0) ∧
      ∀ (j : Fin 2) (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d),
        f ((B j).chart ⟨aen L (by linarith) ((s : Qu (4 * L)), u),
          ax1 hd oT _ u⟩) =
          τ' (PoincareMT.aY.dO.a05 j u, s) := by
  classical
  choose m n P I rev hP hPi hI hIi hn hreg r b hr hb hbi atC eDF hout hin p8
    using fun j ↦ q9V a hd oT (c j) (hc j)
  let b' (j : Fin 2) := (b j).trans (Homeomorph.setCongr (hreg j).symm)
  have hb' (j : Fin 2) : (b' j).f8 := by
    obtain ⟨g, hg, hbg⟩ := hb j
    exact ⟨g, hg, hbg⟩
  let B (j : Fin 2) : azb L d (A j) :=
    ⟨m j, n j, P j, I j, hP j, hPi j, hI j, hIi j, hn j, hreg j,
      b' j, hb' j, hout j, hin j⟩
  let τ' := τ ∘ cWm (rev 0) (rev 1)
  obtain ⟨hPL, him, bPQ⟩ := q9Q e (by linarith) hd
    (rev 0) (rev 1) τ hτ abD
  refine ⟨B, τ', hPL, him, bPQ, ?_, ?_⟩
  · intro j p
    have hcp : (B j).chart p = c j (r j p) := Subtype.ext (atC j p)
    rw [hcp, (c j).symm_apply_apply, eDF]
    cases rev j <;> simp
  intro j s hs u
  let v : Icc (-d) d := ⟨if rev j then -(u : ℝ) else u, by
    split_ifs <;> constructor <;> linarith [u.property.1, u.property.2]⟩
  have heq : r j ⟨aen L (by linarith) ((s : Qu (4 * L)), u),
      ax1 hd oT _ u⟩ =
      ⟨aen L (by linarith) ((s : Qu (4 * L)), v),
        ax1 hd oT _ v⟩ := Subtype.ext (p8 j s hs u)
  change f (b j _) = _
  rw [atC, heq, hvalue j s hs v]
  apply congrArg τ
  apply Prod.ext
  · change PoincareMT.aY.dO.a05 j v =
      cWl (rev 0) (rev 1) (PoincareMT.aY.dO.a05 j u)
    rw [q9P]
    fin_cases j <;> rfl
  · rfl
end dO
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
def b7G
    {E X : Type*} [Qd E] [Qj ℝ E] [Qb X]
    (Q : Qk X V3) (S : Set X) (g : E → X)
    (s : Finset E) (A : E →ᴬ[ℝ] V3) : Prop :=
  let T := convexHull ℝ (A '' (s : Set E))
  let t := g '' convexHull ℝ (s : Set E)
  ∃ G : SimplicialComplex ℝ V3,
    G.faces.Finite ∧ G.space ⊆ T ∩ Q.target ∧
    (∀ a ∈ G.faces, a.card ≤ 2) ∧ Q.symm '' G.space = S ∩ t ∧
    (∀ v : G.vertices, (v : V3) ∈ intrinsicInterior ℝ T →
      (G.lJ.pZ.neighborSet v).ncard = 2) ∧
    (∀ v : G.vertices, (v : V3) ∉ intrinsicInterior ℝ T →
      (G.lJ.pZ.neighborSet v).ncard = 1) ∧
    (G.space ∩ intrinsicFrontier ℝ T).Finite ∧
    (∀ w ∈ G.space ∩ intrinsicInterior ℝ T,
      ∀ O : Set V3, IsOpen O → w ∈ O →
        ∃ B : Qk V3 P3,
          w ∈ B.source ∧ B.source ⊆ O ∧ B w = 0 ∧
          k7 B B.source ∧
          k7 B.symm B.target ∧
          (∀ x ∈ B.source, Q.symm x ∈ S ↔ (B x).2 = 0) ∧
          ∀ x ∈ B.source, x ∈ T ↔ (B x).1.1 = 0) ∧
    ∀ a : Finset E, a ⊆ s → a.card = 2 →
      ¬ ∃ C : G.lJ.pZ.ConnectedComponent,
        (∃ v : C, (G.lJ.pZ.neighborSet v.val).ncard = 1) ∧
        Subtype.val '' {v : G.vertices | v ∈ C.supp ∧
          (G.lJ.pZ.neighborSet v).ncard = 1} ⊆
            convexHull ℝ (A '' (a : Set E))
theorem b7G.mFR
    {E X : Type*} [Qd E] [Qj ℝ E] [Qb X]
    {Q : Qk X V3} {S : Set X} {g : E → X}
    {s : Finset E} {A : E →ᴬ[ℝ] V3}
    (h : b7G Q S g s A) (H : X ≃ₜ X)
    {W : Set X} (hW : IsOpen W)
    (htW : g '' convexHull ℝ (s : Set E) ⊆ W) (hfix : EqOn H id W) :
    b7G Q (H '' S) g s A := by
  obtain ⟨G, hG, hGT, hGc, aar, hi, he, hf, mD, aqe⟩ := h
  obtain ⟨hp, hc⟩ := qO8 Q H G
    (hGT.trans inter_subset_right) aar hW htW hfix mD
  exact ⟨G, hG, hGT, hGc, hp, hi, he, hf, hc, aqe⟩
end PoincareMT.aY
end
