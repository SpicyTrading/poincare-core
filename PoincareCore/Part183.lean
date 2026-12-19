/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Connected.Clopen
import Mathlib.Order.Zorn
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.InnerProductSpace.ConformalLinearMap
import Mathlib.Analysis.SpecialFunctions.Sqrt
import PoincareCore.Part179
import PoincareCore.Part180
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => TangentSpace
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => IsManifold
local notation:max "Qf" => ContMDiffOn
local notation:max "Qg" => ContinuousOn
local notation:max "Qh" => NormedAddCommGroup
local notation:max "Qi" => ContDiff
local notation:max "Qj" => ContMDiff
local notation:max "Qk" => OpenPartialHomeomorph
local notation:max "Ql" => IsCompact
local notation:max "Qm" => HasDerivAt
local notation:max "Qn" => HasCompactSupport
local notation:max "Qo" => ConnectedSpace
local notation:max "Qp" => MeasurableSpace
local notation:max "Qq" => NormedSpace
local notation:max "Qr" => ContinuousAt
local notation:max "Qs" => ContMDiffAt
local notation:max "Qt" => Continuous
local notation:max "Qu" => AffineBasis
local notation:max "Qv" => ContDiffAt
local notation:max "Qw" => BorelSpace
local notation:max "Qx" => DifferentiableAt
local notation:max "Qy" => MDifferentiableAt
local notation:max "Qz" => IsContinuousRiemannianBundle
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
private instance : Qo aZ := by
  apply isConnected_iff_connectedSpace.mp
  exact isConnected_sphere
    (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num)
namespace apt
variable {F : uO.{u}} {T epsilon : ℝ}
  {E : awo F T}
theorem c06 (horn : apt E epsilon) :
    IsPreconnected horn.carrier := by
  have heq : horn.carrier = horn.parameterization '' (univ ×ˢ Ico (0 : ℝ) 1) := by
    ext x
    constructor
    · intro hx
      let z := horn.coordinate.symm ⟨x, hx⟩
      exact ⟨(z.1, z.2), ⟨mem_univ _, z.2.property⟩,
        horn.jVD ⟨x, hx⟩⟩
    · rintro ⟨⟨s, t⟩, ⟨_, ht⟩, rfl⟩
      have hx := (horn.coordinate (s, ⟨t, ht⟩)).property
      rwa [horn.aLn] at hx
  rw [heq]
  apply (isPreconnected_univ.prod isPreconnected_Ico).image
  apply horn.chV.continuousOn.mono
  intro z hz
  exact ⟨hz.1, (neg_lt_zero.mpr horn.bm3).trans_le hz.2.1, hz.2.2⟩
end apt
namespace ab9
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
end ab9
namespace aEd
attribute [local instance] d5.topologicalSpace
end aEd
end PoincareMT
end
section
set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 800000
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.aho
theorem pSC
    {n : ℕ} {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {J : Set ℝ} (F : bY n M J) (hJ : IsOpen J)
    {T : ℝ} (hT : 0 < T) (htime : Ico 0 T ⊆ J)
    {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    {e : Qa ℝ (Fin n) → M}
    (he : Qf (𝓡 n) (𝓡 n) ∞ e U)
    (hi : ∀ x ∈ U, (mfderiv (𝓡 n) (𝓡 n) e x).IsInvertible)
    {A : Set (Qa ℝ (Fin n))} (hA : Ql A) (hAU : A ⊆ U)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (d7 : ∀ t ∈ Ico 0 T, ∀ x ∈ A, ∀ v,
      a * ‖v‖ ^ 2 ≤ (F.metric t).c7 e x v v ∧
        (F.metric t).c7 e x v v ≤ b * ‖v‖ ^ 2)
    (kq : ∀ k : ℕ, ∃ K : ℝ, ∀ t ∈ Ico 0 T, ∀ x ∈ A,
      (F.connection t).aah k (e x) ≤ K) :
    ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ico 0 T, ∀ x ∈ A,
      ‖iteratedFDeriv ℝ m ((F.metric t).c7 e) x‖ ≤ B := by
  choose K hK using kq
  have hall : ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ico 0 T, ∀ x ∈ A,
      ∀ j ≤ m, ‖iteratedFDeriv ℝ j ((F.metric t).c7 e) x‖ ≤ B := by
    intro m
    induction m with
    | zero =>
        refine ⟨b, hb, ?_⟩
        intro t ht x hx j hj
        have hj0 : j = 0 := by omega
        subst j
        rw [norm_iteratedFDeriv_zero]
        apply atf.cyO _ hb
        · intro v w
          exact (F.metric t).symm (e x) _ _
        · intro v
          have h := d7 t ht x hx v
          rw [abs_of_nonneg ((mul_nonneg ha.le (sq_nonneg ‖v‖)).trans h.1)]
          exact h.2
    | succ q ih =>
        obtain ⟨B, hB, hbound⟩ := ih
        let D : ℝ := max B 1
        have hD : 1 ≤ D := le_max_right _ _
        obtain ⟨C, hC, aoC⟩ := aaI.c0V
          n q (fun j => max (K j) 0) (fun _ => le_max_right _ _) ha hb D hD
        obtain ⟨Z, oC⟩ := hA.exists_bound_of_continuousOn
          (f := iteratedFDeriv ℝ (q + 1) ((F.metric 0).c7 e))
          (fun x hx => ((F.metric 0).aii
            (he.contMDiffAt (hU.mem_nhds (hAU hx)))).continuousAt_iteratedFDeriv
              (by exact_mod_cast le_top) |>.continuousWithinAt)
        let E : ℝ := max Z 1 * Real.exp ((C + C) * T)
        have hE : 0 ≤ E := by dsimp [E]; positivity
        refine ⟨max B E, le_max_of_le_left hB, ?_⟩
        intro t ht x hx j hj
        rcases Nat.eq_or_lt_of_le hj with rfl | hj
        · have hdiff : ∀ s ∈ Ico 0 T, Qx ℝ
              (fun u => iteratedFDeriv ℝ (q + 1)
                ((F.metric u).c7 e) x) s := by
            intro s hs
            have aox := aaI.cl0
              (F.cux hJ hU he) hJ hU (q + 1)
            exact ((aox.contDiffAt (x := (s, x))
              ((hJ.prod hU).mem_nhds ⟨htime hs, hAU hx⟩)).comp s
                (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
          have hderiv : ∀ s ∈ Ico 0 T,
              ‖deriv (fun u => iteratedFDeriv ℝ (q + 1)
                ((F.metric u).c7 e) x) s‖ ≤
                  C + C * ‖iteratedFDeriv ℝ (q + 1)
                    ((F.metric s).c7 e) x‖ := by
            intro s hs
            have h := aoC F hJ hU he hi (htime hs) (hAU hx)
              (fun v => (d7 s hs x hx v).1)
              (fun v => (d7 s hs x hx v).2)
              (fun d _ => (hK d s hs x hx).trans (le_max_left _ _))
              (fun d hd hdq => (hbound s hs x hx d hdq).trans
                ((le_max_left B 1).trans
                  (by simpa only [pow_one] using pow_le_pow_right₀ hD hd)))
            simpa only [mul_add, mul_one] using h
          have a85 := aaI.fgB
            (convex_Ico 0 T) (show (0 : ℝ) ∈ Ico 0 T from ⟨le_rfl, hT⟩)
            hdiff hC hC (oC x hx) hderiv ht
          apply a85.trans
          apply le_trans _ (le_max_right B E)
          apply mul_le_mul_of_nonneg_left _ (le_trans zero_le_one (le_max_right Z 1))
          apply Real.exp_le_exp.mpr
          apply mul_le_mul_of_nonneg_left _ (add_nonneg hC hC)
          simpa only [abs_of_nonneg ht.1] using ht.2.le
        · exact (hbound t ht x hx j (by omega)).trans (le_max_left B E)
  intro m
  obtain ⟨B, hB, hbound⟩ := hall m
  exact ⟨B, hB, fun t ht x hx => hbound t ht x hx m le_rfl⟩
end PoincareMT.aho
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD.brk
variable {aEB : RiemannianMetric 3 cZ} {aCD : ℕ → Type}
  [∀ k, Qb (aCD k)] [∀ k, Qd cZ (aCD k)]
  [∀ k, Qe (𝓡 3) ∞ (aCD k)] (A : brk aEB aCD)
noncomputable def is5 (k : ℕ) : bY 3 (aCD k) (Ioo 0 A.time) := by
  have hne : (Ioo 0 A.time).Nontrivial := by
    refine ⟨A.time / 3, ⟨?_, ?_⟩, 2 * A.time / 3, ⟨?_, ?_⟩, ?_⟩ <;>
      linarith [A.af7]
  exact Poincare.Geometry.bY.ad8.asr (A.flow k)
    Ioo_subset_Icc_self ordConnected_Ioo hne
theorem lQE (k m : ℕ) {x : cZ}
    (hx : x ∈ A.source k) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ s ∈ Ioo 0 A.time,
      ‖deriv (fun u => iteratedFDeriv ℝ m (A.coefficients k u) x) s‖ ≤
        C * (1 + ‖iteratedFDeriv ℝ m (A.coefficients k s) x‖))
    {t : ℝ} (ht : t ∈ Icc 0 A.time) :
    ‖iteratedFDeriv ℝ m (A.coefficients k t) x‖ ≤
      max ‖iteratedFDeriv ℝ m (A.coefficients k 0) x‖ 1 * Real.exp (2 * C * t) := by
  apply jPp
    (f := fun u : ℝ => iteratedFDeriv ℝ m (A.coefficients k u) x)
    (T := A.time) (C := C)
  · exact A.is9 k m (x := x) hx
  · intro s hs
    exact A.itd k m (x := x) hx (t := s) hs
  · exact hC
  · exact hb
  · exact ht
set_option backward.isDefEq.respectTransparency false in
theorem is8 (P : kD.{0})
    {K : Set cZ} (hK : Ql K) (m : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ j ≤ m, ∀ k t, t ∈ Icc 0 A.time →
      ∀ x ∈ K, x ∈ A.source k →
        ‖iteratedFDeriv ℝ j (A.coefficients k t) x‖ ≤ B := by
  obtain ⟨a, b, ha, hb, hcoeff⟩ := A.is7 P hK
  induction m with
  | zero =>
      refine ⟨max b 1, le_max_right _ _, ?_⟩
      intro j hj k t ht x hx hsource
      have cQ3 : j = 0 := by omega
      subst j
      rw [norm_iteratedFDeriv_zero]
      exact (A.lQB k t x hb
        (fun v => (hcoeff k t ht x hx hsource v).2)).trans (le_max_left _ _)
  | succ q ih =>
      obtain ⟨B, hB, jG⟩ := ih
      obtain ⟨C, hC, aoC⟩ := aaI.c0V
        3 q A.apC (fun d => (A.bound_pos d).le) ha hb B hB
      have oC : ∃ Z : ℝ, ∀ x ∈ K,
          ‖iteratedFDeriv ℝ (q + 1) aEB.jd x‖ ≤ Z :=
        hK.exists_bound_of_continuousOn
          (f := iteratedFDeriv ℝ (q + 1) aEB.jd)
          (fun x _ => ((aEB.afL x).continuousAt_iteratedFDeriv
            (by exact_mod_cast le_top)).continuousWithinAt)
      obtain ⟨Z, hZ⟩ := oC
      let E := max Z 1 * Real.exp (2 * C * A.time)
      refine ⟨max B E, hB.trans (le_max_left _ _), ?_⟩
      intro j hj k t ht x hx hsource
      rcases Nat.eq_or_lt_of_le hj with rfl | hj
      · have hbound (s : ℝ) (hs : s ∈ Ioo 0 A.time) :
            ‖deriv (fun u => iteratedFDeriv ℝ (q + 1) (A.coefficients k u) x) s‖ ≤
              C * (1 + ‖iteratedFDeriv ℝ (q + 1) (A.coefficients k s) x‖) := by
          exact aoC (A.is5 k) isOpen_Ioo (A.dEA k)
            (A.a4n k)
            (fun _ hy => A.is3 k _ hy) hs hsource
            (fun v => (hcoeff k s (Ioo_subset_Icc_self hs) x hx hsource v).1)
            (fun v => (hcoeff k s (Ioo_subset_Icc_self hs) x hx hsource v).2)
            (fun d _ => A.fV0 d k s (Ioo_subset_Icc_self hs) _)
            (fun d hd hdq =>
              (jG d hdq k s (Ioo_subset_Icc_self hs) x hx hsource).trans
                (le_self_pow₀ hB (by omega)))
        have hgr := A.lQE k (q + 1) hsource hC hbound ht
        rw [A.fV1 k (q + 1) hsource] at hgr
        apply hgr.trans ((le_trans ?_ (le_max_right B E)))
        apply mul_le_mul (max_le_max (hZ x hx) le_rfl)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by positivity)))
          (Real.exp_pos _).le (by positivity)
      · exact (jG j (by omega) k t ht x hx hsource).trans (le_max_left _ _)
end PoincareMT.nD.brk
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD
set_option backward.isDefEq.respectTransparency false in
theorem w06 (P : kD.{0})
    {g0 : k5} (E0 : aHV g0)
    (F : ao0 g0) {S B : ℝ} (hS : 0 < S)
    (hSF : S ≤ F.lifetime) (hB : 0 < B)
    (kL : ∀ t ∈ Ico 0 S, ∀ x : cZ,
      (F.flow.connection t).iQ x ≤ B)
    {K : Set cZ} (hK : Ql K) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ {U : Set cZ}, IsOpen U →
      ∀ {e : cZ → cZ}, Qf (𝓡 3) (𝓡 3) ∞ e U →
      (∀ x ∈ U, (mfderiv (𝓡 3) (𝓡 3) e x).IsInvertible) →
      (∀ x ∈ U, ∀ u v : Qc (𝓡 3) x, g0.metric.inner x u v =
        g0.metric.inner (e x) (mfderiv (𝓡 3) (𝓡 3) e x u)
          (mfderiv (𝓡 3) (𝓡 3) e x v)) →
      ∀ t ∈ Ico 0 S, ∀ x ∈ K, x ∈ U →
        ‖fderiv ℝ ((F.flow.metric t).c7 e) x‖ ≤ G := by
  classical
  obtain ⟨a, b, ha, hb, hell⟩ := fVW P F hSF hB.le kL hK
  choose C hC ikT using fun k => pwI P E0 F
    hS hSF hB kL k
  obtain ⟨D, hD, aoC⟩ := aaI.c0V
    3 0 C (fun k => (hC k).le) ha hb 1 le_rfl
  obtain ⟨Z, hZ⟩ := hK.exists_bound_of_continuousOn
    (f := iteratedFDeriv ℝ 1 g0.metric.jd)
    (fun x _ => ((g0.metric.afL x).continuousAt_iteratedFDeriv
      (by exact_mod_cast le_top)).continuousWithinAt)
  refine ⟨max Z 1 * Real.exp (2 * D * S), by positivity, ?_⟩
  intro U hU e he hinv d7 t ht x hx hxU
  let c := fun t => (F.flow.metric t).c7 e
  have hcoeff := F.flow.smooth.eTW hU he
  have aox : ContDiffOn ℝ ∞
      (fun p : ℝ × cZ => iteratedFDeriv ℝ 1 (c p.1) p.2)
      (Ico 0 F.lifetime ×ˢ U) :=
    hcoeff.c2C hU 1
  have hsub : Ioo 0 S ⊆ Ico 0 F.lifetime := fun _ hs => ⟨hs.1.le, hs.2.trans_le hSF⟩
  have hne : (Ioo 0 S).Nontrivial := by
    refine ⟨S / 3, ⟨?_, ?_⟩, 2 * S / 3, ⟨?_, ?_⟩, ?_⟩ <;> linarith
  let H := Poincare.Geometry.bY.ad8.asr F.flow hsub ordConnected_Ioo hne
  have hbound (s : ℝ) (hs : s ∈ Ioo 0 S) :
      ‖deriv (fun u => iteratedFDeriv ℝ 1 (c u) x) s‖ ≤
        D * (1 + ‖iteratedFDeriv ℝ 1 (c s) x‖) := by
    exact aoC H isOpen_Ioo hU he hinv hs hxU
      (fun v => (hell s ⟨hs.1.le, hs.2⟩ x hx e (d7 x hxU) v).1)
      (fun v => (hell s ⟨hs.1.le, hs.2⟩ x hx e (d7 x hxU) v).2)
      (fun j _ => ikT j s ⟨hs.1.le, hs.2⟩ (e x)) (by intros; omega)
  let T := (t + S) / 2
  have htT : t ≤ T := by dsimp [T]; linarith [ht.2]
  have hTS : T < S := by dsimp [T]; linarith [ht.2]
  have hc : Qg (fun u => iteratedFDeriv ℝ 1 (c u) x) (Icc 0 T) := by
    apply aox.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
    exact fun _ hu => ⟨⟨hu.1, (hu.2.trans_lt hTS).trans_le hSF⟩, hxU⟩
  have hd (s : ℝ) (hs : s ∈ Ioo 0 T) :
      Qx ℝ (fun u => iteratedFDeriv ℝ 1 (c u) x) s := by
    have hreg := aox.mono (prod_mono hsub (Subset.refl U))
    have hat := hreg.contDiffAt (x := (s, x))
      ((isOpen_Ioo.prod hU).mem_nhds ⟨⟨hs.1, hs.2.trans hTS⟩, hxU⟩)
    exact (hat.comp s (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  have hgr := jPp hc hd hD
    (fun s hs => hbound s ⟨hs.1, hs.2.trans hTS⟩) ⟨ht.1, htT⟩
  have hzero : c 0 =ᶠ[𝓝 x] g0.metric.jd := by
    filter_upwards [hU.mem_nhds hxU] with y hy
    dsimp [c]
    rw [F.aPW]
    ext u v
    exact (d7 y hy u v).symm
  rw [(hzero.iteratedFDeriv (𝕜 := ℝ) 1).eq_of_nhds] at hgr
  rw [norm_iteratedFDeriv_one] at hgr
  exact hgr.trans (mul_le_mul (max_le_max (hZ x hx) le_rfl)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2.le (by positivity)))
    (Real.exp_pos _).le (by positivity))
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.nD
open aDt
universe u
variable {n dH dA dS : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  (qH : FH n ≃L[ℝ] Qa ℝ (Fin dH))
  (qA : FA n ≃L[ℝ] Qa ℝ (Fin dA))
  (qS : FS n ≃L[ℝ] Qa ℝ (Fin dS))
  {g g' : RiemannianMetric n M} (D : aO g) (D' : aO g')
noncomputable def b6O (x : M) : ℝ :=
  let H : FH n := g.inner x - g'.inner x
  let A : FA n := CovariantDerivative.difference D.connection D'.connection x
  let S : FS n := bcE D x - bcE D' x
  (∑ i, qH H i ^ 2) + (∑ i, qA A i ^ 2) + (∑ i, qS S i ^ 2)
theorem fVA (x : M) :
    0 ≤ b6O qH qA qS D D' x := by
  dsimp only [b6O]
  positivity
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.nD
open RiemannianMetric
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M] [Qp M] [Qw M]
  [T3Space M] [SecondCountableTopology M]
theorem pt4
    (g : RiemannianMetric n M) (D : aO g) (p : M)
    (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R)
    (hcompact : Ql (closure (g.ball p R)))
    (m5 : ∀ x ∈ g.ball p R, ∀ v : Qc (𝓡 n) x, 0 ≤ D.e4 x v v) :
    AntitoneOn (fun r : ℝ => m7 g (g.ball p r) /
      ENNReal.ofReal r ^ n) (Ioo 0 R) := by
  rw [pt5]
  have hc0 : ENNReal.ofReal (axf n) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (bzK n)).ne'
  have hnorm (r : ℝ) (hr : 0 < r) :
      (g.e6 (g.ball p r) / ENNReal.ofReal (akE n 0 r)) *
          ENNReal.ofReal (axf n) =
        g.e6 (g.ball p r) / ENNReal.ofReal r ^ n := by
    rw [c7h hn, ENNReal.ofReal_mul (cF1 n),
      ENNReal.ofReal_pow hr.le,
      ENNReal.div_mul _ (Or.inr hc0) (Or.inr ENNReal.ofReal_ne_top),
      mul_comm (ENNReal.ofReal (axf n)),
      ENNReal.mul_div_cancel_right hc0 ENNReal.ofReal_ne_top]
  have hmono := (g.gkQ p hn hR
    (le_refl (0 : ℝ)) hcompact D (by
      intro x hx v
      simpa only [mul_zero, neg_zero, zero_mul] using m5 x hx v)).1
  intro r hr s hs hrs
  have hmul := mul_le_mul' (hmono hr hs hrs)
    (le_refl (ENNReal.ofReal (axf n)))
  simpa only [hnorm r hr.1, hnorm s hs.1] using hmul
theorem wOc
    [Qo M] (g : RiemannianMetric n M) (D : aO g)
    (hn : 1 ≤ n) (hcomplete : mC g)
    (m5 : ∀ x, ∀ v : Qc (𝓡 n) x, 0 ≤ D.e4 x v v) (p : M) :
    flB g p := by
  intro r s hrs
  have hs : 0 < (s : ℝ) := s.2
  have hmono := pt4 g D p hn
    (mul_pos two_pos hs) (Proofs.M09.bri g hcomplete p (2 * s))
    (fun x _ v => m5 x v)
  exact hmono ⟨r.2, by change (r : ℝ) ≤ s at hrs; linarith⟩
    ⟨s.2, by linarith⟩ hrs
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 8
open scoped BigOperators
namespace PoincareMT.nD
open aDt
theorem lOU {n dH dA dS : ℕ}
    (qH : FH n ≃L[ℝ] Qa ℝ (Fin dH))
    (qA : FA n ≃L[ℝ] Qa ℝ (Fin dA))
    (qS : FS n ≃L[ℝ] Qa ℝ (Fin dS)) {m : ℝ} (hm : 0 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : V n →L[ℝ] V n), ‖L‖ ≤ m → ‖L.inverse‖ ≤ m →
      ∀ (H H' : FH n) (A A' : FA n) (S S' : FS n),
        (∀ u v, H u v = H' (L u) (L v)) →
        (∀ u v, A u v = L.inverse (A' (L u) (L v))) →
        (∀ u v w, S u v w = L.inverse (S' (L u) (L v) (L w))) →
        (∑ i, qH H i ^ 2) + (∑ i, qA A i ^ 2) + (∑ i, qS S i ^ 2) ≤
          C * ((∑ i, qH H' i ^ 2) + (∑ i, qA A' i ^ 2) + (∑ i, qS S' i ^ 2)) := by
  let cH := ‖qH.toContinuousLinearMap‖ * m ^ 2 * ‖qH.symm.toContinuousLinearMap‖
  let cA := ‖qA.toContinuousLinearMap‖ * m ^ 3 * ‖qA.symm.toContinuousLinearMap‖
  let cS := ‖qS.toContinuousLinearMap‖ * m ^ 4 * ‖qS.symm.toContinuousLinearMap‖
  let C := cH ^ 2 + cA ^ 2 + cS ^ 2
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro L hL hLi H H' A A' S S' hH hA hS
  have hHb : ‖H‖ ≤ m ^ 2 * ‖H'‖ := by
    have hh := ContinuousLinearMap.puP L
      (ContinuousLinearMap.id ℝ ℝ) H H' hH
    simp only [ContinuousLinearMap.norm_id, one_mul] at hh
    calc
      ‖H‖ ≤ ‖H'‖ * ‖L‖ ^ 2 := hh
      _ ≤ ‖H'‖ * m ^ 2 := by gcongr
      _ = m ^ 2 * ‖H'‖ := by ring
  have hAb : ‖A‖ ≤ m ^ 3 * ‖A'‖ := by
    calc
      ‖A‖ ≤ ‖L.inverse‖ * ‖A'‖ * ‖L‖ ^ 2 :=
        ContinuousLinearMap.puP L L.inverse A A' hA
      _ ≤ m * ‖A'‖ * m ^ 2 := by gcongr
      _ = m ^ 3 * ‖A'‖ := by ring
  have hSb : ‖S‖ ≤ m ^ 4 * ‖S'‖ := by
    calc
      ‖S‖ ≤ ‖L.inverse‖ * ‖S'‖ * ‖L‖ ^ 3 :=
        ContinuousLinearMap.wUm L L.inverse S S' hS
      _ ≤ m * ‖S'‖ * m ^ 3 := by gcongr
      _ = m ^ 4 * ‖S'‖ := by ring
  have jU {T : Type} [Qh T] [Qq ℝ T] {d : ℕ}
      (q : T ≃L[ℝ] Qa ℝ (Fin d)) {X Y : T} {b : ℝ}
      (hb : 0 ≤ b) (hXY : ‖X‖ ≤ b * ‖Y‖) :
      ‖q X‖ ≤ (‖q.toContinuousLinearMap‖ * b * ‖q.symm.toContinuousLinearMap‖) * ‖q Y‖ := by
    have hY : ‖Y‖ ≤ ‖q.symm.toContinuousLinearMap‖ * ‖q Y‖ := by
      simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] using
        q.symm.toContinuousLinearMap.le_opNorm (q Y)
    calc
      ‖q X‖ ≤ ‖q.toContinuousLinearMap‖ * ‖X‖ := q.toContinuousLinearMap.le_opNorm X
      _ ≤ ‖q.toContinuousLinearMap‖ * (b * ‖Y‖) := by gcongr
      _ ≤ ‖q.toContinuousLinearMap‖ * (b * (‖q.symm.toContinuousLinearMap‖ * ‖q Y‖)) := by
        gcongr
      _ = _ := by ring
  have hqH : ‖qH H‖ ≤ cH * ‖qH H'‖ := jU qH (by positivity) hHb
  have hqA : ‖qA A‖ ≤ cA * ‖qA A'‖ := jU qA (by positivity) hAb
  have hqS : ‖qS S‖ ≤ cS * ‖qS S'‖ := jU qS (by positivity) hSb
  have hsq {a b c : ℝ} (ha : 0 ≤ a)
      (hab : a ≤ c * b) (hcC : c ^ 2 ≤ C) : a ^ 2 ≤ C * b ^ 2 := by
    have hh := pow_le_pow_left₀ ha hab 2
    rw [mul_pow] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hcC (sq_nonneg b))
  have hCH : cH ^ 2 ≤ C := (le_add_of_nonneg_right (sq_nonneg cA)).trans
    (le_add_of_nonneg_right (sq_nonneg cS))
  have hCA : cA ^ 2 ≤ C := (le_add_of_nonneg_left (sq_nonneg cH)).trans
    (le_add_of_nonneg_right (sq_nonneg cS))
  have hCS : cS ^ 2 ≤ C := le_add_of_nonneg_left (add_nonneg (sq_nonneg cH) (sq_nonneg cA))
  have hsH := hsq (norm_nonneg _) hqH hCH
  have hsA := hsq (norm_nonneg _) hqA hCA
  have hsS := hsq (norm_nonneg _) hqS hCS
  rw [← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq,
    ← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq,
    ← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq]
  simpa only [mul_add] using add_le_add (add_le_add hsH hsA) hsS
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open scoped BigOperators
namespace PoincareMT.nD.aDt
noncomputable def irN {n : ℕ} (T : FS n) (u v : V n) : ℝ :=
  ∑ k : Fin n, EuclideanSpace.proj k (T (EuclideanSpace.single k 1) u v)
noncomputable def fVo {n : ℕ} (I : Inverse n) (T : FS n)
    (u v w : V n) : V n :=
  let e := fun i : Fin n => EuclideanSpace.single i (1 : ℝ)
  ∑ i : Fin n, ∑ j : Fin n, EuclideanSpace.proj i (I (EuclideanSpace.proj j)) •
    (T (T u v (e i)) (e j) w - (2 : ℝ) • T v (e i) (T (e j) u w) +
      (2 : ℝ) • T (e i) u (T v (e j) w) + irN T (T u v w) (e i) • e j -
      irN T u (e i) • T (e j) v w -
      irN T v (e i) • T u (e j) w -
      irN T w (e i) • T u v (e j))
noncomputable def ewm {n : ℕ}
    (G G' : FH n) (R R' : FS n) : Raw n := fun l j k m =>
  EuclideanSpace.proj l
    (fVo G.inverse R (EuclideanSpace.single j 1)
      (EuclideanSpace.single k 1) (EuclideanSpace.single m 1) -
    fVo G'.inverse R' (EuclideanSpace.single j 1)
      (EuclideanSpace.single k 1) (EuclideanSpace.single m 1))
theorem wQL {n dH dS : ℕ}
    (qH : FH n ≃L[ℝ] Qa ℝ (Fin dH))
    (qS : FS n ≃L[ℝ] Qa ℝ (Fin dS)) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (G G' : FH n), G.IsInvertible → G'.IsInvertible →
      ∀ (R R' : FS n), ‖G.inverse‖ ≤ M → ‖G'.inverse‖ ≤ M → ‖R‖ ≤ M → ‖R'‖ ≤ M →
        (∑ alpha : Fin dS, 2 * qS (R - R') alpha *
          cbW qS (ewm G G' R R') alpha) ≤
          C * ((∑ i, qH (G - G') i ^ 2) + (∑ i, qS (R - R') i ^ 2)) := by
  classical
  let e := fun i : Fin n => EuclideanSpace.single i (1 : ℝ)
  let B : Fin n → Fin n → Fin n → Fin n → FS n := fun l j k m =>
    (EuclideanSpace.proj j).smulRight ((EuclideanSpace.proj k).smulRight
      ((EuclideanSpace.proj m).smulRight (e l)))
  let theta := fun alpha : Fin dS => ∑ l, ∑ j, ∑ k, ∑ m, |qS (B l j k m) alpha|
  let T := ∑ alpha, theta alpha
  let C0 := (n : ℝ) ^ 2 * (5 + 4 * n) *
    (M ^ 4 * ‖qH.symm.toContinuousLinearMap‖ +
      2 * M ^ 2 * ‖qS.symm.toContinuousLinearMap‖)
  have hC0 : 0 ≤ C0 := by dsimp [C0]; positivity
  have lX (alpha : Fin dS) : 0 ≤ theta alpha := by dsimp [theta]; positivity
  have hT : 0 ≤ T := Finset.sum_nonneg (fun alpha _ => lX alpha)
  refine ⟨3 * T * C0, by positivity, fun G G' hG hG' R R' hI hI' hR hR' => ?_⟩
  let h := qH (G - G')
  let s := qS (R - R')
  have hh : ‖G - G'‖ ≤ ‖qH.symm.toContinuousLinearMap‖ * ‖h‖ := by
    simpa only [h, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
      using qH.symm.toContinuousLinearMap.le_opNorm h
  have hs : ‖R - R'‖ ≤ ‖qS.symm.toContinuousLinearMap‖ * ‖s‖ := by
    simpa only [s, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
      using qS.symm.toContinuousLinearMap.le_opNorm s
  have he (i : Fin n) : ‖e i‖ = 1 := by simp [e, PiLp.norm_single]
  have z8 (l j k m : Fin n) : |ewm G G' R R' l j k m| ≤
      C0 * (‖h‖ + ‖s‖) := by
    have hr := Proofs.M03.lyV G G' hG hG' R R'
      (e j) (e k) (e m)
    change ‖fVo G.inverse R (e j) (e k) (e m) -
      fVo G'.inverse R' (e j) (e k) (e m)‖ ≤ _ at hr
    simp only [he, mul_one] at hr
    have hc := PiLp.norm_apply_le
      (fVo G.inverse R (e j) (e k) (e m) -
        fVo G'.inverse R' (e j) (e k) (e m)) l
    rw [Real.norm_eq_abs] at hc
    refine (hc.trans hr).trans ?_
    calc
      _ ≤ (n : ℝ) ^ 2 * (5 + 4 * n) *
          (M * (‖qH.symm.toContinuousLinearMap‖ * ‖h‖) * M * M ^ 2 +
            M * (M + M) * (‖qS.symm.toContinuousLinearMap‖ * ‖s‖)) := by gcongr
      _ ≤ C0 * (‖h‖ + ‖s‖) := by
        dsimp only [C0]
        nlinarith only [mul_nonneg
          (show 0 ≤ (n : ℝ) ^ 2 * (5 + 4 * n) * M ^ 4 *
            ‖qH.symm.toContinuousLinearMap‖ by positivity) (norm_nonneg s),
          mul_nonneg (show 0 ≤ (n : ℝ) ^ 2 * (5 + 4 * n) * 2 * M ^ 2 *
            ‖qS.symm.toContinuousLinearMap‖ by positivity) (norm_nonneg h)]
  have hq (alpha : Fin dS) :
      |cbW qS (ewm G G' R R') alpha| ≤
        theta alpha * (C0 * (‖h‖ + ‖s‖)) := by
    dsimp only [cbW, LinearMap.coe_mk, AddHom.coe_mk, theta, B, e]
    simp only [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro l _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro j _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro k _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro m _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (z8 l j k m) (abs_nonneg _)
  have hpoint (alpha : Fin dS) :
      2 * s alpha * cbW qS (ewm G G' R R') alpha ≤
        2 * ‖s‖ * (theta alpha * (C0 * (‖h‖ + ‖s‖))) := by
    have hsc : |s alpha| ≤ ‖s‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le s alpha
    calc
      _ ≤ |2 * s alpha *
        cbW qS (ewm G G' R R') alpha| :=
          le_abs_self _
      _ = 2 * |s alpha| *
          |cbW qS (ewm G G' R R') alpha| := by
        rw [abs_mul, abs_mul]
        norm_num
      _ ≤ _ := by gcongr; exact hq alpha
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun alpha _ => hpoint alpha)
  have hright : (∑ alpha : Fin dS, 2 * ‖s‖ * (theta alpha * (C0 * (‖h‖ + ‖s‖)))) =
      T * C0 * (2 * ‖s‖ * (‖h‖ + ‖s‖)) := by
    dsimp only [T]
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro alpha _
    ring
  rw [hright] at hsum
  have aRM : 2 * ‖s‖ * (‖h‖ + ‖s‖) ≤ 3 * (‖h‖ ^ 2 + ‖s‖ ^ 2) := by
    nlinarith [sq_nonneg (‖h‖ - ‖s‖), sq_nonneg ‖h‖]
  have hfinal := hsum.trans (mul_le_mul_of_nonneg_left aRM (mul_nonneg hT hC0))
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at hfinal
  change _ ≤ 3 * T * C0 * ((∑ i, h i ^ 2) + (∑ i, s i ^ 2))
  nlinarith only [hfinal]
end PoincareMT.nD.aDt
end
section
set_option maxSynthPendingDepth 8
open Set
open scoped BigOperators
namespace PoincareMT.nD.aDt
variable {X : Type*} [Qb X] {K : Set X} {n : ℕ}
theorem jPo {gamma : X → Gamma n} {T : X → Raw n}
    (kN : ∀ i j l, Qg (fun p => gamma p i j l) K)
    (hT : ∀ l j k m, Qg (fun p => T p l j k m) K) (d l j k m : Fin n) :
    Qg (fun p => b2i (gamma p) d (T p) l j k m) K := by
  dsimp only [b2i, LinearMap.coe_mk, AddHom.coe_mk]
  exact continuousOn_finsetSum _ (fun b _ =>
    ((((kN d b l).mul (hT b j k m)).sub ((kN d j b).mul (hT l b k m))).sub
      ((kN d k b).mul (hT l j b m))).sub ((kN d m b).mul (hT l j k b)))
theorem irP {gamma : X → Gamma n} {T : X → bdU n}
    (kN : ∀ i j l, Qg (fun p => gamma p i j l) K)
    (hT : ∀ i l j k m, Qg (fun p => T p i l j k m) K) (l j k m : Fin n) :
    Qg (fun p => flQ (gamma p) (T p) l j k m) K := by
  dsimp only [flQ, LinearMap.coe_mk, AddHom.coe_mk]
  exact continuousOn_finsetSum _ (fun i _ =>
    (jPo kN (hT i) i l j k m).add
      (continuousOn_finsetSum _ (fun b _ => (kN i b i).mul (hT b l j k m))))
theorem flR {dS : ℕ}
    (qS : FS n ≃L[ℝ] Qa ℝ (Fin dS)) {T : X → Raw n}
    (hT : ∀ l j k m, Qg (fun p => T p l j k m) K) (alpha : Fin dS) :
    Qg (fun p => cbW qS (T p) alpha) K := by
  dsimp only [cbW, LinearMap.coe_mk, AddHom.coe_mk]
  exact continuousOn_finsetSum _ (fun l _ => continuousOn_finsetSum _ (fun j _ =>
    continuousOn_finsetSum _ (fun k _ => continuousOn_finsetSum _ (fun m _ =>
      continuousOn_const.mul (hT l j k m)))))
theorem ptc {I0 I1 : X → Inverse n} {kp : X → bdU n}
    (hI0 : Qg I0 K) (hI1 : Qg I1 K)
    (hkp : ∀ d l j k m, Qg (fun p => kp p d l j k m) K)
    (H : FH n) (i l j k m : Fin n) :
    Qg (fun p => gFC (I0 p) (I1 p) (kp p) H i l j k m) K := by
  dsimp only [gFC, LinearMap.coe_mk, AddHom.coe_mk]
  apply continuousOn_finsetSum
  intro d _
  exact (((EuclideanSpace.proj i).continuous.comp_continuousOn
    (hI0.clm_apply (H.continuous.comp_continuousOn
      (hI1.clm_apply continuousOn_const)))).neg).mul (hkp d l j k m)
theorem ptd {I0 : X → Inverse n} {R1 : X → Raw n}
    (hI0 : Qg I0 K)
    (hR1 : ∀ l j k m, Qg (fun p => R1 p l j k m) K)
    (A : FA n) (i l j k m : Fin n) :
    Qg (fun p => cO3 (I0 p) (R1 p) A i l j k m) K := by
  dsimp only [cO3, LinearMap.coe_mk, AddHom.coe_mk]
  exact continuousOn_finsetSum _ (fun d _ =>
    ((EuclideanSpace.proj i).continuous.comp_continuousOn
      (hI0.clm_apply continuousOn_const)).mul
        (jPo (gamma := fun _ : X => ag A)
          (fun _ _ _ => continuousOn_const) hR1 d l j k m))
theorem pte {I0 : X → Inverse n} {gamma : X → Gamma n}
    (hI0 : Qg I0 K)
    (kN : ∀ i j l, Qg (fun p => gamma p i j l) K)
    (S : FS n) (i l j k m : Fin n) :
    Qg (fun p => gFD (I0 p) (gamma p) S i l j k m) K := by
  dsimp only [gFD, LinearMap.coe_mk, AddHom.coe_mk]
  exact continuousOn_finsetSum _ (fun d _ =>
    ((EuclideanSpace.proj i).continuous.comp_continuousOn
      (hI0.clm_apply continuousOn_const)).mul
        (jPo (T := fun _ : X => raw S)
          kN (fun _ _ _ _ => continuousOn_const) d l j k m))
theorem wQN {dS : ℕ} {I0 : X → Inverse n}
    (hI0 : Qg I0 K) (qS : FS n ≃L[ℝ] Qa ℝ (Fin dS))
    (d : Fin dS × Fin n → ℝ) (i l j k m : Fin n) :
    Qg (fun p => irL (I0 p) qS d i l j k m) K := by
  dsimp only [irL, LinearMap.coe_mk, AddHom.coe_mk]
  exact continuousOn_finsetSum _ (fun b _ =>
    ((EuclideanSpace.proj i).continuous.comp_continuousOn
      (hI0.clm_apply continuousOn_const)).mul continuousOn_const)
theorem wQO {vp : X → bdU n}
    (hvp : ∀ i l j k m, Qg (fun p => vp p i l j k m) K)
    (A : FA n) (l j k m : Fin n) :
    Qg (fun p => irM (vp p) A l j k m) K := by
  dsimp only [irM, LinearMap.coe_mk, AddHom.coe_mk]
  exact irP (gamma := fun _ : X => ag A)
    (fun _ _ _ => continuousOn_const) hvp l j k m
end PoincareMT.nD.aDt
end
section
set_option maxSynthPendingDepth 8
open scoped BigOperators
noncomputable section
namespace PoincareMT.nD.aDt
def fVI (n : ℕ) : Gamma n →ₗ[ℝ] Gamma n where
  toFun C i j k := -C i j k - C j k i + C k i j
  map_add' C C' := by
    ext i j k
    simp only [Pi.add_apply]
    ring
  map_smul' r C := by
    ext i j k
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    ring
def fVs {n dS : ℕ}
    (qS : FS n ≃L[ℝ] Qa ℝ (Fin dS)) :
    (Fin dS × Fin n → ℝ) →ₗ[ℝ] Gamma n where
  toFun d i j k := ∑ beta : Fin dS,
    (∑ l : Fin n, raw (qS.symm (EuclideanSpace.single beta 1)) l l j k) * d (beta, i)
  map_add' d d' := by
    ext i j k
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r d := by
    ext i j k
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro beta _
    ring
def fVw {n : ℕ} (gamma : Gamma n) : FS n →ₗ[ℝ] Gamma n where
  toFun S i j k :=
    -(∑ p : Fin n, gamma i j p * ∑ l : Fin n, raw S l l p k) -
      ∑ p : Fin n, gamma i k p * ∑ l : Fin n, raw S l l j p
  map_add' S S' := by
    ext i j k
    simp only [raw, map_add, add_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' r S := by
    ext i j k
    simp only [raw, map_smul, smul_apply, Pi.smul_apply, RingHom.id_apply,
      smul_eq_mul, Finset.mul_sum]
    simp only [mul_left_comm _ r]
    simp only [mul_neg, mul_sub, Finset.mul_sum]
def fVv {n : ℕ} (R1 : Raw n) : FA n →ₗ[ℝ] Gamma n where
  toFun A i j k :=
    -(∑ p : Fin n, ag A i j p * ∑ l : Fin n, R1 l l p k) -
      ∑ p : Fin n, ag A i k p * ∑ l : Fin n, R1 l l j p
  map_add' A A' := by
    ext i j k
    simp only [ag, map_add, add_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' r A := by
    ext i j k
    simp only [ag, map_smul, smul_apply, Pi.smul_apply, RingHom.id_apply,
      smul_eq_mul, Finset.mul_sum, mul_assoc]
    simp only [mul_neg, mul_sub, Finset.mul_sum]
def ewr {n : ℕ} (I0 : Inverse n) : Gamma n →ₗ[ℝ] FA n where
  toFun P := ContinuousLinearMap.a77 (p := 2) (q := 2)
    (fun j i => I0 (∑ k : Fin n, P i j k • EuclideanSpace.proj k))
  map_add' P Q := by
    have h : (fun j i => I0 (∑ k : Fin n, (P + Q) i j k • EuclideanSpace.proj k)) =
        (fun j i => I0 (∑ k : Fin n, P i j k • EuclideanSpace.proj k)) +
          (fun j i => I0 (∑ k : Fin n, Q i j k • EuclideanSpace.proj k)) := by
      funext j i
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add]
    rw [h, map_add]
  map_smul' r P := by
    have h : (fun j i => I0 (∑ k : Fin n, (r • P) i j k • EuclideanSpace.proj k)) =
        r • (fun j i => I0 (∑ k : Fin n, P i j k • EuclideanSpace.proj k)) := by
      funext j i
      simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, map_smul]
    rw [h, map_smul]
    rfl
def isj {n : ℕ} (I0 : Inverse n) (vp : Fin n → Fin n → V n) :
    FH n →ₗ[ℝ] FA n where
  toFun H := ContinuousLinearMap.a77 (p := 2) (q := 2)
    (fun j i => -I0 (H (vp i j)))
  map_add' H H' := by
    have h : (fun j i => -I0 ((H + H') (vp i j))) =
        (fun j i => -I0 (H (vp i j))) + (fun j i => -I0 (H' (vp i j))) := by
      funext j i
      simp only [add_apply, map_add, neg_add, Pi.add_apply]
    rw [h, map_add]
  map_smul' r H := by
    have h : (fun j i => -I0 ((r • H) (vp i j))) =
        r • (fun j i => -I0 (H (vp i j))) := by
      funext j i
      simp only [smul_apply, map_smul, Pi.smul_apply, smul_neg]
    rw [h, map_smul]
    rfl
def jPU {n dS : ℕ}
    (qS : FS n ≃L[ℝ] Qa ℝ (Fin dS)) (I0 : Inverse n) :
    (Fin dS × Fin n → ℝ) →ₗ[ℝ] FA n :=
  (ewr I0).comp ((fVI n).comp (fVs qS))
def jPV {n : ℕ} (I0 : Inverse n) (R1 : Raw n) : FA n →ₗ[ℝ] FA n :=
  (ewr I0).comp ((fVI n).comp (fVv R1))
def jPW {n : ℕ} (I0 : Inverse n) (gamma : Gamma n) : FS n →ₗ[ℝ] FA n :=
  (ewr I0).comp ((fVI n).comp (fVw gamma))
def isk {n dA : ℕ}
    (qA : FA n ≃L[ℝ] Qa ℝ (Fin dA)) : FA n →ₗ[ℝ] (Fin dA → ℝ) :=
  LinearMap.pi fun alpha => (EuclideanSpace.proj alpha).toLinearMap.comp qA.toLinearMap
def gFQ {n dS : ℕ}
    (qS : FS n ≃L[ℝ] Qa ℝ (Fin dS)) (I0 : Inverse n)
    (gamma : Gamma n) (R1 : Raw n) (vp : Fin n → Fin n → V n)
    (d : Fin dS × Fin n → ℝ) (H : FH n) (A : FA n) (S : FS n) : FA n :=
  jPU qS I0 d + isj I0 vp H +
    jPV I0 R1 A + jPW I0 gamma S
end PoincareMT.nD.aDt
end
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.rH
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
def flz {a b : ℝ} (hab : a < b) (F : bY n M (Icc a b)) :
    bY n M (Ioo a b) where
  metric := F.metric
  connection := F.connection
  interval := ordConnected_Ioo
  nontrivial := by
    obtain ⟨c, hac, hcb⟩ := exists_between hab
    obtain ⟨d, hcd, hdb⟩ := exists_between hcb
    exact ⟨c, ⟨hac, hcb⟩, d, ⟨hac.trans hcd, hdb⟩, hcd.ne⟩
  smooth := F.smooth.mono (prod_mono Ioo_subset_Icc_self (Subset.refl _))
  equation t ht x v w := (F.equation t (Ioo_subset_Icc_self ht) x v w).mono Ioo_subset_Icc_self
private theorem wKC
    {V E : Type*} [Qh V] [Qq ℝ V]
    [Qh E] [Qq ℝ E]
    (f : ℝ → V → E) (x : V) {t : ℝ} (hf : Qx ℝ (fun s => f s x) t) :
    ‖deriv (fun s => iteratedFDeriv ℝ 0 (f s) x) t‖ = ‖deriv (fun s => f s x) t‖ := by
  let c := (continuousMultilinearCurryFin0 ℝ V E).symm
  have hd : Qm (fun s => iteratedFDeriv ℝ 0 (f s) x)
      (c (deriv (fun s => f s x) t)) t :=
    c.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt
  rw [hd.deriv, c.norm_map]
theorem pqK [T2Space M]
    {l r b K : ℝ} (hlr : l < r) (hb : 0 ≤ b) (hK : 0 ≤ K)
    (F : bY n M (Icc l r)) {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    {e : Qa ℝ (Fin n) → M} (he : Qf (𝓡 n) (𝓡 n) ∞ e U)
    (j4 : ∀ t ∈ Icc l r, ∀ x ∈ U, ∀ v,
      (F.metric t).c7 e x v v ≤ b * ‖v‖ ^ 2)
    (kq : ∀ t ∈ Icc l r, ∀ x ∈ U, (F.connection t).iQ (e x) ≤ K) :
    ∀ x ∈ U,
      (∀ t ∈ Icc l r, ‖iteratedFDeriv ℝ 0 ((F.metric t).c7 e) x‖ ≤ b) ∧
      (∀ s ∈ Icc l r, ∀ t ∈ Icc l r,
        ‖iteratedFDeriv ℝ 0 ((F.metric t).c7 e) x -
          iteratedFDeriv ℝ 0 ((F.metric s).c7 e) x‖ ≤
            (2 * (n : ℝ) ^ 3 * K * b) * |t - s|) := by
  intro x hx
  constructor
  · intro t ht
    rw [norm_iteratedFDeriv_zero]
    apply atf.cyO _ hb
    · exact fun v w => (F.metric t).symm _ _ _
    · intro v
      have hnonneg : 0 ≤ (F.metric t).c7 e x v v := by
        let w := mfderiv (𝓡 n) (𝓡 n) e x v
        change 0 ≤ (F.metric t).inner (e x) w w
        by_cases hw : w = 0
        · simp only [hw, map_zero]
          exact le_rfl
        · exact ((F.metric t).pos _ _ hw).le
      rw [abs_of_nonneg hnonneg]
      exact j4 t ht x hx v
  · apply lLn hlr
      ((fUW hlr F hU he 0 hx).of_le (by simp))
    intro t ht
    let G := flz hlr F
    rw [wKC _ x
      (G.gFc isOpen_Ioo hU he ht hx)]
    exact G.pqL isOpen_Ioo hU he ht hx hb hK
      (j4 t (Ioo_subset_Icc_self ht) x hx) (kq t (Ioo_subset_Icc_self ht) x hx)
theorem wKz
    (n q : ℕ) (K : ℕ → ℝ) (hK : ∀ j, 0 ≤ K j)
    {a b A Z T : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hA : 1 ≤ A)
    (hZ : 1 ≤ Z) (hT : 0 ≤ T) :
    ∃ B L : ℝ, 1 ≤ B ∧ 0 ≤ L ∧
      ∀ {M : Type*} [Qb M]
        [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
        {l r : ℝ} (_hlr : l < r) (F : bY n M (Icc l r)), r - l ≤ T →
        ∀ {U : Set (Qa ℝ (Fin n))}, IsOpen U →
        ∀ {e : Qa ℝ (Fin n) → M}, Qf (𝓡 n) (𝓡 n) ∞ e U →
        (∀ y ∈ U, (mfderiv (𝓡 n) (𝓡 n) e y).IsInvertible) →
        (∀ t ∈ Icc l r, ∀ x ∈ U, ∀ v,
          a * ‖v‖ ^ 2 ≤ (F.metric t).c7 e x v v) →
        (∀ t ∈ Icc l r, ∀ x ∈ U, ∀ v,
          (F.metric t).c7 e x v v ≤ b * ‖v‖ ^ 2) →
        (∀ t ∈ Icc l r, ∀ x ∈ U, ∀ s ≤ q + 1,
          (F.connection t).aah s (e x) ≤ K s) →
        (∀ t ∈ Icc l r, ∀ x ∈ U, ∀ j, 1 ≤ j → j ≤ q →
          ‖iteratedFDeriv ℝ j ((F.metric t).c7 e) x‖ ≤ A) →
        (∀ x ∈ U, ‖iteratedFDeriv ℝ (q + 1) ((F.metric l).c7 e) x‖ ≤ Z) →
        ∀ x ∈ U,
          (∀ t ∈ Icc l r,
            ‖iteratedFDeriv ℝ (q + 1) ((F.metric t).c7 e) x‖ ≤ B) ∧
          (∀ s ∈ Icc l r, ∀ t ∈ Icc l r,
            ‖iteratedFDeriv ℝ (q + 1) ((F.metric t).c7 e) x -
              iteratedFDeriv ℝ (q + 1) ((F.metric s).c7 e) x‖ ≤ L * |t - s|) := by
  obtain ⟨C, hC, aoC⟩ := aaI.c0V
    n q K hK ha hb A hA
  let B := Z * Real.exp ((2 * C) * T)
  have hB : 1 ≤ B := by
    have hexp : 1 ≤ Real.exp ((2 * C) * T) := Real.one_le_exp_iff.mpr (by positivity)
    simpa only [one_mul] using mul_le_mul hZ hexp zero_le_one (by linarith : 0 ≤ Z)
  refine ⟨B, C * (1 + B), hB, by positivity, ?_⟩
  intro M _ _ _ l r hlr F htime U hU e he hi jG j4 kq qO oC x hx
  let G := flz hlr F
  let f := fun t => iteratedFDeriv ℝ (q + 1) ((F.metric t).c7 e) x
  have hf : ContDiffOn ℝ 1 f (Icc l r) :=
    (fUW hlr F hU he (q + 1) hx).of_le (by simp)
  have apU (t : ℝ) (ht : t ∈ Ioo l r) : ‖deriv f t‖ ≤ C * (1 + ‖f t‖) := by
    exact aoC G isOpen_Ioo hU he hi ht hx
      (jG t (Ioo_subset_Icc_self ht) x hx)
      (j4 t (Ioo_subset_Icc_self ht) x hx)
      (kq t (Ioo_subset_Icc_self ht) x hx)
      (fun j hj hjq => (qO t (Ioo_subset_Icc_self ht) x hx j hj hjq).trans
        (by simpa only [pow_one] using pow_le_pow_right₀ hA hj))
  have hbound (t : ℝ) (ht : t ∈ Icc l r) : ‖f t‖ ≤ B := by
    apply (po7 hlr hf hC hZ (oC x hx) apU t ht).trans
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left htime (by positivity))) (by linarith : 0 ≤ Z)
  refine ⟨hbound, ?_⟩
  apply lLn hlr hf
  intro t ht
  exact (apU t ht).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (hbound t (Ioo_subset_Icc_self ht))) hC)
end PoincareMT.rH
end
section
open scoped Manifold ContDiff Topology
namespace PoincareMT.rH
open aaI
local notation "E" n:max => EuclideanSpace ℝ (Fin n)
noncomputable local instance afbx (n : ℕ) :
    Qh (aaT n) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afby (n : ℕ) :
    Qq ℝ (aaT n) := ContinuousLinearMap.toNormedSpace
noncomputable local instance afbz (n : ℕ) :
    Qh (afh n) := Prod.normedAddCommGroup
noncomputable local instance afbA (n : ℕ) :
    Qq ℝ (afh n) := Prod.normedSpace
theorem flf {n : ℕ} (B A : E n → aaT n)
    (x : E n) {L : ℝ}
    (h : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j B x - iteratedFDeriv ℝ j A x‖ ≤ L) :
    ‖aax B x - aax A x‖ ≤ L := by
  change max ‖B x - A x‖ (max ‖fderiv ℝ B x - fderiv ℝ A x‖
    ‖fderiv ℝ (fderiv ℝ B) x - fderiv ℝ (fderiv ℝ A) x‖) ≤ L
  apply max_le
  · rw [← poZ]
    exact h 0 (by omega)
  · apply max_le
    · rw [po1]
      exact h 1 (by omega)
    · rw [po1, po0]
      exact h 2 le_rfl
theorem ppV {n : ℕ} (B : ℝ → E n → aaT n)
    (x : E n) {s t L : ℝ}
    (h : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (B t) x - iteratedFDeriv ℝ j (B s) x‖ ≤
      L * |t - s|) :
    ‖aax (B t) x - aax (B s) x‖ ≤ L * |t - s| :=
  flf _ _ x h
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.rH
theorem flo
    (P : aqZ.{u}) {n : ℕ} {M : Type u}
    [Qb M] [Qd (Qa ℝ (Fin n)) M]
    [Qe (𝓡 n) ∞ M] {g : RiemannianMetric n M} (D : aO g) :
    Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ D.aF := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡 n) ∞ (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) := ⟨g.inner, g.contMDiff, fun _ _ _ => rfl⟩
  have hD := P.curvature.acO n M g D
  have hs := (hD.2.1.ak7 (g := g)).2 univ isOpen_univ
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  change ContMDiff (𝓡 n) (𝓘(ℝ, ℝ)) ∞
    (fun x => ∑ i, D.e4 x (g.orthonormalBasis x i) (g.orthonormalBasis x i))
  simpa [contMDiffOn_univ, RiemannianMetric.ak7, aO.aF,
    aO.v9] using hs
section Contractions
variable {n : ℕ} {M N : Type*}
  [Qb M] [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M] [T2Space M]
  [Qb N] [Qd (Qa ℝ (Fin n)) N]
  [Qe (𝓡 n) ∞ N] [T2Space N]
  {g : RiemannianMetric n M} {h : RiemannianMetric n N}
theorem ppm
    (D : aO g) (D' : aO h) (x : M) (y : N)
    (L : Qc (𝓡 n) x ≃ₗ[ℝ] Qc (𝓡 n) y)
    (d7 : ∀ v w, h.inner y (L v) (L w) = g.inner x v w)
    (kq : ∀ v w a b, D'.jW y (L v) (L w) (L a) (L b) =
      D.jW x v w a b) :
    (∀ v w, D'.e4 y (L v) (L w) = D.e4 x v w) ∧
      D'.aF y = D.aF x ∧ D'.z6 y = D.z6 x := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : N → Type _) :=
    ⟨h.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qc (𝓡 n) y) := by
    unfold TangentSpace
    infer_instance
  let : FiniteDimensional ℝ (Qc (𝓡 n) x) := by
    unfold TangentSpace
    infer_instance
  let e := L.isometryOfInner d7
  let b := g.orthonormalBasis x
  have asq (v w : Qc (𝓡 n) x) :
      D'.e4 y (L v) (L w) = D.e4 x v w := by
    rw [M13.cPb D' y (b.map e)]
    change (∑ i, D'.jW y (L v) (L (b i)) (L w) (L (b i))) = _
    simp only [kq]
    rfl
  refine ⟨asq, ?_, ?_⟩
  · rw [M13.fFH D' y (b.map e)]
    change (∑ i, D'.e4 y (L (b i)) (L (b i))) = _
    simp only [asq]
    rfl
  · have hn := M13.dkP (M13.a9V D' y)
      (h.orthonormalBasis y) (b.map e)
    have hn0 := M13.dkP (M13.a9V D x)
      (g.orthonormalBasis x) b
    change D'.z6 y = ∑ i, ∑ j, D'.e4 y (L (b i)) (L (b j)) ^ 2 at hn
    change D.z6 x = ∑ i, ∑ j, D.e4 x (b i) (b j) ^ 2 at hn0
    calc
      D'.z6 y = ∑ i, ∑ j, D'.e4 y (L (b i)) (L (b j)) ^ 2 := hn
      _ = ∑ i, ∑ j, D.e4 x (b i) (b j) ^ 2 := by simp only [asq]
      _ = D.z6 x := hn0.symm
end Contractions
section kIV
local notation "E" n:max => EuclideanSpace ℝ (Fin n)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
variable {n : ℕ} {N : Type*} [Qb N] [Qd (E n) N]
  [Qe (𝓡 n) ∞ N] [T2Space N]
  {g : RiemannianMetric n (E n)} {h : RiemannianMetric n N}
theorem iqF
    (D : aO g) (D' : aO h) {f : E n → N} {x : E n}
    (hf : Qs (𝓡 n) (𝓡 n) ∞ f x)
    (hinv : ∀ᶠ y in 𝓝 x, (mfderiv (𝓡 n) (𝓡 n) f y).IsInvertible)
    (d7 : ∀ᶠ y in 𝓝 x, ∀ v w : E n, g.inner y v w = h.inner (f y)
      (mfderiv (𝓡 n) (𝓡 n) f y v) (mfderiv (𝓡 n) (𝓡 n) f y w)) :
    D'.aF (f x) = D.aF x ∧
      D'.z6 (f x) = D.z6 x := by
  obtain ⟨e, he⟩ := hinv.self_of_nhds
  apply (ppm D D' x (f x) e.toLinearEquiv
    (fun v w => ?_) (fun v w a b => ?_)).2
  · rw [d7.self_of_nhds, ← he]
    rfl
  · rw [D.cqU D' hf hinv d7, ← he]
    rfl
theorem ppd
    (D : aO g) (D' : aO h) {f : E n → N} {U : Set (E n)}
    (hU : IsOpen U) (hf : Qf (𝓡 n) (𝓡 n) ∞ f U)
    (hinv : ∀ y ∈ U, (mfderiv (𝓡 n) (𝓡 n) f y).IsInvertible)
    (d7 : ∀ y ∈ U, ∀ v w : E n, g.inner y v w = h.inner (f y)
      (mfderiv (𝓡 n) (𝓡 n) f y v) (mfderiv (𝓡 n) (𝓡 n) f y w))
    {x : E n} (hx : x ∈ U)
    (hscalar : Qs (𝓡 n) 𝓘(ℝ, ℝ) ∞ D'.aF (f x)) :
    D.laplacian D.aF x + 2 * D.z6 x =
      D'.laplacian D'.aF (f x) + 2 * D'.z6 (f x) := by
  have hid (y : E n) (hy : y ∈ U) :=
    iqF D D' (hf.contMDiffAt (hU.mem_nhds hy))
      (Filter.eventually_of_mem (hU.mem_nhds hy) (fun z hz => hinv z hz))
      (Filter.eventually_of_mem (hU.mem_nhds hy) (fun z hz => d7 z hz))
  have heq : D.aF =ᶠ[𝓝 x] D'.aF ∘ f := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (hid y hy).1.symm
  have hcomp : Qv ℝ ∞ (D'.aF ∘ f) x :=
    contMDiffAt_iff_contDiffAt.mp (hscalar.comp x (hf.contMDiffAt (hU.mem_nhds hx)))
  have ab7 : D.laplacian D.aF x =
      D.laplacian (D'.aF ∘ f) x := by
    rw [D.ens (lLx D).contDiffAt,
      D.ens hcomp, heq.fderiv_eq,
      (heq.fderiv (𝕜 := ℝ)).fderiv_eq]
  rw [ab7, D.b89 D'
    (hf.contMDiffAt (hU.mem_nhds hx))
    (Filter.eventually_of_mem (hU.mem_nhds hx) (fun z hz => hinv z hz))
    (Filter.eventually_of_mem (hU.mem_nhds hx) (fun z hz => d7 z hz)) hscalar,
    (hid x hx).2]
end kIV
end PoincareMT.rH
end
section
set_option maxSynthPendingDepth 12
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.rH
open PoincareMT.aaI
local notation "E" n:max => EuclideanSpace ℝ (Fin n)
noncomputable def bGa {n : ℕ} (J : afh n) : aaT n :=
  ∑ i, ∑ j, byo J (EuclideanSpace.basisFun (Fin n) ℝ i)
    (EuclideanSpace.basisFun (Fin n) ℝ j) •
      (innerSL ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)).smulRight
        (innerSL ℝ (EuclideanSpace.basisFun (Fin n) ℝ j))
theorem iqH {n : ℕ}
    {g : RiemannianMetric n (E n)} (D : aO g) (x : E n) :
    bGa (aax g.jd x) =
      (show E n →ₗ[ℝ] E n →ₗ[ℝ] ℝ from M13.a9V D x).toContinuousBilinearMap := by
  unfold bGa
  simp_rw [ePR D]
  exact (eTD (EuclideanSpace.basisFun (Fin n) ℝ)
    (show E n →ₗ[ℝ] E n →ₗ[ℝ] ℝ from M13.a9V D x).toContinuousBilinearMap).symm
theorem fUH {n : ℕ} {J : afh n}
    (hJ : J.1.IsInvertible) : Qv ℝ ∞ (@bGa n) J := by
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.sum
  intro j _
  exact (etz hJ _ _).smul contDiffAt_const
theorem wHv {n : ℕ} (g : RiemannianMetric n (E n))
    (x : E n) (B : aaT n) {a : ℝ} (ha : 0 < a)
    (hell : ∀ v : E n, a * ‖v‖ ^ 2 ≤ g.inner x v v) :
    (∑ i, ∑ j, (B (g.orthonormalBasis x i) (g.orthonormalBasis x j)) ^ 2) ≤
      (n : ℝ) ^ 2 * (‖B‖ / a) ^ 2 := by
  have hunit (i : Fin (Module.finrank ℝ (Qc (𝓡 n) x))) :
      g.inner x (g.orthonormalBasis x i) (g.orthonormalBasis x i) = 1 := by
    let : Bundle.RiemannianBundle (Qc (𝓡 n) : E n → Type _) :=
      ⟨g.toRiemannianMetric⟩
    change inner ℝ (g.orthonormalBasis x i) (g.orthonormalBasis x i) = 1
    rw [real_inner_self_eq_norm_sq, (g.orthonormalBasis x).norm_eq_one]
    norm_num
  have hterm (i j : Fin (Module.finrank ℝ (Qc (𝓡 n) x))) :
      (B (g.orthonormalBasis x i) (g.orthonormalBasis x j)) ^ 2 ≤ (‖B‖ / a) ^ 2 := by
    let u : E n := g.orthonormalBasis x i
    let v : E n := g.orthonormalBasis x j
    have hi := hell u
    have hj := hell v
    change a * ‖u‖ ^ 2 ≤ g.inner x (g.orthonormalBasis x i) (g.orthonormalBasis x i) at hi
    change a * ‖v‖ ^ 2 ≤ g.inner x (g.orthonormalBasis x j) (g.orthonormalBasis x j) at hj
    rw [hunit] at hi hj
    have hp : a * ‖u‖ * ‖v‖ ≤ 1 := by
      nlinarith [mul_nonneg ha.le (sq_nonneg (‖u‖ - ‖v‖))]
    have hB : |B u v| ≤ ‖B‖ / a := by
      apply (le_div_iff₀ ha).mpr
      calc
        _ ≤ (‖B‖ * ‖u‖ * ‖v‖) * a :=
          mul_le_mul_of_nonneg_right (B.le_opNorm₂ _ _) ha.le
        _ = ‖B‖ * (a * ‖u‖ * ‖v‖) := by ring
        _ ≤ ‖B‖ * 1 := mul_le_mul_of_nonneg_left hp (norm_nonneg _)
        _ = _ := mul_one _
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _)
      (div_nonneg (norm_nonneg _) ha.le)).mpr hB
  have hdim : Module.finrank ℝ (Qc (𝓡 n) x) = n := by
    unfold TangentSpace
    simp
  calc
    _ ≤ ∑ _i : Fin (Module.finrank ℝ (Qc (𝓡 n) x)),
        ∑ _j : Fin (Module.finrank ℝ (Qc (𝓡 n) x)), (‖B‖ / a) ^ 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = _ := by simp [hdim]; ring
theorem wHl {n : ℕ}
    {g : RiemannianMetric n (E n)} (D : aO g) (x : E n)
    {a : ℝ} (ha : 0 < a) (hell : ∀ v : E n, a * ‖v‖ ^ 2 ≤ g.inner x v v) :
    D.z6 x ≤ (n : ℝ) ^ 2 *
      (‖bGa (aax g.jd x)‖ / a) ^ 2 := by
  rw [iqH D]
  exact wHv g x
    (show E n →ₗ[ℝ] E n →ₗ[ℝ] ℝ from M13.a9V D x).toContinuousBilinearMap ha hell
end PoincareMT.rH
end
section
set_option maxSynthPendingDepth 16
open Filter
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.rH
open PoincareMT.aaI
local notation "E" n:max => EuclideanSpace ℝ (Fin n)
abbrev byL (n : ℕ) := afh n ×
  (Fin n → afh n) × (Fin n → Fin n → afh n)
noncomputable def a6Y {n : ℕ} (B : E n → aaT n)
    (x : E n) : byL n :=
  (aax B x,
    fun i => fderiv ℝ (aax B) x (EuclideanSpace.basisFun (Fin n) ℝ i),
    fun i j => fderiv ℝ (fderiv ℝ (aax B)) x
      (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j))
theorem c2A {n : ℕ} {B : E n → aaT n} {x : E n}
    (hB : Qv ℝ ∞ B x) : Qv ℝ ∞ (aax B) x := by
  have hB' := hB.fderiv_right (m := ∞) (by simp)
  exact hB.prodMk (hB'.prodMk (hB'.fderiv_right (m := ∞) (by simp)))
noncomputable def fUI {n : ℕ} (K : byL n) (i : Fin n) : ℝ :=
  fderiv ℝ (@aFc n) K.1 (K.2.1 i)
noncomputable def iqI {n : ℕ} (K : byL n)
    (i j : Fin n) : ℝ :=
  fderiv ℝ (fderiv ℝ (@aFc n)) K.1 (K.2.1 i) (K.2.1 j) +
    fderiv ℝ (@aFc n) K.1 (K.2.2 i j)
noncomputable def fUJ {n : ℕ} (J : afh n) : E n :=
  ∑ i, aKk J (EuclideanSpace.basisFun (Fin n) ℝ i)
    (J.1.inverse (EuclideanSpace.proj i))
noncomputable def eTC {n : ℕ} (K : byL n) : ℝ :=
  po3 (@aFc n)
    (fun L : byL n => L.1)
    (fun i (L : byL n) => L.2.1 i)
    (fun i j (L : byL n) => L.2.2 i j)
    (fun i j (L : byL n) =>
      EuclideanSpace.proj j (L.1.1.inverse (EuclideanSpace.proj i)))
    (fun i (L : byL n) => EuclideanSpace.proj i (fUJ L.1)) K
section ChainRule
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
noncomputable local instance ae8Z (n : ℕ) :
    Qh (aaT n) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance ae80 (n : ℕ) :
    Qq ℝ (aaT n) := ContinuousLinearMap.toNormedSpace
noncomputable local instance ae81 (n : ℕ) :
    Qh (afh n) := Prod.normedAddCommGroup
noncomputable local instance ae82 (n : ℕ) :
    Qq ℝ (afh n) := Prod.normedSpace
noncomputable local instance ae83 (n : ℕ) :
    Qh (E n →L[ℝ] afh n) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance ae84 (n : ℕ) :
    Qq ℝ (E n →L[ℝ] afh n) := ContinuousLinearMap.toNormedSpace
noncomputable local instance ae85 (n : ℕ) :
    Qh (E n →L[ℝ] E n →L[ℝ] afh n) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance ae86 (n : ℕ) :
    Qq ℝ (E n →L[ℝ] E n →L[ℝ] afh n) := ContinuousLinearMap.toNormedSpace
theorem ppG {n : ℕ}
    {g : RiemannianMetric n (E n)} (D : aO g) (x : E n) (i : Fin n) :
    fUI (a6Y g.jd x) i =
      fderiv ℝ D.aF x (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  have hJ := c2A (g.afL x)
  have hS : Qv ℝ ∞ (@aFc n)
      (aax g.jd x) :=
    ctD (g.akx x)
  have heq : D.aF = aFc ∘ aax g.jd :=
    funext fun y => (ev9 D y).symm
  rw [heq, fderiv_comp x (hS.differentiableAt (by simp)) (hJ.differentiableAt (by simp))]
  rfl
theorem wHz {n : ℕ}
    {g : RiemannianMetric n (E n)} (D : aO g) (x : E n) (i j : Fin n) :
    iqI (a6Y g.jd x) i j =
      fderiv ℝ (fderiv ℝ D.aF) x
        (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j) := by
  let J := aax g.jd
  have hJ : Qv ℝ ∞ J x :=
    c2A (g.afL x)
  have hS : Qv ℝ ∞ (@aFc n) (J x) :=
    ctD (g.akx x)
  have h := po2 hJ hS
    (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j)
  have heq : aFc ∘ J = D.aF :=
    funext fun y => ev9 D y
  rw [heq] at h
  exact h.symm
theorem ppl {n : ℕ}
    {g : RiemannianMetric n (E n)} (D : aO g) (x : E n) :
    eTC (a6Y g.jd x) =
      D.laplacian D.aF x := by
  have ab7 : D.laplacian D.aF x =
      (∑ i, fderiv ℝ (fderiv ℝ D.aF) x (EuclideanSpace.basisFun (Fin n) ℝ i)
        ((g.jd x).inverse (EuclideanSpace.proj i))) -
      fderiv ℝ D.aF x (∑ i, abq.aaZ
        g.jd x (EuclideanSpace.basisFun (Fin n) ℝ i)
        ((g.jd x).inverse (EuclideanSpace.proj i))) :=
    D.ens (lLx D).contDiffAt
  rw [ab7]
  have bTP : fUJ (a6Y g.jd x).1 =
      ∑ i, abq.aaZ g.jd x
        (EuclideanSpace.basisFun (Fin n) ℝ i)
        ((g.jd x).inverse (EuclideanSpace.proj i)) := by
    unfold fUJ
    apply Finset.sum_congr rfl
    intro i hi
    change aKk (aax g.jd x)
      (EuclideanSpace.basisFun (Fin n) ℝ i)
      ((g.jd x).inverse (EuclideanSpace.proj i)) = _
    rw [lLC D]
    simp only [aO.aeZ]
    rw [D.bbL]
    rfl
  change (∑ i, ∑ j,
    EuclideanSpace.proj j ((g.jd x).inverse (EuclideanSpace.proj i)) *
      iqI (a6Y g.jd x) i j) -
    (∑ i, EuclideanSpace.proj i
      (fUJ (a6Y g.jd x).1) *
      fUI (a6Y g.jd x) i) = _
  simp_rw [ppG D, wHz D]
  rw [bTP]
  have yA (L : E n →L[ℝ] ℝ) (v : E n) :
      (∑ j, EuclideanSpace.proj j v * L (EuclideanSpace.basisFun (Fin n) ℝ j)) = L v := by
    have h := congrArg L ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.sum_repr v)
    simpa only [map_sum, map_smul, smul_eq_mul, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
      PiLp.proj_apply] using h
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    exact yA _ _
  · exact yA _ _
end ChainRule
theorem wHA {n : ℕ} {J : afh n}
    (hJ : J.1.IsInvertible) : Qv ℝ ∞ (@fUJ n) J := by
  have hI : Qv ℝ ∞ (fun K : afh n => K.1.inverse) J :=
    hJ.contDiffAt_map_inverse.comp J contDiffAt_fst
  apply ContDiffAt.sum
  intro i _
  exact fUK hJ contDiffAt_const (hI.clm_apply contDiffAt_const)
theorem ppk {n : ℕ} {K : byL n}
    (hK : K.1.1.IsInvertible) : Qr (@eTC n) K := by
  have hA (i : Fin n) : Qr (fun L : byL n => L.2.1 i) K :=
    (continuous_apply i).continuousAt.comp continuousAt_snd.fst
  have hB (i j : Fin n) : Qr (fun L : byL n => L.2.2 i j) K :=
    (continuous_apply j).continuousAt.comp
      ((continuous_apply i).continuousAt.comp continuousAt_snd.snd)
  have hC : Qr (fun L : byL n => fUJ L.1) K :=
    (wHA hK).continuousAt.comp continuousAt_fst
  unfold eTC
  exact wGH (ctD hK)
    continuousAt_fst hA hB
    (fun i j => (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.continuousAt.comp
      ((wHu hK (EuclideanSpace.proj i)).comp continuousAt_fst))
    (fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.comp hC)
end PoincareMT.rH
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Manifold ContDiff Topology Bundle
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M]
  [Qp M] [Qw M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
omit [Qp M] [Qw M] [T3Space M] in
private theorem kT7 (g : RiemannianMetric n M)
    {p x : M} {R r : ℝ} (hR : 0 ≤ R) (hx : x ∈ g.ball p R) (hr : 0 ≤ r) :
    g.ball x r ⊆ g.ball p (R + r) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro y hy
  change g.edist p y < ENNReal.ofReal (R + r)
  rw [ENNReal.ofReal_add hR hr]
  exact lt_of_le_of_lt Manifold.riemannianEDist_triangle (ENNReal.add_lt_add hx hy)
theorem d4J₉₉ (g : RiemannianMetric n M) (p : M)
    {R : ℝ} (hR : 0 < R) : 0 < g.e6 (g.ball p R) := by
  obtain ⟨r, hbound, hr, hrR⟩ :=
    ((g.kT8 p (K := 2) (by norm_num)).and
      (Ioo_mem_nhdsGT hR)).exists
  have hpos : 0 < g.e6 (g.ball p r) := by
    by_contra! hzero
    have h := hbound.2
    rw [le_zero_iff.mp hzero, mul_zero] at h
    exact (Metric.measure_ball_pos volume (0 : Qa ℝ (Fin n)) hr).not_ge h
  exact hpos.trans_le (measure_mono fun y hy =>
    hy.trans_le (ENNReal.ofReal_le_ofReal hrR.le))
private theorem tqE
    [SecondCountableTopology M]
    (g : RiemannianMetric n M) (p : M) (hn : 1 ≤ n)
    {R δ κ : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hδR : δ ≤ R) (hκ : 0 ≤ κ)
    (hcompact : Ql (closure (g.ball p (5 * R))))
    (D : aO g)
    (m5 : ∀ x ∈ g.ball p (5 * R), ∀ v : Qc (𝓡 n) x,
      -(((n : ℝ) - 1) * κ) * g.inner x v v ≤ D.e4 x v v)
    {x : M} (hx : x ∈ g.ball p R) :
    (ENNReal.ofReal (akE n κ (δ / 2)) /
      ENNReal.ofReal (akE n κ (3 * R))) *
        g.e6 (g.ball p (2 * R)) ≤ g.e6 (g.ball x (δ / 2)) := by
  have aor : g.ball x (4 * R) ⊆ g.ball p (5 * R) := by
    convert kT7 g (by positivity) hx (by positivity : 0 ≤ 4 * R) using 1
    ring_nf
  have tqF : Ql (closure (g.ball x (4 * R))) :=
    hcompact.of_isClosed_subset isClosed_closure (closure_mono aor)
  have hpx : p ∈ g.ball x R := by
    change g.edist x p < ENNReal.ofReal R
    change g.edist p x < ENNReal.ofReal R at hx
    simpa only [edist, Manifold.riemannianEDist_comm] using hx
  have acM : g.ball p (2 * R) ⊆ g.ball x (3 * R) := by
    convert kT7 g (by positivity) hpx (by positivity : 0 ≤ 2 * R) using 1
    ring_nf
  exact (mul_le_mul_of_nonneg_left (measure_mono acM) (by positivity)).trans
    (g.gqh x hn (by positivity) hκ
      tqF D (fun y hy => m5 y (aor hy)) (by positivity)
      (by linarith) (by linarith))
private theorem tqG
    [SecondCountableTopology M]
    (g : RiemannianMetric n M) (p : M) (hn : 1 ≤ n)
    {R δ κ : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hδR : δ ≤ R) (hκ : 0 ≤ κ)
    (hcompact : Ql (closure (g.ball p (5 * R))))
    (D : aO g)
    (m5 : ∀ x ∈ g.ball p (5 * R), ∀ v : Qc (𝓡 n) x,
      -(((n : ℝ) - 1) * κ) * g.inner x v v ≤ D.e4 x v v)
    (S : Finset M) (hS : (↑S : Set M) ⊆ g.ball p R)
    (hsep : (↑S : Set M).Pairwise (fun x y => ENNReal.ofReal δ ≤ g.edist x y)) :
    (S.card : ℝ) ≤ akE n κ (3 * R) / akE n κ (δ / 2) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qz (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have cQ := bl1 hn hκ (by positivity : 0 < δ / 2)
  have abo := bl1 hn hκ (by positivity : 0 < 3 * R)
  have hball (x : M) (r : ℝ) : Metric.eball x (ENNReal.ofReal r) = g.ball x r := by
    ext y
    change g.edist y x < ENNReal.ofReal r ↔ g.edist x y < ENNReal.ofReal r
    rw [show g.edist y x = g.edist x y from Manifold.riemannianEDist_comm]
  have h := Poincare.MeasureTheory.tqH
    g.e6 S (r := ENNReal.ofReal (δ / 2))
    (c := akE n κ (δ / 2) / akE n κ (3 * R))
    (U := g.ball p (2 * R)) (div_pos cQ abo)
    (g.d4J₉₉ p (by positivity)).ne'
    (g.tqI p (by positivity)
      (by linarith : 2 * R < 5 * R) hcompact).ne ?_ ?_ ?_
  · simpa only [inv_div] using h
  · intro x hx y hy hxy
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      show δ / 2 + δ / 2 = δ by ring]
    exact hsep hx hy hxy
  · intro x hx
    rw [hball]
    apply (kT7 g hR.le (hS hx) (by positivity)).trans
    intro y hy
    exact hy.trans_le (ENNReal.ofReal_le_ofReal (by linarith : R + δ / 2 ≤ 2 * R))
  · intro x hx
    rw [hball, ENNReal.ofReal_div_of_pos abo]
    exact tqE g p hn hR hδ hδR hκ hcompact D m5 (hS hx)
theorem gkV
    [SecondCountableTopology M]
    (g : RiemannianMetric n M) (p : M) (hn : 1 ≤ n)
    {R δ κ : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hδR : δ ≤ R) (hκ : 0 ≤ κ)
    (hcompact : Ql (closure (g.ball p (5 * R))))
    (D : aO g)
    (m5 : ∀ x ∈ g.ball p (5 * R), ∀ v : Qc (𝓡 n) x,
      -(((n : ℝ) - 1) * κ) * g.inner x v v ≤ D.e4 x v v) :
    ∃ S : Finset M, (↑S : Set M) ⊆ g.ball p R ∧
      S.card ≤ ⌈akE n κ (3 * R) / akE n κ (δ / 2)⌉₊ ∧
      (↑S : Set M).Pairwise (fun x y => ENNReal.ofReal δ ≤ g.edist x y) ∧
      g.ball p R ⊆ ⋃ x ∈ S, g.ball x δ := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qz (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  obtain ⟨S, hS, hcard, hsep, hcover⟩ :=
    Poincare.jno (g.ball p R)
      (ENNReal.ofReal_pos.mpr hδ)
      ⌈akE n κ (3 * R) / akE n κ (δ / 2)⌉₊ (by
        intro S hS hsep
        exact_mod_cast (tqG g p hn hR hδ hδR hκ
          hcompact D m5 S hS hsep).trans (Nat.le_ceil _))
  refine ⟨S, hS, hcard, hsep, ?_⟩
  intro x hx
  obtain ⟨y, hy, hxy⟩ := hcover x hx
  refine mem_iUnion₂.mpr ⟨y, hy, ?_⟩
  change g.edist y x < ENNReal.ofReal δ
  change g.edist x y < ENNReal.ofReal δ at hxy
  simpa only [edist, Manifold.riemannianEDist_comm] using hxy
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal Bundle
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem hJ5
    (D : aO g) (x : M) {K : ℝ}
    (hK : D.iQ x ≤ K) (v : Qc (𝓡 n) x) :
    -(((n : ℝ) - 1) * K) * g.inner x v v ≤ D.e4 x v v := by
  have h := D.eHL x K
    (fun u w => (D.dMz x u w).trans hK) v
  simpa only [neg_mul] using h
end PoincareMT.aO
namespace PoincareMT.RiemannianMetric
def cza (n : ℕ) (K R v s : ℝ) : ℝ :=
  (akE n K s / akE n K R) * v
theorem jnC {n : ℕ} {K R v s : ℝ}
    (hn : 1 ≤ n) (hK : 0 ≤ K) (hR : 0 < R) (hv : 0 < v) (hs : 0 < s) :
    0 < cza n K R v s :=
  mul_pos (div_pos (bl1 hn hK hs) (bl1 hn hK hR)) hv
variable {n : ℕ} {M : Type*} [Qb M]
  [Qp M] [Qw M] [T3Space M] [SecondCountableTopology M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem gqm
    (g : RiemannianMetric n M) (D : aO g) (p : M)
    {K R v s : ℝ} (hn : 1 ≤ n) (hK : 0 ≤ K) (hR : 0 < R) (hv : 0 < v)
    (hcompact : Ql (closure (g.ball p (2 * R))))
    (kq : ∀ x ∈ g.ball p (2 * R), D.iQ x ≤ K)
    (hvol : ENNReal.ofReal v ≤ g.e6 (g.ball p R))
    (hs : 0 < s) (hsR : s ≤ R) :
    0 < cza n K R v s ∧
      ENNReal.ofReal (cza n K R v s) ≤
        g.e6 (g.ball p s) := by
  refine ⟨jnC hn hK hR hv hs, ?_⟩
  have m5 : ∀ x ∈ g.ball p (2 * R), ∀ w : Qc (𝓡 n) x,
      -(((n : ℝ) - 1) * K) * g.inner x w w ≤ D.e4 x w w :=
    fun x hx w => D.hJ5 x (kq x hx) w
  have acM := g.gqh p hn
    (by positivity : 0 < 2 * R) hK hcompact D m5 hs hsR (by linarith : R < 2 * R)
  unfold cza
  rw [ENNReal.ofReal_mul (div_nonneg (bl1 hn hK hs).le
      (bl1 hn hK hR).le),
    ENNReal.ofReal_div_of_pos (bl1 hn hK hR)]
  exact (mul_le_mul_right hvol _).trans acM
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology Bundle
namespace Poincare.Manifold
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
theorem trk {R r : ℝ} (hr : 0 < r) (hrR : r < R)
    {e : Qa ℝ (Fin n) → M}
    (he : Qf (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    {φ : M → ℝ} (hφ : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ)
    (θ : Qa ℝ (Fin n)) (hθ : ‖θ‖ = 1) :
    ∃ f : ℝ → ℝ, Qi ℝ ∞ f ∧ Qn f ∧
      ∀ t ∈ Icc (0 : ℝ) r, f =ᶠ[𝓝 t] (fun s => φ (e (s • θ))) := by
  let a := (r + R) / 2
  let b := (a + R) / 2
  have hra : r < a := by dsimp [a]; linarith
  have haR : a < R := by dsimp [a]; linarith
  have hab : a < b := by dsimp [b]; linarith
  have hbR : b < R := by dsimp [b]; linarith
  let χ : ContDiffBump (0 : ℝ) := ⟨a, b, hr.trans hra, hab⟩
  let F := fun t : ℝ => φ (e (t • θ))
  have u7 : Qj 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun t : ℝ => t • θ) :=
    (contDiff_id.smul contDiff_const).contMDiff
  have hF : ContDiffOn ℝ ∞ F (Metric.ball 0 R) := by
    intro t ht
    have bxE : t • θ ∈ Metric.ball 0 R := by
      rw [mem_ball_zero_iff, norm_smul, hθ, mul_one]
      exact mem_ball_zero_iff.mp ht
    have hcomp := (hφ (e (t • θ))).comp t
      ((he.contMDiffAt (Metric.isOpen_ball.mem_nhds bxE)).comp t (u7 t))
    exact hcomp.contDiffAt.contDiffWithinAt
  have hsupp : tsupport χ ⊆ Metric.ball 0 R := by
    rw [χ.tsupport_eq]
    exact Metric.closedBall_subset_ball hbR
  have aix : Qi ℝ ∞ (fun t => χ t * F t) := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : t ∈ tsupport χ
    · exact χ.contDiffAt.mul (hF.contDiffAt (Metric.isOpen_ball.mem_nhds (hsupp ht)))
    · apply contDiffAt_const.congr_of_eventuallyEq (f := fun _ : ℝ => (0 : ℝ))
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp ht] with s hs
      simp [hs]
  refine ⟨fun t => χ t * F t, aix, χ.hasCompactSupport.mul_right, ?_⟩
  intro t ht
  have hta : t ∈ Metric.ball (0 : ℝ) χ.rIn := by
    rw [mem_ball_zero_iff, Real.norm_of_nonneg ht.1]
    exact ht.2.trans_lt hra
  filter_upwards [χ.eventuallyEq_one_of_mem_ball hta] with s hs
  simp only [hs, Pi.one_apply, one_mul, F]
end Poincare.Manifold
namespace PoincareMT.RiemannianMetric
open Poincare.aCt
variable {m : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qd (Qa ℝ (Fin (m + 1))) M]
  [Qe (𝓡 (m + 1)) ∞ M]
theorem tq7
    (g : RiemannianMetric (m + 1) M) (D : aO g) (hm : 0 < m)
    {p : M} {R r : ℝ} (hr : 0 < r) (hrR : r < R)
    {L : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1))}
    {e : EuclideanSpace ℝ (Fin (m + 1)) → M}
    (hL : ∀ v w, g.c7 (extChartAt (𝓡 (m + 1)) p).symm
      (extChartAt (𝓡 (m + 1)) p p) (L v) (L w) = inner ℝ v w)
    (he : ContMDiffOn (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ e (Metric.ball 0 R))
    (he0 : e 0 = p)
    (hed : HasFDerivAt (fun v => extChartAt (𝓡 (m + 1)) p (e v)) L.toContinuousLinearMap 0)
    (ow : ∀ v ∈ Metric.ball 0 R,
      g.og (fun t : ℝ => e (t • v)) {t | t • v ∈ Metric.ball 0 R} ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        g.cV (e (t • v))
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) (fun s : ℝ => e (s • v)) t 1) = ‖v‖ ∧
        g.edist p (e (t • v)) ≤ ENNReal.ofReal ‖v‖ * ENNReal.ofReal t)
    (m5 : ∀ x ∈ g.ball p R, ∀ v : TangentSpace (𝓡 (m + 1)) x, 0 ≤ D.e4 x v v)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    {φ : M → ℝ} (hφ : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ φ)
    (hφ0 : ∀ x, 0 ≤ φ x) :
    let S := aC2 (fun v => g.edist p (e v)) R
    let H := fun t : ℝ => (S \ aVz S R).indicator
      (g.zR e) (t • (θ : EuclideanSpace ℝ (Fin (m + 1))));
    -(∫ t in Ioo (0 : ℝ) r, (t ^ m * H t) *
      deriv (fun s => φ (e (s • (θ : EuclideanSpace ℝ (Fin (m + 1)))))) t) ≤
      ∫ t in Ioo (0 : ℝ) r, (m : ℝ) / t *
        φ (e (t • (θ : EuclideanSpace ℝ (Fin (m + 1))))) * (t ^ m * H t) := by
  obtain ⟨f, hf, _, heq⟩ := Poincare.Manifold.trk hr hrR he hφ
    (θ : EuclideanSpace ℝ (Fin (m + 1))) (mem_sphere_zero_iff_norm.mp θ.property)
  have hfpos : ∀ t ∈ Icc (0 : ℝ) r, 0 ≤ f t := by
    intro t ht
    rw [(heq t ht).self_of_nhds]
    exact hφ0 _
  have h := g.tq9 D hm hr hrR hL he he0 hed ow m5 θ
    (hf.of_le (by norm_num)) hfpos
  dsimp only at h ⊢
  convert h using 1
  · congr 1
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    dsimp only
    rw [(heq t ⟨ht.1.le, ht.2.le⟩).deriv_eq]
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    dsimp only
    rw [(heq t ⟨ht.1.le, ht.2.le⟩).self_of_nhds]
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qo M] [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
theorem n99
    (g : RiemannianMetric n M) (D : aO g)
    (hcomplete : mC g) (hsec : D.ahW)
    {γ σ : ℝ → M} {p : M} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hγ : g.og γ (Icc 0 a)) (hσ : g.og σ (Icc 0 b))
    (hγ0 : γ 0 = p) (hσ0 : σ 0 = p)
    (emW : ∀ t ∈ Icc 0 b,
      g.cV (σ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) σ t 1) = 1)
    (bgH : ∀ s ∈ Icc 0 a, ∀ t ∈ Icc 0 a,
      g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|)
    (d2W : ∀ s ∈ Icc 0 b, ∀ t ∈ Icc 0 b,
      g.edist (σ s) (σ t) = ENNReal.ofReal |s - t|) :
    (g.edist (γ a) (σ b)).toReal ^ 2 ≤ a ^ 2 + b ^ 2 - 2 * a * b *
      g.inner p (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) σ 0 1) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let η : ℝ → M := fun t => γ (-a * t + a)
  have hη0 : η 0 = γ a := by simp [η]
  have hη1 : η 1 = p := by simp [η, hγ0]
  have u7 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : -a * t + a ∈ Icc 0 a :=
    ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩
  have hη : g.og η (Icc 0 1) :=
    fun t ht => hγ.bip (-a) a t (u7 ht)
  have hdist : g.edist (η 0) (η 1) = ENNReal.ofReal a := by
    change g.edist (γ (-a * 0 + a)) (γ (-a * 1 + a)) = _
    norm_num only [mul_zero, zero_add, mul_one, neg_add_cancel]
    rw [bgH a ⟨ha.le, le_rfl⟩ 0 ⟨le_rfl, ha.le⟩, sub_zero, abs_of_pos ha]
  have hneq : η 0 ≠ η 1 := by
    intro h
    have hself : g.edist (η 0) (η 1) = 0 := by
      rw [h]
      exact Manifold.riemannianEDist_self
    have := ENNReal.ofReal_pos.mpr ha
    rw [← hdist, hself] at this
    exact lt_irrefl _ this
  have bRU : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      g.edist (η s) (η t) = ENNReal.ofReal |s - t| * g.edist (η 0) (η 1) := by
    intro s hs t ht
    change g.edist (γ (-a * s + a)) (γ (-a * t + a)) = _
    rw [bgH _ (u7 hs) _ (u7 ht), hdist,
      ← ENNReal.ofReal_mul (abs_nonneg _)]
    congr 1
    rw [show -a * s + a - (-a * t + a) = -a * (s - t) by ring,
      abs_mul, abs_neg, abs_of_pos ha]
    ring
  have g5W := Conjugate.Realization.aVh hσ
    (show (0 : ℝ) ∈ Icc 0 b from ⟨le_rfl, hb.le⟩)
  obtain ⟨u, ayF, j4, hu⟩ :=
    g.kH4 D hcomplete hη hneq bRU
      g5W (hσ0.trans hη1.symm)
  have g7o : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) η 1 1 =
      (-a) • mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1 := by
    have hf : Qm (fun t : ℝ => -a * t + a) (-a) 1 := by
      convert! ((hasDerivAt_id (1 : ℝ)).const_mul (-a)).add_const a using 1
      simp
    have hγd := (Conjugate.Realization.aVh hγ
      (show (0 : ℝ) ∈ Icc 0 a from ⟨le_rfl, ha.le⟩)).mdifferentiableAt (by simp)
    have hc := glq (by simpa using hγd) hf
    have hv := congrArg (fun t : ℝ =>
      (show EuclideanSpace ℝ (Fin n) from mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1))
      (show -a * 1 + a = 0 by ring)
    exact hc.trans (congrArg (fun z : Qa ℝ (Fin n) => (-a) • z) hv)
  let q := g.inner p (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1)
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) σ 0 1)
  have g7p : Qm u (-2 * a * q) 0 := by
    have hcoef : 2 * g.inner (η 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) η 1 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) σ 0 1) = -2 * a * q := by
      rw [g7o, map_smul, smul_apply, smul_eq_mul]
      have hi := congrArg (fun x : M => g.inner x
        (show EuclideanSpace ℝ (Fin n) from mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1)
        (show EuclideanSpace ℝ (Fin n) from mfderiv 𝓘(ℝ, ℝ) (𝓡 n) σ 0 1)) hη1
      rw [hi]
      dsimp [q]
      ring
    exact hcoef ▸ hu
  let F : ℝ → ℝ := fun t => (g.edist (γ a) (σ t)).toReal ^ 2
  have hzero : F 0 = a ^ 2 := by
    dsimp [F]
    rw [hσ0, ← hγ0, bgH a ⟨ha.le, le_rfl⟩ 0 ⟨le_rfl, ha.le⟩,
      sub_zero, abs_of_pos ha, ENNReal.toReal_ofReal ha.le]
  have aUd := g.glQ D hcomplete hsec (γ a)
    hσ emW d2W
  have txQ : Qm (fun t => u t - t ^ 2) (-2 * a * q) 0 := by
    convert! g7p.sub ((hasDerivAt_id (0 : ℝ)).pow 2) using 1
    simp
  have kJf : u 0 - (0 : ℝ) ^ 2 = F 0 - (0 : ℝ) ^ 2 := by
    rw [ayF, hη0]
  have bp0 : ∀ᶠ t in 𝓝 0, F t - t ^ 2 ≤ u t - t ^ 2 := by
    filter_upwards [j4] with t ht
    exact sub_le_sub_right (by simpa only [hη0] using ht) _
  have h := Poincare.Analysis.nQP hb
    aUd kJf bp0 txQ
  change F b - b ^ 2 ≤ F 0 - (0 : ℝ) ^ 2 + (-2 * a * q) * (b - 0) at h
  rw [hzero] at h
  change F b ≤ a ^ 2 + b ^ 2 - 2 * a * b * q
  nlinarith
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qo M] [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
theorem oaa
    (g : RiemannianMetric n M) (D : aO g)
    (hcomplete : mC g) (hsec : D.ahW)
    {γ σ : ℝ → M} {p : M} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hγ : g.og γ (Icc 0 a)) (hσ : g.og σ (Icc 0 b))
    (hγ0 : γ 0 = p) (hσ0 : σ 0 = p)
    (bRT : ∀ s ∈ Icc 0 a,
      g.cV (γ s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1) = 1)
    (emW : ∀ t ∈ Icc 0 b,
      g.cV (σ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) σ t 1) = 1)
    (bgH : ∀ s ∈ Icc 0 a, ∀ t ∈ Icc 0 a,
      g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|)
    (d2W : ∀ s ∈ Icc 0 b, ∀ t ∈ Icc 0 b,
      g.edist (σ s) (σ t) = ENNReal.ofReal |s - t|) :
    ∀ s ∈ Icc 0 a, ∀ t ∈ Icc 0 b,
      (g.edist (γ s) (σ t)).toReal ^ 2 ≥ s ^ 2 + t ^ 2 -
        2 * s * t * ((a ^ 2 + b ^ 2 - (g.edist (γ a) (σ b)).toReal ^ 2) /
          (2 * a * b)) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hcomm (x y : M) : g.edist x y = g.edist y x := Manifold.riemannianEDist_comm
  apply ocp ha hb
  · intro t ht
    simpa only [hcomm (σ t)] using
      g.glQ D hcomplete hsec (σ t) hγ bRT bgH
  · intro s hs
    exact g.glQ D hcomplete hsec (γ s) hσ emW d2W
  · intro s hs
    have hzero : σ 0 = γ 0 := hσ0.trans hγ0.symm
    rw [hzero, bgH s hs 0 ⟨le_rfl, ha.le⟩, sub_zero,
      ENNReal.toReal_ofReal (abs_nonneg _), sq_abs]
  · intro t ht
    have hzero : γ 0 = σ 0 := hγ0.trans hσ0.symm
    rw [hzero, d2W 0 ⟨le_rfl, hb.le⟩ t ht, zero_sub,
      ENNReal.toReal_ofReal (abs_nonneg _), sq_abs]
    ring
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology NNReal
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem tpN
    {n : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (D : aO g)
    (hcomplete : mC g) {K : ℝ} (hK : 0 ≤ K)
    (hsec : ∀ y : M, ∀ v w : TangentSpace (𝓡 n) y,
      -K ≤ D.oH y v w)
    (S : Set M) (hS : IsClosed S) (hSne : S.Nonempty)
    (x : M) (hx : x ∉ S) {η : ℝ} (hη : 0 < η) :
    letI := g.toMetricSpace
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ U ⊆ Sᶜ ∧
      ∀ ε : ℝ, 0 < ε → ∃ rho : M → ℝ,
        ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ rho U ∧
        (∀ y ∈ U, |rho y - Metric.infDist y S| ≤ ε) ∧
        (∀ y ∈ U, g.cV y (D.gradient rho y) ≤ 1 + η) ∧
        ∀ y ∈ U, ∀ v : TangentSpace (𝓡 n) y,
          D.k8 rho y v v ≤
            (4 / (3 * Metric.infDist x S) + K * Metric.infDist x S / 4 + η) *
              g.inner y v v := by
  let := g.toMetricSpace
  let d0 := Metric.infDist x S
  have hd0 : 0 < d0 := (hS.notMem_iff_infDist_pos hSne).mp hx
  let H0 := 4 / (3 * d0) + K * d0 / 4
  have hH0 : 0 ≤ H0 := by dsimp [H0]; positivity
  obtain ⟨t, ht, eKu, hG9, hH4⟩ :=
    kTQ hH0 hη
  let A := 1 + t
  let H := H0 + t
  let C := H * A + A * t
  let L : ℝ≥0 := ⟨Real.sqrt A, Real.sqrt_nonneg A⟩
  have hA : 1 ≤ A := by dsimp [A]; linarith
  have hA0 : 0 ≤ A := by linarith
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hb : 0 < 1 - t := by linarith
  obtain ⟨e, R0, hR0, bmh, he0, he, hei, hcoeff⟩ :=
    g.jjE x ht
  have hzero : (0 : EuclideanSpace ℝ (Fin n)) ∈ e.source :=
    bmh (Metric.mem_ball_self hR0)
  let d : EuclideanSpace ℝ (Fin n) → ℝ := fun z => Metric.infDist (e z) S
  have a6j : ContinuousAt d 0 :=
    (Metric.continuous_infDist_pt S).continuousAt.comp
      (he.contMDiffAt (e.open_source.mem_nhds hzero)).continuousAt
  have cy7 : d 0 = d0 := by dsimp [d]; rw [he0]
  have akF : 0 < d 0 := cy7.symm ▸ hd0
  have biK : ContinuousAt (fun z => 4 / (3 * d z) + K * d z / 4) 0 :=
    (continuousAt_const.div (continuousAt_const.mul a6j)
      (mul_ne_zero (by norm_num) akF.ne')).add
      ((continuousAt_const.mul a6j).div_const 4)
  have hev : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin n)),
      z ∈ Metric.ball 0 R0 ∧ 0 < d z ∧ 4 / (3 * d z) + K * d z / 4 ≤ H := by
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) hR0,
      continuousAt_const.eventually_lt a6j akF,
      biK.eventually_lt continuousAt_const (show _ < H by
        rw [cy7]
        dsimp [H, H0]
        linarith)] with z hz hdz hHz
    exact ⟨hz, hdz, hHz.le⟩
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hsource : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ⊆ e.source :=
    fun z hz => bmh (hball hz).1
  have hne (z : EuclideanSpace ℝ (Fin n)) (hz : z ∈ Metric.ball 0 R) : e z ∉ S :=
    (hS.notMem_iff_infDist_pos hSne).mpr (hball hz).2.1
  have d7 (z : EuclideanSpace ℝ (Fin n)) (hz : z ∈ Metric.ball 0 R)
      (v : EuclideanSpace ℝ (Fin n)) :
      (1 - t) * ‖v‖ ^ 2 ≤ g.c7 e z v v ∧
        g.c7 e z v v ≤ A * ‖v‖ ^ 2 :=
    (hcoeff z (hball hz).1).2.2 v
  have hconn (z : EuclideanSpace ℝ (Fin n)) (hz : z ∈ Metric.ball 0 R) :
      ‖abq.aaZ (g.c7 e) z‖ ≤ t :=
    (hcoeff z (hball hz).1).2.1.le
  have zO : LipschitzOnWith L d (Metric.ball 0 R) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro z hz w hw
    have hdist : dist (Metric.infDist (e z) S) (Metric.infDist (e w) S) ≤
        (g.edist (e z) (e w)).toReal := by
      change dist (Metric.infDist (e z) S) (Metric.infDist (e w) S) ≤ dist (e z) (e w)
      simpa only [NNReal.coe_one, one_mul] using
        (Metric.lipschitz_infDist_pt S).dist_le_mul (e z) (e w)
    apply hdist.trans
    exact g.toReal_edist_le_of_pullback_upper Metric.isOpen_ball (convex_ball 0 R)
      (he.mono hsource) hA0 (fun y hy v => (d7 y hy v).2) hz hw
  have aUd : ConcaveOn ℝ (Metric.ball 0 R) (fun z => d z - C * ‖z‖ ^ 2 / 2) := by
    apply Poincare.Analysis.kTR (convex_ball 0 R)
    · exact (Metric.continuous_infDist_pt S).comp_continuousOn (he.continuousOn.mono hsource)
    · intro z hz
      obtain ⟨V, rho, hV, hzV, jD, ayF, arJ, oR, agQ⟩ :=
        g.tpO D hcomplete hK hsec S hS hSne (e z) (hne z hz)
      have cy8 := jD.contMDiffAt (hV.mem_nhds hzV)
      have hez := he.contMDiffAt (e.open_source.mem_nhds (hsource hz))
      refine ⟨rho ∘ e,
        (contMDiffAt_iff_contDiffAt.mp (cy8.comp z hez)).of_le (by norm_cast),
        ayF, ?_, ?_⟩
      · filter_upwards [hez.continuousAt.preimage_mem_nhds (hV.mem_nhds hzV)] with y hy
        exact arJ (e y) hy
      · intro v
        apply D.kTS e he hei (hsource hz)
          cy8 oR hH hA ht.le (fun w => (d7 z hz w).2) (hconn z hz)
        intro w
        apply (agQ w).trans
        apply mul_le_mul_of_nonneg_right (hball hz).2.2
        by_cases hw : w = 0
        · simp [hw]
        · exact (g.pos _ w hw).le
  let U := e.target ∩ e.symm ⁻¹' Metric.ball 0 (R / 2)
  have hU : IsOpen U := hei.continuousOn.isOpen_inter_preimage e.open_target Metric.isOpen_ball
  have hxU : x ∈ U := by
    refine ⟨he0 ▸ e.map_source hzero, ?_⟩
    change e.symm x ∈ Metric.ball 0 (R / 2)
    rw [← he0, e.left_inv hzero]
    exact Metric.mem_ball_self (half_pos hR)
  have abo (y : M) (hy : y ∈ U) : e.symm y ∈ Metric.ball 0 R :=
    Metric.ball_subset_ball (half_le_self hR.le) hy.2
  have hUS : U ⊆ Sᶜ := by
    intro y hy
    change y ∉ S
    simpa only [e.right_inv hy.1] using hne (e.symm y) (abo y hy)
  refine ⟨U, hU, hxU, hUS, ?_⟩
  intro ε hε
  obtain ⟨u, hu, hLu, zL, kJ⟩ :=
    Poincare.n9M
      (half_lt_self hR) zO aUd hε
  let rho := u ∘ e.symm
  have jD : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ rho U := by
    intro y hy
    exact ((contMDiffAt_iff_contDiffAt.mpr hu.contDiffAt).comp y
      (hei.contMDiffAt (e.open_target.mem_nhds hy.1))).contMDiffWithinAt
  have hbounds (y : M) (hy : y ∈ U) :
      g.cV y (D.gradient rho y) ≤ 1 + η ∧
      ∀ v : TangentSpace (𝓡 n) y,
        D.k8 rho y v v ≤ (H0 + η) * g.inner y v v := by
    let z := e.symm y
    have hz : z ∈ e.source := e.map_target hy.1
    have heq : (rho ∘ e) =ᶠ[𝓝 z] u := by
      filter_upwards [e.open_source.mem_nhds hz] with w hw
      exact congrArg u (e.left_inv hw)
    have fO : ‖fderiv ℝ (rho ∘ e) z‖ ≤ (L : ℝ) := by
      rw [heq.fderiv_eq]
      exact norm_fderiv_le_of_lipschitz ℝ hLu
    have bVN : ∀ v : EuclideanSpace ℝ (Fin n),
        fderiv ℝ (fderiv ℝ (rho ∘ e)) z v v ≤ C * ‖v‖ ^ 2 := by
      rw [heq.fderiv.fderiv_eq]
      exact kJ z hy.2
    have cy8 : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ rho (e z) := by
      rw [show e z = y from e.right_inv hy.1]
      exact jD.contMDiffAt (hU.mem_nhds hy)
    have dOc := D.kTT e he hei hz cy8
      hb hC L.coe_nonneg ht.le (fun v => (d7 z (abo y hy) v).1)
      fO bVN (hconn z (abo y hy))
    let P : M → Prop := fun q =>
      g.cV q (D.gradient rho q) ≤ 1 + η ∧
      ∀ v : TangentSpace (𝓡 n) q,
        D.k8 rho q v v ≤ (H0 + η) * g.inner q v v
    have hP : P (e z) := by
      refine ⟨dOc.1.trans hG9, ?_⟩
      intro v
      apply (dOc.2 v).trans
      apply mul_le_mul_of_nonneg_right hH4
      by_cases hv : v = 0
      · simp [hv]
      · exact (g.pos _ v hv).le
    exact (congrArg P (e.right_inv hy.1)).mp hP
  refine ⟨rho, jD, ?_, fun y hy => (hbounds y hy).1, fun y hy => (hbounds y hy).2⟩
  intro y hy
  have heq : e (e.symm y) = y := e.right_inv hy.1
  have eo9 := zL (e.symm y) (abo y hy)
  change |u (e.symm y) - Metric.infDist y S| ≤ ε
  simpa only [Real.dist_eq, d, heq] using eo9
theorem n9N
    {n : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (D : aO g)
    (hcomplete : mC g) {K : ℝ} (hK : 0 ≤ K)
    (hsec : ∀ y : M, ∀ v w : TangentSpace (𝓡 n) y,
      -K ≤ D.oH y v w)
    (S : Set M) (hS : IsClosed S) (hSne : S.Nonempty)
    {T : Set M} (hT : IsCompact T) {r R : ℝ} (hr : 0 < r)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    letI := g.toMetricSpace
    (∀ x ∈ T, r ≤ Metric.infDist x S) →
    (∀ x ∈ T, Metric.infDist x S ≤ R) →
    ∃ rho : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ rho ∧
      (∀ x ∈ T, |rho x - Metric.infDist x S| ≤ ε) ∧
      (∀ x ∈ T, g.cV x (D.gradient rho x) ≤ 1 + η) ∧
      ∀ x ∈ T, ∀ v : TangentSpace (𝓡 n) x,
        D.k8 rho x v v ≤ (4 / (3 * r) + K * R / 4 + η) * g.inner x v v := by
  let := g.toMetricSpace
  intro hrT hRT
  have kF : 0 < η / 2 := half_pos hη
  have hlocal (x : M) (hx : x ∈ T) :
      ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
        ∀ e : ℝ, 0 < e → ∃ rho : M → ℝ,
          ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ rho U ∧
          (∀ y ∈ U, |rho y - Metric.infDist y S| ≤ e) ∧
          (∀ y ∈ U, g.cV y (D.gradient rho y) ≤ 1 + η / 2) ∧
          ∀ y ∈ U, ∀ v : TangentSpace (𝓡 n) y,
            D.k8 rho y v v ≤
              (4 / (3 * r) + K * R / 4 + η / 2) * g.inner y v v := by
    have hxS : x ∉ S := (hS.notMem_iff_infDist_pos hSne).mpr (hr.trans_le (hrT x hx))
    obtain ⟨U, hU, hxU, _, akM⟩ :=
      g.tpN D hcomplete hK hsec S hS hSne x hxS kF
    refine ⟨U, hU, hxU, ?_⟩
    intro e he
    obtain ⟨rho, jD, zL, oR, agQ⟩ := akM e he
    refine ⟨rho, jD, zL, oR, ?_⟩
    intro y hy v
    apply (agQ y hy v).trans
    have hinv : 4 / (3 * Metric.infDist x S) ≤ 4 / (3 * r) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left (hrT x hx) (by norm_num))
    have kq : K * Metric.infDist x S / 4 ≤ K * R / 4 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hRT x hx) hK) (by norm_num)
    apply mul_le_mul_of_nonneg_right (by linarith : _ ≤ _)
    by_cases hv : v = 0
    · simp [hv]
    · exact (g.pos y v hv).le
  obtain ⟨rho, jD, zL, oR, agQ⟩ :=
    D.n9O hT (Metric.continuous_infDist_pt S).continuousOn
      (L := 1 + η / 2) (H := 4 / (3 * r) + K * R / 4 + η / 2)
      (by linarith) hlocal hε kF
  refine ⟨rho, jD, zL, ?_, ?_⟩
  · intro x hx
    simpa only [show (1 + η / 2) + η / 2 = 1 + η by ring] using oR x hx
  · intro x hx v
    simpa only [show (4 / (3 * r) + K * R / 4 + η / 2) + η / 2 =
      4 / (3 * r) + K * R / 4 + η by ring] using agQ x hx v
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
private theorem tpP
    {n : ℕ} {M : Type*} [Qb M] [T3Space M] [Qo M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (D : aO g)
    (hcomplete : mC g) {K : ℝ} (hK : 0 ≤ K)
    (hsec : ∀ y : M, ∀ v w : Qc (𝓡 n) y,
      -K ≤ D.oH y v w)
    (p x : M) {r R : ℝ} (hr : 0 < r)
    (hrx : r ≤ (g.edist p x).toReal) (hRx : (g.edist p x).toReal ≤ R)
    {η : ℝ} (hη : 0 < η) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∀ ε : ℝ, 0 < ε → ∃ rho : M → ℝ,
        Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ rho U ∧
        (∀ y ∈ U, |rho y - (g.edist p y).toReal| ≤ ε) ∧
        (∀ y ∈ U, g.cV y (D.gradient rho y) ≤ 1 + η) ∧
        ∀ y ∈ U, ∀ v : Qc (𝓡 n) y,
          D.k8 rho y v v ≤
            (4 / (3 * r) + K * R / 4 + η) * g.inner y v v := by
  have hpx : p ≠ x := by
    intro heq
    rw [← heq] at hrx
    simp only [edist, Manifold.riemannianEDist_self, ENNReal.toReal_zero] at hrx
    linarith
  obtain ⟨U, hU, hxU, _, hlocal⟩ :=
    g.n9P D hcomplete hK hsec p x hpx hη
  have hinv : 4 / (3 * (g.edist p x).toReal) ≤ 4 / (3 * r) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left hrx (by norm_num))
  have kq : K * (g.edist p x).toReal / 4 ≤ K * R / 4 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRx hK) (by norm_num)
  refine ⟨U, hU, hxU, ?_⟩
  intro ε hε
  obtain ⟨rho, jD, zL, oR, agQ⟩ := hlocal ε hε
  refine ⟨rho, jD, zL, oR, ?_⟩
  intro y hy v
  apply (agQ y hy v).trans
  apply mul_le_mul_of_nonneg_right (by linarith :
    4 / (3 * (g.edist p x).toReal) + K * (g.edist p x).toReal / 4 + η ≤
      4 / (3 * r) + K * R / 4 + η)
  by_cases hv : v = 0
  · simp [hv]
  · exact (g.pos y v hv).le
theorem tpQ
    {n : ℕ} {M : Type*} [Qb M] [T3Space M] [Qo M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (D : aO g)
    (hcomplete : mC g) {K : ℝ} (hK : 0 ≤ K)
    (hsec : ∀ y : M, ∀ v w : Qc (𝓡 n) y,
      -K ≤ D.oH y v w)
    (p : M) {S : Set M} (hS : Ql S)
    {r R : ℝ} (hr : 0 < r)
    (hrS : ∀ x ∈ S, r ≤ (g.edist p x).toReal)
    (hRS : ∀ x ∈ S, (g.edist p x).toReal ≤ R)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ rho : M → ℝ, Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ rho ∧
      (∀ x ∈ S, |rho x - (g.edist p x).toReal| ≤ ε) ∧
      (∀ x ∈ S, g.cV x (D.gradient rho x) ≤ 1 + η) ∧
      ∀ x ∈ S, ∀ v : Qc (𝓡 n) x,
        D.k8 rho x v v ≤ (4 / (3 * r) + K * R / 4 + η) * g.inner x v v := by
  have kF : 0 < η / 2 := half_pos hη
  obtain ⟨rho, jD, zL, oR, agQ⟩ :=
    D.n9O hS (g.aSv p).continuousOn
      (L := 1 + η / 2) (H := 4 / (3 * r) + K * R / 4 + η / 2)
      (by linarith)
      (fun x hx => tpP g D hcomplete hK hsec
        p x hr (hrS x hx) (hRS x hx) kF)
      hε kF
  refine ⟨rho, jD, zL, ?_, ?_⟩
  · intro x hx
    simpa only [show (1 + η / 2) + η / 2 = 1 + η by ring] using oR x hx
  · intro x hx v
    simpa only [show (4 / (3 * r) + K * R / 4 + η / 2) + η / 2 =
      4 / (3 * r) + K * R / 4 + η by ring] using agQ x hx v
end PoincareMT.RiemannianMetric
end
end
section
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M] [Qo M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem tpW
    (g : RiemannianMetric n M) (D : aO g)
    (hc : mC g) {K : ℝ} (hK : 0 ≤ K)
    (hsec : ∀ x : M, ∀ v w : Qc (𝓡 n) x,
      -K ≤ D.oH x v w)
    (p y q : M) (hl : 0 < (g.edist y q).toReal)
    (aHg : (g.edist y q).toReal < (g.edist p y).toReal) {c : ℝ}
    (hinc : c < ((g.edist p q).toReal - (g.edist p y).toReal) /
      (g.edist y q).toReal -
        (4 / (3 * ((g.edist p y).toReal - (g.edist y q).toReal)) +
          K * ((g.edist p y).toReal + (g.edist y q).toReal) / 4) *
            (g.edist y q).toReal / 2) :
    ∀ s : ℝ, 0 < s → ∃ z : M, (g.edist y z).toReal < s ∧
      c * (g.edist y z).toReal < (g.edist p z).toReal - (g.edist p y).toReal := by
  let l := (g.edist y q).toReal
  let r := (g.edist p y).toReal - l
  let R := (g.edist p y).toReal + l
  let H := 4 / (3 * r) + K * R / 4
  have hr : 0 < r := sub_pos.mpr aHg
  have hH : 0 ≤ H := by
    have hdpy := ENNReal.toReal_nonneg (a := g.edist p y)
    dsimp only [H, R]
    positivity
  obtain ⟨γ, hγ0, hγl, hγ, oM, hmin⟩ :=
    g.cGa hc y q hl
  have hdist (t : ℝ) (ht : t ∈ Icc (0 : ℝ) l) : (g.edist y (γ t)).toReal = t := by
    have heq := congrArg ENNReal.toReal (hmin 0 ⟨le_rfl, hl.le⟩ t ht)
    simpa only [hγ0, zero_sub, abs_neg, abs_of_nonneg ht.1,
      ENNReal.toReal_ofReal ht.1] using heq
  have aYz (t : ℝ) (ht : t ∈ Icc (0 : ℝ) l) :
      r ≤ (g.edist p (γ t)).toReal ∧ (g.edist p (γ t)).toReal ≤ R := by
    have hbound := abs_le.mp (g.cYB p y (γ t))
    rw [hdist t ht] at hbound
    dsimp only [r, R]
    constructor <;> linarith [hbound.1, hbound.2, ht.2]
  have aUd : ConcaveOn ℝ (Icc 0 l)
      (fun t => (g.edist p (γ t)).toReal - H * t ^ 2 / 2) := by
    have h := g.tpY D hc hK hsec p
      hr hγ oM aYz
    convert! h using 1
    funext t
    dsimp only [H]
    ring
  have hc' : c < ((g.edist p (γ l)).toReal - (g.edist p (γ 0)).toReal) / l -
      H * l / 2 := by
    rw [hγ0, hγl]
    exact hinc
  intro s hs
  let t := min s l / 2
  have ht : 0 < t := half_pos (lt_min hs hl)
  have hts : t < s := by
    dsimp only [t]
    linarith [min_le_left s l]
  have htl : t ≤ l := by
    dsimp only [t]
    linarith [min_le_right s l]
  refine ⟨γ t, ?_, ?_⟩
  · rw [hdist t ⟨ht.le, htl⟩]
    exact hts
  · rw [hdist t ⟨ht.le, htl⟩, ← hγ0]
    exact Poincare.Analysis.tpZ
      hl hH aUd hc' ht htl
end PoincareMT.RiemannianMetric
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem kTF (D : aO g)
    {U : Set M} (hU : IsOpen U) {f : M → ℝ}
    (hf : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U)
    {γ : ℝ → M} (hγ : g.og γ (Icc 0 1))
    (hγU : MapsTo γ (Icc 0 1) U) {r C : ℝ}
    (oM : ∀ t ∈ Icc (0 : ℝ) 1,
      g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = r)
    (agQ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : Qc (𝓡 n) (γ t),
      D.k8 f (γ t) v v ≤ C * g.inner (γ t) v v) :
    mvfderiv (𝓡 n) f (γ 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 1 1) ≤
      f (γ 1) - f (γ 0) + C * r ^ 2 / 2 := by
  let F : ℝ → ℝ := f ∘ γ
  let V := fun t => mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1
  let A := fun t => D.k8 f (γ t) (V t) (V t)
  have fO (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Qm F (deriv F t) t := by
    exact ((contMDiffAt_iff_contDiffAt.mp
      (((hf.contMDiffAt (hU.mem_nhds (hγU ht))).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).comp t
        (hγ.contMDiffAt ht))).differentiableAt (by simp)).hasDerivAt
  have kJ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      Qm (deriv F) (A t) t :=
    D.dMC hU hf hγ ht (hγU ht)
  have hA (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : A t ≤ C * r ^ 2 := by
    have hsq : g.inner (γ t) (V t) (V t) = r ^ 2 := by
      have hs := congrArg (fun s : ℝ => s ^ 2) (oM t ht)
      change (Real.sqrt (g.inner (γ t) (V t) (V t))) ^ 2 = r ^ 2 at hs
      have hnonneg : 0 ≤ g.inner (γ t) (V t) (V t) := by
        by_cases hv : V t = 0
        · simp [hv]
        · exact (g.pos (γ t) (V t) hv).le
      rw [Real.sq_sqrt hnonneg] at hs
      exact hs
    simpa only [A, hsq] using agQ t ht (V t)
  have ano (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 1 - t ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hrev : ∀ t ∈ Icc (0 : ℝ) 1,
      Qm (fun s => F (1 - s)) (-deriv F (1 - t)) t := by
    intro t ht
    simpa only [Function.comp_def, mul_neg_one] using
      (fO (1 - t) (ano t ht)).comp t ((hasDerivAt_id t).const_sub 1)
  have tp9 : ∀ t ∈ Ioo (0 : ℝ) 1,
      Qm (fun s => -deriv F (1 - s)) (A (1 - t)) t := by
    intro t ht
    convert! ((kJ (1 - t) (ano t ⟨ht.1.le, ht.2.le⟩)).comp t
      ((hasDerivAt_id t).const_sub 1)).neg using 1
    simp only [mul_neg_one, neg_neg]
  have hbound := Poincare.Analysis.fDs
    (by norm_num : (0 : ℝ) ≤ 1) hrev tp9
    (fun t ht => hA (1 - t) (ano t ⟨ht.1.le, ht.2.le⟩))
  have hdu : deriv F 1 =
      mvfderiv (𝓡 n) f (γ 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 1 1) := by
    have heq := congrArg (fun L => L (1 : ℝ))
      (mfderiv_comp 1 ((hf.contMDiffAt (hU.mem_nhds (hγU (by simp)))).mdifferentiableAt
        (by simp)) ((hγ.contMDiffAt (by simp)).mdifferentiableAt (by simp)))
    rw [mfderiv_eq_fderiv] at heq
    exact heq
  simp only [sub_self, sub_zero, one_mul, one_pow] at hbound
  rw [← hdu]
  change F 0 ≤ F 1 + -deriv F 1 + C * r ^ 2 * 1 / 2 at hbound
  change deriv F 1 ≤ F 1 - F 0 + C * r ^ 2 / 2
  linarith
end PoincareMT.aO
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qo M] [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
theorem n9Z
    (g : RiemannianMetric n M) (D : aO g)
    (hcomplete : mC g) {γ : ℝ → M}
    (hγ : g.og γ (Icc 0 1)) (hneq : γ 0 ≠ γ 1)
    (hmin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      g.edist (γ s) (γ t) = ENNReal.ofReal |s - t| * g.edist (γ 0) (γ 1)) :
    ∃ (U : Set M) (rho : M → ℝ), IsOpen U ∧ γ 1 ∈ U ∧
      Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ rho U ∧
      rho (γ 1) = (g.edist (γ 0) (γ 1)).toReal ∧
      (∀ y ∈ U, (g.edist (γ 0) y).toReal ≤ rho y) ∧
      D.gradient rho (γ 1) = (g.edist (γ 0) (γ 1)).toReal⁻¹ •
        mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 1 1 ∧
      g.inner (γ 1) (D.gradient rho (γ 1)) (D.gradient rho (γ 1)) = 1 := by
  obtain ⟨R, e, v, B, he, hnorm, ads, hv, hv0, hx, aB7, hmatch,
      hvB, heB, hBi, arJ⟩ :=
    g.n91 D hcomplete hγ hneq hmin
  let d := (g.edist (γ 0) (γ 1)).toReal
  have hd : 0 < d := by
    let := g.toMetricSpace
    exact dist_pos.mpr hneq
  let Ω : Set (Qa ℝ (Fin n)) := Metric.ball 0 R ∩ {z | z ≠ 0}
  have hΩ : IsOpen Ω := Metric.isOpen_ball.inter (isClosed_singleton.isOpen_compl)
  let B' := B.restrOpen Ω hΩ
  have hvB' : v ∈ B'.source := ⟨hvB, hv, hv0⟩
  have hBe : Qf (𝓡 n) (𝓡 n) ∞ B' B'.source := by
    intro z hz
    have hez := he.contMDiffAt (Metric.isOpen_ball.mem_nhds hz.2.1)
    apply (hez.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [B.open_source.mem_nhds hz.1] with w hw
    exact (heB hw).symm
  have fGU : Qf (𝓡 n) (𝓡 n) ∞ B'.symm B'.target :=
    hBi.mono (fun _ hy => hy.1)
  have hxB : B' v = γ 1 := (heB hvB).symm.trans hx
  have hxmem : γ 1 ∈ B'.target := hxB ▸ B'.map_source hvB'
  have ceo : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => ‖B'.symm y‖) B'.target := by
    intro y hy
    exact (((contDiffAt_norm ℝ hy.2.2 (n := ∞)).contMDiffAt).comp y
      (fGU.contMDiffAt (B'.open_target.mem_nhds hy))).contMDiffWithinAt
  have hlocal : e =ᶠ[𝓝 v] B' :=
    Filter.eventuallyEq_of_mem (B.open_source.mem_nhds hvB) heB
  have afr := g.djP D he hnorm ads v hv
  have jeo : ∀ w : Qa ℝ (Fin n),
      g.inner (B' v) (mfderiv (𝓡 n) (𝓡 n) B' v v)
        (mfderiv (𝓡 n) (𝓡 n) B' v w) = inner ℝ v w := by
    intro w
    have hg := afr w
    rw [hlocal.mfderiv_eq] at hg
    change g.inner (e v)
      (show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) B' v v)
      (show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) B' v w) = _ at hg
    rw [hlocal.self_of_nhds] at hg
    exact hg
  have hev := (he.contMDiffAt (Metric.isOpen_ball.mem_nhds hv)).mdifferentiableAt (by simp)
  have kT3 : mfderiv (𝓡 n) (𝓡 n) e v v =
      (1 / 2 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 1 1 := by
    have w8 : Qm (fun r : ℝ => r • v) v 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const v
    have dyS := mfderiv_comp 1 (by simpa only [one_smul] using hev)
      w8.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv] at dyS
    have hd1 := congrArg (fun L : ℝ →L[ℝ] Qa ℝ (Fin n) => L 1) dyS
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun r : ℝ => e (r • v)) 1 1 =
      mfderiv (𝓡 n) (𝓡 n) e (1 • v) (fderiv ℝ (fun r : ℝ => r • v) 1 1) at hd1
    rw [fderiv_eq_smul_deriv, one_smul, w8.deriv, one_smul] at hd1
    have hγd := (hγ.contMDiffAt (by simp : (1 : ℝ) ∈ Icc 0 1)).mdifferentiableAt
      (by simp)
    have aWW : Qm (fun r : ℝ => r / 2 + 1 / 2) (1 / 2) 1 := by
      convert! ((hasDerivAt_id (1 : ℝ)).div_const 2).add_const (1 / 2) using 1
    have hcomp := glq (by norm_num; exact hγd) aWW
    have hmaps : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun r : ℝ => e (r • v)) 1 =
        mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun r : ℝ => γ (r / 2 + 1 / 2)) 1 :=
      hmatch.mfderiv_eq
    have hm := congrArg (fun L : ℝ →L[ℝ] Qa ℝ (Fin n) => L 1) hmaps
    have hg1 := congrArg (fun t : ℝ =>
      (show EuclideanSpace ℝ (Fin n) from mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1))
      (show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num)
    exact hd1.symm.trans (hm.trans (hcomp.trans
      (congrArg (fun z : Qa ℝ (Fin n) => (1 / 2 : ℝ) • z) hg1)))
  let rho : M → ℝ := fun y => d / 2 + ‖B'.symm y‖
  have oR : D.gradient rho (γ 1) =
      d⁻¹ • mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 1 1 := by
    rw [show D.gradient rho (γ 1) = D.gradient (fun y => ‖B'.symm y‖) (γ 1) from
      D.d2Q ((ceo.contMDiffAt
        (B'.open_target.mem_nhds hxmem)).mdifferentiableAt (by simp)) (d / 2)]
    have hg := D.jgl B' hBe fGU hvB' hv0 jeo
    have hH7 : (show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) B' v v) =
        (1 / 2 : ℝ) • (show EuclideanSpace ℝ (Fin n) from
          mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 1 1) := by
      rw [← hlocal.mfderiv_eq]
      exact kT3
    calc
      D.gradient (fun y => ‖B'.symm y‖) (γ 1) =
          mfderiv (𝓡 n) (𝓡 n) B' v (‖v‖⁻¹ • v) := by
        change (show EuclideanSpace ℝ (Fin n) from
          D.gradient (fun y => ‖B'.symm y‖) (B' v)) =
          (show EuclideanSpace ℝ (Fin n) from
            mfderiv (𝓡 n) (𝓡 n) B' v (‖v‖⁻¹ • v)) at hg
        rw [hxB] at hg
        exact hg
      _ = ‖v‖⁻¹ • (show EuclideanSpace ℝ (Fin n) from
          mfderiv (𝓡 n) (𝓡 n) B' v v) := by rw [map_smul]
      _ = d⁻¹ • mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 1 1 := by
        rw [hH7, smul_smul, aB7]
        congr 1
        dsimp only [d]
        field_simp
  refine ⟨B'.target, rho, B'.open_target, hxmem,
    contMDiffOn_const.add ceo, ?_, fun y hy => arJ y hy.1, oR, ?_⟩
  · dsimp only [rho]
    rw [show B'.symm (γ 1) = v by rw [← hxB, B'.left_inv hvB'], aB7]
    change d / 2 + d / 2 = d
    ring
  · have hu := D.n92 B' hBe fGU hvB' hv0 jeo
    rw [hxB] at hu
    simpa only [rho, D.d2Q ((ceo.contMDiffAt
      (B'.open_target.mem_nhds hxmem)).mdifferentiableAt (by simp))] using hu
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.aO.Dirichlet
variable {n : ℕ} [NeZero n] {M : Type*} [Qb M]
  [Qp M] [Qw M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {Ω : Set M}
private theorem tmN (D : aO g)
    (S : Poincare.Manifold.auB n Ω) (φ : aep D Ω) (x : M) :
    Tendsto (fun t : ℝ => ∫ y in Ω, aC1 D S t x y * φ y ∂g.e6)
      (𝓝[Ioi 0] (0 : ℝ)) (𝓝 (φ x)) := by
  have h := (Boundary.tmO D S φ).tendsto_at x
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [cfb D S ht,
    Boundary.crP D S 0 ht,
    fbS D S t ht x φ]
private theorem n8P (D : aO g)
    (S : Poincare.Manifold.auB n Ω) (t : ℝ) (ht : 0 < t)
    (x : M) (φ : aep D Ω) (a c : ℝ) :
    (∫ y in Ω, aEs D S t ht x y * (a * φ y + c) ∂g.e6) =
      a * (∫ y in Ω, aEs D S t ht x y * φ y ∂g.e6) +
      c * (∫ y in Ω, aEs D S t ht x y ∂g.e6) := by
  have h₁ := jm3 D S t ht x
    φ.smooth.continuous.continuousOn
  have h₂ := jmY D S t ht x
  calc
    _ = ∫ y in Ω, a * (aEs D S t ht x y * φ y) +
        c * aEs D S t ht x y ∂g.e6 := by
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by ring
    _ = _ := by rw [integral_add (h₁.const_mul a) (h₂.const_mul c),
      integral_const_mul, integral_const_mul]
omit [Qp M] [Qw M] in
private theorem tmP (D : aO g)
    (S : Poincare.Manifold.auB n Ω) {φ : M → ℝ}
    (hφ : Qg φ (closure Ω)) (x : M) (hx : x ∈ Ω)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ b : aep D Ω, b x = 1 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ y ∈ Ω, (φ x - ε + C) * b y - C ≤ φ y ∧
        φ y ≤ (φ x + ε - C) * b y + C := by
  obtain ⟨C₀, hC₀⟩ := S.isCompact_closure.bddAbove_image hφ.norm
  let C := max C₀ 0
  have hC : 0 ≤ C := le_max_right _ _
  have hbound (y : M) (hy : y ∈ Ω) : -C ≤ φ y ∧ φ y ≤ C := by
    have h := (hC₀ (mem_image_of_mem (fun z => ‖φ z‖) (subset_closure hy))).trans
      (le_max_left C₀ 0)
    exact abs_le.mp h
  have hcont : Qr φ x := hφ.continuousAt
    (mem_of_superset (S.isOpen.mem_nhds hx) subset_closure)
  have hU : Ω ∩ φ ⁻¹' Ioo (φ x - ε) (φ x + ε) ∈ 𝓝 x :=
    inter_mem (S.isOpen.mem_nhds hx) (hcont.preimage_mem_nhds
      (Ioo_mem_nhds (by linarith) (by linarith)))
  obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) x).mem_iff.mp hU
  refine ⟨⟨b, b.contMDiff, b.hasCompactSupport, hb.trans inter_subset_left⟩,
    b.eq_one, C, hC, ?_⟩
  intro y hy
  obtain ⟨hlo, hhi⟩ := hbound y hy
  by_cases hby : b y = 0
  · simpa only [hby, mul_zero, zero_sub, zero_add] using And.intro hlo hhi
  · have hyb : y ∈ tsupport (b : M → ℝ) := subset_tsupport _ hby
    obtain ⟨kTi, kTj⟩ := (hb hyb).2
    have hb₀ : 0 ≤ b y := b.nonneg
    have hb₁ : 0 ≤ 1 - b y := sub_nonneg.mpr b.le_one
    constructor
    · nlinarith [mul_nonneg hb₀ (sub_nonneg.mpr kTi.le),
        mul_nonneg hb₁ (show 0 ≤ φ y + C by linarith)]
    · nlinarith [mul_nonneg hb₀ (sub_nonneg.mpr kTj.le),
        mul_nonneg hb₁ (sub_nonneg.mpr hhi)]
private theorem tmQ (D : aO g)
    (S : Poincare.Manifold.auB n Ω) {φ : M → ℝ}
    (hφ : Qg φ (closure Ω)) (x : M) (b : aep D Ω)
    (a₁ a₂ C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ y ∈ Ω, a₁ * b y - C ≤ φ y ∧ φ y ≤ a₂ * b y + C)
    (t : ℝ) (ht : 0 < t) :
    a₁ * (∫ y in Ω, aEs D S t ht x y * b y ∂g.e6) - C ≤
      (∫ y in Ω, aEs D S t ht x y * φ y ∂g.e6) ∧
    (∫ y in Ω, aEs D S t ht x y * φ y ∂g.e6) ≤
      a₂ * (∫ y in Ω, aEs D S t ht x y * b y ∂g.e6) + C := by
  have nW := jm3 D S t ht x
    ((continuous_const.mul b.smooth.continuous).add continuous_const).continuousOn
      (φ := fun y => a₁ * b y + -C)
  have tW := jm3 D S t ht x
    ((continuous_const.mul b.smooth.continuous).add continuous_const).continuousOn
      (φ := fun y => a₂ * b y + C)
  have hmid := jm3 D S t ht x hφ
  have h₁ := integral_mono_ae nW hmid (by
    filter_upwards [ae_restrict_mem S.isOpen.measurableSet] with y hy
    exact mul_le_mul_of_nonneg_left (by simpa only [← sub_eq_add_neg] using (hbound y hy).1)
      (dN6 D S t ht x y))
  have h₂ := integral_mono_ae hmid tW (by
    filter_upwards [ae_restrict_mem S.isOpen.measurableSet] with y hy
    exact mul_le_mul_of_nonneg_left (hbound y hy).2
      (dN6 D S t ht x y))
  rw [n8P D S t ht x b a₁ (-C)] at h₁
  rw [n8P D S t ht x b a₂ C] at h₂
  have hm := mul_le_mul_of_nonneg_left (n8H D S t ht x) hC
  constructor <;> nlinarith
theorem n8I (D : aO g)
    (S : Poincare.Manifold.auB n Ω)
    {φ : M → ℝ} (hφ : Qg φ (closure Ω)) (x : M) (hx : x ∈ Ω) :
    Tendsto (fun t : ℝ => ∫ y in Ω, aC1 D S t x y * φ y ∂g.e6)
      (𝓝[Ioi 0] (0 : ℝ)) (𝓝 (φ x)) := by
  have aq1 (ε : ℝ) (hε : 0 < ε) :
      ∃ L U : ℝ → ℝ,
        Tendsto L (𝓝[Ioi 0] (0 : ℝ)) (𝓝 (φ x - ε)) ∧
        Tendsto U (𝓝[Ioi 0] (0 : ℝ)) (𝓝 (φ x + ε)) ∧
        ∀ᶠ t in 𝓝[Ioi 0] (0 : ℝ),
          L t ≤ (∫ y in Ω, aC1 D S t x y * φ y ∂g.e6) ∧
          (∫ y in Ω, aC1 D S t x y * φ y ∂g.e6) ≤ U t := by
    obtain ⟨b, hbx, C, hC, hbounds⟩ := tmP D S hφ x hx ε hε
    let I : ℝ → ℝ := fun t => ∫ y in Ω, aC1 D S t x y * b y ∂g.e6
    have hI : Tendsto I (𝓝[Ioi 0] (0 : ℝ)) (𝓝 1) := by
      simpa only [hbx] using tmN D S b x
    refine ⟨fun t => (φ x - ε + C) * I t - C,
      fun t => (φ x + ε - C) * I t + C, ?_, ?_, ?_⟩
    · simpa only [mul_one, add_sub_cancel_right] using
        (hI.const_mul (φ x - ε + C)).sub_const C
    · simpa only [mul_one, sub_add_cancel] using
        (hI.const_mul (φ x + ε - C)).add_const C
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [I, cfb D S ht]
      exact tmQ D S hφ x b
        (φ x - ε + C) (φ x + ε - C) C hC hbounds t ht
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨L, U, hL, -, hbounds⟩ := aq1 ((φ x - a) / 2) (by linarith)
    have hla : a < φ x - (φ x - a) / 2 := by linarith
    filter_upwards [hbounds, hL.eventually (Ioi_mem_nhds hla)] with t ht hlt
    exact lt_of_lt_of_le hlt ht.1
  · intro a ha
    obtain ⟨L, U, -, hU, hbounds⟩ := aq1 ((a - φ x) / 2) (by linarith)
    have hla : φ x + (a - φ x) / 2 < a := by linarith
    filter_upwards [hbounds, hU.eventually (Iio_mem_nhds hla)] with t ht hut
    exact lt_of_le_of_lt ht.2 hut
end PoincareMT.aO.Dirichlet
end
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.RiemannianMetric
lemma kSv
    {n : ℕ} {M : Type*} [Qb M] [T3Space M]
    [Qp M] [Qw M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    [PreconnectedSpace M] (g : RiemannianMetric n M) (D : aO g)
    (hn : 1 ≤ n) (hcomplete : mC g) {κ : ℝ} (hκ : 0 ≤ κ)
    (m5 : ∀ x (v : Qc (𝓡 n) x),
      -(((n : ℝ) - 1) * κ) * g.inner x v v ≤ D.e4 x v v)
    (p : M) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    g.e6.real (g.ball p R) ≤ (R / r) ^ n *
      Real.exp ((n - 1 : ℕ) * (Real.sqrt κ * R)) * g.e6.real (g.ball p r) := by
  let : SecondCountableTopology M := g.secondCountableTopology
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qz (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have hR : 0 < R := hr.trans_le hrR
  have hclosed : IsClosed {q | g.edist p q ≤ ENNReal.ofReal (R + 1)} :=
    isClosed_le (continuous_const.edist continuous_id) continuous_const
  have hcompact : Ql (closure (g.ball p (R + 1))) :=
    (g.aEl hcomplete p (R + 1)).of_isClosed_subset
      isClosed_closure (closure_minimal (fun q hq =>
        (show g.edist p q < ENNReal.ofReal (R + 1) from hq).le) hclosed)
  have hmono := (g.gkQ p hn
    (show 0 < R + 1 by linarith) hκ hcompact D (fun x _ v => m5 x v)).1
      (show r ∈ Ioo 0 (R + 1) from ⟨hr, by linarith⟩)
      (show R ∈ Ioo 0 (R + 1) from ⟨hR, by linarith⟩) hrR
  have hvr := bl1 hn hκ hr
  have hvR := bl1 hn hκ hR
  have hreal := ENNReal.toReal_mono
    (ENNReal.div_ne_top (g.cF4 hcomplete p r).ne
      (ENNReal.ofReal_pos.mpr hvr).ne') hmono
  simp only [ENNReal.toReal_div, ENNReal.toReal_ofReal hvr.le,
    ENNReal.toReal_ofReal hvR.le] at hreal
  have hratio : g.e6.real (g.ball p R) ≤
      (akE n κ R / akE n κ r) * g.e6.real (g.ball p r) := by
    have h := (div_le_div_iff₀ hvR hvr).mp hreal
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hvr).mpr (by simpa only [Measure.real, mul_comm] using h)
  exact hratio.trans (mul_le_mul_of_nonneg_right (nOc hn hκ hr hR.le)
    ENNReal.toReal_nonneg)
theorem tjv
    (n : ℕ) (κ A c : ℝ) (hn : 0 < n) (hκ : 0 ≤ κ) (hA : 1 ≤ A) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : Type u) [Qb M] [T3Space M]
        [Qp M] [Qw M]
        [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
        [PreconnectedSpace M] (g : RiemannianMetric n M), mC g →
        ∀ D : aO g,
          (∀ x (v : Qc (𝓡 n) x),
            -(((n : ℝ) - 1) * κ) * g.inner x v v ≤ D.e4 x v v) →
          ∀ H : M → M → ℝ → ℝ,
            (∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x : M,
              Measurable (fun y => H x y t) ∧ (∀ y, 0 ≤ H x y t) ∧
                (∀ y, H x y t ≤ A / g.e6.real (g.ball x (Real.sqrt t)) *
                  Real.exp (-(g.edist x y).toReal ^ 2 / (c * t)))) →
            (∀ x t, 0 < t → t ≤ 1 →
              Integrable (fun y => (g.edist x y).toReal * H x y t) g.e6 ∧
              (∫ y, (g.edist x y).toReal * H x y t ∂g.e6) ≤ C) ∧
            Tendsto (fun t => ⨆ x, ∫ y, (g.edist x y).toReal * H x y t ∂g.e6)
              (𝓝[>] 0) (𝓝 0) := by
  let B : ℝ := (n - 1 : ℕ) * Real.sqrt κ
  obtain ⟨C, hC, hbound⟩ := tjw.{u} n A B c hn hA
    (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg κ)) hc
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ _ _ _ g hcomplete D m5 H hH
  have hgrowth (x : M) (r R : ℝ) (hr : 0 < r) (hrR : r ≤ R) :
      g.e6.real (g.ball x R) ≤ A * (R / r) ^ n * Real.exp (B * R) *
        g.e6.real (g.ball x r) := by
    have h := g.kSv D hn hcomplete hκ m5 x hr hrR
    have h0 : 0 ≤ (R / r) ^ n * Real.exp (B * R) * g.e6.real (g.ball x r) :=
      mul_nonneg (mul_nonneg (pow_nonneg (div_nonneg (hr.le.trans hrR) hr.le) _)
        (Real.exp_pos _).le) ENNReal.toReal_nonneg
    calc
      _ ≤ (R / r) ^ n * Real.exp (B * R) * g.e6.real (g.ball x r) := by
        simpa only [B, mul_assoc] using h
      _ ≤ A * ((R / r) ^ n * Real.exp (B * R) * g.e6.real (g.ball x r)) :=
        le_mul_of_one_le_left h0 hA
      _ = _ := by ring
  obtain ⟨hi, hb, _, hlim⟩ := hbound M g hcomplete hgrowth H hH
  exact ⟨fun x t ht ht1 => ⟨(hi x t ht ht1).1, hb x t ht ht1⟩, hlim⟩
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
variable {M : Type u} [Qb M] [T2Space M] [SecondCountableTopology M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
theorem jgE (g : RiemannianMetric 3 M)
    (gamma : yW (M := M)) (aag : a9Q gamma)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃ D : aok g gamma,
      (∀ z : q9, D.map z = gamma z) ∧ D.area < als g gamma + epsilon := by
  obtain ⟨D⟩ := jgF g gamma aag
  obtain ⟨E, hE⟩ := jgt g gamma D hepsilon
  obtain ⟨E', fq, aeW⟩ := nRA g E
  exact ⟨E', fq, aeW.trans_lt hE⟩
theorem sGm (g : RiemannianMetric 3 M)
    (hcompact : Ql (univ : Set M)) :
    Qg (fun gamma : yW (M := M) => als g gamma)
      {gamma | a9Q gamma} :=
  sGn g hcompact
    (jgE g)
theorem sGo (g : RiemannianMetric 3 M)
    (hcompact : Ql (univ : Set M)) : g8o g where
  sGb := kJ2 g
  nonnegative := by
    intro gamma aag
    obtain ⟨D⟩ := jgF g gamma aag
    exact kJ3 g gamma D
  e9E := by
    intro gamma aag epsilon hepsilon
    obtain ⟨D, _, aeW⟩ :=
      jgE g gamma aag epsilon hepsilon
    exact ⟨D, aeW⟩
  reparameterization := fun _ _ h => sGp g h
  nRw := sGm g hcompact
end PoincareMT
end
section
open Set Filter MeasureTheory Metric
open scoped Manifold ContDiff Topology ENNReal
open Poincare.Analysis.Sobolev Poincare.Analysis.Sobolev.Weak
open Poincare.Analysis.Elliptic.aXR
open Poincare.Analysis.Sobolev.cYz.jiU
noncomputable section
namespace PoincareMT.q6
theorem sUi
    {I K J L a b c d e nu C : ℝ} (hnu : 0 < nu) (hC : 0 ≤ C)
    (hI : 0 ≤ I) (hK : 0 ≤ K) (hJ : 0 ≤ J)
    (hmain : nu * I ≤ L + a + b + c + d + e)
    (ha : a ^ 2 ≤ C ^ 2 * I * K)
    (hb : b ^ 2 ≤ 4 * C ^ 2 * I * J)
    (hc : c ^ 2 ≤ 4 * C ^ 2 * K * J)
    (hd : d ^ 2 ≤ C ^ 2 * I * K) (he : e ≤ 2 * C * K) :
    nu / 2 * I ≤ L + (8 * C ^ 2 / nu + 3 * C) * (K + J) := by
  have fO {z : ℝ} (hz : z ^ 2 ≤ C ^ 2 * I * K) :
      2 * z ≤ (nu / 4) * I + (4 * C ^ 2 / nu) * K := by
    apply two_mul_le_add_of_sq_le_mul (by positivity) (by positivity)
    apply hz.trans_eq
    field_simp
  have kJ : 2 * b ≤ (nu / 4) * I + (16 * C ^ 2 / nu) * J := by
    apply two_mul_le_add_of_sq_le_mul (by positivity) (by positivity)
    apply hb.trans_eq
    field_simp
    ring
  have apq : 2 * c ≤ (2 * C) * K + (2 * C) * J := by
    apply two_mul_le_add_of_sq_le_mul (by positivity) (by positivity)
    exact hc.trans_eq (by ring)
  have sUj : 0 ≤ (4 * C ^ 2 / nu) * K := by positivity
  have nWL : 0 ≤ 2 * C * J := by positivity
  have aeYG : 0 ≤ nu * I := by positivity
  simp only [div_eq_mul_inv] at fO kJ sUj ⊢
  nlinarith [fO ha, fO hd, kJ, apq]
private theorem jiV
    {E : Type*} [Qh E] [Qq ℝ E]
    (L : E →L[ℝ] ℝ) (v : E) : (L v) ^ 2 ≤ ‖L‖ ^ 2 * ‖v‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg (L v)) (L.le_opNorm v) 2
  simpa only [Real.norm_eq_abs, sq_abs, mul_pow] using h
theorem nWH
    {E F : Type*} [Qh E] [Qq ℝ E]
    [Qh F] [Qq ℝ F]
    (P A : E →L[ℝ] ℝ) (B D : F →L[ℝ] ℝ) (q j : E) (u : F)
    {xi W H nu C : ℝ} (hnu : 0 < nu) (hC : 0 ≤ C) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hmono : nu * W * ‖q‖ ^ 2 ≤ P q)
    (hP : ‖P‖ ≤ C * W * ‖q‖)
    (hA : ‖A‖ ^ 2 ≤ C ^ 2 * W * H * (1 + ‖u‖ ^ 2))
    (hB : ‖B‖ ^ 2 ≤ C ^ 2 * W * H * ‖q‖ ^ 2)
    (hD : ‖D‖ ≤ C * H * (1 + ‖u‖)) :
    nu / 2 * (W * xi ^ 2 * ‖q‖ ^ 2) ≤
      (P + A) (xi ^ 2 • q + (2 * xi) • j) - (B + D) (xi ^ 2 • u) +
      (8 * C ^ 2 / nu + 3 * C) *
        (H * xi ^ 2 * (1 + ‖u‖ ^ 2) + W * ‖j‖ ^ 2) := by
  let I := W * xi ^ 2 * ‖q‖ ^ 2
  let K := H * xi ^ 2 * (1 + ‖u‖ ^ 2)
  let J := W * ‖j‖ ^ 2
  let L := (P + A) (xi ^ 2 • q + (2 * xi) • j) - (B + D) (xi ^ 2 • u)
  have ha : (-xi ^ 2 * A q) ^ 2 ≤ C ^ 2 * I * K := by
    have h1 := mul_le_mul_of_nonneg_left (jiV A q) (sq_nonneg (xi ^ 2))
    have h2 := mul_le_mul_of_nonneg_right hA
      (by positivity : 0 ≤ xi ^ 4 * ‖q‖ ^ 2)
    dsimp only [I, K]
    nlinarith
  have hb : (-2 * xi * P j) ^ 2 ≤ 4 * C ^ 2 * I * J := by
    have hp := pow_le_pow_left₀ (norm_nonneg P) hP 2
    have h1 := mul_le_mul_of_nonneg_left (jiV P j)
      (by positivity : 0 ≤ 4 * xi ^ 2)
    have h2 := mul_le_mul_of_nonneg_right hp
      (by positivity : 0 ≤ 4 * xi ^ 2 * ‖j‖ ^ 2)
    dsimp only [I, J]
    nlinarith
  have hc : (-2 * xi * A j) ^ 2 ≤ 4 * C ^ 2 * K * J := by
    have h1 := mul_le_mul_of_nonneg_left (jiV A j)
      (by positivity : 0 ≤ 4 * xi ^ 2)
    have h2 := mul_le_mul_of_nonneg_right hA
      (by positivity : 0 ≤ 4 * xi ^ 2 * ‖j‖ ^ 2)
    dsimp only [K, J]
    nlinarith
  have hd : (xi ^ 2 * B u) ^ 2 ≤ C ^ 2 * I * K := by
    have h1 := mul_le_mul_of_nonneg_left (jiV B u) (sq_nonneg (xi ^ 2))
    have h2 := mul_le_mul_of_nonneg_right hB
      (by positivity : 0 ≤ xi ^ 4 * ‖u‖ ^ 2)
    have h3 : 0 ≤ C ^ 2 * W * H * ‖q‖ ^ 2 * xi ^ 4 := by positivity
    dsimp only [I, K]
    nlinarith
  have he : xi ^ 2 * D u ≤ 2 * C * K := by
    have h1 : D u ≤ ‖D‖ * ‖u‖ := (le_abs_self _).trans (D.le_opNorm u)
    have h2 := mul_le_mul_of_nonneg_right hD (norm_nonneg u)
    have h3 := mul_le_mul_of_nonneg_left
      (show (1 + ‖u‖) * ‖u‖ ≤ 2 * (1 + ‖u‖ ^ 2) by nlinarith [sq_nonneg (‖u‖ - 1)])
      (by positivity : 0 ≤ C * H)
    have h4 : D u ≤ C * H * (2 * (1 + ‖u‖ ^ 2)) := h1.trans (h2.trans (by nlinarith))
    have h := mul_le_mul_of_nonneg_left h4 (sq_nonneg xi)
    dsimp only [K]
    nlinarith
  apply sUi hnu hC (by dsimp [I]; positivity)
    (by dsimp [K]; positivity) (by dsimp [J]; positivity) _ ha hb hc hd he
  have h := mul_le_mul_of_nonneg_left hmono (sq_nonneg xi)
  dsimp only [I, L]
  simp only [add_apply, map_add, map_smul, smul_eq_mul]
  nlinarith
theorem sUk
    {center : aW} {r R : ℝ} (hrR : r < R)
    {u : aW → ℝ} {V : Fin 2 → aW → ℝ}
    (hu : MemLp u 2 (volume.restrict (Metric.ball center R)))
    (hV : ∀ i, MemLp (V i) 2 (volume.restrict (Metric.ball center R)))
    (hw : ∀ i, aaK i (V i) u (Metric.ball center R))
    (q : ℝ) (hq : 1 ≤ q) :
    MemLp u (ENNReal.ofReal q) (volume.restrict (Metric.ball center r)) := by
  let O := Metric.ball center R
  let mu := volume.restrict O
  let : IsFiniteMeasure mu := ⟨by
    change volume.restrict (Metric.ball center R) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  have hsubset : Metric.ball center r ⊆ O := Metric.ball_subset_ball hrR.le
  by_cases hq2 : q ≤ 2
  · exact (hu.mono_exponent (by
      simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hq2)).mono_measure
        (Measure.restrict_mono hsubset le_rfl)
  have h2q : 2 < q := lt_of_not_ge hq2
  let p := 2 * q / (q + 2)
  have hden : 0 < q + 2 := by linarith
  have hp1 : 1 ≤ p := (le_div_iff₀ hden).mpr (by linarith)
  have hp2 : p < 2 := (div_lt_iff₀ hden).mpr (by linarith)
  have hpE : ENNReal.ofReal p ≤ 2 := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hp2.le
  have ab8 : 2 * p / (2 - p) = q := by
    dsimp only [p]
    field_simp
    ring
  obtain ⟨oF, alb, cyv, _, fD8, jiI⟩ :=
    aOi.apg.bzR
      (isCompact_closedBall center r) isOpen_ball
      (Metric.closedBall_subset_ball hrR)
  let v (x : aW) := oF x * u x
  let dv (i : Fin 2) (x : aW) :=
    oF x * V i x + fderiv ℝ oF x (EuclideanSpace.single i 1) * u x
  have nWM : MemLp oF ⊤ mu :=
    (alb.continuous.memLp_of_hasCompactSupport cyv).restrict O
  have huP : MemLp u (ENNReal.ofReal p) mu := hu.mono_exponent hpE
  have sUl : ∀ i, MemLp (V i) (ENNReal.ofReal p) mu :=
    fun i => (hV i).mono_exponent hpE
  have hv : MemLp v (ENNReal.ofReal p) mu := huP.mul' nWM
  have hdv (i : Fin 2) : MemLp (dv i) (ENNReal.ofReal p) mu := by
    have kLX : MemLp (fun x => fderiv ℝ oF x (EuclideanSpace.single i 1)) ⊤ mu :=
      (((alb.continuous_fderiv (by simp)).clm_apply continuous_const
        ).memLp_of_hasCompactSupport (cyv.fderiv_apply (𝕜 := ℝ) _)).restrict O
    exact ((sUl i).mul' nWM).add (huP.mul' kLX)
  have hwv (i : Fin 2) : aaK i (dv i) v O :=
    (hw i).bVZ isOpen_ball alb
      (hu.locallyIntegrable (by norm_num)) ((hV i).locallyIntegrable (by norm_num))
  have hvW : Euclidean.ac4 1 (ENNReal.ofReal p) v O :=
    Euclidean.ac4.cOY.mpr ⟨hv, fun i => ⟨dv i, hdv i, hwv i⟩⟩
  have hvq : MemLp v (ENNReal.ofReal q) mu := by
    refine ⟨hv.1, ?_⟩
    have hs := jiW hp1 hp2 isOpen_ball hvW
        cyv.mul_right (tsupport_mul_subset_left.trans jiI)
    simp only [Nat.cast_ofNat, ab8] at hs
    exact hs.trans_lt (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by norm_num))
      (Euclidean.g9V hvW))
  apply (hvq.mono_measure (Measure.restrict_mono hsubset le_rfl)).ae_eq
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  simp only [v, fD8 x (Metric.ball_subset_closedBall hx), one_mul]
theorem nWt
    {m : ℕ} {u : aW → Qa ℝ (Fin m)}
    {V : Fin 2 → aW → Qa ℝ (Fin m)}
    {center : aW} {r gnC h0 : ℝ}
    (hr : 0 < r) (hro : r ≤ gnC) (hh0 : 0 < h0)
    (hu : Qg u (Metric.closedBall center r))
    (hu2 : MemLp u 2 (volume.restrict (Metric.ball center r)))
    (hV : ∀ i, MemLp (V i) 2 volume)
    (hw : ∀ (i : Fin 2) (a : Fin m),
      aaK i (fun x => V i x a) (fun x => u x a) (Metric.ball center r))
    (C : Fin m → Fin 2 → ℝ)
    (hbound : ∀ (a : Fin m) (k : Fin 2) (h : ℝ), h ≠ 0 → |h| ≤ h0 →
      (∫ x in Metric.ball center r,
        ∑ i : Fin 2, oI k h (fun y => V i y a) x ^ 2) ≤ C a k) :
    Nonempty (bB4 u V center gnC) := by
  have hc : Ql (closure (Metric.ball center r)) := by
    rw [closure_ball _ hr.ne']
    exact isCompact_closedBall _ _
  choose H hHm hHw _hHn using fun (a : Fin m) (i k : Fin 2) =>
    kLM isOpen_ball hc
        (fun j => (hV j).eval_piLp a) hh0 (hbound a) i k
  have hsub : Metric.ball center (r / 2) ⊆ Metric.ball center r :=
    Metric.ball_subset_ball (by linarith)
  refine ⟨{
    radius := r / 2
    radius_pos := half_pos hr
    bgR := (half_lt_self hr).trans_le hro
    a8N := hu.mono (Metric.closedBall_subset_closedBall (by linarith))
    bHT := hu2.mono_measure (Measure.restrict_mono hsub le_rfl)
    bgN := ?_
    aUg := fun i a => (hw i a).restrict isOpen_ball hsub
    k8 := fun i k x => WithLp.toLp 2 (fun a => H a i k x)
    k8_memLp := ?_
    dxU := fun i k a => (hHw a i k).restrict isOpen_ball hsub
  }⟩
  · intro q hq i
    apply MemLp.of_eval_piLp
    intro a
    exact sUk (half_lt_self hr)
      ((hV i).eval_piLp a |>.restrict _) (hHm a i) (hHw a i) q hq
  · intro i k
    apply MemLp.of_eval_piLp
    intro a
    exact (hHm a i k).mono_measure (Measure.restrict_mono hsub le_rfl)
theorem nWr
    {center : aW} {r R kappa : ℝ} {H W : aW → ℝ}
    (hH : Integrable H) (hW : Integrable W)
    (aQh : ∀ phi : aW → ℝ, Qi ℝ ∞ phi → Qn phi →
      tsupport phi ⊆ Metric.ball center R →
      (∫ x, H x * phi x ^ 2) ≤ kappa *
        ∫ x, W x * ∑ i : Fin 2, (fderiv ℝ phi x (EuclideanSpace.single i 1)) ^ 2)
    (a : aW) (ha : r + ‖a‖ ≤ R)
    {phi : aW → ℝ} (jw : Qi ℝ ∞ phi) (hc : Qn phi)
    (hs : tsupport phi ⊆ Metric.ball center r) :
    (∫ x, (H x + H (x + a)) * phi x ^ 2) ≤ kappa *
      ∫ x, (W x + W (x + a)) *
        ∑ i : Fin 2, (fderiv ℝ phi x (EuclideanSpace.single i 1)) ^ 2 := by
  let psi (x : aW) := phi (x - a)
  have aad : Qi ℝ ∞ psi := jw.comp (contDiff_id.sub contDiff_const)
  have cOZ : Qn psi := by
    have ht := hc.comp_homeomorph (Homeomorph.addRight (-a))
    change HasCompactSupport (fun x => phi (x + -a)) at ht
    simpa only [psi, sub_eq_add_neg] using ht
  have fEK : tsupport psi ⊆ Metric.ball center R := by
    have ht : tsupport psi ⊆ (fun x => x - a) ⁻¹' tsupport phi :=
      tsupport_comp_subset_preimage phi (continuous_id.sub continuous_const)
    intro x hx
    have hd : dist (x - a) center < r := hs (ht hx)
    have hx : dist x center ≤ ‖a‖ + dist (x - a) center := by
      calc
        _ ≤ dist x (x - a) + dist (x - a) center := dist_triangle _ _ _
        _ = _ := by rw [dist_eq_norm]; congr 2; abel
    exact lt_of_le_of_lt hx (by linarith)
  have hDp (x : aW) : fderiv ℝ psi x = fderiv ℝ phi (x - a) := by
    have hd := (jw.differentiable (by simp) (x - a)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const a)
    simpa only [psi, Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using hd.fderiv
  have sUm : (∫ x, H (x + a) * phi x ^ 2) = ∫ x, H x * psi x ^ 2 := by
    simpa only [psi, add_sub_cancel_right] using
      integral_add_right_eq_self (fun x => H x * psi x ^ 2) a
  have kNp : (∫ x, W (x + a) *
      ∑ i : Fin 2, (fderiv ℝ phi x (EuclideanSpace.single i 1)) ^ 2) =
      ∫ x, W x * ∑ i : Fin 2, (fderiv ℝ psi x (EuclideanSpace.single i 1)) ^ 2 := by
    simpa only [hDp, add_sub_cancel_right] using integral_add_right_eq_self
      (fun x => W x * ∑ i : Fin 2, (fderiv ℝ psi x (EuclideanSpace.single i 1)) ^ 2) a
  have hsq {A : aW → ℝ} (hA : Integrable A) :
      Integrable (fun x => A x * phi x ^ 2) := by
    have g9T : Qn (fun x => phi x ^ 2) := hc.of_isClosed_subset
      (isClosed_tsupport _) (tsupport_comp_subset (g := fun t : ℝ => t ^ 2) (by simp) phi)
    exact memLp_one_iff_integrable.mp
      (((jw.continuous.pow 2).memLp_of_hasCompactSupport g9T : MemLp _ ⊤ volume
        ).mul' (memLp_one_iff_integrable.mpr hA))
  have oR {A : aW → ℝ} (hA : Integrable A) : Integrable (fun x => A x *
      ∑ i : Fin 2, (fderiv ℝ phi x (EuclideanSpace.single i 1)) ^ 2) := by
    simp_rw [Finset.mul_sum]
    apply integrable_finsetSum
    intro i _
    have hd : MemLp (fun x => fderiv ℝ phi x (EuclideanSpace.single i 1)) ⊤ volume :=
      ((jw.continuous_fderiv (by simp)).clm_apply continuous_const
        ).memLp_of_hasCompactSupport (hc.fderiv_apply (𝕜 := ℝ) _)
    have hs2 : MemLp (fun x => (fderiv ℝ phi x (EuclideanSpace.single i 1)) ^ 2) ⊤ volume :=
      by simpa only [pow_two] using hd.mul' hd
    exact memLp_one_iff_integrable.mp (hs2.mul' (memLp_one_iff_integrable.mpr hA))
  have hHt : Integrable (fun x => H (x + a)) :=
    (measurePreserving_add_right volume a).integrable_comp_of_integrable hH
  have hWt : Integrable (fun x => W (x + a)) :=
    (measurePreserving_add_right volume a).integrable_comp_of_integrable hW
  simp_rw [add_mul]
  rw [integral_add (hsq hH) (hsq hHt), integral_add (oR hW) (oR hWt), mul_add,
    sUm, kNp]
  exact add_le_add (aQh phi jw hc (hs.trans
    (Metric.ball_subset_ball (by linarith [norm_nonneg a])))) (aQh psi aad cOZ fEK)
theorem nWp {m : ℕ}
    (L : (Qa ℝ (Fin m) × Qa ℝ (Fin m)) →L[ℝ] ℝ)
    (B : Qa ℝ (Fin m) →L[ℝ] ℝ)
    (d : Fin 2 → Qa ℝ (Fin m)) (w : Qa ℝ (Fin m))
    (dx : Fin 2 → ℝ) {xi H W nu C : ℝ}
    (hnu : 0 ≤ nu) (hC : 0 ≤ C) (hW : 0 ≤ W)
    (hbound : nu * (W * xi ^ 2 * ‖(d 0, d 1)‖ ^ 2) ≤
      L (xi ^ 2 • (d 0, d 1) + (2 * xi) • (dx 0 • w, dx 1 • w)) -
        B (xi ^ 2 • w) + C *
          (H * xi ^ 2 * (1 + ‖w‖ ^ 2) + W * ‖(dx 0 • w, dx 1 • w)‖ ^ 2)) :
    nu / 2 * (W * ∑ a : Fin m, ∑ i : Fin 2, (xi * d i a) ^ 2) ≤
      (∑ a : Fin m, ∑ i : Fin 2, L (aVq a i) *
        (xi ^ 2 * d i a + 2 * xi * dx i * w a)) -
      (∑ a : Fin m, B (EuclideanSpace.single a 1) * (xi ^ 2 * w a)) +
      C * ((H * xi ^ 2 + ∑ a : Fin m, H * (xi * w a) ^ 2) +
        W * ∑ a : Fin m, ∑ i : Fin 2, (dx i * w a) ^ 2) := by
  have hsum (v : Fin 2 → Qa ℝ (Fin m)) :
      (∑ a : Fin m, ∑ i : Fin 2, v i a ^ 2) = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
    simp only [Fin.sum_univ_two, Finset.sum_add_distrib,
      ← EuclideanSpace.real_norm_sq_eq]
  have hnorm (v : Fin 2 → Qa ℝ (Fin m)) :
      ‖(v 0, v 1)‖ ^ 2 ≤ ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 ∧
      ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 ≤ 2 * ‖(v 0, v 1)‖ ^ 2 := by
    have h0 := pow_le_pow_left₀ (norm_nonneg (v 0))
      (le_max_left ‖v 0‖ ‖v 1‖) 2
    have h1 := pow_le_pow_left₀ (norm_nonneg (v 1))
      (le_max_right ‖v 0‖ ‖v 1‖) 2
    rw [Prod.norm_def]
    constructor
    · rcases le_total ‖v 0‖ ‖v 1‖ with h | h
      · rw [max_eq_right h]
        nlinarith [sq_nonneg ‖v 0‖]
      · rw [max_eq_left h]
        nlinarith [sq_nonneg ‖v 1‖]
    · linarith
  have aCM : (∑ a : Fin m, ∑ i : Fin 2, (xi * d i a) ^ 2) ≤
      2 * xi ^ 2 * ‖(d 0, d 1)‖ ^ 2 := by
    simp only [mul_pow, ← Finset.mul_sum]
    rw [hsum]
    nlinarith [mul_le_mul_of_nonneg_left (hnorm d).2 (sq_nonneg xi)]
  have aix : ‖(dx 0 • w, dx 1 • w)‖ ^ 2 ≤
      ∑ a : Fin m, ∑ i : Fin 2, (dx i * w a) ^ 2 := by
    have h := (hnorm (fun i => dx i • w)).1
    rw [← hsum (fun i => dx i • w)] at h
    simpa only [PiLp.smul_apply, smul_eq_mul] using h
  have aoS : H * xi ^ 2 * (1 + ‖w‖ ^ 2) =
      H * xi ^ 2 + ∑ a : Fin m, H * (xi * w a) ^ 2 := by
    simp only [mul_pow, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
    ring
  have hL : L (xi ^ 2 • (d 0, d 1) + (2 * xi) • (dx 0 • w, dx 1 • w)) =
      ∑ a : Fin m, ∑ i : Fin 2, L (aVq a i) *
        (xi ^ 2 * d i a + 2 * xi * dx i * w a) := by
    have he := jiF L (fun i => xi ^ 2 • d i + (2 * xi * dx i) • w)
    have hv : (xi ^ 2 • d 0 + (2 * xi * dx 0) • w,
        xi ^ 2 • d 1 + (2 * xi * dx 1) • w) =
        xi ^ 2 • (d 0, d 1) + (2 * xi) • (dx 0 • w, dx 1 • w) := by
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_smul]
    rw [hv] at he
    simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using he.symm
  have hB : B (xi ^ 2 • w) =
      ∑ a : Fin m, B (EuclideanSpace.single a 1) * (xi ^ 2 * w a) := by
    simpa only [PiLp.smul_apply, smul_eq_mul] using
      (g9L B (xi ^ 2 • w)).symm
  rw [aoS, hL, hB] at hbound
  have hp := mul_le_mul_of_nonneg_left aCM (mul_nonneg hnu hW)
  have hj := mul_le_mul_of_nonneg_left aix (mul_nonneg hC hW)
  nlinarith
theorem nWq
    {m : ℕ} {p r t : ℝ≥0∞} (hp : 1 ≤ p) (bHW : p ≠ ⊤) [Fact (1 ≤ r)]
    [ENNReal.HolderTriple p p t] [ENNReal.HolderConjugate r t]
    {u : Fin m → aW → ℝ} {du : Fin m → Fin 2 → aW → ℝ}
    {xi H W : aW → ℝ} {kappa : ℝ} (aaS : 0 ≤ kappa)
    (hu : ∀ a, Qt (u a)) (huc : ∀ a, Qn (u a))
    (hdu : ∀ a i, MemLp (du a i) p volume)
    (hw : ∀ a i, aaK i (du a i) (u a) univ)
    (hxi : Qi ℝ ∞ xi) (c7U : Qn xi) (g9O : ∀ x, |xi x| ≤ 1)
    (hH : Integrable H) (hH0 : ∀ x, 0 ≤ H x) (hW : MemLp W r volume) :
    ∃ C : ℝ, ∀ (k : Fin 2) (h : ℝ),
      (∫ x, (H x + translate k h H x) * xi x ^ 2) + (1 + 2 * kappa) *
        (∫ x, (W x + translate k h W x) * ∑ a : Fin m, ∑ i : Fin 2,
          (fderiv ℝ xi x (EuclideanSpace.single i 1) * oI k h (u a) x) ^ 2) ≤ C := by
  choose C hC hbound using fun a : Fin m => sTL (t := t) hp bHW
    (hu a) (huc a) (hdu a) (hw a) hxi c7U hW
  refine ⟨2 * (∫ x, H x) + (1 + 2 * kappa) * ∑ a : Fin m, ∑ i : Fin 2, C a i,
    fun k h => ?_⟩
  have hHt : Integrable (translate k h H) :=
    (measurePreserving_add_right volume (h • EuclideanSpace.single k (1 : ℝ))
      ).integrable_comp_of_integrable hH
  have hsum : Integrable (fun x => H x + translate k h H x) := hH.add hHt
  have g9T : Qn (fun x => xi x ^ 2) := c7U.of_isClosed_subset
    (isClosed_tsupport _) (tsupport_comp_subset (g := fun s : ℝ => s ^ 2) (by simp) xi)
  have hsq : MemLp (fun x => xi x ^ 2) ⊤ volume :=
    (show Continuous (fun x => xi x ^ 2) from hxi.continuous.pow 2
      ).memLp_of_hasCompactSupport g9T
  have hKI : Integrable (fun x => (H x + translate k h H x) * xi x ^ 2) :=
    memLp_one_iff_integrable.mp (hsq.mul' (memLp_one_iff_integrable.mpr hsum))
  have hK : (∫ x, (H x + translate k h H x) * xi x ^ 2) ≤ 2 * ∫ x, H x := by
    have hmono := integral_mono hKI hsum (fun x =>
      mul_le_of_le_one_right (add_nonneg (hH0 x) (hH0 _))
        (by nlinarith [sq_abs (xi x), g9O x, abs_nonneg (xi x)]))
    rw [integral_add hH hHt] at hmono
    have hshift : (∫ x, translate k h H x) = ∫ x, H x :=
      integral_add_right_eq_self H (h • EuclideanSpace.single k (1 : ℝ))
    rw [hshift] at hmono
    linarith
  have hJ : (∫ x, (W x + translate k h W x) * ∑ a : Fin m, ∑ i : Fin 2,
      (fderiv ℝ xi x (EuclideanSpace.single i 1) * oI k h (u a) x) ^ 2) ≤
      ∑ a : Fin m, ∑ i : Fin 2, C a i := by
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _
      (fun i _ => (hbound a i k h).1))]
    apply Finset.sum_le_sum
    intro a _
    rw [integral_finsetSum _ (fun i _ => (hbound a i k h).1)]
    exact Finset.sum_le_sum fun i _ => (hbound a i k h).2
  exact add_le_add hK (mul_le_mul_of_nonneg_left hJ (by positivity))
namespace bsC
variable {m : ℕ} {u : aW → Qa ℝ (Fin m)}
  {V : Fin 2 → aW → Qa ℝ (Fin m)} {center : aW} {R : ℝ}
theorem sTn (S : bsC u V center R)
    {x : aW × Qa ℝ (Fin m)}
    (hx : x ∈ Metric.closedBall center R ×ˢ
      Metric.closedBall (u center) S.cky)
    (q : Qa ℝ (Fin m) × Qa ℝ (Fin m)) :
    S.nu / 2 * (1 + ‖q‖ ^ 2) - (S.nu / 2 + S.constant ^ 2 / S.nu) ≤
      S.asX x q q := by
  have hmono := S.asX_monotone x hx q 0
  simp only [sub_zero, sub_apply] at hmono
  have h0 : ‖S.asX x 0‖ ≤ S.constant := by
    simpa only [norm_zero, add_zero, mul_one] using S.asX_bound x hx 0
  have nW : -(S.constant * ‖q‖) ≤ S.asX x 0 q := by
    have h := (S.asX x 0).le_opNorm q
    have hb := mul_le_mul_of_nonneg_right h0 (norm_nonneg q)
    exact (neg_le_neg (h.trans hb)).trans (neg_abs_le _)
  have hy : 2 * (S.constant * ‖q‖) ≤
      S.nu * ‖q‖ ^ 2 + S.constant ^ 2 / S.nu := by
    apply two_mul_le_add_of_sq_le_mul (by positivity [S.dxT])
      (by positivity [S.dxT])
    field_simp [S.dxT.ne']
    exact le_rfl
  have hnonneg : 0 ≤ S.constant ^ 2 / S.nu := by positivity [S.dxT]
  nlinarith
theorem sTo (S : bsC u V center R)
    {x y : aW × EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ Metric.closedBall center R ×ˢ
      Metric.closedBall (u center) S.cky)
    (hy : y ∈ Metric.closedBall center R ×ˢ
      Metric.closedBall (u center) S.cky)
    (q r j : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin m)) {h xi : ℝ} (hh : h ≠ 0)
    (hbase : ‖y - x‖ ≤ |h| * (1 + ‖w‖)) :
    let d := h⁻¹ • (q - r)
    let H := 2 + ‖q‖ ^ 2 + ‖r‖ ^ 2
    S.nu / 2 * (xi ^ 2 * ‖d‖ ^ 2) ≤
      (h⁻¹ • (S.asX y q - S.asX x r)) (xi ^ 2 • d + (2 * xi) • j) -
      (h⁻¹ • (S.source y q - S.source x r)) (xi ^ 2 • w) +
      (32 * S.constant ^ 2 / S.nu + 6 * S.constant) *
        (H * xi ^ 2 * (1 + ‖w‖ ^ 2) + ‖j‖ ^ 2) := by
  let d := h⁻¹ • (q - r)
  let H := 2 + ‖q‖ ^ 2 + ‖r‖ ^ 2
  let P := h⁻¹ • (S.asX y q - S.asX y r)
  let A := h⁻¹ • (S.asX y r - S.asX x r)
  let B := h⁻¹ • (S.source y q - S.source y r)
  let D := h⁻¹ • (S.source y r - S.source x r)
  have hnu := S.dxT
  have hC := S.an2
  have hcancel : |h⁻¹| * |h| = 1 := by simp [abs_inv, hh]
  have hd : ‖d‖ = |h⁻¹| * ‖q - r‖ := by simp [d, norm_smul]
  have hmono : S.nu * ‖d‖ ^ 2 ≤ P d := by
    have hm := mul_le_mul_of_nonneg_left (S.asX_monotone y hy q r) (sq_nonneg h⁻¹)
    simpa only [d, P, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      smul_apply, map_smul, smul_eq_mul] using
      (show S.nu * (h⁻¹ ^ 2 * ‖q - r‖ ^ 2) ≤
        h⁻¹ * (h⁻¹ * (S.asX y q - S.asX y r) (q - r)) by nlinarith)
  have hP : ‖P‖ ≤ S.constant * ‖d‖ := by
    calc
      ‖P‖ = |h⁻¹| * ‖S.asX y q - S.asX y r‖ := by simp [P, norm_smul]
      _ ≤ |h⁻¹| * (S.constant * ‖q - r‖) :=
        mul_le_mul_of_nonneg_left (S.asX_gradient_bound y hy q r) (abs_nonneg _)
      _ = _ := by rw [hd]; ring
  have hA : ‖A‖ ≤ S.constant * (1 + ‖r‖) * (1 + ‖w‖) := by
    calc
      ‖A‖ = |h⁻¹| * ‖S.asX y r - S.asX x r‖ := by simp [A, norm_smul]
      _ ≤ |h⁻¹| * (S.constant * (1 + ‖r‖) * ‖y - x‖) :=
        mul_le_mul_of_nonneg_left (S.asX_base_bound x hx y hy r) (abs_nonneg _)
      _ ≤ |h⁻¹| * (S.constant * (1 + ‖r‖) * (|h| * (1 + ‖w‖))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbase (by positivity))
          (abs_nonneg _)
      _ = _ := by
        calc
          _ = (|h⁻¹| * |h|) * (S.constant * (1 + ‖r‖) * (1 + ‖w‖)) := by ring
          _ = _ := by rw [hcancel, one_mul]
  have hB : ‖B‖ ≤ S.constant * (1 + ‖q‖ + ‖r‖) * ‖d‖ := by
    calc
      ‖B‖ = |h⁻¹| * ‖S.source y q - S.source y r‖ := by simp [B, norm_smul]
      _ ≤ |h⁻¹| * (S.constant * (1 + ‖q‖ + ‖r‖) * ‖q - r‖) :=
        mul_le_mul_of_nonneg_left (S.jiR y hy q r) (abs_nonneg _)
      _ = _ := by rw [hd]; ring
  have hD : ‖D‖ ≤ S.constant * H * (1 + ‖w‖) := by
    have hb := S.jiS x hx y hy r
    have ht := mul_le_mul_of_nonneg_left
      (hb.trans (mul_le_mul_of_nonneg_left hbase (by positivity))) (abs_nonneg h⁻¹)
    have he : |h⁻¹| * (S.constant * (1 + ‖r‖ ^ 2) * (|h| * (1 + ‖w‖))) =
        S.constant * (1 + ‖r‖ ^ 2) * (1 + ‖w‖) := by
      calc
        _ = (|h⁻¹| * |h|) * (S.constant * (1 + ‖r‖ ^ 2) * (1 + ‖w‖)) := by ring
        _ = _ := by rw [hcancel, one_mul]
    rw [he] at ht
    rw [show ‖D‖ = |h⁻¹| * ‖S.source y r - S.source x r‖ by simp [D, norm_smul]]
    exact ht.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by dsimp [H]; nlinarith [sq_nonneg ‖q‖]) hC.le)
      (by positivity))
  have c7T : ‖A‖ ^ 2 ≤ (2 * S.constant) ^ 2 * H * (1 + ‖w‖ ^ 2) := by
    have ha := pow_le_pow_left₀ (norm_nonneg A) hA 2
    have hr : (1 + ‖r‖) ^ 2 ≤ 2 * H := by
      dsimp [H]
      nlinarith [sq_nonneg (‖r‖ - 1), sq_nonneg ‖q‖]
    have hw : (1 + ‖w‖) ^ 2 ≤ 2 * (1 + ‖w‖ ^ 2) := by
      nlinarith [sq_nonneg (‖w‖ - 1)]
    have hp := mul_le_mul hr hw (sq_nonneg _) (by dsimp [H]; positivity)
    have hb := mul_le_mul_of_nonneg_left hp (sq_nonneg S.constant)
    nlinarith
  have b9g : ‖B‖ ^ 2 ≤ (2 * S.constant) ^ 2 * H * ‖d‖ ^ 2 := by
    have hb := pow_le_pow_left₀ (norm_nonneg B) hB 2
    have hp : (1 + ‖q‖ + ‖r‖) ^ 2 ≤ 4 * H := by
      dsimp [H]
      nlinarith [sq_nonneg (‖q‖ - ‖r‖), sq_nonneg (‖q‖ - 1),
        sq_nonneg (‖r‖ - 1)]
    have hm := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ S.constant ^ 2 * ‖d‖ ^ 2)
    nlinarith
  have hmain := nWH P A B D d j w
    (xi := xi) (W := 1) (H := H) hnu (show 0 ≤ 2 * S.constant by positivity)
    zero_le_one (by dsimp [H]; positivity)
    (by simpa only [mul_one] using hmono)
    (by simp only [mul_one]; nlinarith [norm_nonneg d])
    (by simpa only [mul_one] using c7T)
    (by simpa only [mul_one] using b9g)
    (hD.trans (by
      have hpos : 0 ≤ S.constant * H * (1 + ‖w‖) := by dsimp [H]; positivity
      nlinarith))
  have hPA : P + A = h⁻¹ • (S.asX y q - S.asX x r) := by
    dsimp [P, A]
    rw [← smul_add]
    congr 1
    abel
  have hBD : B + D = h⁻¹ • (S.source y q - S.source x r) := by
    dsimp [B, D]
    rw [← smul_add]
    congr 1
    abel
  rw [hPA, hBD] at hmain
  convert hmain using 1 <;> ring
end bsC
end PoincareMT.q6
end
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
noncomputable section
universe u
namespace PoincareMT.q6
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
local instance : Qh
    (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : Qq ℝ
    (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance : Qh
    (Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : Qq ℝ
    (Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
def bOl (g : RiemannianMetric n M) (b : M) (alpha : ℝ)
    (z : aW) (w : Qa ℝ (Fin n) ×
      (Qa ℝ (Fin n) × Qa ℝ (Fin n))) : ℝ :=
  let lambda := 16 / (‖z‖ ^ 2 + 4) ^ 2
  lambda ^ (1 - alpha) * a8K
    (bu3 (g.c7 (extChartAt (𝓡 n) b).symm w.1))
      lambda alpha w.2
private theorem kMY (g : RiemannianMetric n M) (b : M)
    (y v : Qa ℝ (Fin n)) :
    0 ≤ g.c7 (extChartAt (𝓡 n) b).symm y v v := by
  change 0 ≤ g.inner ((extChartAt (𝓡 n) b).symm y)
    (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) b).symm y v)
    (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) b).symm y v)
  by_cases h : mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) b).symm y v = 0
  · rw [h]
    simp
  · exact (g.pos _ _ h).le
private theorem nVX (g : RiemannianMetric n M) (b : M) (alpha : ℝ)
    (z : aW) (y v0 v1 : Qa ℝ (Fin n)) :
    bOl g b alpha z (y, (v0, v1)) =
      alG z * (1 +
        (g.c7 (chartAt (Qa ℝ (Fin n)) b).symm y v0 v0 +
          g.c7 (chartAt (Qa ℝ (Fin n)) b).symm y v1 v1) /
            alG z) ^ alpha := by
  let lambda := alG z
  let q := g.c7 (extChartAt (𝓡 n) b).symm y v0 v0 +
    g.c7 (extChartAt (𝓡 n) b).symm y v1 v1
  have hl : 0 < lambda := by dsimp [lambda, alG]; positivity
  have hq : 0 ≤ q := add_nonneg (kMY g b y v0) (kMY g b y v1)
  change lambda ^ (1 - alpha) * (lambda + q) ^ alpha =
    lambda * (1 + q / lambda) ^ alpha
  rw [one_add_div hl.ne', Real.div_rpow (add_nonneg hl.le hq) hl.le,
    Real.rpow_sub hl, Real.rpow_one]
  ring
theorem sSw (g : RiemannianMetric n M) (b : M)
    {alpha : ℝ} (ha : 1 ≤ alpha)
    (u phi : aW → Qa ℝ (Fin n))
    (V : Fin 2 → aW → Qa ℝ (Fin n)) (z : aW) (s : ℝ)
    (hs : u z + s • phi z ∈ (extChartAt (𝓡 n) b).target) :
    Qm
      (fun t : ℝ => bOl g b alpha z
        ((u z, (V 0 z, V 1 z)) + t • (phi z, aWe phi z)))
      (a6l g b alpha (fun y => u y + s • phi y)
        (fun i y => V i y + s • fderiv ℝ phi y (EuclideanSpace.single i 1)) phi z) s := by
  let G := g.c7 (extChartAt (𝓡 n) b).symm
  let d := fun i : Fin 2 => fderiv ℝ phi z (EuclideanSpace.single i 1)
  let v := fun i : Fin 2 => V i z + s • d i
  let Q := fun t : ℝ => ∑ i : Fin 2,
    G (u z + t • phi z) (V i z + t • d i) (V i z + t • d i)
  let Q' := (∑ i : Fin 2, fderiv ℝ G (u z + s • phi z) (phi z) (v i) (v i)) +
    2 * ∑ i : Fin 2, G (u z + s • phi z) (v i) (d i)
  have hu : Qm (fun t : ℝ => u z + t • phi z) (phi z) s := by
    simpa using ((hasDerivAt_id s).smul_const (phi z)).const_add (u z)
  have hv (i : Fin 2) : Qm (fun t : ℝ => V i z + t • d i) (d i) s := by
    simpa using ((hasDerivAt_id s).smul_const (d i)).const_add (V i z)
  have hG : Qx ℝ G (u z + s • phi z) :=
    ((g.apf b).contDiffAt
      ((isOpen_extChartAt_target b).mem_nhds hs)).differentiableAt (by simp)
  have hc := hG.hasFDerivAt.comp_hasDerivAt (l := G)
    (f := fun t : ℝ => u z + t • phi z) s hu
  have hsymm (i : Fin 2) : G (u z + s • phi z) (d i) (v i) =
      G (u z + s • phi z) (v i) (d i) := g.symm _ _ _
  have hQ : Qm Q Q' s := by
    have h := HasDerivAt.sum (u := Finset.univ)
      (fun i _ => (hc.clm_apply (hv i)).clm_apply (hv i))
    convert! h using 1
    simp only [Q', Fin.sum_univ_two, Function.comp_apply, add_apply]
    change _ = ((fderiv ℝ G (u z + s • phi z) (phi z) (v 0) +
      G (u z + s • phi z) (d 0)) (v 0) + G (u z + s • phi z) (v 0) (d 0)) +
      ((fderiv ℝ G (u z + s • phi z) (phi z) (v 1) +
      G (u z + s • phi z) (d 1)) (v 1) + G (u z + s • phi z) (v 1) (d 1))
    simp only [add_apply, hsymm]
    ring
  have hl : 0 < alG z := by unfold alG; positivity
  have h := (((hQ.div_const (alG z)).const_add 1).rpow_const
    (Or.inr ha)).const_mul (alG z)
  convert! h using 1
  · funext t
    simpa [aWe, Q, G, d] using
        nVX g b alpha z (u z + t • phi z)
          (V 0 z + t • d 0) (V 1 z + t • d 1)
  · change alpha * (1 + Q s / alG z) ^ (alpha - 1) * Q' = _
    field_simp
theorem sSx (g : RiemannianMetric n M) (b : M)
    {alpha C P L : ℝ} (ha : 1 ≤ alpha) (hC : 0 ≤ C) (hP : 0 ≤ P) (hL : 0 ≤ L)
    (u phi : aW → Qa ℝ (Fin n))
    (V : Fin 2 → aW → Qa ℝ (Fin n)) (z : aW)
    (hB : ‖g.c7 (extChartAt (𝓡 n) b).symm (u z)‖ ≤ C)
    (hD : ‖fderiv ℝ (g.c7 (extChartAt (𝓡 n) b).symm) (u z)‖ ≤ C)
    (jw : ‖phi z‖ ≤ P)
    (hd : ∀ i : Fin 2, ‖fderiv ℝ phi z (EuclideanSpace.single i 1)‖ ≤ P)
    (hl : (alG z)⁻¹ ≤ L) :
    ‖a6l g b alpha u V phi z‖ ≤
      (6 * alpha * C * P * (1 + 2 * C * L) ^ (alpha - 1)) *
        (1 + ‖(V 0 z, V 1 z)‖) ^ (2 * alpha) := by
  let G := g.c7 (extChartAt (𝓡 n) b).symm
  let A := 1 + ‖(V 0 z, V 1 z)‖
  let d := fun i : Fin 2 => fderiv ℝ phi z (EuclideanSpace.single i 1)
  let Q := ∑ i : Fin 2, G (u z) (V i z) (V i z)
  let T := (∑ i : Fin 2, fderiv ℝ G (u z) (phi z) (V i z) (V i z)) +
    2 * ∑ i : Fin 2, G (u z) (V i z) (d i)
  have hA : 1 ≤ A := le_add_of_nonneg_right (norm_nonneg _)
  have hA0 : 0 < A := by linarith
  have hv (i : Fin 2) : ‖V i z‖ ≤ A := by
    have hi : ‖V i z‖ ≤ ‖(V 0 z, V 1 z)‖ := by
      fin_cases i
      · exact norm_fst_le (V 0 z, V 1 z)
      · exact norm_snd_le (V 0 z, V 1 z)
    exact hi.trans (le_add_of_nonneg_left zero_le_one)
  have afR (i : Fin 2) : ‖G (u z) (V i z) (V i z)‖ ≤ C * A ^ 2 := by
    calc
      _ ≤ ‖G (u z)‖ * ‖V i z‖ * ‖V i z‖ := (G (u z)).le_opNorm₂ _ _
      _ ≤ C * A * A := by gcongr <;> first | exact hB | exact hv i
      _ = _ := by ring
  have d7 (i : Fin 2) :
      ‖fderiv ℝ G (u z) (phi z) (V i z) (V i z)‖ ≤ C * P * A ^ 2 := by
    calc
      _ ≤ ‖fderiv ℝ G (u z) (phi z)‖ * ‖V i z‖ * ‖V i z‖ :=
        (fderiv ℝ G (u z) (phi z)).le_opNorm₂ _ _
      _ ≤ ‖fderiv ℝ G (u z)‖ * ‖phi z‖ * ‖V i z‖ * ‖V i z‖ := by
        gcongr
        exact (fderiv ℝ G (u z)).le_opNorm _
      _ ≤ C * P * A * A := by gcongr <;> first | exact hD | exact jw | exact hv i
      _ = _ := by ring
  have aj7 (i : Fin 2) : ‖G (u z) (V i z) (d i)‖ ≤ C * A * P := by
    calc
      _ ≤ ‖G (u z)‖ * ‖V i z‖ * ‖d i‖ := (G (u z)).le_opNorm₂ _ _
      _ ≤ C * A * P := by gcongr <;> first | exact hB | exact hv i | exact hd i
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg (fun i _ => kMY g b _ _)
  have hQ : Q ≤ 2 * C * A ^ 2 := by
    dsimp only [Q]
    rw [Fin.sum_univ_two]
    have h0 := (le_abs_self _).trans (afR 0)
    have h1 := (le_abs_self _).trans (afR 1)
    linarith
  have hT : ‖T‖ ≤ 6 * C * P * A ^ 2 := by
    have hsum := norm_add_le
      (fderiv ℝ G (u z) (phi z) (V 0 z) (V 0 z) +
        fderiv ℝ G (u z) (phi z) (V 1 z) (V 1 z))
      (2 * (G (u z) (V 0 z) (d 0) + G (u z) (V 1 z) (d 1)))
    rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hsum
    have hs0 := norm_add_le (fderiv ℝ G (u z) (phi z) (V 0 z) (V 0 z))
      (fderiv ℝ G (u z) (phi z) (V 1 z) (V 1 z))
    have hs1 := norm_add_le (G (u z) (V 0 z) (d 0)) (G (u z) (V 1 z) (d 1))
    have hp := mul_le_mul_of_nonneg_left (show A ≤ A ^ 2 by nlinarith)
      (show 0 ≤ 4 * C * P by positivity)
    dsimp only [T]
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    nlinarith [d7 0, d7 1, aj7 0, aj7 1]
  have aq3 : 0 < alG z := by unfold alG; positivity
  have hbase : 1 + Q / alG z ≤ (1 + 2 * C * L) * A ^ 2 := by
    have hdiv : Q / alG z ≤ (2 * C * A ^ 2) * L := by
      rw [div_eq_mul_inv]
      exact mul_le_mul hQ hl (inv_nonneg.mpr aq3.le) (by positivity)
    nlinarith [sq_nonneg A]
  have aoK : (1 + Q / alG z) ^ (alpha - 1) ≤
      (1 + 2 * C * L) ^ (alpha - 1) * A ^ (2 * (alpha - 1)) := by
    calc
      _ ≤ ((1 + 2 * C * L) * A ^ 2) ^ (alpha - 1) :=
        Real.rpow_le_rpow (by positivity) hbase (by linarith)
      _ = _ := by
        rw [Real.mul_rpow (by positivity) (sq_nonneg A), ← Real.rpow_natCast,
          ← Real.rpow_mul hA0.le]
        norm_num
  change ‖alpha * (1 + Q / alG z) ^ (alpha - 1) * T‖ ≤ _
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (by linarith : 0 ≤ alpha),
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  calc
    _ ≤ (alpha * ((1 + 2 * C * L) ^ (alpha - 1) * A ^ (2 * (alpha - 1)))) *
        (6 * C * P * A ^ 2) := by gcongr
    _ = (6 * alpha * C * P * (1 + 2 * C * L) ^ (alpha - 1)) * A ^ (2 * alpha) := by
      rw [show A ^ (2 : ℕ) = A ^ (2 : ℝ) by rw [Real.rpow_two]]
      rw [show A ^ (2 * alpha) = A ^ (2 * (alpha - 1)) * A ^ (2 : ℝ) by
        rw [← Real.rpow_add hA0]; congr 1; ring]
      ring
private theorem cOT {X E F : Type*} [Qp X]
    [Qh E] [Qq ℝ E]
    [Qh F] [Qq ℝ F] {m0 : Qp X} {mu : Measure[m0] X}
    {A : X → E →L[ℝ] F} {v : X → E}
    (hA : AEStronglyMeasurable A mu) (hv : AEStronglyMeasurable v mu) :
    AEStronglyMeasurable (fun z => A z (v z)) mu :=
  (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable (hA.prodMk hv)
set_option maxHeartbeats 1000000 in
theorem sRY (g : RiemannianMetric n M) (b : M)
    {alpha : ℝ} (ha : 1 ≤ alpha)
    (u phi : aW → Qa ℝ (Fin n)) (hu : Qt u)
    (jw : Qi ℝ ∞ phi) (V : Fin 2 → aW → Qa ℝ (Fin n))
    (x : aW) (R : ℝ)
    (hV : ∀ i, MemLp (V i) (ENNReal.ofReal (2 * alpha))
      (volume.restrict (Metric.ball x R)))
    {K : Set (Qa ℝ (Fin n))} (hK : Ql K)
    (hKt : K ⊆ (extChartAt (𝓡 n) b).target) {delta : ℝ} (hdelta : 0 < delta)
    (hrange : ∀ t : ℝ, |t| < delta → ∀ z ∈ Metric.closedBall x R,
      u z + t • phi z ∈ K)
    (hint : IntegrableOn (fun z => bOl g b alpha z
      (u z, (V 0 z, V 1 z))) (Metric.ball x R)) :
    IntegrableOn (a6l g b alpha u V phi) (Metric.ball x R) ∧
      Qm
        (fun t : ℝ => ∫ z in Metric.ball x R, bOl g b alpha z
          ((u z, (V 0 z, V 1 z)) + t • (phi z, aWe phi z)))
        (∫ z in Metric.ball x R, a6l g b alpha u V phi z) 0 := by
  let mu := volume.restrict (Metric.ball x R)
  let S := Metric.closedBall x R
  let G := g.c7 (extChartAt (𝓡 n) b).symm
  let U := fun (t : ℝ) (z : aW) => u z + t • phi z
  let W := fun (t : ℝ) (i : Fin 2) (z : aW) =>
    V i z + t • fderiv ℝ phi z (EuclideanSpace.single i 1)
  let F := fun (t : ℝ) (z : aW) => bOl g b alpha z
    ((u z, (V 0 z, V 1 z)) + t • (phi z, aWe phi z))
  let F' := fun t => a6l g b alpha (U t) (W t) phi
  let A := fun z => 1 + ‖V 0 z‖ + ‖V 1 z‖
  let : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hGB : Qg G K := (g.apf b).continuousOn.mono hKt
  have hGD : Qg (fderiv ℝ G) K :=
    ((g.apf b).continuousOn_fderiv_of_isOpen
      (isOpen_extChartAt_target b) (by simp)).mono hKt
  obtain ⟨C0, hC0⟩ := hK.bddAbove_image
    ((continuous_norm.comp_continuousOn hGB).add (continuous_norm.comp_continuousOn hGD))
  let C := max C0 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hcoeff (y) (hy : y ∈ K) : ‖G y‖ ≤ C ∧ ‖fderiv ℝ G y‖ ≤ C := by
    have hh := (hC0 (mem_image_of_mem _ hy)).trans (le_max_left C0 1)
    exact ⟨le_trans (le_add_of_nonneg_right (norm_nonneg _)) hh,
      le_trans (le_add_of_nonneg_left (norm_nonneg _)) hh⟩
  have a6j := jw.continuous_fderiv (by simp)
  obtain ⟨P0, hP0⟩ := (isCompact_closedBall x R).bddAbove_image
    ((jw.continuous.norm.add a6j.norm).continuousOn)
  let P := max P0 1
  have hP : 0 < P := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have af3 (z) (hz : z ∈ S) : ‖phi z‖ ≤ P ∧
      ∀ i : Fin 2, ‖fderiv ℝ phi z (EuclideanSpace.single i 1)‖ ≤ P := by
    have hh := (hP0 (mem_image_of_mem _ hz)).trans (le_max_left P0 1)
    refine ⟨le_trans (le_add_of_nonneg_right (norm_nonneg _)) hh, fun i => ?_⟩
    have hd := (fderiv ℝ phi z).le_opNorm (EuclideanSpace.single i 1)
    simp only [EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one] at hd
    exact hd.trans (le_trans (le_add_of_nonneg_left (norm_nonneg _)) hh)
  have aq3 : Qt alG := continuous_const.div₀
    (((continuous_norm.pow 2).add continuous_const).pow 2) (fun _ => by positivity)
  have dM3 (z) : 0 < alG z := by unfold alG; positivity
  have hinv := aq3.inv₀ (fun z => (dM3 z).ne')
  obtain ⟨L0, hL0⟩ := (isCompact_closedBall x R).bddAbove_image hinv.continuousOn
  let L := max L0 1
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let D := 6 * alpha * C * P * (1 + 2 * C * L) ^ (alpha - 1)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hA : MemLp A (ENNReal.ofReal (2 * alpha)) mu :=
    ((memLp_const (1 : ℝ)).add (hV 0).norm).add (hV 1).norm
  have aoK : Integrable (fun z => A z ^ (2 * alpha)) mu := by
    have hp := hA.integrable_norm_rpow
      (by simp; linarith : ENNReal.ofReal (2 * alpha) ≠ 0) ENNReal.ofReal_ne_top
    have hn (z) : ‖A z‖ = A z := Real.norm_of_nonneg (by dsimp [A]; positivity)
    simpa only [ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * alpha), hn] using hp
  let bound := fun z => (D * (1 + P) ^ (2 * alpha)) * A z ^ (2 * alpha)
  have fEw : Integrable bound mu := aoK.const_mul _
  have hU (t) : Qt (U t) := hu.add (jw.continuous.const_smul t)
  have hW (t i) : AEStronglyMeasurable (W t i) mu :=
    (hV i).1.add (((a6j.clm_apply continuous_const).const_smul t).aestronglyMeasurable)
  have en3 (t) (ht : |t| < delta) :
      AEStronglyMeasurable (fun z => G (U t z)) mu ∧
        AEStronglyMeasurable (fun z => fderiv ℝ G (U t z)) mu := by
    have hmap : MapsTo (U t) (Metric.ball x R) K := fun z hz =>
      hrange t ht z (Metric.ball_subset_closedBall hz)
    exact ⟨(hGB.comp (hU t).continuousOn hmap).aestronglyMeasurable measurableSet_ball,
      (hGD.comp (hU t).continuousOn hmap).aestronglyMeasurable measurableSet_ball⟩
  have nVY (t) (ht : |t| < delta) : AEStronglyMeasurable
      (fun z => ∑ i : Fin 2, G (U t z) (W t i z) (W t i z)) mu := by
    convert!
      (cOT (cOT (en3 t ht).1 (hW t 0)) (hW t 0)).add
        (cOT (cOT (en3 t ht).1 (hW t 1)) (hW t 1)) using 1
    simp only [Fin.sum_univ_two, Pi.add_def]
  have sSy (t) (ht : |t| < delta) : AEStronglyMeasurable (F t) mu := by
    have hh := aq3.aestronglyMeasurable.mul
      ((Real.continuous_rpow_const (by linarith : 0 ≤ alpha)).comp_aestronglyMeasurable
        ((aestronglyMeasurable_const (b := (1 : ℝ))).add
          ((nVY t ht).div₀ aq3.aestronglyMeasurable)))
    convert! hh using 1
    funext z
    simpa [F, U, W, Fin.sum_univ_two, G, aWe] using
      nVX g b alpha z (U t z) (W t 0 z) (W t 1 z)
  have g9l : AEStronglyMeasurable (F' 0) mu := by
    have hzero : |(0 : ℝ)| < delta := by simpa using hdelta
    have d7 (i : Fin 2) : AEStronglyMeasurable
        (fun z => fderiv ℝ G (U 0 z) (phi z) (W 0 i z) (W 0 i z)) mu :=
      cOT (cOT (cOT (en3 0 hzero).2
        jw.continuous.aestronglyMeasurable) (hW 0 i)) (hW 0 i)
    have aqc (i : Fin 2) : AEStronglyMeasurable
        (fun z => G (U 0 z) (W 0 i z) (fderiv ℝ phi z (EuclideanSpace.single i 1))) mu :=
      cOT (cOT (en3 0 hzero).1 (hW 0 i))
        (a6j.clm_apply continuous_const).aestronglyMeasurable
    have hp := (Real.continuous_rpow_const (by linarith : 0 ≤ alpha - 1)).comp_aestronglyMeasurable
      ((aestronglyMeasurable_const (b := (1 : ℝ))).add
        ((nVY 0 hzero).div₀ aq3.aestronglyMeasurable))
    have hh := ((aestronglyMeasurable_const (b := alpha)).mul hp).mul
      ((d7 0).add (d7 1) |>.add
        ((aestronglyMeasurable_const (b := (2 : ℝ))).mul ((aqc 0).add (aqc 1))))
    convert! hh using 1
    funext z
    simp only [F', a6l, Fin.sum_univ_two, Pi.mul_apply, Pi.add_apply,
      Pi.div_apply]
    simp [G]
  have hdiff : ∀ᵐ z ∂mu, ∀ t ∈ Metric.ball (0 : ℝ) (min delta 1),
      Qm (fun s => F s z) (F' t z) t := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz t ht
    have ht' : |t| < delta := lt_of_lt_of_le
      (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht) (min_le_left _ _)
    exact sSw g b ha u phi V z t
      (hKt (hrange t ht' z (Metric.ball_subset_closedBall hz)))
  have hbound : ∀ᵐ z ∂mu, ∀ t ∈ Metric.ball (0 : ℝ) (min delta 1),
      ‖F' t z‖ ≤ bound z := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz t ht
    have ht0 : |t| < min delta 1 := by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht
    have ht' := lt_of_lt_of_le ht0 (min_le_left _ _)
    have ht1 : |t| ≤ 1 := (lt_of_lt_of_le ht0 (min_le_right _ _)).le
    have hzS := Metric.ball_subset_closedBall hz
    have hc := hcoeff (U t z) (hrange t ht' z hzS)
    have kMZ := af3 z hzS
    have hvl (i : Fin 2) : ‖W t i z‖ ≤ ‖V i z‖ + P := by
      calc
        _ ≤ ‖V i z‖ + ‖t • fderiv ℝ phi z (EuclideanSpace.single i 1)‖ := norm_add_le _ _
        _ ≤ ‖V i z‖ + P := by
          rw [norm_smul, Real.norm_eq_abs]
          simpa only [one_mul] using add_le_add_right
            (mul_le_mul ht1 (kMZ.2 i) (norm_nonneg _) zero_le_one) ‖V i z‖
    have hnorm : 1 + ‖(W t 0 z, W t 1 z)‖ ≤ (1 + P) * A z := by
      rw [Prod.norm_def, add_max]
      apply max_le
      · dsimp only [A]
        nlinarith [hvl 0, norm_nonneg (V 0 z), norm_nonneg (V 1 z)]
      · dsimp only [A]
        nlinarith [hvl 1, norm_nonneg (V 0 z), norm_nonneg (V 1 z)]
    have hh := sSx g b ha hC.le hP.le hL.le (U t) phi (W t) z
      hc.1 hc.2 kMZ.1 kMZ.2
        ((hL0 (mem_image_of_mem _ hzS)).trans (le_max_left L0 1))
    refine hh.trans ?_
    change D * (1 + ‖(W t 0 z, W t 1 z)‖) ^ (2 * alpha) ≤
      (D * (1 + P) ^ (2 * alpha)) * A z ^ (2 * alpha)
    calc
      _ ≤ D * ((1 + P) * A z) ^ (2 * alpha) := by gcongr
      _ = _ := by rw [Real.mul_rpow (by positivity) (by dsimp [A]; positivity)]; ring
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) (lt_min hdelta zero_lt_one))
    (Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℝ) hdelta)
      (fun t ht => sSy t (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht)))
    (show Integrable (F 0) mu by simpa only [F, zero_smul, add_zero, IntegrableOn, mu] using hint)
    g9l hbound fEw hdiff
  simpa only [F', F, U, W, zero_smul, add_zero, IntegrableOn, mu] using hh
end PoincareMT.q6
end
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
open abq ah8 aRH
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem cOQ (g : RiemannianMetric n M)
    {φ : aW → M} (hφ : Qj (𝓡 2) (𝓡 n) ∞ φ) (i j : Fin 2) :
    Qi ℝ ∞ (fun q => xZ g φ q i j) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  let c := extChartAt (𝓡 n) (φ p)
  let u := c ∘ φ
  let B := g.c7 c.symm
  have hc : Qs (𝓡 n) (𝓡 n) ∞ c (φ p) := contMDiffAt_extChartAt
  have hu : Qv ℝ ∞ u p :=
    contMDiffAt_iff_contDiffAt.mp (hc.comp p (hφ p))
  have hB : Qv ℝ ∞ B (u p) :=
    (g.apf (φ p)).contDiffAt
      ((isOpen_extChartAt_target (φ p)).mem_nhds (c.map_source (mem_extChartAt_source _)))
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hdu (k : Fin 2) : Qv ℝ ∞ (fun q => fderiv ℝ u q (e k)) p :=
    (hu.fderiv_right (by simp)).clm_apply contDiffAt_const
  apply (((hB.comp p hu).clm_apply (hdu i)).clm_apply (hdu j)).congr_of_eventuallyEq
  have hmem : ∀ᶠ q in 𝓝 p, φ q ∈ c.source :=
    (hφ.continuous.continuousAt).preimage_mem_nhds
      ((isOpen_extChartAt_source _).mem_nhds (mem_extChartAt_source _))
  filter_upwards [hmem] with q hq
  have hd (k : Fin 2) : fderiv ℝ u q (e k) = mfderiv (𝓡 n) (𝓡 n) c (φ q)
      (mfderiv (𝓡 2) (𝓡 n) φ q (e k)) := by
    have hh := mfderiv_comp q
      ((contMDiffAt_extChartAt' (x := φ p) (by simpa only [c, extChartAt_source] using hq)
        (n := ∞)).mdifferentiableAt (by simp))
      ((hφ q).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hh
    exact congrArg (fun L => L (e k)) hh
  dsimp only [xZ]
  rw [hd i, hd j]
  exact (c7J g (φ p) hq _ _).symm
theorem sRH (g : RiemannianMetric n M)
    (f : aZ → M) (hf : ContMDiff (𝓡 2) (𝓡 n) ∞ f)
    (ai3 : ceB g f) (p : aW) :
    let G := xZ g (f ∘ aeJ)
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    fderiv ℝ (fun q => G q 0 0 - G q 1 1) p (e 0) =
        fderiv ℝ (fun q => -2 * G q 0 1) p (e 1) ∧
      fderiv ℝ (fun q => G q 0 0 - G q 1 1) p (e 1) =
        -fderiv ℝ (fun q => -2 * G q 0 1) p (e 0) := by
  let φ := f ∘ aeJ
  let c := extChartAt (𝓡 n) (φ p)
  let u := c ∘ φ
  let B := g.c7 c.symm
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hφ : ContMDiff (𝓡 2) (𝓡 n) ∞ φ := hf.comp bds
  have hc : ContMDiffAt (𝓡 n) (𝓡 n) ∞ c (φ p) := contMDiffAt_extChartAt
  have hu : ContDiffAt ℝ ∞ u p :=
    contMDiffAt_iff_contDiffAt.mp (hc.comp p (hφ p))
  have hB : ContDiffAt ℝ ∞ B (u p) :=
    (g.apf (φ p)).contDiffAt
      ((isOpen_extChartAt_target (φ p)).mem_nhds (c.map_source (mem_extChartAt_source _)))
  have hdu (k : Fin 2) : ContDiffAt ℝ ∞ (fun q => fderiv ℝ u q (e k)) p :=
    (hu.fderiv_right (by simp)).clm_apply contDiffAt_const
  have lV (v : aW) (b d : EuclideanSpace ℝ (Fin n)) :
      fderiv ℝ (fun q => B (u q) b d) p v =
        B (u p) (aaZ B (u p) (fderiv ℝ u p v) b) d +
          B (u p) b (aaZ B (u p) (fderiv ℝ u p v) d) := by
    have hBd := hB.differentiableAt (by simp)
    have hud := hu.differentiableAt (by simp)
    have hd := ((hBd.hasFDerivAt.comp p hud.hasFDerivAt).clm_apply
      (hasFDerivAt_const b p)).clm_apply (hasFDerivAt_const d p)
    dsimp only [Function.comp_def] at hd
    rw [hd.fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      zero_apply, map_zero, zero_add]
    exact cYl g (φ p)
      (c.map_source (mem_extChartAt_source _)) _ _ _
  have bl7 := d3N
    (hu.of_le (WithTop.coe_le_coe.mpr le_top))
    (c7E g (φ p) (u p)) (e 0) (e 1)
  have hcr := q6.kMq
    (Γ := q6.dkg (aaZ B) u) (e 0) (e 1)
    ((hB.comp p hu).differentiableAt (by simp))
    ((hdu 0).differentiableAt (by simp)) ((hdu 1).differentiableAt (by simp))
    lV (fun _ _ => g.symm _ _ _) bl7
    (ai3 (φ p) p (mem_extChartAt_source _))
  have hmem : ∀ᶠ q in 𝓝 p, φ q ∈ c.source :=
    hφ.continuous.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source _).mem_nhds (mem_extChartAt_source _))
  have hpair (i j : Fin 2) :
      (fun q => B (u q) (fderiv ℝ u q (e i)) (fderiv ℝ u q (e j))) =ᶠ[𝓝 p]
        (fun q => xZ g φ q i j) := by
    filter_upwards [hmem] with q hq
    have hd (k : Fin 2) : fderiv ℝ u q (e k) = mfderiv (𝓡 n) (𝓡 n) c (φ q)
        (mfderiv (𝓡 2) (𝓡 n) φ q (e k)) := by
      have hh := mfderiv_comp q
        ((contMDiffAt_extChartAt' (x := φ p) (by simpa only [c, extChartAt_source] using hq)
          (n := ∞)).mdifferentiableAt (by simp))
        ((hφ q).mdifferentiableAt (by simp))
      rw [mfderiv_eq_fderiv] at hh
      exact congrArg (fun L => L (e k)) hh
    rw [hd i, hd j]
    exact c7J g (φ p) hq _ _
  have hA : (fun q => B (u q) (fderiv ℝ u q (e 0)) (fderiv ℝ u q (e 0)) -
      B (u q) (fderiv ℝ u q (e 1)) (fderiv ℝ u q (e 1))) =ᶠ[𝓝 p]
      (fun q => xZ g φ q 0 0 - xZ g φ q 1 1) :=
    (hpair 0 0).sub (hpair 1 1)
  have hC : (fun q => -2 * B (u q) (fderiv ℝ u q (e 0)) (fderiv ℝ u q (e 1))) =ᶠ[𝓝 p]
      (fun q => -2 * xZ g φ q 0 1) :=
    (EventuallyEq.refl _ _).mul (hpair 0 1)
  dsimp only [Function.comp_def] at hcr
  rw [hA.fderiv_eq, hC.fderiv_eq] at hcr
  exact hcr
end PoincareMT
end
section
open Set Metric Filter MeasureTheory Real
open scoped Topology Manifold ContDiff Pointwise
noncomputable section
namespace PoincareMT.q6
open Proofs.lT
private def e99 (R d : ℝ) (z : aW) : ℝ :=
  smoothTransition ((‖z‖ - (R - d)) / (2 * d))
private theorem nTS (R d : ℝ) {z : aW} (hz : z ≠ 0) :
    Qx ℝ (e99 R d) z := by
  have hn := (contDiffAt_norm ℝ hz).differentiableAt one_ne_zero
  apply ((smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).comp z
  simpa only [div_eq_mul_inv] using (hn.sub_const (R - d)).mul_const ((2 * d)⁻¹)
private theorem sLk :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ R d : ℝ, 0 < d → ∀ z : aW, z ≠ 0 →
      R - d < ‖z‖ → ‖z‖ < R + d → ‖fderiv ℝ (e99 R d) z‖ ≤ H / (2 * d) := by
  obtain ⟨H, hH⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((smoothTransition.contDiff (n := ⊤)).continuous_deriv (by simp)).continuousOn
  refine ⟨max H 0, le_max_right _ _, ?_⟩
  intro R d hd z hz hlo hhi
  let x := (‖z‖ - (R - d)) / (2 * d)
  have hx : x ∈ Icc (0 : ℝ) 1 :=
    ⟨(div_nonneg (by linarith only [hlo]) (by positivity)),
      (div_le_one (by positivity)).mpr (by linarith only [hhi])⟩
  have hs : |deriv smoothTransition x| ≤ max H 0 := (hH x hx).trans (le_max_left _ _)
  have hn := (contDiffAt_norm ℝ hz).differentiableAt one_ne_zero
  have hlin : HasFDerivAt (fun w : aW => (‖w‖ - (R - d)) / (2 * d))
      ((2 * d)⁻¹ • fderiv ℝ (fun w : aW => ‖w‖) z) z := by
    simpa only [div_eq_mul_inv, mul_comm] using
      (hn.hasFDerivAt.sub_const (R - d)).const_mul ((2 * d)⁻¹)
  have hsmooth := ((smoothTransition.contDiff (n := ⊤)).differentiable (by simp) x).hasDerivAt
  have hder := (hsmooth.comp_hasFDerivAt z hlin).fderiv
  change fderiv ℝ (e99 R d) z = _ at hder
  rw [hder, norm_smul, norm_smul, Real.norm_eq_abs, norm_fderiv_norm hn,
    mul_one, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
  simpa only [div_eq_mul_inv] using
    mul_le_mul_of_nonneg_right hs (inv_nonneg.mpr (by positivity : 0 ≤ 2 * d))
private theorem sLl (R d : ℝ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    fderiv ℝ (e99 R d) (r • lO t) (aoc t) = 0 := by
  have hnorm (s : ℝ) : ‖r • lO s‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, amC, mul_one]
  have hz : r • lO t ≠ 0 := norm_pos_iff.mp (by rwa [hnorm])
  have hδ := (b4w t).const_smul r
  have hder := ((nTS R d hz).hasFDerivAt.comp_hasDerivAt t hδ).deriv
  have heq : (fun s => e99 R d (r • lO s)) =
      fun _ : ℝ => smoothTransition ((r - (R - d)) / (2 * d)) := by
    funext s
    simp only [e99, hnorm]
  change deriv (fun s => e99 R d (r • lO s)) t = _ at hder
  rw [heq, deriv_const] at hder
  rw [map_smul, smul_eq_mul] at hder
  exact (mul_eq_zero.mp hder.symm).resolve_left hr.ne'
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
open scoped Bundle in
private theorem sLm (g : RiemannianMetric n M)
    (F : aW → M) (z : aW) (t : ℝ) :
    abV g F z ≤
      g.cV (F z) (mfderiv (𝓡 2) (𝓡 n) F z (lO t)) *
      g.cV (F z) (mfderiv (𝓡 2) (𝓡 n) F z (aoc t)) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let D := mfderiv (𝓡 2) (𝓡 n) F z
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let u := D (e 0)
  let v := D (e 1)
  have aeW : abV g F z = bOf u v := by
    unfold abV xZ bOf
    dsimp only
    erw [Matrix.det_fin_two]
    change sqrt (max 0 (inner ℝ u u * inner ℝ v v - inner ℝ u v * inner ℝ v u)) = _
    rw [real_inner_comm v u, pow_two]
  have hrep (w : aW) : D w = w 0 • u + w 1 • v := by
    have hw : w = w 0 • e 0 + w 1 • e 1 := by
      simpa only [e, Fin.sum_univ_two, EuclideanSpace.basisFun_repr] using (e.sum_repr w).symm
    calc
      D w = D (w 0 • e 0 + w 1 • e 1) := congrArg D hw
      _ = _ := by rw [map_add, map_smul, map_smul]
  have hframe : bOf (D (lO t)) (D (aoc t)) =
      abV g F z := by
    rw [hrep, hrep]
    change bOf (cos t • u + sin t • v) (-sin t • u + cos t • v) = _
    rw [gl6]
    have hdet : cos t * cos t - sin t * -sin t = 1 := by
      nlinarith only [cos_sq_add_sin_sq t]
    rw [hdet, abs_one, one_mul, ← aeW]
  exact hframe ▸ g8l (D (lO t)) (D (aoc t))
open scoped Bundle in
theorem sLn (g : RiemannianMetric n M) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (C : ℝ × (M × M) → M) (U : Set (M × M)),
      (∀ x ∈ Icc (0 : ℝ) 1 ×ˢ U,
        Qy (𝓘(ℝ, ℝ).prod ((𝓡 n).prod (𝓡 n))) (𝓡 n) C x) →
      ∀ A B L : ℝ, 0 ≤ A → 0 ≤ B → 0 ≤ L →
      (∀ x ∈ Icc (0 : ℝ) 1 ×ˢ U, g.cV (C x)
        (mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 n).prod (𝓡 n))) (𝓡 n) C x (1, 0, 0)) ≤ A) →
      (∀ x ∈ Icc (0 : ℝ) 1 ×ˢ U,
        ∀ v : Qc (𝓡 n) x.2.1, ∀ w : Qc (𝓡 n) x.2.2,
          g.cV (C x)
            (mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 n).prod (𝓡 n))) (𝓡 n) C x (0, v, w)) ≤
              B * (g.cV x.2.1 v + g.cV x.2.2 w)) →
      ∀ (f a : aW → M), Qj (𝓡 2) (𝓡 n) 1 f →
        Qj (𝓡 2) (𝓡 n) 1 a → ∀ R d : ℝ, 0 < d →
      ∀ z : aW, z ≠ 0 → R - d < ‖z‖ → ‖z‖ < R + d → (f z, a z) ∈ U →
      (∀ w : aW,
        g.cV (f z) (mfderiv (𝓡 2) (𝓡 n) f z w) +
          g.cV (a z) (mfderiv (𝓡 2) (𝓡 n) a z w) ≤ L * ‖w‖) →
      abV g (bVP C f a R d) z ≤
        (H / (2 * d) * A + B * L) * (B * L) := by
  obtain ⟨H, hH, aDT⟩ := sLk
  refine ⟨H, hH, ?_⟩
  intro C U hC A B L hA hB hL htime oD f a hf ha R d hd z hz hlo hhi aqI hmaps
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let θ := e99 R d
  let x := (θ z, f z, a z)
  let D := mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 n).prod (𝓡 n))) (𝓡 n) C x
  let F := fun y : aW => C (θ y, f y, a y)
  have hx : x ∈ Icc (0 : ℝ) 1 ×ˢ U :=
    ⟨⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩, aqI⟩
  have hθ : Qx ℝ θ z := nTS R d hz
  have hfm := (hf z).mdifferentiableAt one_ne_zero
  have ham := (ha z).mdifferentiableAt one_ne_zero
  have hin := hθ.mdifferentiableAt.prodMk (hfm.prodMk ham)
  have hder (w : aW) : mfderiv (𝓡 2) (𝓡 n) F z w =
      D (fderiv ℝ θ z w, mfderiv (𝓡 2) (𝓡 n) f z w, mfderiv (𝓡 2) (𝓡 n) a z w) := by
    have h := mfderiv_comp_apply z (hC x hx) hin w
    erw [mfderiv_prodMk hθ.mdifferentiableAt (hfm.prodMk ham),
      mfderiv_prodMk hfm ham, mfderiv_eq_fderiv] at h
    exact h
  have heq : bVP C f a R d =ᶠ[𝓝 z] F := by
    have iJ : ∀ᶠ y in 𝓝 z, R - d < ‖y‖ ∧ ‖y‖ < R + d :=
      ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨hlo, hhi⟩
    filter_upwards [iJ] with y hy
    simp only [bVP, if_neg (not_le.mpr hy.2), if_neg (not_le.mpr hy.1)]
    rfl
  rw [cOx g heq]
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hunit : ‖‖z‖⁻¹ • z‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
  obtain ⟨t, _, ht⟩ := cOw ⟨‖z‖⁻¹ • z, hunit⟩
  have aA8 : z = ‖z‖ • lO t := by rw [ht, smul_inv_smul₀ hr.ne']
  have aB7 : ‖aoc t‖ = 1 := by
    simp [aoc, EuclideanSpace.norm_eq, Fin.sum_univ_two, sin_sq_add_cos_sq]
  have hθu : |fderiv ℝ θ z (lO t)| ≤ H / (2 * d) := by
    have h := (fderiv ℝ θ z).le_opNorm (lO t)
    rw [amC, mul_one] at h
    exact h.trans (aDT R d hd z hz hlo hhi)
  have hθv : fderiv ℝ θ z (aoc t) = 0 := by
    conv_lhs => rw [aA8]
    exact sLl R d hr t
  have hrad : g.cV (F z)
      (mfderiv (𝓡 2) (𝓡 n) F z (lO t)) ≤ H / (2 * d) * A + B * L := by
    rw [hder]
    change ‖D (fderiv ℝ θ z (lO t),
      mfderiv (𝓡 2) (𝓡 n) f z (lO t),
      mfderiv (𝓡 2) (𝓡 n) a z (lO t))‖ ≤ _
    have hsplit : (fderiv ℝ θ z (lO t),
        mfderiv (𝓡 2) (𝓡 n) f z (lO t),
        mfderiv (𝓡 2) (𝓡 n) a z (lO t)) =
      fderiv ℝ θ z (lO t) • ((1, 0, 0) :
        Qc (𝓘(ℝ, ℝ).prod ((𝓡 n).prod (𝓡 n))) x) +
      (0, mfderiv (𝓡 2) (𝓡 n) f z (lO t),
        mfderiv (𝓡 2) (𝓡 n) a z (lO t)) := by simp
    rw [hsplit, map_add, map_smul]
    apply (norm_add_le _ _).trans
    apply add_le_add
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hθu (htime x hx) (norm_nonneg _)
        (div_nonneg hH (by positivity))
    · have hmap := hmaps (lO t)
      rw [amC, mul_one] at hmap
      exact (oD x hx _ _).trans (mul_le_mul_of_nonneg_left hmap hB)
  have hang : g.cV (F z)
      (mfderiv (𝓡 2) (𝓡 n) F z (aoc t)) ≤ B * L := by
    rw [hder, hθv]
    have hmap := hmaps (aoc t)
    rw [aB7, mul_one] at hmap
    exact (oD x hx _ _).trans (mul_le_mul_of_nonneg_left hmap hB)
  exact (sLm g F z t).trans
    (mul_le_mul hrad hang (by
      change 0 ≤ ‖mfderiv (𝓡 2) (𝓡 n) F z (aoc t)‖
      exact norm_nonneg _) (by positivity))
private theorem sLp {R d : ℝ} (hd : 0 < d) (hRd : d < R) :
    volume.real (ball (0 : aW) (R + d) \ closedBall 0 (R - d)) = 4 * π * R * d := by
  have hsub : closedBall (0 : aW) (R - d) ⊆ ball 0 (R + d) :=
    closedBall_subset_ball (by linarith only [hd])
  rw [measureReal_sdiff hsub measurableSet_closedBall (measure_ball_lt_top.ne),
    Measure.real, Measure.real, EuclideanSpace.volume_ball_fin_two,
    EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by linarith only [hd, hRd] : 0 ≤ R + d),
    ENNReal.toReal_ofReal (by linarith only [hRd] : 0 ≤ R - d),
    ENNReal.toReal_ofReal pi_pos.le]
  ring
theorem sLq (g : RiemannianMetric n M)
    {F : aW → M} (hF : Qj (𝓡 2) (𝓡 n) 1 F)
    {R d H A B L : ℝ} (hd : 0 < d) (hRd : d < R)
    (hbound : ∀ z ∈ ball (0 : aW) (R + d) \ closedBall 0 (R - d),
      abV g F z ≤ (H / (2 * d) * A + B * L) * (B * L)) :
    IntegrableOn (abV g F)
      (ball (0 : aW) (R + d) \ closedBall 0 (R - d)) ∧
    (∫ z in ball (0 : aW) (R + d) \ closedBall 0 (R - d), abV g F z) ≤
      4 * π * R * (H * A / 2 * (B * L) + d * (B * L) ^ 2) := by
  let S := ball (0 : aW) (R + d) \ closedBall 0 (R - d)
  have hS : MeasurableSet S := measurableSet_ball.diff measurableSet_closedBall
  have hi : IntegrableOn (abV g F) S :=
    ((fDR g hF).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : aW) (R + d))).mono_set
        (fun _ hz => ball_subset_closedBall hz.1)
  have hfin : volume S ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono sdiff_subset) measure_ball_lt_top).ne
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ _ in S, (H / (2 * d) * A + B * L) * (B * L) :=
      setIntegral_mono_on hi (integrableOn_const hfin) hS hbound
    _ = _ := by
      rw [setIntegral_const, smul_eq_mul, sLp hd hRd]
      field_simp
theorem nTT (g : RiemannianMetric n M)
    {f : aZ → M} (hf : Qj (𝓡 2) (𝓡 n) 1 f)
    (c : aZ) {s : ℝ} (hs : 0 < s) :
    Integrable (abV g (fun z => f ((chartAt aW c).symm (s • z)))) ∧
      (∫ z : aW, abV g (fun z => f ((chartAt aW c).symm (s • z))) z) =
        aGY g f := by
  obtain ⟨hi, aeW⟩ := sLi g hf c
  have hset : s • (univ : Set aW) = univ := by
    ext z
    constructor
    · exact fun _ => mem_univ z
    · intro _
      exact ⟨s⁻¹ • z, mem_univ _, smul_inv_smul₀ hs.ne' z⟩
  have h := nRX g
    (f ∘ (chartAt aW c).symm) hs.ne' univ (by simpa only [hset, integrableOn_univ] using hi)
  have ha := nRW g (f ∘ (chartAt aW c).symm) hs univ
  rw [hset, setIntegral_univ, setIntegral_univ] at ha
  exact ⟨by simpa only [integrableOn_univ, Function.comp_apply] using h, ha.trans aeW⟩
theorem sLr (g : RiemannianMetric n M)
    (C : ℝ × (M × M) → M) (f a : aW → M) {R d E : ℝ}
    (hd : 0 < d)
    (hf : Integrable (abV g f))
    (ha : IntegrableOn (abV g a) (ball (0 : aW) R))
    (hB : Integrable (abV g (bVP C f a R d)))
    (ad6 : (∫ z in ball (0 : aW) (R + d) \ closedBall 0 (R - d),
      abV g (bVP C f a R d) z) ≤ E) :
    (∫ z, abV g (bVP C f a R d) z) ≤
      (∫ z, abV g f z) - (∫ z in ball (0 : aW) R, abV g f z) +
        (∫ z in ball (0 : aW) R, abV g a z) + E := by
  let B := bVP C f a R d
  have hi : (∫ z in closedBall (0 : aW) (R - d), abV g B z) =
      ∫ z in closedBall (0 : aW) (R - d), abV g a z := by
    rw [setIntegral_congr_set (cYd volume (0 : aW) (R - d)).symm,
      setIntegral_congr_set (cYd volume (0 : aW) (R - d)).symm]
    apply setIntegral_congr_fun measurableSet_ball
    intro z hz
    apply cOx
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact jhz C f a hd (mem_ball_zero_iff.mp hw).le
  have ho : (∫ z in (closedBall (0 : aW) (R + d))ᶜ, abV g B z) =
      ∫ z in (closedBall (0 : aW) (R + d))ᶜ, abV g f z := by
    apply setIntegral_congr_fun measurableSet_closedBall.compl
    intro z hz
    apply cOx
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with w hw
    exact gmO C f a (le_of_lt (not_le.mp (by
      simpa only [mem_compl_iff, mem_closedBall_zero_iff] using hw)))
  have hm : (∫ z in closedBall (0 : aW) (R + d) \ closedBall 0 (R - d),
      abV g B z) ≤ E := by
    have aKF : closedBall (0 : aW) (R + d) \ closedBall 0 (R - d) =ᵐ[volume]
        ball 0 (R + d) \ closedBall 0 (R - d) :=
      ((cYd volume (0 : aW) (R + d)).symm).diff EventuallyEq.rfl
    rw [setIntegral_congr_set aKF]
    exact ad6
  have hia : (∫ z in closedBall (0 : aW) (R - d), abV g a z) ≤
      ∫ z in ball (0 : aW) R, abV g a z :=
    setIntegral_mono_set ha (Eventually.of_forall (ckn g a))
      (Eventually.of_forall fun _ hz => closedBall_subset_ball (by linarith only [hd]) hz)
  have hof : (∫ z in (closedBall (0 : aW) (R + d))ᶜ, abV g f z) ≤
      ∫ z in (ball (0 : aW) R)ᶜ, abV g f z :=
    setIntegral_mono_set hf.integrableOn (Eventually.of_forall (ckn g f))
      (Eventually.of_forall fun _ hz => fun hb => hz
        (ball_subset_closedBall ((ball_subset_ball (by linarith only [hd])) hb)))
  have hsplit := setIntegral_sdiff
    (s := closedBall (0 : aW) (R + d)) (t := closedBall (0 : aW) (R - d))
    measurableSet_closedBall hB.integrableOn
    (closedBall_subset_closedBall (show R - d ≤ R + d by linarith only [hd]))
  have ajC := integral_add_compl (μ := volume)
    (measurableSet_closedBall (x := (0 : aW)) (ε := R + d)) hB
  have aeXB := integral_add_compl (μ := volume)
    (measurableSet_ball (x := (0 : aW)) (ε := R)) hf
  change (∫ z in closedBall (0 : aW) (R + d) \ closedBall 0 (R - d),
    abV g B z) = _ at hsplit
  change (∫ z in closedBall (0 : aW) (R + d), abV g B z) +
    (∫ z in (closedBall (0 : aW) (R + d))ᶜ, abV g B z) = _ at ajC
  rw [hi] at hsplit
  rw [ho] at ajC
  linarith
end PoincareMT.q6
end
end
section
open Set Metric Filter Real
open scoped Topology Manifold ContDiff
noncomputable section
namespace PoincareMT.q6
private def dkd (R d : ℝ) (z : aW) : ℝ :=
  smoothTransition ((‖z‖ - (R - d)) / (2 * d))
private theorem nTX (R d : ℝ) : Qt (dkd R d) :=
  (smoothTransition.contDiff (n := 0)).continuous.comp
    ((continuous_norm.sub continuous_const).div_const _)
private theorem nTY (R d : ℝ) (z : aW) :
    dkd R d z ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
private theorem nTZ {R d : ℝ} (hd : 0 < d)
    {z : aW} (hz : R + d ≤ ‖z‖) : dkd R d z = 1 :=
  smoothTransition.one_of_one_le ((le_div_iff₀ (by positivity : 0 < 2 * d)).mpr
    (by linarith only [hz]))
private theorem nT0 {R d : ℝ} (hd : 0 < d)
    {z : aW} (hz : ‖z‖ ≤ R - d) : dkd R d z = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hz) (by positivity))
variable {M : Type*} [Qb M]
private def eIp (C : ℝ × (M × M) → M) (f v : aW → M)
    (R d : ℝ) (x : unitInterval × aW) : M :=
  if R + d ≤ ‖x.2‖ then f x.2
    else C (1 - x.1.val * (1 - dkd R d x.2), f x.2, v x.2)
private theorem sLH (t : unitInterval) (R d : ℝ) (z : aW) :
    1 - t.val * (1 - dkd R d z) ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨ht0, ht1⟩ := t.property
  obtain ⟨hp0, hp1⟩ := nTY R d z
  constructor
  · nlinarith [mul_nonneg ht0 hp0]
  · nlinarith [mul_nonneg ht0 (sub_nonneg.mpr hp1)]
private theorem sLI
    (C : ℝ × (M × M) → M) {U : Set (M × M)}
    (h1 : ∀ v ∈ U, C (1, v) = v.1)
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v ∈ U, Qr C (t, v))
    {f v : aW → M} (hf : Qt f) (hv : Qt v)
    {R d : ℝ} (hd : 0 < d)
    (aqI : ∀ z : aW, ‖z‖ < R + 2 * d → (f z, v z) ∈ U) :
    Qt (eIp C f v R d) := by
  have htime : Qt (fun x : unitInterval × aW =>
      1 - x.1.val * (1 - dkd R d x.2)) :=
    continuous_const.sub ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_const.sub ((nTX R d).comp continuous_snd)))
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hout : R + d < ‖x.2‖
  · apply (hf.comp continuous_snd).continuousAt.congr
    filter_upwards [(isOpen_lt continuous_const continuous_snd.norm).mem_nhds hout] with y hy
    exact (if_pos hy.le).symm
  have hx : ‖x.2‖ < R + 2 * d := by linarith only [le_of_not_gt hout, hd]
  have hin : Qr (fun y : unitInterval × aW =>
      (1 - y.1.val * (1 - dkd R d y.2), f y.2, v y.2)) x :=
    htime.continuousAt.prodMk
      ((hf.comp continuous_snd).continuousAt.prodMk (hv.comp continuous_snd).continuousAt)
  have hc : Qr (fun y : unitInterval × aW =>
      C (1 - y.1.val * (1 - dkd R d y.2), f y.2, v y.2)) x :=
    (hC _ (sLH x.1 R d x.2) _ (aqI x.2 hx)).comp
      (f := fun y : unitInterval × aW =>
        (1 - y.1.val * (1 - dkd R d y.2), f y.2, v y.2)) hin
  apply hc.congr
  filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hx] with y hy
  dsimp only [eIp]
  split_ifs with ho
  · rw [nTZ hd ho, sub_self, mul_zero, sub_zero, h1 _ (aqI y.2 hy)]
  · rfl
omit [Qb M] in
private theorem sLJ
    (C : ℝ × (M × M) → M) {U : Set (M × M)}
    (h1 : ∀ v ∈ U, C (1, v) = v.1)
    (f v : aW → M) {R d : ℝ} (hd : 0 < d)
    (aqI : ∀ z : aW, ‖z‖ < R + 2 * d → (f z, v z) ∈ U)
    (z : aW) : eIp C f v R d (0, z) = f z := by
  dsimp only [eIp]
  split_ifs with ho
  · rfl
  · simp only [Set.Icc.coe_zero, zero_mul, sub_zero]
    exact h1 _ (aqI z (by linarith only [lt_of_not_ge ho, hd]))
omit [Qb M] in
private theorem sLK
    (C : ℝ × (M × M) → M) (h0 : ∀ p q, C (0, p, q) = q)
    (f v : aW → M) {R d : ℝ} (hd : 0 < d) (z : aW) :
    eIp C f v R d (1, z) = bVP C f v R d z := by
  dsimp only [eIp, bVP]
  split_ifs with ho hi
  · rfl
  · simp only [Set.Icc.coe_one, one_mul, sub_sub_cancel]
    rw [nT0 hd hi, h0]
  · simp only [Set.Icc.coe_one, one_mul, sub_sub_cancel]
    rfl
theorem sLL
    {X : Type*} [Qb X]
    (C : ℝ × (M × M) → M) {U : Set (M × M)}
    (h0 : ∀ p q, C (0, p, q) = q) (h1 : ∀ v ∈ U, C (1, v) = v.1)
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v ∈ U, Qr C (t, v))
    {f a : X × aW → M} (hf : Qt f) (ha : Qt a)
    {R d : ℝ} (hd : 0 < d)
    (aqI : ∀ x : X × aW, R - 2 * d < ‖x.2‖ →
      ‖x.2‖ < R + 2 * d → (f x, a x) ∈ U) :
    Qt (fun x : X × aW =>
      bVP C (fun z => f (x.1, z)) (fun z => a (x.1, z)) R d x.2) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hout : R + d < ‖x.2‖
  · apply hf.continuousAt.congr
    filter_upwards [(isOpen_lt continuous_const continuous_snd.norm).mem_nhds hout] with y hy
    exact (gmO C (fun z => f (y.1, z))
      (fun z => a (y.1, z)) hy.le).symm
  by_cases hin : ‖x.2‖ < R - d
  · apply ha.continuousAt.congr
    filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hin] with y hy
    exact (jhz C (fun z => f (y.1, z))
      (fun z => a (y.1, z)) hd hy.le).symm
  have hlo : R - d ≤ ‖x.2‖ := le_of_not_gt hin
  have hhi : ‖x.2‖ ≤ R + d := le_of_not_gt hout
  have hx := aqI x (by linarith only [hlo, hd]) (by linarith only [hhi, hd])
  have anc : Qr
      (fun y : X × aW => (dkd R d y.2, f y, a y)) x :=
    ((nTX R d).comp continuous_snd).continuousAt.prodMk
      (hf.continuousAt.prodMk ha.continuousAt)
  have hcont : Qr
    (fun y : X × aW => C (dkd R d y.2, f y, a y)) x :=
    (hC _ (nTY R d x.2) _ hx).comp
      (f := fun y : X × aW => (dkd R d y.2, f y, a y)) anc
  apply hcont.congr
  have hlo' : R - 2 * d < ‖x.2‖ := by linarith only [hlo, hd]
  have bZX : ‖x.2‖ < R + 2 * d := by linarith only [hhi, hd]
  have iJ : ∀ᶠ y in 𝓝 x, R - 2 * d < ‖y.2‖ ∧ ‖y.2‖ < R + 2 * d :=
    ((isOpen_lt continuous_const continuous_snd.norm).inter
      (isOpen_lt continuous_snd.norm continuous_const)).mem_nhds ⟨hlo', bZX⟩
  filter_upwards [iJ] with y hy
  have hpair := aqI y hy.1 hy.2
  change C (dkd R d y.2, f y, a y) = _
  by_cases ho : R + d ≤ ‖y.2‖
  · rw [gmO C _ _ ho, nTZ hd ho, h1 _ hpair]
  by_cases hi : ‖y.2‖ ≤ R - d
  · rw [jhz C _ _ hd hi, nT0 hd hi, h0]
  · simp only [bVP, if_neg ho, if_neg hi]
    rfl
set_option maxHeartbeats 400000 in
theorem sLD
    (C : ℝ × (M × M) → M) {U : Set (M × M)}
    (h0 : ∀ p q, C (0, p, q) = q) (h1 : ∀ v ∈ U, C (1, v) = v.1)
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v ∈ U, Qr C (t, v))
    (f v a : C(aW, M)) (H : v.Homotopy a) {R d : ℝ} (hd : 0 < d)
    (fO : ∀ z : aW, ‖z‖ < R + 2 * d → (f z, v z) ∈ U)
    (acg : ∀ x : unitInterval × aW, R - 2 * d < ‖x.2‖ →
      ‖x.2‖ < R + 2 * d → (f x.2, H x) ∈ U) :
    ∃ (B : C(aW, M)) (G : f.Homotopy B),
      (∀ z, B z = bVP C f a R d z) ∧
      ∀ t : unitInterval, ∀ z : aW, R + d ≤ ‖z‖ → G (t, z) = f z := by
  have hc₀ := sLI C h1 hC f.continuous v.continuous hd fO
  let B₀ : C(aW, M) := ⟨fun z => eIp C f v R d (1, z),
    hc₀.comp (continuous_const.prodMk continuous_id)⟩
  let G₀ : f.Homotopy B₀ := {
    toFun := eIp C f v R d
    continuous_toFun := hc₀
    map_zero_left := sLJ C h1 f v hd fO
    map_one_left := fun _ => rfl
  }
  have hc₁ : Qt (fun x : unitInterval × aW =>
      bVP C f (fun z => H (x.1, z)) R d x.2) :=
    sLL C h0 h1 hC
      (f.continuous.comp continuous_snd) H.continuous hd acg
  let B : C(aW, M) := ⟨fun z =>
    bVP C f (fun y => H (1, y)) R d z,
    hc₁.comp (f := fun z : aW => ((1 : unitInterval), z))
      (continuous_const.prodMk continuous_id)⟩
  let G₁ : B₀.Homotopy B := {
    toFun := fun x => bVP C f (fun z => H (x.1, z)) R d x.2
    continuous_toFun := hc₁
    map_zero_left := fun z => by
      change bVP C f (fun y => H (0, y)) R d z = eIp C f v R d (1, z)
      simp only [H.apply_zero]
      exact (sLK C h0 f v hd z).symm
    map_one_left := fun _ => rfl
  }
  refine ⟨B, G₀.trans G₁, ?_, ?_⟩
  · intro z
    change bVP C f (fun y => H (1, y)) R d z = _
    simp only [H.apply_one]
  · intro t z hz
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact if_pos hz
    · dsimp only [G₁, DFunLike.coe, ContinuousMap.Homotopy.instFunLike]
      exact gmO C f _ hz
theorem sLM
    {X : Type*} [Qb X]
    {f : aZ → M} (hf : Qt f) (c : aZ)
    {F : X × aW → M} (hF : Qt F) {R : ℝ}
    (hout : ∀ x : X, ∀ z : aW, R < ‖z‖ → F (x, z) = f ((chartAt aW c).symm z)) :
    Qt (fun x : X × aZ => dMQ f c (fun z => F (x.1, z)) x.2) := by
  classical
  let e := chartAt aW c
  let K := e.symm '' closedBall (0 : aW) R
  have hK : Ql K := (isCompact_closedBall (0 : aW) R).image
    (aTh c).continuous
  have bn8 : K ⊆ e.source := by
    rintro _ ⟨z, _, rfl⟩
    apply e.map_target
    rw [d3D]
    trivial
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x.2 ∈ e.source
  · have he : Qr e x.2 := e.continuousOn.continuousAt (e.open_source.mem_nhds hx)
    apply (hF.continuousAt.comp (continuous_fst.continuousAt.prodMk
      (he.comp continuous_snd.continuousAt))).congr
    filter_upwards [(e.open_source.preimage continuous_snd).mem_nhds hx] with y hy
    exact (if_pos hy).symm
  · have hxK : x.2 ∉ K := fun h => hx (bn8 h)
    apply (hf.comp continuous_snd).continuousAt.congr
    filter_upwards [(hK.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds hxK] with y hy
    exact (nT1 f c (hout y.1) hy).symm
theorem sLF
    (f : C(aZ, M)) (c : aZ)
    (F : C(unitInterval × aW, M)) {R : ℝ}
    (hout : ∀ t : unitInterval, ∀ z : aW, R < ‖z‖ →
      F (t, z) = f ((chartAt aW c).symm z))
    (hzero : ∀ z : aW, F (0, z) = f ((chartAt aW c).symm z)) :
    ∃ h : C(aZ, M), h.Homotopic f ∧
      ∀ p, h p = dMQ f c (fun z => F (1, z)) p := by
  classical
  have hc := sLM f.continuous c F.continuous hout
  let h : C(aZ, M) := ⟨fun p => dMQ f c (fun z => F (1, z)) p,
    hc.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨h, ?_, fun _ => rfl⟩
  apply ContinuousMap.Homotopic.symm
  refine ⟨{
    toFun := fun x => dMQ f c (fun z => F (x.1, z)) x.2
    continuous_toFun := hc
    map_zero_left := ?_
    map_one_left := fun _ => rfl
  }⟩
  intro p
  dsimp only [dMQ]
  split_ifs with hp
  · rw [hzero, (chartAt aW c).left_inv hp]
  · rfl
end PoincareMT.q6
end
end
section
open Set MeasureTheory Filter
open scoped Manifold ContDiff InnerProductSpace
noncomputable section
namespace PoincareMT.q6
open aO.Dirichlet
open Poincare.Analysis.Sobolev
open Poincare.Analysis.Sobolev.Weak
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "gEucl" => RiemannianMetric.aFI 2
private theorem kLB {X : Type*} [Qp X] {μ : Measure X}
    (v : Lp ℝ 2 μ) : (∫ x, v x ^ 2 ∂μ) = ‖v‖ ^ 2 := by
  simpa only [Lp.norm_def] using (cYk (Lp.memLp v)).symm
theorem sKk :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Lp ℝ 2 (gEucl).e6),
      ∃ (u : Plane → ℝ) (p : Fin 2 → Plane → ℝ)
        (H : Fin 2 → Fin 2 → Plane → ℝ),
        MemLp u 2 volume ∧
        (∀ i, MemLp (p i) 2 (volume.restrict (Metric.ball 0 2))) ∧
        (∀ i, aaK i (p i) u (Metric.ball 0 2)) ∧
        (∀ φ : Plane → ℝ, Qi ℝ ∞ φ → Qn φ →
          tsupport φ ⊆ Metric.ball 0 1 →
          (∫ x in Metric.ball 0 1, ∑ i : Fin 2,
            p i x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
              ∫ x in Metric.ball 0 1, F x * φ x) ∧
        (∀ i k, MemLp (H i k) 2 (volume.restrict (Metric.ball 0 (1 / 2)))) ∧
        (∀ i k, aaK k (H i k) (p i) (Metric.ball 0 (1 / 2))) ∧
        (∫ x in Metric.ball 0 (1 / 2), ∑ k : Fin 2, ∑ i : Fin 2, H i k x ^ 2) ≤
          C * ‖F‖ ^ 2 := by
  let O : Set Plane := Metric.ball 0 2
  let V : Set Plane := Metric.ball 0 1
  let W : Set Plane := Metric.ball 0 (1 / 2)
  let K : Set Plane := Metric.closedBall 0 2
  have hK : Ql K := isCompact_closedBall _ _
  have hOK : O ⊆ K := Metric.ball_subset_closedBall
  have hVO : V ⊆ O := Metric.ball_subset_ball (by norm_num)
  have hVK : V ⊆ K := hVO.trans hOK
  have hVc : Ql (closure V) := by
    simpa only [V, closure_ball (0 : Plane) (by norm_num : (1 : ℝ) ≠ 0)] using
      isCompact_closedBall                       (0 : Plane) (1 : ℝ)
  have hWc : Ql (closure W) := by
    simpa only [W, closure_ball (0 : Plane) (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
      isCompact_closedBall                       (0 : Plane) (1 / 2 : ℝ)
  have sLW : closure V ⊆ O :=
    Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by norm_num))
  have hWV : closure W ⊆ V :=
    Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by norm_num))
  obtain ⟨C, hC, hH⟩ := sLX gmJ
    Metric.isOpen_ball Metric.isOpen_ball hVc sLW (subset_univ _)
    Metric.isOpen_ball hWc hWV
  refine ⟨57 * C, mul_nonneg (by norm_num) hC, ?_⟩
  intro F
  let D := (gEucl).a6k
  obtain ⟨w, hw, hwL, hwE⟩ := sLV D (by norm_num : (0 : ℝ) < 1) F
  change aeI D V at w
  let u : Plane → ℝ := toL2 D V w
  let T (i : Fin 2) := bl6 (D := D) (Ω := V)
    (OpenPartialHomeomorph.refl Plane) contMDiffOn_id contMDiffOn_id hK (subset_univ _)
    (EuclideanSpace.single i 1)
  let p : Fin 2 → Plane → ℝ := fun i => T i w
  have hu : MemLp u 2 volume := by
    simpa only [RiemannianMetric.d3F] using Lp.memLp (toL2 D V w)
  have hpK (i : Fin 2) : MemLp (p i) 2 (volume.restrict K) := Lp.memLp (T i w)
  have hpO (i : Fin 2) : MemLp (p i) 2 (volume.restrict O) :=
    (hpK i).mono_measure (Measure.restrict_mono hOK le_rfl)
  have hpV (i : Fin 2) : MemLp (p i) 2 (volume.restrict V) :=
    (hpK i).mono_measure (Measure.restrict_mono hVK le_rfl)
  have nT5 (i : Fin 2) : aaK i (p i) u O :=
    sKE D hK Metric.isOpen_ball hOK w i
  have hF : MemLp (F : Plane → ℝ) 2 volume := by
    simpa only [RiemannianMetric.d3F] using Lp.memLp F
  have heq (φ : Plane → ℝ) (hφ : Qi ℝ ∞ φ) (hφc : Qn φ)
      (hφV : tsupport φ ⊆ V) :
      (∫ x in V, ∑ i : Fin 2, p i x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
        ∫ x in V, F x * φ x :=
    sKD D hK hVK (Subset.rfl) w F hw hφ hφc hφV
  obtain ⟨H, hHm, hHw, hHb⟩ := hH (hu.restrict O) (hF.restrict V) hpO nT5 (by
    intro φ hφ hφc hφV
    simpa [gmJ, Matrix.one_apply] using heq φ hφ hφc hφV)
  have hwN : ‖w‖ ^ 2 ≤ 20 * ‖F‖ ^ 2 := by
    have h := kLC (nT2 D (by norm_num)) w
    norm_num at h hwE
    nlinarith
  have hpN (i : Fin 2) : ‖T i w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    have h := atf.nT6
      (show (0 : ℝ) < 1 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num) D (by
        intro x _ v
        change 1 * ‖v‖ ^ 2 ≤ (gEucl).inner x v v ∧
          (gEucl).inner x v v ≤ 1 * ‖v‖ ^ 2
        simp) (Subset.rfl : V ⊆ Metric.ball 0 1) hK (EuclideanSpace.single i 1) w
    simpa [T] using h
  have hpI (i : Fin 2) : (∫ x in V, p i x ^ 2) ≤ 20 * ‖F‖ ^ 2 := by
    calc
      _ ≤ ∫ x in K, p i x ^ 2 := integral_mono_measure
        (Measure.restrict_mono hVK le_rfl) (Eventually.of_forall fun x => sq_nonneg _)
        (hpK i).integrable_sq
      _ = ‖T i w‖ ^ 2 := kLB (T i w)
      _ ≤ ‖w‖ ^ 2 := hpN i
      _ ≤ _ := hwN
  have aeXC : (∫ x in V, ∑ i : Fin 2, p i x ^ 2) ≤ 40 * ‖F‖ ^ 2 := by
    rw [integral_finsetSum _ (fun i _ => (hpV i).integrable_sq)]
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hpI i
    simp only [Fin.sum_univ_two] at h ⊢
    linarith
  have huI : (∫ x in V, u x ^ 2) ≤ 16 * ‖F‖ ^ 2 := by
    calc
      _ ≤ ∫ x, u x ^ 2 := setIntegral_le_integral hu.integrable_sq
        (Eventually.of_forall fun x => sq_nonneg _)
      _ = ‖toL2 D V w‖ ^ 2 := by
        simpa only [RiemannianMetric.d3F] using
          kLB (toL2 D V w)
      _ ≤ _ := by
        norm_num at hwL
        have h := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hwL
        nlinarith
  have hFI : (∫ x in V, F x ^ 2) ≤ ‖F‖ ^ 2 := by
    calc
      _ ≤ ∫ x, F x ^ 2 := setIntegral_le_integral hF.integrable_sq
        (Eventually.of_forall fun x => sq_nonneg _)
      _ = _ := by
        simpa only [RiemannianMetric.d3F] using kLB F
  refine ⟨u, p, H, hu, hpO, nT5, heq, hHm, hHw, ?_⟩
  calc
    _ ≤ C * ((∫ x in V, ∑ i : Fin 2, p i x ^ 2) +
        (∫ x in V, u x ^ 2) + ∫ x in V, F x ^ 2) := hHb
    _ ≤ C * (57 * ‖F‖ ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hC
    _ = _ := by ring
end PoincareMT.q6
end
end
section
open Set Filter
open scoped Topology Manifold ContDiff
noncomputable section
universe u
namespace PoincareMT.q6
variable {n : ℕ} {M : Type u} [MetricSpace M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem sML
    (p : aZ) (b : M) {U : Set aZ} (hU : IsOpen U)
    (hUe : U ⊆ (chartAt aW p).source)
    {rho : aZ → ℝ} {f : aZ → M}
    {G : aW → Qa ℝ (Fin n)}
    (jD : Qj (𝓡 2) 𝓘(ℝ) ∞ rho) (hf : Qj (𝓡 2) (𝓡 n) 1 f)
    (hG : Qi ℝ ∞ G) (hsupp : tsupport rho ⊆ U)
    (hfU : MapsTo f U (chartAt (Qa ℝ (Fin n)) b).source)
    (hrange : ∀ x ∈ U,
      (chartAt (Qa ℝ (Fin n)) b) (f x) +
        M40.bB1 (chartAt aW p)
          (chartAt (Qa ℝ (Fin n)) b) rho f G x ∈
        (chartAt (Qa ℝ (Fin n)) b).target) :
    Qj (𝓡 2) (𝓡 n) 1
      (M40.cre (chartAt aW p)
        (chartAt (Qa ℝ (Fin n)) b) U rho f G) := by
  let e := chartAt aW p
  let h := chartAt (Qa ℝ (Fin n)) b
  intro x
  by_cases hx : x ∈ U
  · have he : Qs (𝓡 2) (𝓡 2) 1 e x :=
      ((contMDiffOn_chart (I := 𝓡 2) (n := ∞) x (hUe hx)).contMDiffAt
        (e.open_source.mem_nhds (hUe hx))).of_le (by simp)
    have hh : Qs (𝓡 n) (𝓡 n) 1 h (f x) :=
      ((contMDiffOn_chart (I := 𝓡 n) (n := ∞) (f x) (hfU hx)).contMDiffAt
        (h.open_source.mem_nhds (hfU hx))).of_le (by simp)
    have hhf := hh.comp x (hf x)
    have hGe : Qs (𝓡 2) (𝓡 n) 1 (G ∘ e) x :=
      (hG.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).contMDiff.contMDiffAt.comp x he
    have hv := hhf.add (((jD.of_le (by simp)) x).smul (hGe.sub hhf))
    have hhi : Qs (𝓡 n) (𝓡 n) 1 h.symm
        (h (f x) + M40.bB1 e h rho f G x) :=
      ((contMDiffOn_chart_symm (I := 𝓡 n) (n := ∞) _ (hrange x hx)).contMDiffAt
        (h.open_target.mem_nhds (hrange x hx))).of_le (by simp)
    apply (hhi.comp x hv).congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hx] with y hy
    exact M40.c7K h U f _ hy
  · exact (hf x).congr_of_eventuallyEq
      (M40.enQ e h U rho f G hfU
        (fun hs => hx (hsupp hs)))
theorem sMi
    (g : RiemannianMetric n M) (p : aZ) (b : M)
    (rho : aZ → ℝ) (jD : Qj (𝓡 2) 𝓘(ℝ) ∞ rho)
    (d3J : ∀ x, rho x ∈ Icc 0 1)
    (hKe : tsupport rho ⊆ (chartAt aW p).source)
    (f : C(aZ, M)) (hf : Qj (𝓡 2) (𝓡 n) 1 f)
    (hfK : MapsTo f (tsupport rho) (chartAt (Qa ℝ (Fin n)) b).source)
    {epsilon eta : ℝ} (hepsilon : 0 < epsilon) (jh : 0 < eta) :
    ∃ h : C(aZ, M), Qj (𝓡 2) (𝓡 n) 1 h ∧
      (∀ x, rho =ᶠ[𝓝 x] 1 → Qs (𝓡 2) (𝓡 n) ∞ h x) ∧
      (∀ x, Qs (𝓡 2) (𝓡 n) ∞ f x → Qs (𝓡 2) (𝓡 n) ∞ h x) ∧
      h.Homotopic f ∧ (∀ x, dist (h x) (f x) < epsilon) ∧
      ∀ x, |aPv g h x - aPv g f x| < eta := by
  let e := chartAt aW p
  let c := chartAt (Qa ℝ (Fin n)) b
  have hc : (extChartAt (𝓡 n) b : M → Qa ℝ (Fin n)) = c := rfl
  let U := e.source ∩ f ⁻¹' c.source
  let V := e.target ∩ e.symm ⁻¹' (f ⁻¹' c.source)
  let u := c ∘ f ∘ e.symm
  let r := rho ∘ e.symm
  have hK : Ql (tsupport rho) := (isClosed_tsupport rho).isCompact
  have hU : IsOpen U := e.open_source.inter (c.open_source.preimage f.continuous)
  have hUe : U ⊆ e.source := inter_subset_left
  have hsupport : tsupport rho ⊆ U := fun x hx => ⟨hKe hx, hfK hx⟩
  have hfU : MapsTo f U c.source := fun _ hx => hx.2
  have hV : IsOpen V := e.open_target.inter
    (c.open_source.preimage (f.continuous.comp (aTh p).continuous))
  have kLQ : Ql (e '' tsupport rho) :=
    hK.image_of_continuousOn (e.continuousOn.mono hKe)
  have hKV : e '' tsupport rho ⊆ V := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨e.map_source (hKe hx), ?_⟩
    change f (e.symm (e x)) ∈ c.source
    rw [e.left_inv (hKe hx)]
    exact hfK hx
  have hu : ContDiffOn ℝ 1 u V := by
    apply ContMDiffOn.contDiffOn
    apply ((contMDiffOn_chart (I := 𝓡 n) (n := ∞)).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).comp
      (hf.comp ((aTh p).of_le (by simp))).contMDiffOn
    exact fun _ hx => hx.2
  have hr : Qi ℝ ∞ r := (jD.comp (aTh p)).contDiff
  have kLR : Ql ((c ∘ f) '' tsupport rho) :=
    hK.image_of_continuousOn (c.continuousOn.comp f.continuous.continuousOn hfK)
  obtain ⟨delta, hdelta, adh⟩ := jhL c kLR
    (by rintro _ ⟨x, hx, rfl⟩; exact c.map_source (hfK hx)) hepsilon
  obtain ⟨G, hG, fD7, nUl⟩ := sMM
    kLQ hV hKV hu (fag g b r u)
    (fun z hz => sMN g b
      ((hr.of_le (by simp)).contDiffAt)
      ((hu z (hKV hz)).contDiffAt (hV.mem_nhds (hKV hz)))
      (by rw [extChartAt_target]
          exact ⟨c.map_source (hKV hz).2, ⟨u z, rfl⟩⟩)) hdelta jh
  have kLS (x : aZ) (hx : x ∈ tsupport rho) :
      dist (G (e x)) (c (f x)) < delta := by
    simpa only [u, Function.comp_apply, e.left_inv (hKe hx)] using
      fD7 (e x) (mem_image_of_mem e hx)
  let displacement := M40.bB1 e c rho f G
  have g84 (t : unitInterval) (x : aZ) (hx : x ∈ tsupport rho) :
      c (f x) + (t : ℝ) • displacement x ∈ c.target ∧
      dist (c.symm (c (f x) + (t : ℝ) • displacement x)) (f x) < epsilon := by
    have ht : (t : ℝ) * rho x ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg t.property.1 (d3J x).1,
        (mul_le_mul_of_nonneg_right t.property.2 (d3J x).1).trans
          (by simpa using (d3J x).2)⟩
    have lZ : dist (c (f x) + (t : ℝ) • displacement x) (c (f x)) < delta := by
      have hq : c (f x) + (t : ℝ) • displacement x - c (f x) =
          ((t : ℝ) * rho x) • (G (e x) - c (f x)) := by
        dsimp [displacement, M40.bB1]
        module
      rw [dist_eq_norm, hq, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt
        (by simpa only [dist_eq_norm] using kLS x hx)
    have hc := adh (c (f x)) (mem_image_of_mem (c ∘ f) hx) _ lZ
    rwa [c.left_inv (hfK hx)] at hc
  have hrange (t : unitInterval) (x : aZ) (hx : x ∈ U) :
      c (f x) + (t : ℝ) • displacement x ∈ c.target := by
    by_cases hxs : x ∈ tsupport rho
    · exact (g84 t x hxs).1
    · have hr0 := image_eq_zero_of_notMem_tsupport hxs
      simpa only [displacement, M40.bB1, hr0,
        zero_smul, smul_zero, add_zero] using c.map_source (hfU hx)
  have eIs (x : aZ) (hx : x ∈ U) : c (f x) + displacement x ∈ c.target := by
    simpa using hrange 1 x hx
  let h := M40.cre e c U rho f G
  have hh : Qj (𝓡 2) (𝓡 n) 1 h :=
    sML p b hU hUe jD hf hG hsupport hfU eIs
  refine ⟨⟨h, hh.continuous⟩, hh, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact M40.gmS e c hU hUe hG
      contMDiffOn_chart contMDiffOn_chart_symm hsupport eIs hx
  · intro x hx
    exact M40.gmT e c hU hUe
      jD hG contMDiffOn_chart contMDiffOn_chart contMDiffOn_chart_symm
      hsupport hfU eIs hx
  · exact ⟨(M40.gmU e c hU hUe rho f G
      jD.continuous hG.continuous hsupport hfU hrange).symm⟩
  · intro x
    by_cases hx : x ∈ tsupport rho
    · change dist (M40.b9c c U f displacement x) (f x) < epsilon
      rw [M40.c7K c U f displacement (hsupport hx)]
      simpa using (g84 1 x hx).2
    · have hEq := M40.enQ e c U rho f G hfU hx
      change dist (M40.cre e c U rho f G x) (f x) < epsilon
      rw [hEq.self_of_nhds, dist_self]
      exact hepsilon
  · intro x
    by_cases hx : x ∈ tsupport rho
    · have hxe := hKe hx
      have hzV : e x ∈ V := hKV (mem_image_of_mem e hx)
      have hEq : c ∘ h ∘ e.symm =ᶠ[𝓝 (e x)] M40.aVn r u G := by
        filter_upwards [hV.mem_nhds hzV] with z hz
        have hyU : e.symm z ∈ U := ⟨e.map_target hz.1, hz.2⟩
        have jU : M40.aVn rho (c ∘ f) (G ∘ e) (e.symm z) =
            M40.aVn r u G z := by
          simp only [M40.aVn, r, u, Function.comp_apply, e.right_inv hz.1]
        have htarget : M40.aVn r u G z ∈ c.target := by
          have ht := eIs (e.symm z) hyU
          dsimp [displacement, M40.bB1] at ht
          have heq : M40.aVn r u G z =
              c (f (e.symm z)) + rho (e.symm z) • (G (e (e.symm z)) - c (f (e.symm z))) := by
            simp only [M40.aVn, r, u, Function.comp_apply, e.right_inv hz.1]
            module
          rw [heq]
          exact ht
        change c (M40.cre e c U rho f G (e.symm z)) = _
        rw [M40.gmV e c U rho f G hyU, jU,
          c.right_inv htarget]
      have sMO : h x ∈ c.source := by
        change M40.b9c c U f displacement x ∈ c.source
        rw [M40.c7K c U f displacement (hsupport hx)]
        exact c.map_target (eIs x (hsupport hx))
      have g85 := enP g b
        ((hh.comp ((aTh p).of_le (by simp))).mdifferentiable
          one_ne_zero (e x))
        (by change h (e.symm (e x)) ∈ (extChartAt (𝓡 n) b).source
            rw [e.left_inv hxe, extChartAt_source]
            exact sMO)
      have nUm := enP g b
        ((hf.comp ((aTh p).of_le (by simp))).mdifferentiable
          one_ne_zero (e x))
        (by change f (e.symm (e x)) ∈ (extChartAt (𝓡 n) b).source
            rw [e.left_inv hxe, extChartAt_source]
            exact hfK hx)
      have hder := sMP
        (hr.differentiable (by simp) (e x))
        (((hu (e x) hzV).contDiffAt (hV.mem_nhds hzV)).differentiableAt one_ne_zero)
        (hG.differentiable (by simp) (e x))
      have hnew : fag g b r u (e x, G (e x), fderiv ℝ G (e x)) =
          aPv g h x := by
        rw [enC g h hh p, e.left_inv hxe] at g85
        have sMQ : c ((h ∘ (chartAt aW p).symm) (e x)) =
            (1 - r (e x)) • u (e x) + r (e x) • G (e x) := by
          calc
            _ = M40.aVn r u G (e x) := hEq.self_of_nhds
            _ = _ := by dsimp [M40.aVn]; module
        have sMR : fderiv ℝ (c ∘ h ∘ e.symm) (e x) =
            fderiv ℝ (M40.aVn r u G) (e x) := hEq.fderiv_eq
        rw [hc] at g85
        rw [sMR, hder] at g85
        rw [sMQ] at g85
        unfold fag
        rw [← g85]
        exact mul_div_cancel_right₀ _ (by positivity)
      have hold : fag g b r u (e x, u (e x), fderiv ℝ u (e x)) =
          aPv g f x := by
        rw [sMS]
        rw [enC g f hf p, e.left_inv hxe] at nUm
        have hd := congrArg (fun a => a / (16 / (‖e x‖ ^ 2 + 4) ^ 2)) nUm.symm
        rw [mul_div_cancel_right₀ _
          (show (16 : ℝ) / (‖e x‖ ^ 2 + 4) ^ 2 ≠ 0 by positivity)] at hd
        simpa only [u, e, hc, Function.comp_apply] using hd
      have he := nUl (e x) (mem_image_of_mem e hx)
      rw [hnew, hold, Real.dist_eq] at he
      exact he
    · have hEq := M40.enQ e c U rho f G hfU hx
      have hi : aPv g h x = aPv g f x := by
        dsimp only [aPv, h]
        rw [hEq.mfderiv_eq, hEq.self_of_nhds]
      change |aPv g h x - aPv g f x| < eta
      rw [hi, sub_self, abs_zero]
      exact jh
end PoincareMT.q6
end
end
section
open Set Filter VectorField Bundle
open ComplexConjugate
open scoped Manifold ContDiff Bundle Topology NNReal
noncomputable section
namespace PoincareMT.q6
private abbrev Plane := Qa ℝ (Fin 2)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
private theorem dkj {X : Plane → Plane} (hX : Qi ℝ ∞ X) :
    Qj (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞
      (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 2) Plane)) := by
  intro x
  rw [contMDiffAt_totalSpace]
  exact ⟨contMDiffAt_id, by simpa using contMDiffAt_iff_contDiffAt.mpr hX.contDiffAt⟩
theorem sOg
    (g : RiemannianMetric 2 Plane) (D : _root_.PoincareMT.aO g)
    (e₁ e₂ : Plane → Plane) (he₁ : Qi ℝ ∞ e₁) (he₂ : Qi ℝ ∞ e₂)
    (hu₁ : ∀ x, g.inner x (e₁ x) (e₁ x) = 1)
    (hu₂ : ∀ x, g.inner x (e₂ x) (e₂ x) = 1)
    (ho : ∀ x, g.inner x (e₁ x) (e₂ x) = 0)
    (hflat : ∀ x, D.aF x = 0) :
    ∃ theta : Plane → ℝ, Qi ℝ ∞ theta ∧
      ∀ x v, fderiv ℝ theta x v = g.inner x (D.connection e₁ x v) (e₂ x) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let X : Plane → Plane := fun _ => b 0
  let Y : Plane → Plane := fun _ => b 1
  let A := D.bdu e₁ e₂ X
  let B := D.bdu e₁ e₂ Y
  have h₁ := dkj he₁
  have h₂ := dkj he₂
  have hX : Qj (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞
      (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 2) Plane)) :=
    dkj contDiff_const
  have hY : Qj (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞
      (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 2) Plane)) :=
    dkj contDiff_const
  have hA : Qi ℝ ∞ A := contDiff_iff_contDiffAt.mpr fun x =>
    contMDiffAt_iff_contDiffAt.mp
      (D.e9k (hX x) (h₁ x) (h₂ x))
  have hB : Qi ℝ ∞ B := contDiff_iff_contDiffAt.mpr fun x =>
    contMDiffAt_iff_contDiffAt.mp
      (D.e9k (hY x) (h₁ x) (h₂ x))
  have a3X : mlieBracket (𝓡 2) X Y = 0 := by
    funext x
    simp only [X, Y, mlieBracket, mlieBracketWithin_eq_lieBracketWithin,
      lieBracketWithin, fderivWithin_univ, fderiv_const_apply]
    simp +instances
  have g89 (x : Plane) : fderiv ℝ B x (b 0) - fderiv ℝ A x (b 1) = 0 := by
    have h := D.nUG
      isOpen_univ (mem_univ x) h₁.contMDiffOn h₂.contMDiffOn
      (fun y _ => hu₁ y) (fun y _ => hu₂ y) (fun y _ => ho y) (hX x) (hY x)
    rw [D.cYp, hflat x] at h
    simp only [a3X, aO.bdu,
      aO.aiR, Pi.zero_apply,
      map_zero] at h
    simpa [A, B, X, Y, mvfderiv, mfderiv_eq_fderiv,
      aO.bdu, aO.aiR]
      using! h.symm
  obtain ⟨theta, lX, hd⟩ := kL0 hB hA.neg
    (show StarConvex ℝ (0 : Plane) univ from convex_univ.starConvex (mem_univ _))
    (fun x _ => by
      rw [show (fun y => -A y) = -A from rfl, fderiv_neg]
      exact g89 x)
  refine ⟨theta, lX, fun x v => ?_⟩
  rw [(hd x (mem_univ x)).fderiv]
  let L : Plane →L[ℝ] ℝ := ((g.jd x).flip (e₂ x)).comp (D.connection e₁ x)
  have hL := d3K L v
  simpa only [crh, A, B, X, Y, L, b, Pi.neg_apply, neg_neg,
    add_apply, smul_apply, smul_eq_mul, EuclideanSpace.coe_proj,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    RiemannianMetric.jd, aO.bdu,
    aO.aiR] using! hL.symm
theorem sOh
    (g : RiemannianMetric 2 Plane) (D : _root_.PoincareMT.aO g)
    (hflat : ∀ x, D.aF x = 0) :
    ∃ e₁ e₂ : Plane → Plane, Qi ℝ ∞ e₁ ∧ Qi ℝ ∞ e₂ ∧
      (∀ x, g.inner x (e₁ x) (e₁ x) = 1) ∧
      (∀ x, g.inner x (e₂ x) (e₂ x) = 1) ∧
      (∀ x, g.inner x (e₁ x) (e₂ x) = 0) ∧
      (∀ x v, D.connection e₁ x v = 0) ∧
      (∀ x v, D.connection e₂ x v = 0) := by
  classical
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  obtain ⟨u₁, u₂, hu₁, hu₂, a6p, a8I, horth, _⟩ :=
    g.sOi
      (dkj (X := fun _ => b 0) contDiff_const).contMDiffOn
      (dkj (X := fun _ => b 1) contDiff_const).contMDiffOn
      (U := univ) (fun _ _ => by
        have hb : (![b 0, b 1] : Fin 2 → Plane) = b := by
          funext i
          fin_cases i <;> rfl
        rw [hb]
        exact b.toBasis.linearIndependent)
  have hs₁ : Qi ℝ ∞ u₁ := contDiff_iff_contDiffAt.mpr fun x => by
    have h := (contMDiffAt_totalSpace.mp ((contMDiffOn_univ.mp hu₁) x)).2
    exact contMDiffAt_iff_contDiffAt.mp (by simpa using h)
  have hs₂ : Qi ℝ ∞ u₂ := contDiff_iff_contDiffAt.mpr fun x => by
    have h := (contMDiffAt_totalSpace.mp ((contMDiffOn_univ.mp hu₂) x)).2
    exact contMDiffAt_iff_contDiffAt.mp (by simpa using h)
  have hu₁' (x) := a6p x (mem_univ x)
  have hu₂' (x) := a8I x (mem_univ x)
  have ho (x) := horth x (mem_univ x)
  have ho' (x) : g.inner x (u₂ x) (u₁ x) = 0 := (g.symm x _ _).trans (ho x)
  obtain ⟨theta, lX, cyy⟩ :=
    sOg g D u₁ u₂ hs₁ hs₂ hu₁' hu₂' ho hflat
  let c : Plane → ℝ := fun x => Real.cos (-theta x)
  let s : Plane → ℝ := fun x => Real.sin (-theta x)
  let e₁ : Plane → Plane := fun x => c x • u₁ x + s x • u₂ x
  let e₂ : Plane → Plane := fun x => -s x • u₁ x + c x • u₂ x
  have hc : Qi ℝ ∞ c := Real.contDiff_cos.comp lX.neg
  have hs : Qi ℝ ∞ s := Real.contDiff_sin.comp lX.neg
  have he₁ : Qi ℝ ∞ e₁ := (hc.smul hs₁).add (hs.smul hs₂)
  have he₂ : Qi ℝ ∞ e₂ := (hs.neg.smul hs₁).add (hc.smul hs₂)
  have hcs (x) : c x ^ 2 + s x ^ 2 = 1 := by
    simpa only [c, s, add_comm] using Real.sin_sq_add_cos_sq (-theta x)
  have jhT (x) : g.inner x (e₁ x) (e₁ x) = 1 := by
    simp only [e₁, map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
      hu₁', hu₂', ho, ho', mul_zero, mul_one, add_zero, zero_add]
    nlinarith [hcs x]
  have jhU (x) : g.inner x (e₂ x) (e₂ x) = 1 := by
    simp only [e₂, map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
      hu₁', hu₂', ho, ho', mul_zero, mul_one, add_zero, zero_add]
    nlinarith [hcs x]
  have jhV (x) : g.inner x (e₁ x) (e₂ x) = 0 := by
    simp only [e₁, e₂, map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
      hu₁', hu₂', ho, ho', mul_zero, mul_one, add_zero, zero_add]
    ring
  have zF (x v : Plane) : g.inner x (D.connection e₁ x v) (e₂ x) = 0 := by
    have h := D.nUH (fun _ => v)
      ((dkj hs₁) x) ((dkj hs₂) x)
      (Eventually.of_forall hu₁') (Eventually.of_forall hu₂')
      (Eventually.of_forall ho)
      ((contMDiff_iff_contDiff.mpr lX.neg).mdifferentiable (by simp) x)
    have hder : mvfderiv (𝓡 2) (fun y => -theta y) x v =
        -g.inner x (D.connection u₁ x v) (u₂ x) := by
      simp only [mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace]
      change fderiv ℝ (-theta) x v = _
      rw [fderiv_neg, neg_apply, cyy]
    change g.inner x (D.connection e₁ x v) (e₂ x) =
      g.inner x (D.connection u₁ x v) (u₂ x) +
        mvfderiv (𝓡 2) (fun y => -theta y) x v at h
    rw [hder, add_neg_cancel] at h
    exact h
  have hz₁ (x v : Plane) : D.connection e₁ x v = 0 := by
    have hself := D.gm3 (fun _ => v)
      ((dkj he₁) x) (Eventually.of_forall jhT)
    rw [g.symm] at hself
    change g.inner x (D.connection e₁ x v) (e₁ x) = 0 at hself
    have heq := g.enU x (jhT x) (jhU x) (jhV x)
      (D.connection e₁ x v)
    simpa only [hself, zF, zero_smul, zero_add] using heq
  have hz₂ (x v : Plane) : D.connection e₂ x v = 0 := by
    have hself := D.gm3 (fun _ => v)
      ((dkj he₂) x) (Eventually.of_forall jhU)
    rw [g.symm] at hself
    change g.inner x (D.connection e₂ x v) (e₂ x) = 0 at hself
    have mD := D.nUI (fun _ => v)
      (((dkj he₁) x).mdifferentiableAt (by simp))
      (((dkj he₂) x).mdifferentiableAt (by simp))
    rw [Poincare.aMc (Eventually.of_forall jhV),
      mvfderiv_const] at mD
    simp only [zero_apply, aO.aiR,
      hz₁, map_zero, zero_apply, zero_add] at mD
    rw [g.symm] at mD
    have heq := g.enU x (jhT x) (jhU x) (jhV x)
      (D.connection e₂ x v)
    simpa only [hself, mD.symm, zero_smul, zero_add] using heq
  exact ⟨e₁, e₂, he₁, he₂, jhT, jhU, jhV, hz₁, hz₂⟩
theorem nUJ
    (g : RiemannianMetric 2 Plane) (D : _root_.PoincareMT.aO g)
    (e : Plane → Plane) (he : Qi ℝ ∞ e)
    (aum : ∀ x v, D.connection e x v = 0) :
    ∃ f : Plane → ℝ, Qi ℝ ∞ f ∧
      (∀ x v, fderiv ℝ f x v = g.inner x (e x) v) ∧
      (∀ x, D.gradient f x = e x) ∧ RiemannianMetric.aIC D f := by
  let omega : Plane → Plane →L[ℝ] ℝ := fun x => g.jd x (e x)
  have hg : Qi ℝ ∞ g.jd :=
    contDiff_iff_contDiffAt.mpr fun x => g.afL x
  have a5f : ContDiff ℝ ∞ omega := hg.clm_apply he
  have hclosed (x v w : Plane) : fderiv ℝ omega x v w = fderiv ℝ omega x w v := by
    have hc (v : Plane) := dkj (X := fun _ => v) contDiff_const
    have hder (v w : Plane) : fderiv ℝ omega x v w =
        g.inner x (e x) (D.connection (fun _ => w) x v) := by
      have h := D.nUI (fun _ => v)
        (((dkj he) x).mdifferentiableAt (by simp))
        ((hc w x).mdifferentiableAt (by simp))
      simp only [aO.aiR,
        aum, map_zero, zero_apply, zero_add] at h
      have hd := ((a5f.differentiable (by simp) x).hasFDerivAt.clm_apply
        (hasFDerivAt_const w x)).fderiv
      have heq := congrArg (fun L : Plane →L[ℝ] ℝ => L v) hd
      simp only [add_apply, ContinuousLinearMap.comp_apply, zero_apply,
        map_zero, zero_add, ContinuousLinearMap.flip_apply] at heq
      change fderiv ℝ (fun y => g.inner y (e y) w) x v = fderiv ℝ omega x v w at heq
      rw [← heq]
      simpa only [mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace] using! h
    rw [hder, hder]
    congr 1
    have ht := D.connection.torsion_eq_zero_iff.mp D.aTg
      ((hc v x).mdifferentiableAt (by simp)) ((hc w x).mdifferentiableAt (by simp))
    have hb : mlieBracket (𝓡 2) (fun _ : Plane => v) (fun _ => w) x = 0 := by
      simp only [mlieBracket, mlieBracketWithin_eq_lieBracketWithin,
        lieBracketWithin, fderivWithin_univ, fderiv_const_apply]
      simp +instances
    simpa only [hb, sub_eq_zero] using ht
  let f := dMT omega
  have hf : Qi ℝ ∞ f := nUB a5f
  have hdf (x : Plane) : HasFDerivAt f (omega x) x :=
    jhP a5f
      (show StarConvex ℝ (0 : Plane) univ from convex_univ.starConvex (mem_univ _))
      (fun y _ => hclosed y) (mem_univ x)
  have oR (x : Plane) : D.gradient f x = e x := by
    apply (g.akx x).injective
    ext v
    rw [D.aha]
    simp only [mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace]
    exact congrArg (fun L : Plane →L[ℝ] ℝ => L v) (hdf x).fderiv
  refine ⟨f, hf, fun x v => congrArg (fun L : Plane →L[ℝ] ℝ => L v) (hdf x).fderiv,
    oR, ?_⟩
  intro x v w
  rw [D.aHf
    ((contMDiff_iff_contDiff.mpr hf) x), show D.gradient f = e from funext oR,
    aum, map_zero, zero_apply]
theorem sOj
    (g : RiemannianMetric 2 Plane) (D : _root_.PoincareMT.aO g)
    (hflat : ∀ x, D.aF x = 0) :
    ∃ F : Plane → Plane, Qi ℝ ∞ F ∧
      (∀ x v w, inner ℝ (fderiv ℝ F x v) (fderiv ℝ F x w) = g.inner x v w) ∧
      (∀ i : Fin 2, RiemannianMetric.aIC D (fun x => F x i)) := by
  obtain ⟨e₁, e₂, he₁, he₂, hu₁, hu₂, ho, hp₁, hp₂⟩ :=
    sOh g D hflat
  obtain ⟨f₁, hf₁, hd₁, _, hh₁⟩ := nUJ g D e₁ he₁ hp₁
  obtain ⟨f₂, hf₂, hd₂, _, hh₂⟩ := nUJ g D e₂ he₂ hp₂
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let F : Plane → Plane := fun x => f₁ x • b 0 + f₂ x • b 1
  have hF : Qi ℝ ∞ F := (hf₁.smul contDiff_const).add (hf₂.smul contDiff_const)
  have hdF (x v : Plane) : fderiv ℝ F x v =
      g.inner x (e₁ x) v • b 0 + g.inner x (e₂ x) v • b 1 := by
    have h : HasFDerivAt F
        ((fderiv ℝ f₁ x).smulRight (b 0) + (fderiv ℝ f₂ x).smulRight (b 1)) x :=
      ((hf₁.differentiable (by simp) x).hasFDerivAt.smul_const (b 0)).add
        ((hf₂.differentiable (by simp) x).hasFDerivAt.smul_const (b 1))
    rw [h.fderiv]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, hd₁, hd₂]
  have jU (x : Plane) : F x 0 = f₁ x ∧ F x 1 = f₂ x := by
    simp [F, b, EuclideanSpace.basisFun_apply]
  refine ⟨F, hF, fun x v w => ?_, fun i => ?_⟩
  · rw [hdF, hdF, g.sOk x (hu₁ x) (hu₂ x) (ho x) v w]
    have hb (i j : Fin 2) : inner ℝ (b i) (b j) = if i = j then 1 else 0 :=
      b.inner_eq_ite i j
    simp only [inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hb]
    norm_num
    rw [g.symm x (e₁ x) v, g.symm x (e₂ x) v,
      g.symm x (e₁ x) w, g.symm x (e₂ x) w]
    ring
  · fin_cases i
    · convert! hh₁ using 1
      exact funext fun x => (jU x).1
    · convert! hh₂ using 1
      exact funext fun x => (jU x).2
private theorem nUK
    {g : RiemannianMetric 2 Plane} {D : _root_.PoincareMT.aO g}
    {f : Plane → ℝ} {gamma : ℝ → Plane} {S : Set ℝ}
    (hf : Qi ℝ ∞ f) (hh : RiemannianMetric.aIC D f)
    (hS : IsOpen S) (hSc : Convex ℝ S) (h0 : 0 ∈ S)
    (kN : g.og gamma S) {t : ℝ} (ht : t ∈ S) :
    f (gamma t) = f (gamma 0) + t * deriv (f ∘ gamma) 0 := by
  have hd (u : ℝ) (hu : u ∈ S) :=
    RiemannianMetric.jhW
      (contMDiff_iff_contDiff.mpr hf) hh kN hu
  have hconst (u : ℝ) (hu : u ∈ S) :
      deriv (f ∘ gamma) u = deriv (f ∘ gamma) 0 :=
    hS.is_const_of_deriv_eq_zero hSc.isPreconnected
      (fun v hv => (hd v hv).differentiableAt.differentiableWithinAt)
      (fun v hv => (hd v hv).deriv) hu h0
  have hdiff : DifferentiableOn ℝ (f ∘ gamma) S := by
    intro u hu
    apply DifferentiableAt.differentiableWithinAt
    exact (hf.differentiable (by simp) (gamma u)).comp u
      ((contMDiffAt_iff_contDiffAt.mp (kN.contMDiffAt hu)).differentiableAt (by simp))
  have hlin (u : ℝ) : Qm (fun s => f (gamma 0) + s * deriv (f ∘ gamma) 0)
      (deriv (f ∘ gamma) 0) u := by
    simpa only [id_eq, one_mul] using
      ((hasDerivAt_id u).mul_const (deriv (f ∘ gamma) 0)).const_add (f (gamma 0))
  exact hS.eqOn_of_deriv_eq hSc.isPreconnected hdiff
    (fun u _ => (hlin u).differentiableAt.differentiableWithinAt)
    (fun u hu => (hconst u hu).trans (hlin u).deriv.symm) h0 (by simp) ht
theorem sNR
    (g : RiemannianMetric 2 Plane) (D : _root_.PoincareMT.aO g)
    (hc : mC g) (hflat : ∀ x, D.aF x = 0) :
    ∃ F : Plane ≃ₘ[ℝ] Plane,
      ∀ x v w, inner ℝ (fderiv ℝ F x v) (fderiv ℝ F x w) = g.inner x v w := by
  classical
  obtain ⟨F, hF, d7, hzero⟩ := sOj g D hflat
  have hinj (x : Plane) : Function.Injective (fderiv ℝ F x) := by
    apply (LinearMap.ker_eq_bot).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    change fderiv ℝ F x v = 0 at hv
    have heq := d7 x v v
    rw [hv, inner_zero_left] at heq
    by_contra hne
    exact (g.pos x v hne).ne' heq.symm
  let L (x : Plane) : Plane ≃L[ℝ] Plane :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ F x).toLinearMap (hinj x)).toContinuousLinearEquiv
  have hL (x : Plane) : (L x : Plane →L[ℝ] Plane) = fderiv ℝ F x := rfl
  have hfi (i : Fin 2) : Qi ℝ ∞ (fun x => F x i) :=
    (show Plane →L[ℝ] ℝ from EuclideanSpace.proj i).contDiff.comp hF
  have hcomp (gamma : ℝ → Plane) {S : Set ℝ} (hg : g.og gamma S)
      {t : ℝ} (ht : t ∈ S) (i : Fin 2) :
      deriv ((fun x => F x i) ∘ gamma) t = fderiv ℝ F (gamma t) (deriv gamma t) i := by
    have hdg := ((contMDiffAt_iff_contDiffAt.mp (hg.contMDiffAt ht)).differentiableAt
      (by simp)).hasDerivAt
    have h := ((EuclideanSpace.proj i).hasFDerivAt.comp (gamma t)
      (hF.differentiable (by simp) (gamma t)).hasFDerivAt).comp_hasDerivAt t hdg
    exact h.deriv
  have hsurj : Function.Surjective F := by
    intro y
    let v := (L 0).symm (y - F 0)
    obtain ⟨gamma, hg, h0, hd0⟩ := g.g9a hc 0 v
    have cGw : HasDerivAt gamma v 0 := by simpa using hd0
    refine ⟨gamma 1, ?_⟩
    ext i
    have ha := nUK (hfi i) (hzero i) isOpen_univ
      convex_univ (mem_univ 0) hg (mem_univ 1)
    rw [hcomp gamma hg (mem_univ 0), cGw.deriv, h0] at ha
    have hv : fderiv ℝ F 0 v = y - F 0 := by
      rw [← hL]
      exact (L 0).apply_symm_apply (y - F 0)
    simpa only [one_mul, hv, PiLp.sub_apply, add_sub_cancel] using ha
  have awv : Function.Injective F := by
    intro x y hxy
    obtain ⟨epsilon, oQ, gamma, hg, h0, h1, _⟩ :=
      g.bzJ hc x y
    let S := Ioo (-epsilon) (1 + epsilon)
    have hS0 : (0 : ℝ) ∈ S := ⟨by linarith, by linarith⟩
    have hS1 : (1 : ℝ) ∈ S := ⟨by linarith, by linarith⟩
    have fO (i : Fin 2) : deriv ((fun z => F z i) ∘ gamma) 0 = 0 := by
      have ha := nUK (hfi i) (hzero i) isOpen_Ioo
        (convex_Ioo _ _) hS0 hg hS1
      rw [h0, h1, one_mul, hxy] at ha
      linarith
    have hdF (t : ℝ) (ht : t ∈ S) : fderiv ℝ F (gamma t) (deriv gamma t) = 0 := by
      ext i
      rw [← hcomp gamma hg ht i]
      have hd (u : ℝ) (hu : u ∈ S) :=
        RiemannianMetric.jhW
          (contMDiff_iff_contDiff.mpr (hfi i)) (hzero i) hg hu
      have heq := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo _ _).isPreconnected
        (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt)
        (fun u hu => (hd u hu).deriv) ht hS0
      exact heq.trans (fO i)
    have hdg (t : ℝ) (ht : t ∈ S) : deriv gamma t = 0 :=
      hinj (gamma t) (by simpa only [map_zero] using hdF t ht)
    have heq := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo _ _).isPreconnected
      (fun t ht => ((contMDiffAt_iff_contDiffAt.mp (hg.contMDiffAt ht)).differentiableAt
        (by simp)).differentiableWithinAt) hdg hS0 hS1
    simpa only [h0, h1] using heq
  let e := Equiv.ofBijective F ⟨awv, hsurj⟩
  have hinv : Qi ℝ ∞ e.symm := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    let x := e.symm y
    have hFx : F x = y := e.apply_symm_apply y
    have hd : HasFDerivAt F (L x : Plane →L[ℝ] Plane) x := by
      rw [hL]
      exact (hF.differentiable (by simp) x).hasFDerivAt
    let a := hF.contDiffAt.toOpenPartialHomeomorph F hd (by simp)
    have hy : y ∈ a.target := by
      rw [← hFx]
      exact hF.contDiffAt.image_mem_toOpenPartialHomeomorph_target hd (by simp)
    have heq : e.symm =ᶠ[𝓝 y] a.symm := by
      filter_upwards [a.open_target.mem_nhds hy] with z hz
      apply awv
      exact (e.apply_symm_apply z).trans (a.right_inv hz).symm
    apply (a.contDiffAt_symm (f₀' := L x) hy ?_ ?_).congr_of_eventuallyEq heq
    · have hx : a.symm y = x := by
        apply awv
        exact (a.right_inv hy).trans hFx.symm
      simpa only [hx] using! hd
    · exact hF.contDiffAt
  let phi : Plane ≃ₘ[ℝ] Plane :=
    ⟨e, contMDiff_iff_contDiff.mpr hF, contMDiff_iff_contDiff.mpr hinv⟩
  exact ⟨phi, d7⟩
attribute [-instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
end PoincareMT.q6
end
end
section
open Set Metric
open scoped Topology Manifold ContDiff ENNReal
namespace PoincareMT.RiemannianMetric
open Poincare.Riemannian.ayY
variable {n : ℕ} {M : Type*} [MetricSpace M] [T3Space M]
  [Qo M] [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
theorem glN
    (g : RiemannianMetric n M) (hcomplete : mC g)
    (hdist : ∀ x y : M, dist x y = (g.edist x y).toReal) (p q : M) :
    ∃ curve : ℝ → M, curve 0 = p ∧ curve (dist p q) = q ∧
      ces curve (Icc 0 (dist p q)) ∧
      g.og curve (Icc 0 (dist p q)) := by
  by_cases hpq : p = q
  · subst q
    refine ⟨fun _ => p, rfl, rfl, ?_, g.e9r p _⟩
    intro s hs t ht
    simp only [dist_self, mem_Icc] at hs ht ⊢
    have hs0 : s = 0 := by linarith [hs.1, hs.2]
    have ht0 : t = 0 := by linarith [ht.1, ht.2]
    simp [hs0, ht0]
  · have hd : 0 < dist p q := dist_pos.mpr hpq
    obtain ⟨ε, hε, γ, hγ, hγ0, hγ1, hmin⟩ :=
      g.bzJ hcomplete p q
    let curve : ℝ → M := fun t => γ ((dist p q)⁻¹ * t)
    have u7 {t : ℝ} (ht : t ∈ Icc 0 (dist p q)) :
        (dist p q)⁻¹ * t ∈ Icc (0 : ℝ) 1 := by
      rw [← div_eq_inv_mul]
      exact ⟨div_nonneg ht.1 hd.le, (div_le_one hd).mpr ht.2⟩
    refine ⟨curve, by simp [curve, hγ0], by simp [curve, hd.ne', hγ1], ?_, ?_⟩
    · intro s hs t ht
      change dist (γ ((dist p q)⁻¹ * s)) (γ ((dist p q)⁻¹ * t)) = _
      rw [hdist, hmin _ (u7 hs) _ (u7 ht), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (abs_nonneg _), ← hdist p q]
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hd)]
      field_simp
    · intro t ht
      apply hγ.comp_mul (dist p q)⁻¹ t
      have h := u7 ht
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
theorem g7V
    (g : RiemannianMetric n M) (hcomplete : mC g)
    (hdist : ∀ x y : M, dist x y = (g.edist x y).toReal) :
    glI M := by
  intro p q
  obtain ⟨curve, h0, h1, hmin, _⟩ :=
    g.glN hcomplete hdist p q
  exact ⟨curve, h0, h1, hmin⟩
theorem e9s
    (g : RiemannianMetric n M) (hcomplete : mC g)
    (hdist : ∀ x y : M, dist x y = (g.edist x y).toReal) : ProperSpace M := by
  apply ProperSpace.of_isCompact_closedBall_of_le 0
  intro x r hr
  have hset : closedBall x r = {y | g.edist x y ≤ ENNReal.ofReal r} := by
    ext y
    rw [mem_closedBall, dist_comm, hdist]
    exact (ENNReal.le_ofReal_iff_toReal_le (g.edist_ne_top x y) hr).symm
  rw [hset]
  exact g.aEl hcomplete x r
theorem fDn
    (g : RiemannianMetric n M) (D : aO g)
    (hcomplete : mC g) (hsec : D.ahW)
    (hdist : ∀ x y : M, dist x y = (g.edist x y).toReal)
    (p : M) {r : ℝ} (hr : 0 ≤ r) :
    Ql (aDP p r) := by
  let : ProperSpace M := g.e9s hcomplete hdist
  apply sCW p hr
  intro q hq
  obtain ⟨curve, h0, h1, hmin, ow⟩ :=
    g.glN hcomplete hdist p q
  refine ⟨curve, h0, h1, hmin, ?_⟩
  apply glH
    (fun ray acX _ => g.e9q
      D hcomplete hsec hdist acX ow)
  · rw [h0]
    exact e9o p r (by simpa only [mem_closedBall, dist_self] using hr)
  · simpa only [h1] using hq
end PoincareMT.RiemannianMetric
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qo M] [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
theorem sDV
    (g : RiemannianMetric n M) (D : aO g)
    (hc : mC g) {γ σ : ℝ → M} {L : ℝ} (hL : 0 < L)
    (hγ : g.og γ (Icc 0 L))
    (hmin : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L,
      g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|)
    (hσ : Qs 𝓘(ℝ, ℝ) (𝓡 n) ∞ σ 0) (hσ0 : σ 0 = γ 0) :
    ∃ u : ℝ → ℝ,
      u 0 = (g.edist (γ L) (σ 0)).toReal ∧
      (∀ᶠ s in 𝓝 0, (g.edist (γ L) (σ s)).toReal ≤ u s) ∧
      Qm u (-g.inner (γ 0)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) σ 0 1)) 0 := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let η : ℝ → M := fun t => γ (-L * t + L)
  have hη0 : η 0 = γ L := by simp [η]
  have hη1 : η 1 = γ 0 := by simp [η]
  have u7 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : -L * t + L ∈ Icc 0 L :=
    ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩
  have hη : g.og η (Icc 0 1) :=
    fun t ht => hγ.bip (-L) L t (u7 ht)
  have hdist : g.edist (η 0) (η 1) = ENNReal.ofReal L := by
    rw [hη0, hη1, hmin L ⟨hL.le, le_rfl⟩ 0 ⟨le_rfl, hL.le⟩,
      sub_zero, abs_of_pos hL]
  have hneq : η 0 ≠ η 1 := by
    intro h
    have hself : g.edist (η 0) (η 1) = 0 := by
      rw [h]
      exact Manifold.riemannianEDist_self
    have := ENNReal.ofReal_pos.mpr hL
    rw [← hdist, hself] at this
    exact lt_irrefl _ this
  have bRU : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      g.edist (η s) (η t) = ENNReal.ofReal |s - t| * g.edist (η 0) (η 1) := by
    intro s hs t ht
    change g.edist (γ (-L * s + L)) (γ (-L * t + L)) = _
    rw [hmin _ (u7 hs) _ (u7 ht), hdist,
      ← ENNReal.ofReal_mul (abs_nonneg _)]
    congr 1
    rw [show -L * s + L - (-L * t + L) = -L * (s - t) by ring,
      abs_mul, abs_neg, abs_of_pos hL]
    ring
  obtain ⟨u, ayF, j4, hu⟩ :=
    g.kH4 D hc hη hneq bRU
      hσ (hσ0.trans hη1.symm)
  have g7o : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) η 1 1 =
      (-L) • mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1 := by
    have hf : Qm (fun t : ℝ => -L * t + L) (-L) 1 := by
      convert! ((hasDerivAt_id (1 : ℝ)).const_mul (-L)).add_const L using 1
      simp
    have hγd := (hγ.contMDiffAt (show (0 : ℝ) ∈ Icc 0 L from
      ⟨le_rfl, hL.le⟩)).mdifferentiableAt (by simp)
    have hc := glq (by simpa using hγd) hf
    have hv := congrArg (fun t : ℝ =>
      (show EuclideanSpace ℝ (Fin n) from mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1))
      (show -L * 1 + L = 0 by ring)
    exact hc.trans (congrArg (fun z : Qa ℝ (Fin n) => (-L) • z) hv)
  have azo : (g.edist (γ L) (σ 0)).toReal = L := by
    rw [hσ0, ← hη0, ← hη1, hdist, ENNReal.toReal_ofReal hL.le]
  have hu0 : u 0 = L ^ 2 := by
    rw [hη0, azo] at ayF
    exact ayF
  have yT : Real.sqrt (u 0) = L := by rw [hu0, Real.sqrt_sq hL.le]
  refine ⟨fun s => Real.sqrt (u s), ?_, ?_, ?_⟩
  · exact yT.trans azo.symm
  · filter_upwards [j4] with s hs
    rw [hη0] at hs
    have hb := Real.sqrt_le_sqrt hs
    simpa only [Real.sqrt_sq ENNReal.toReal_nonneg] using hb
  · have hd := hu.sqrt (by rw [hu0]; positivity)
    have hcoef : (2 * g.inner (η 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) η 1 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) σ 0 1)) / (2 * Real.sqrt (u 0)) =
        -g.inner (γ 0) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) σ 0 1) := by
      rw [g7o, map_smul, smul_apply, smul_eq_mul, yT]
      have hi := congrArg (fun x : M => g.inner x
        (show EuclideanSpace ℝ (Fin n) from mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1)
        (show EuclideanSpace ℝ (Fin n) from mfderiv 𝓘(ℝ, ℝ) (𝓡 n) σ 0 1)) hη1
      rw [hi]
      field_simp
    exact hcoef ▸ hd
theorem sDN
    (g : RiemannianMetric n M) (D : aO g)
    (hc : mC g) {c : ℝ → M} {p : M} {a b κ : ℝ}
    (hab : a ≤ b)
    (dxn : ∀ t ∈ Icc a b, Qs 𝓘(ℝ, ℝ) (𝓡 n) ∞ c t)
    (aHg : ∀ t ∈ Icc a b, c t ≠ p)
    (as2 : ∀ t ∈ Icc a b, ∀ γ : ℝ → M,
      g.og γ (Icc 0 (g.edist (c t) p).toReal) →
      γ 0 = c t → γ (g.edist (c t) p).toReal = p →
      (∀ s ∈ Icc 0 (g.edist (c t) p).toReal,
        g.cV (γ s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1) = 1) →
      (∀ s ∈ Icc 0 (g.edist (c t) p).toReal,
        ∀ u ∈ Icc 0 (g.edist (c t) p).toReal,
          g.edist (γ s) (γ u) = ENNReal.ofReal |s - u|) →
      g.inner (c t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) c t 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1) ≤ -κ) :
    κ * (b - a) ≤ (g.edist p (c b)).toReal - (g.edist p (c a)).toReal := by
  let : MetricSpace M := g.toMetricSpace
  have hcont : Qg (fun t : ℝ => (g.edist p (c (-t))).toReal)
      (Icc (-b) (-a)) := by
    intro t ht
    have ht' : -t ∈ Icc a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hcc : Qr (fun t : ℝ => c (-t)) t :=
      (dxn _ ht').continuousAt.comp (by fun_prop)
    exact ((g.aSv p).continuousAt.comp hcc).continuousWithinAt
  have hb := Poincare.Analysis.nQO
    (neg_le_neg hab) hcont (C := -κ) (fun t ht => ?_)
  · simp only [neg_neg] at hb
    nlinarith only [hb]
  have ht' : -t ∈ Icc a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hL : 0 < (g.edist (c (-t)) p).toReal := by
    exact ENNReal.toReal_pos (edist_pos.mpr (aHg _ ht')).ne'
      (g.edist_ne_top _ _)
  obtain ⟨γ, hγ0, hγL, hγ, oM, hmin⟩ :=
    g.cGa hc (c (-t)) p hL
  let σ : ℝ → M := fun s => c (-(t + s))
  have hσ : Qs 𝓘(ℝ, ℝ) (𝓡 n) ∞ σ 0 := by
    have aWW : Qs 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s : ℝ => -(t + s)) 0 := by
      apply contMDiffAt_iff_contDiffAt.mpr
      fun_prop
    have hcs : Qs 𝓘(ℝ, ℝ) (𝓡 n) ∞ c (-(t + 0)) := by
      simpa only [add_zero] using dxn (-t) ht'
    exact hcs.comp 0 aWW
  have hσ0 : σ 0 = γ 0 := by simpa only [σ, add_zero] using hγ0.symm
  obtain ⟨u, hu0, j4, hu⟩ :=
    g.sDV D hc hL hγ hmin hσ hσ0
  have sDW : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) σ 0 1 =
      -mfderiv 𝓘(ℝ, ℝ) (𝓡 n) c (-t) 1 := by
    have aWW : Qm (fun s : ℝ => -(t + s)) (-1) 0 := by
      convert! ((hasDerivAt_id (0 : ℝ)).add_const t).neg using 1
      ext s
      simp only [Pi.neg_apply, id_eq, add_comm]
    have hcd : Qy 𝓘(ℝ, ℝ) (𝓡 n) c (-(t + 0)) := by
      simpa only [add_zero] using (dxn (-t) ht').mdifferentiableAt (by simp)
    have hd := glq (γ := c) (f := fun s : ℝ => -(t + s))
      (t := 0) hcd aWW
    have hv := congrArg (fun s : ℝ =>
      (show EuclideanSpace ℝ (Fin n) from mfderiv 𝓘(ℝ, ℝ) (𝓡 n) c s 1))
      (show -(t + 0) = -t by simp)
    exact hd.trans ((congrArg (fun z : Qa ℝ (Fin n) => (-1 : ℝ) • z)
      hv).trans (neg_one_smul ℝ _))
  let d := -g.inner (γ 0) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1)
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) σ 0 1)
  refine ⟨fun s => u (s - t), d, ?_, ?_, ?_, ?_⟩
  · have hd : Qm (fun s : ℝ => s - t) 1 t := by
      simpa using (hasDerivAt_id t).sub_const t
    have hcomp := hu.comp_of_eq t hd (by simp)
    simpa only [Function.comp_def, sub_self, mul_one] using hcomp
  · simpa only [sub_self, hγL, σ, add_zero] using hu0
  · have htend : Tendsto (fun s : ℝ => s - t) (𝓝 t) (𝓝 0) := by
      simpa using (show ContinuousAt (fun s : ℝ => s - t) t by fun_prop).tendsto
    filter_upwards [htend.eventually j4] with s hs
    simpa only [hγL, σ, add_sub_cancel] using hs
  · dsimp [d]
    rw [sDW, map_neg, neg_neg]
    have hi := g.symm (γ 0)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) c (-t) 1)
    rw [hi]
    have hbase := congrArg (fun q : M => g.inner q
      (show EuclideanSpace ℝ (Fin n) from mfderiv 𝓘(ℝ, ℝ) (𝓡 n) c (-t) 1)
      (show EuclideanSpace ℝ (Fin n) from mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1)) hγ0
    rw [hbase]
    exact as2 (-t) ht' γ hγ hγ0 hγL oM hmin
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology Bundle InnerProductSpace
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qo M] [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
private theorem sDX
    (g : RiemannianMetric n M) (D : aO g)
    (hc : mC g) (hsec : D.ahW)
    {p q z : M} {L : ℝ} (hL : 0 < L) {rho : M → ℝ}
    (jD : Qy (𝓡 n) 𝓘(ℝ, ℝ) rho q)
    (ayF : rho q = (g.edist z q).toReal)
    (j4 : ∀ᶠ x in 𝓝 q, (g.edist z x).toReal ≤ rho x)
    {γ : ℝ → M} (hγ : g.og γ (Icc 0 L))
    (hγ0 : γ 0 = q) (hγL : γ L = p)
    (oM : ∀ t ∈ Icc 0 L,
      g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = 1)
    (hmin : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L,
      g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|) :
    (g.edist z p).toReal ^ 2 - (g.edist z q).toReal ^ 2 - L ^ 2 ≤
      2 * (g.edist z q).toReal * L *
        mvfderiv (𝓡 n) rho q (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1) := by
  have hgd := (hγ.contMDiffAt (show (0 : ℝ) ∈ Icc 0 L from
    ⟨le_rfl, hL.le⟩)).mdifferentiableAt (by simp)
  have hrd : Qy (𝓡 n) 𝓘(ℝ, ℝ) rho (γ 0) := hγ0.symm ▸ jD
  have hd := (hasMFDerivAt_iff_hasFDerivAt.mp
    (hrd.hasMFDerivAt.comp 0 hgd.hasMFDerivAt)).hasDerivAt
  have hd' : Qm (fun t => rho (γ t))
      (mvfderiv (𝓡 n) rho q (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1)) 0 := by
    change HasDerivAt (fun t => rho (γ t))
      (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) rho (γ 0)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1)) 0 at hd
    rw [hγ0] at hd
    exact hd
  have hderiv := (hd'.pow 2).sub ((hasDerivAt_id (0 : ℝ)).pow 2)
  simp only [hγ0, ayF, Nat.reduceSub, Nat.cast_ofNat, pow_one, id_eq, mul_zero, zero_mul,
    sub_zero] at hderiv
  have arJ : ∀ᶠ t in 𝓝 (0 : ℝ),
      (g.edist z (γ t)).toReal ^ 2 - t ^ 2 ≤ rho (γ t) ^ 2 - t ^ 2 := by
    have htend : Tendsto γ (𝓝 0) (𝓝 q) := by
      simpa only [ContinuousAt, hγ0] using hgd.continuousAt
    filter_upwards [htend.eventually j4] with t ht
    exact sub_le_sub_right (sq_le_sq₀ ENNReal.toReal_nonneg
      (ENNReal.toReal_nonneg.trans ht) |>.2 ht) _
  have h := Poincare.Analysis.nQP hL
    (g.glQ D hc hsec z hγ oM hmin)
    (by simp only [hγ0, ayF]) arJ hderiv
  simp only [hγ0, hγL, zero_pow (by decide : 2 ≠ 0), sub_zero] at h
  nlinarith only [h]
theorem sDY
    (g : RiemannianMetric n M) (D : aO g)
    (hc : mC g) (hsec : D.ahW)
    (p q z : M)
    (o8 : 0 < (g.edist z p).toReal ^ 2 - (g.edist z q).toReal ^ 2 -
      (g.edist q p).toReal ^ 2) :
    let L := (g.edist q p).toReal
    let A := (g.edist z p).toReal ^ 2 - (g.edist z q).toReal ^ 2 - L ^ 2
    ∃ (U : Set M) (rho : M → ℝ), IsOpen U ∧ q ∈ U ∧
      ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ rho U ∧
      rho q = (g.edist z q).toReal ∧
      (∀ x ∈ U, (g.edist z x).toReal ≤ rho x) ∧
      g.inner q (D.gradient rho q) (D.gradient rho q) = 1 ∧
      ∀ (γ : ℝ → M), g.og γ (Icc 0 L) → γ 0 = q → γ L = p →
        (∀ t ∈ Icc 0 L,
          g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = 1) →
        (∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L,
          g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|) →
        A / (2 * (g.edist z q).toReal * L) ≤
          mvfderiv (𝓡 n) rho q (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1) := by
  let := g.toMetricSpace
  have hqp : q ≠ p := by
    intro heq
    have dMB : 0 < dist z p ^ 2 - dist z q ^ 2 - dist q p ^ 2 := o8
    simp only [heq, dist_self, sub_self, zero_pow (by decide : 2 ≠ 0),
      lt_self_iff_false] at dMB
  have hzq : z ≠ q := by
    intro heq
    have dMB : 0 < dist z p ^ 2 - dist z q ^ 2 - dist q p ^ 2 := o8
    simp only [heq, dist_self, zero_pow (by decide : 2 ≠ 0), sub_zero,
      sub_self, lt_self_iff_false] at dMB
  have hL : 0 < (g.edist q p).toReal := dist_pos.mpr hqp
  have hR : 0 < (g.edist z q).toReal := dist_pos.mpr hzq
  have hsec' : ∀ y : M, ∀ u v : TangentSpace (𝓡 n) y,
      -(0 : ℝ) ≤ D.oH y u v := by
    let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    intro y u v
    rw [neg_zero]
    apply div_nonneg (hsec y u v)
    change 0 ≤ inner ℝ u u * inner ℝ v v - inner ℝ u v ^ 2
    nlinarith only [real_inner_mul_inner_self_le u v]
  obtain ⟨U, rho, hU, hq, jD, ayF, j4, hunit, _⟩ :=
    g.g71 D hc (K := 0) le_rfl hsec' z q hzq
  refine ⟨U, rho, hU, hq, jD, ayF, j4, hunit, ?_⟩
  intro γ hγ hγ0 hγL oM hmin
  have hrd := (jD q hq).contMDiffAt (hU.mem_nhds hq)
  have arJ : ∀ᶠ x in 𝓝 q, (g.edist z x).toReal ≤ rho x := by
    filter_upwards [hU.mem_nhds hq] with x hx
    exact j4 x hx
  have h := sDX g D hc hsec hL
    (hrd.mdifferentiableAt (by simp)) ayF arJ hγ hγ0 hγL oM hmin
  exact (div_le_iff₀ (mul_pos (mul_pos (by norm_num) hR) hL)).2
    (by simpa only [mul_comm] using h)
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem sVV (D : aO g)
    {K : Set M} (hK : Ql K) {u : ℝ → M → ℝ} {b : M → ℝ}
    (hu : ∀ t, Qg (u t) K)
    (hlim : ∀ x ∈ K, Tendsto (fun t => u t x) atTop (𝓝 (b x)))
    (hle : ∀ᶠ t in atTop, ∀ x ∈ K, u t x ≤ b x)
    (hsupport : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ x ∈ K,
      ∃ (U : Set M) (σ : M → ℝ), IsOpen U ∧ x ∈ U ∧
        Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ σ U ∧
        σ x = u t x ∧ (∀ y ∈ U, σ y ≤ u t y) ∧ -ε ≤ D.laplacian σ x)
    {φ : M → ℝ} (hφ : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ)
    (ab7 : ∀ x ∈ K, D.laplacian φ x < 0)
    (fq : ∀ x ∈ K, x ∉ interior K → b x ≤ φ x) :
    ∀ x ∈ K, b x ≤ φ x := by
  intro x hx
  obtain ⟨q, hq, hmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩
    (D.bir hφ).continuousOn
  let ε := -(D.laplacian φ q) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith [ab7 q hq]
  apply le_of_tendsto (hlim x hx)
  filter_upwards [hsupport ε hε, hle] with t ht htb
  apply D.sVB hK (hu t) hφ (a := -ε) ?_ ?_ ?_ x hx
  · intro y hy
    exact ht y (interior_subset hy)
  · intro y hy
    have h := hmax (interior_subset hy)
    change D.laplacian φ y ≤ D.laplacian φ q at h
    dsimp [ε]
    linarith [ab7 q hq]
  · intro y hy hnot
    exact (htb y hy).trans (fq y hy hnot)
end PoincareMT.aO
namespace PoincareMT.RiemannianMetric
variable {m : ℕ} {M : Type*} [Qb M] [T3Space M] [Qo M]
  [Qd (Qa ℝ (Fin (m + 1))) M]
  [Qe (𝓡 (m + 1)) ∞ M]
theorem sVW
    (g : RiemannianMetric (m + 1) M) (D : aO g)
    (hm : 0 < m) (hcomplete : mC g)
    (m5 : ∀ y : M, ∀ v : Qc (𝓡 (m + 1)) y,
      0 ≤ D.e4 y v v)
    {γ : ℝ → M}
    (hγ : ∀ s t : ℝ, g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|)
    {K : Set M} (hK : Ql K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ x ∈ K,
      ∃ (U : Set M) (σ : M → ℝ), IsOpen U ∧ x ∈ U ∧
        Qf (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ σ U ∧
        σ x = g.aQY γ t x + g.aQY (fun s => γ (-s)) t x ∧
        (∀ y ∈ U, σ y ≤
          g.aQY γ t y + g.aQY (fun s => γ (-s)) t y) ∧
        -ε ≤ D.laplacian σ x := by
  filter_upwards [g.nXu D hm
    hcomplete m5 γ hγ hK (half_pos hε),
    g.nXu D hm
      hcomplete m5 (fun s => γ (-s)) (g.eoa hγ) hK (half_pos hε)]
    with t ht ht' x hx
  obtain ⟨U, σ, hU, hxU, hσ, heq, hle, _, kNH⟩ := ht x hx
  obtain ⟨V, τ, hV, hxV, hτ, heq', hle', _, aeY6⟩ := ht' x hx
  let W := U ∩ V
  have hσW := hσ.mono (show W ⊆ U from inter_subset_left)
  have hτW := hτ.mono (show W ⊆ V from inter_subset_right)
  have nXx : Qf (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞
      (fun y => (-1 : ℝ) * τ y) W := contMDiffOn_const.mul hτW
  refine ⟨W, fun y => σ y - (-1) * τ y, hU.inter hV, ⟨hxU, hxV⟩,
    hσW.sub nXx, ?_, ?_, ?_⟩
  · dsimp [aQY]
    rw [heq, heq']
    ring
  · intro y hy
    have hs := hle y hy.1
    have ht := hle' y hy.2
    dsimp [aQY]
    linarith
  · rw [aO.Dirichlet.fES D (hU.inter hV) hσW
      nXx ⟨hxU, hxV⟩, D.beZ]
    linarith
theorem sVy
    (g : RiemannianMetric (m + 1) M) (D : aO g)
    (hm : 0 < m) (hcomplete : mC g)
    (m5 : ∀ y : M, ∀ v : Qc (𝓡 (m + 1)) y,
      0 ≤ D.e4 y v v)
    {γ : ℝ → M}
    (hγ : ∀ s t : ℝ, g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|)
    {K : Set M} (hK : Ql K) {φ : M → ℝ}
    (hφ : Qj (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ φ)
    (ab7 : ∀ x ∈ K, D.laplacian φ x < 0)
    (fq : ∀ x ∈ K, x ∉ interior K →
      g.aiH γ x + g.aiH (fun s => γ (-s)) x ≤ φ x) :
    ∀ x ∈ K, g.aiH γ x + g.aiH (fun s => γ (-s)) x ≤ φ x := by
  apply D.sVV hK
    (fun t => ((g.kNB γ t).add
      (g.kNB (fun s => γ (-s)) t)).continuousOn)
    (fun x _ => (g.ckk hγ x).add
      (g.ckk (g.eoa hγ) x)) ?_ ?_ hφ ab7 fq
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht x _
    exact add_le_add (g.kNC hγ ht x)
      (g.kNC (g.eoa hγ) ht x)
  · intro ε hε
    exact g.sVW
      D hm hcomplete m5 hγ hK hε
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
variable {m : ℕ} {M : Type*} [Qb M] [T3Space M] [Qo M]
  [Qp M] [Qw M]
  [Qd (Qa ℝ (Fin (m + 1))) M]
  [Qe (𝓡 (m + 1)) ∞ M]
theorem sVe
    (g : RiemannianMetric (m + 1) M) (D : aO g)
    {γ : ℝ → M}
    (hγ : ∀ s t : ℝ, g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|)
    (mK : ∀ (p : M) (A : ℝ), 0 < A →
      ∀ (φ : M → ℝ), Qj (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ φ →
        Qn φ → (∀ x, 0 ≤ φ x) →
        (∀ x ∈ tsupport φ, A ≤ (g.edist p x).toReal) →
        (∫ x, (g.edist p x).toReal * D.laplacian φ x ∂g.e6) ≤
          (m : ℝ) / A * ∫ x, φ x ∂g.e6)
    (φ : M → ℝ) (hφ : Qj (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ φ)
    (hc : Qn φ) (hφ0 : ∀ x, 0 ≤ φ x) :
    0 ≤ ∫ x, g.aiH γ x * D.laplacian φ x ∂g.e6 := by
  have fDm := D.cGg hc
  have kI8 : Integrable (D.laplacian φ) g.e6 :=
    (D.bir hφ).integrable_of_hasCompactSupport fDm
  have kI9 : (∫ x, D.laplacian φ x ∂g.e6) = 0 := by
    have h := D.g7U
      hφ (contMDiff_const (c := (1 : ℝ))) hc
    simpa [aO.laplacian, aO.k8,
      aO.axg, mvfderiv_const] using h.symm
  have happ (t : ℝ) :
      (∫ x, g.aQY γ t x * D.laplacian φ x ∂g.e6) =
        -(∫ x, (g.edist (γ t) x).toReal * D.laplacian φ x ∂g.e6) := by
    simp only [aQY, sub_mul]
    rw [integral_sub (kI8.const_mul t)
      (D.glM
        (g.aSv (γ t)) hφ hc), integral_const_mul, kI9]
    ring
  have hbound (A : ℝ) (hA : 0 < A) :
      -((m : ℝ) / A * ∫ x, φ x ∂g.e6) ≤
        ∫ x, g.aiH γ x * D.laplacian φ x ∂g.e6 := by
    apply ge_of_tendsto (g.sVv D hγ hφ hc)
    filter_upwards [g.nXt γ hγ hc A] with t ht
    rw [happ]
    exact neg_le_neg (mK (γ t) A hA φ hφ hc hφ0 ht)
  have hI : 0 ≤ ∫ x, φ x ∂g.e6 := integral_nonneg hφ0
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  suffices h : -(∫ x, g.aiH γ x * D.laplacian φ x ∂g.e6) ≤ 0 by
    linarith
  apply le_of_forall_pos_le_add
  intro ε hε
  let A := (m : ℝ) * (∫ x, φ x ∂g.e6) / ε + 1
  have hA : 0 < A := by dsimp [A]; positivity
  have hquot : (m : ℝ) / A * (∫ x, φ x ∂g.e6) ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hA]
    dsimp [A]
    have hcancel : ((m : ℝ) * (∫ x, φ x ∂g.e6) / ε) * ε =
        (m : ℝ) * (∫ x, φ x ∂g.e6) := div_mul_cancel₀ _ hε.ne'
    nlinarith
  have hb := hbound A hA
  linarith
end PoincareMT.RiemannianMetric
end
end
section
open Set VectorField
open scoped Manifold ContDiff Bundle Matrix
open Poincare.Topology.Plane.Triangles
namespace PoincareMT.Topology.Surface
variable {S : Type*} [Qb S]
  [Qd (Qa ℝ (Fin 2)) S] [Qe (𝓡 2) ∞ S]
section Rectangle
variable (F : Qk (Qa ℝ (Fin 2)) S)
  (hF : Qf (𝓡 2) (𝓡 2) ∞ F F.source)
  (hFi : Qf (𝓡 2) (𝓡 2) ∞ F.symm F.target)
  {a b c d : ℝ} (hab : a < b) (hcd : c < d)
  (afm : {z : Qa ℝ (Fin 2) | z 0 ∈ Icc a b ∧ z 1 ∈ Icc c d} ⊆ F.source)
include afm in
omit [Qd (Qa ℝ (Fin 2)) S] [Qe (𝓡 2) ∞ S] in
private theorem gpT :
    convexHull ℝ (range (bdz hab hcd)) ⊆ F.source := by
  apply subset_trans _ afm
  rw [← dNS hab hcd]
  exact subset_union_left
include afm in
omit [Qd (Qa ℝ (Fin 2)) S] [Qe (𝓡 2) ∞ S] in
private theorem n6G :
    convexHull ℝ (range (bmf hab hcd)) ⊆ F.source := by
  apply subset_trans _ afm
  rw [← dNS hab hcd]
  exact subset_union_right
include hF afm in
omit [Qe (𝓡 2) ∞ S] in
theorem teX :
    anp F (bdz hab hcd) 0 2 =
      @Add.add (Qc (𝓡 2) (F !₂[a, c])) inferInstance
        (anp F (bdz hab hcd) 0 1)
        (anp F (bmf hab hcd) 0 1) := by
  dsimp only [TangentSpace]
  rw [bzY F _ hF (gpT F hab hcd afm),
    bzY F _ hF (gpT F hab hcd afm),
    bzY F _ hF (n6G F hab hcd afm)]
  change mfderiv (𝓡 2) (𝓡 2) F !₂[a, c] (!₂[b, d] - !₂[a, c]) =
    mfderiv (𝓡 2) (𝓡 2) F !₂[a, c] (!₂[b, c] - !₂[a, c]) +
    mfderiv (𝓡 2) (𝓡 2) F !₂[a, c] (!₂[a, d] - !₂[a, c])
  rw [← map_add]
  congr 1
  dsimp only [TangentSpace]
  ext k
  fin_cases k <;> simp
include hF afm in
omit [Qe (𝓡 2) ∞ S] in
theorem teY :
    anp F (bdz hab hcd) 2 0 =
      @Add.add (Qc (𝓡 2) (F !₂[b, d])) inferInstance
        (anp F (bdz hab hcd) 2 1)
        (anp F (bmf hab hcd) 2 1) := by
  dsimp only [TangentSpace]
  rw [bzY F _ hF (gpT F hab hcd afm),
    bzY F _ hF (gpT F hab hcd afm),
    bzY F _ hF (n6G F hab hcd afm)]
  change mfderiv (𝓡 2) (𝓡 2) F !₂[b, d] (!₂[a, c] - !₂[b, d]) =
    mfderiv (𝓡 2) (𝓡 2) F !₂[b, d] (!₂[b, c] - !₂[b, d]) +
    mfderiv (𝓡 2) (𝓡 2) F !₂[b, d] (!₂[a, d] - !₂[b, d])
  rw [← map_add]
  congr 1
  dsimp only [TangentSpace]
  ext k
  fin_cases k <;> simp
include hF hFi afm in
theorem teZ (g : RiemannianMetric 2 S) :
    au8 g F (bdz hab hcd) 0 +
      au8 g F (bmf hab hcd) 0 =
      g.agT (F !₂[a, c])
        (anp F (bdz hab hcd) 0 1)
        (anp F (bmf hab hcd) 0 1) := by
  have hdiag := teX F hF hab hcd afm
  have hne := cPg F (bdz hab hcd)
    hF hFi (gpT F hab hcd afm) (i := 0) (j := 2) (by decide)
  dsimp only [TangentSpace] at hdiag hne ⊢
  have aap : anp F (bmf hab hcd) 0 2 =
      anp F (bdz hab hcd) 0 2 := rfl
  change g.agT (F !₂[a, c])
      (anp F (bdz hab hcd) 0 1)
      (anp F (bdz hab hcd) 0 2) +
    g.agT (F !₂[a, c])
      (anp F (bmf hab hcd) 0 1)
      (anp F (bmf hab hcd) 0 2) = _
  rw [aap, g.cYY (F !₂[a, c])
    (anp F (bmf hab hcd) 0 1)
    (anp F (bdz hab hcd) 0 2)]
  have h := g.jlO (F !₂[a, c])
    (anp F (bdz hab hcd) 0 1)
    (anp F (bmf hab hcd) 0 1)
    (a := 1) (b := 1) (by norm_num) (by norm_num) (by
      rw [hdiag] at hne
      dsimp only [TangentSpace] at *
      simpa only [one_smul, HAdd.hAdd] using hne)
  rw [hdiag]
  dsimp only [TangentSpace] at h ⊢
  simpa only [one_smul, HAdd.hAdd] using h.symm
include hF hFi afm in
theorem te0 (g : RiemannianMetric 2 S) :
    au8 g F (bdz hab hcd) 2 +
      au8 g F (bmf hab hcd) 2 =
      g.agT (F !₂[b, d])
        (anp F (bdz hab hcd) 2 1)
        (anp F (bmf hab hcd) 2 1) := by
  have hdiag := teY F hF hab hcd afm
  have hne := cPg F (bdz hab hcd)
    hF hFi (gpT F hab hcd afm) (i := 2) (j := 0) (by decide)
  dsimp only [TangentSpace] at hdiag hne ⊢
  have aap : anp F (bmf hab hcd) 2 0 =
      anp F (bdz hab hcd) 2 0 := rfl
  change g.agT (F !₂[b, d])
      (anp F (bdz hab hcd) 2 0)
      (anp F (bdz hab hcd) 2 1) +
    g.agT (F !₂[b, d])
      (anp F (bmf hab hcd) 2 0)
      (anp F (bmf hab hcd) 2 1) = _
  rw [aap, g.cYY (F !₂[b, d]) (anp F (bdz hab hcd) 2 0)
    (anp F (bdz hab hcd) 2 1)]
  have h := g.jlO (F !₂[b, d])
    (anp F (bdz hab hcd) 2 1)
    (anp F (bmf hab hcd) 2 1)
    (a := 1) (b := 1) (by norm_num) (by norm_num) (by
      rw [hdiag] at hne
      dsimp only [TangentSpace] at *
      simpa only [one_smul, HAdd.hAdd] using hne)
  rw [hdiag]
  dsimp only [TangentSpace] at h ⊢
  simpa only [one_smul, HAdd.hAdd] using h.symm
end Rectangle
namespace afO.n6H
end afO.n6H
namespace bCf
variable {F : Qk (Qa ℝ (Fin 2)) S}
  {lo hi : ℝ → ℝ} {a b : ℝ} {hab : a < b}
  (B : bCf F lo hi hab)
  {U : Set ℝ} (hU : IsOpen U)
  (hlo : ContDiffOn ℝ ∞ lo U) (hhi : ContDiffOn ℝ ∞ hi U)
  (hF : Qf (𝓡 2) (𝓡 2) ∞ F F.source)
  (hFi : Qf (𝓡 2) (𝓡 2) ∞ F.symm F.target)
  (hI : Icc a b ⊆ U)
include hF hFi hI in
theorem n6r (g : RiemannianMetric 2 S) :
    let C := B.adI hU hlo hhi
    au8 g C (B.aa5 false) 0 +
      au8 g C (B.aa5 true) 0 =
      g.agT (C !₂[a, 0])
        (anp C (B.aa5 false) 0 1)
        (anp C (B.aa5 true) 0 1) :=
  teZ (B.adI hU hlo hhi)
    (B.ce5 hU hlo hhi hF) (B.ckO hU hlo hhi hFi)
    hab zero_lt_one (B.kRS hU hlo hhi hI) g
include hF hFi hI in
theorem n6o (g : RiemannianMetric 2 S) :
    let C := B.adI hU hlo hhi
    au8 g C (B.aa5 false) 2 +
      au8 g C (B.aa5 true) 2 =
      g.agT (C !₂[b, 1])
        (anp C (B.aa5 false) 2 1)
        (anp C (B.aa5 true) 2 1) :=
  te0 (B.adI hU hlo hhi)
    (B.ce5 hU hlo hhi hF) (B.ckO hU hlo hhi hFi)
    hab zero_lt_one (B.kRS hU hlo hhi hI) g
end bCf
end PoincareMT.Topology.Surface
end
section
open Set VectorField MeasureTheory
open scoped Manifold ContDiff Bundle Interval
open PoincareMT.Topology.Surface
namespace PoincareMT.aO
variable {S : Type*} [Qb S]
  [Qd (Qa ℝ (Fin 2)) S] [Qe (𝓡 2) ∞ S]
  [Qp S] [Qw S] [T3Space S]
  {g : RiemannianMetric 2 S}
theorem s7m
    (D : aO g)
    (F : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) S)
    (b : AffineBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2)))
    (hF : ContMDiffOn (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : ContMDiffOn (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hsource : convexHull ℝ (range b) ⊆ F.source)
    (Q : RiemannianMetric.a5j g (awf F b)) :
    let e := awf F b
    let X := mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => (1, 0))
    let Y := mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => (0, 1))
    let V := mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => (-1, 1))
    let T := fun x => (Real.sqrt (g.inner x (Y x) (Y x)))⁻¹ • Y x
    let W := fun x => (Real.sqrt (g.inner x (V x) (V x)))⁻¹ • V x
    (∫ x in F '' convexHull ℝ (range b), D.aF x ∂g.e6) +
      2 * ((∫ t in (0 : ℝ)..1, D.aLc Q.first Q.second Q.first X (e.symm (t, 0))) +
        (∫ t in (0 : ℝ)..1, D.aLc Q.first Q.second W V (e.symm (1 - t, t))) -
        (∫ t in (0 : ℝ)..1, D.aLc Q.first Q.second T Y (e.symm (0, t)))) +
      2 * (∑ i : Fin 3, (Real.pi - au8 g F b i)) =
        4 * Real.pi := by
  dsimp only
  let e := awf F b
  let X := mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => (1, 0))
  let Y := mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => (0, 1))
  let V := mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => (-1, 1))
  let T := fun x => (Real.sqrt (g.inner x (Y x) (Y x)))⁻¹ • Y x
  let W := fun x => (Real.sqrt (g.inner x (V x) (V x)))⁻¹ • V x
  let A := F (b 0)
  let B := F (b 1)
  let C := F (b 2)
  have hv (i : Fin 3) : e.symm (aAu i) = F (b i) :=
    kRa F b i
  have hsrc (i : Fin 3) : F (b i) ∈ e.source := by
    rw [← hv]
    apply e.map_target
    apply fby F b hsource
    fin_cases i <;> norm_num [aAu]
  let e₁ := Q.first
  let e₂ := Q.second
  have ha (x : S) (hx : x ∈ e.source) :
      e₁ x = (Real.sqrt (g.inner x (X x) (X x)))⁻¹ • X x := Q.aligned x hx
  have hgb := D.taH e
    (ce0 F b hFi)
    (cyV F b hF)
    Q.fbk Q.fF1 Q.dNH Q.dNI Q.orthogonal
    (fby F b hsource) Q.positive Q.aligned
  have hB : Real.arccos (g.inner B (e₁ B) (W B)) =
      Real.pi - g.agT B (-X B) (V B) := by
    rw [ha B (hsrc 1), g.cPh]
    change g.agT B (X B) (V B) = _
    ring
  have hC : Real.arccos (g.inner C (W C) (-T C)) =
      Real.pi - g.agT C (-Y C) (-V C) := by
    rw [g.jlS, g.cYY C (Y C) (V C)]
    simp only [T, W, RiemannianMetric.agT, map_neg, Real.arccos_neg]
  have hA : Real.arccos (g.inner A (-T A) (e₁ A)) =
      Real.pi - g.agT A (X A) (Y A) := by
    rw [ha A (hsrc 0), g.cYY A (X A) (Y A)]
    simp only [T, X, RiemannianMetric.agT, map_neg, neg_apply, Real.arccos_neg]
  have hang := tbB g F b hF hFi hsource
  change (∑ i : Fin 3, au8 g F b i) =
    g.agT A (X A) (Y A) + g.agT B (-X B) (V B) +
      g.agT C (-Y C) (-V C) at hang
  have hsum : (∑ i : Fin 3, (Real.pi - au8 g F b i)) =
      Real.arccos (g.inner B (e₁ B) (W B)) +
      Real.arccos (g.inner C (W C) (-T C)) +
      Real.arccos (g.inner A (-T A) (e₁ A)) := by
    rw [Finset.sum_sub_distrib, hang, hA, hB, hC]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hsum]
  dsimp only at hgb
  rw [kQ1 F b] at hgb
  have hv0 : e.symm (0, 0) = A := hv 0
  have hv1 : e.symm (1, 0) = B := hv 1
  have hv2 : e.symm (0, 1) = C := hv 2
  rw [hv0, hv1, hv2] at hgb
  exact hgb
end PoincareMT.aO
end
section
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT
variable {S : Type*} [Qb S]
  [Qd (Qa ℝ (Fin 2)) S] [Qe (𝓡 2) ∞ S]
theorem RiemannianMetric.kQH
    (g : RiemannianMetric 2 S) (x : S) (v w : Qc (𝓡 2) x)
    (h : ∀ a : ℝ, w ≠ a • v) : g.agT x v w ∈ Ioo 0 Real.pi := by
  let : Bundle.RiemannianBundle (Qc (𝓡 2) : S → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hang : g.agT x v w = InnerProductGeometry.angle v w := by
    unfold RiemannianMetric.agT InnerProductGeometry.angle
    change Real.arccos (inner ℝ
      ((Real.sqrt (inner ℝ v v))⁻¹ • v) ((Real.sqrt (inner ℝ w w))⁻¹ • w)) = _
    simp only [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _),
      real_inner_smul_left, inner_smul_right, mul_inv_rev, div_eq_mul_inv]
    congr 1
    ring
  rw [hang]
  constructor
  · apply lt_of_le_of_ne (InnerProductGeometry.angle_nonneg _ _)
    intro heq
    obtain ⟨_, a, _, ha⟩ := InnerProductGeometry.angle_eq_zero_iff.mp heq.symm
    exact h a ha
  · apply lt_of_le_of_ne (InnerProductGeometry.angle_le_pi _ _)
    intro heq
    obtain ⟨_, a, _, ha⟩ := InnerProductGeometry.angle_eq_pi_iff.mp heq
    exact h a ha
namespace Topology.Surface
theorem n3l
    (g : RiemannianMetric 2 S)
    (F : Qk (Qa ℝ (Fin 2)) S)
    (c : Qu (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (hF : Qf (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qf (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hc : c 0 ∈ F.source) :
    g.agT (F (c 0))
      ((mfderiv (𝓡 2) (𝓡 2) F (c 0)) (c 1 - c 0))
      ((mfderiv (𝓡 2) (𝓡 2) F (c 0)) (c 2 - c 0)) ∈ Ioo 0 Real.pi := by
  apply g.kQH
  intro a ha
  have hD : F.MDifferentiable (𝓡 2) (𝓡 2) :=
    ⟨hF.mdifferentiableOn (by simp), hFi.mdifferentiableOn (by simp)⟩
  have heq : c 2 - c 0 = a • (c 1 - c 0) := by
    apply hD.mfderiv_injective hc
    exact ha.trans (map_smul (mfderiv (𝓡 2) (𝓡 2) F (c 0)) a (c 1 - c 0)).symm
  have h := congrArg (c.coord 2).linear heq
  have hval (i : Fin 3) : (c.coord 2).linear (c i - c 0) = c.coord 2 (c i) - c.coord 2 (c 0) :=
    (c.coord 2).linearMap_vsub _ _
  rw [map_smul, hval 2, hval 1] at h
  norm_num [AffineBasis.coord_apply, Fin.ext_iff] at h
omit [Qe (𝓡 2) ∞ S] in
theorem s8C
    (F : Qk (Qa ℝ (Fin 2)) S)
    (b : Qu (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (hF : Qf (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qf (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hb : convexHull ℝ (range b) ⊆ F.source)
    {i j k : Fin 3} (hik : i ≠ k) (hjk : j ≠ k) (a : ℝ) :
    anp F b i k ≠ a • anp F b i j := by
  intro h
  rw [bzY F b hF hb,
    bzY F b hF hb] at h
  have hD : F.MDifferentiable (𝓡 2) (𝓡 2) :=
    ⟨hF.mdifferentiableOn (by simp), hFi.mdifferentiableOn (by simp)⟩
  have heq : b k - b i = a • (b j - b i) := by
    apply hD.mfderiv_injective (hb (subset_convexHull ℝ _ (mem_range_self i)))
    dsimp only [TangentSpace] at h ⊢
    exact h.trans (map_smul (mfderiv (𝓡 2) (𝓡 2) F (b i)) a (b j - b i)).symm
  have hc := congrArg (b.coord k).linear heq
  have hval (m : Fin 3) : (b.coord k).linear (b m - b i) = b.coord k (b m) - b.coord k (b i) :=
    (b.coord k).linearMap_vsub (b m) (b i)
  rw [map_smul, hval k, hval j, b.coord_apply_eq,
    b.coord_apply_ne hik.symm, b.coord_apply_ne hjk.symm] at hc
  norm_num at hc
theorem jlm
    (g : RiemannianMetric 2 S)
    (F : Qk (Qa ℝ (Fin 2)) S)
    (b : Qu (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (hF : Qf (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qf (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hb : convexHull ℝ (range b) ⊆ F.source) (i : Fin 3) :
    au8 g F b i ∈ Ioo 0 Real.pi := by
  apply g.kQH
  apply s8C F b hF hFi hb
  · exact (Fin.succAbove_ne i 1).symm
  · exact (Fin.succAbove_right_injective.ne (by decide : (0 : Fin 2) ≠ 1))
end Topology.Surface
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle
namespace PoincareMT.Topology.Surface
variable {S : Type*} [Qb S]
  [Qd (Qa ℝ (Fin 2)) S] [Qe (𝓡 2) ∞ S]
omit [Qe (𝓡 2) ∞ S] in
theorem kQL
    (F : Qk (Qa ℝ (Fin 2)) S)
    (b : Qu (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (e : Fin 3 ≃ Fin 3) (i j : Fin 3) :
    anp F (b.reindex e) i j =
      anp F b (e.symm i) (e.symm j) := rfl
private theorem tdD (e : Fin 3 ≃ Fin 3) (i : Fin 3) :
    (e.symm (i.succAbove 0) = (e.symm i).succAbove 0 ∧
      e.symm (i.succAbove 1) = (e.symm i).succAbove 1) ∨
    (e.symm (i.succAbove 0) = (e.symm i).succAbove 1 ∧
      e.symm (i.succAbove 1) = (e.symm i).succAbove 0) := by
  have h0 : e.symm (i.succAbove 0) ≠ e.symm i :=
    fun h => Fin.succAbove_ne i 0 (e.symm.injective h)
  have h1 : e.symm (i.succAbove 1) ≠ e.symm i :=
    fun h => Fin.succAbove_ne i 1 (e.symm.injective h)
  obtain ⟨u, hu⟩ := Fin.exists_succAbove_eq h0
  obtain ⟨v, hv⟩ := Fin.exists_succAbove_eq h1
  have huv : u ≠ v := by
    intro huv
    have h := hu.symm.trans (huv ▸ hv)
    exact (by decide : (0 : Fin 2) ≠ 1)
      (Fin.succAbove_right_injective (e.symm.injective h))
  fin_cases u <;> fin_cases v <;> simp_all
theorem jlY (g : RiemannianMetric 2 S)
    (F : Qk (Qa ℝ (Fin 2)) S)
    (b : Qu (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (e : Fin 3 ≃ Fin 3) (i : Fin 3) :
    au8 g F (b.reindex e) i =
      au8 g F b (e.symm i) := by
  simp only [au8, kQL, AffineBasis.reindex_apply]
  rcases tdD e i with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [h0, h1]
  · rw [h0, h1]
    exact g.cYY _ _ _
end PoincareMT.Topology.Surface
end
section
open Set
open scoped Manifold ContDiff Bundle Matrix
open Poincare.Topology.Plane.Triangles Poincare.Topology.Plane.anf
namespace PoincareMT.Topology.Surface
private theorem tbh
    (b : Qu (Fin 3) ℝ (Qa ℝ (Fin 2)))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (i : Bool) :
    AffineIndependent ℝ (if i then ![b 0, AffineMap.lineMap (b 1) (b 2) t, b 2]
      else ![b 0, b 1, AffineMap.lineMap (b 1) (b 2) t]) := by
  let u : Qu (Fin 3) ℝ (Qa ℝ (Fin 2)) := afS zero_lt_one
  let E := b4X u b u.ind b.ind
  have href : AffineIndependent ℝ
      (if i then ![u 0, AffineMap.lineMap (u 1) (u 2) t, u 2]
        else ![u 0, u 1, AffineMap.lineMap (u 1) (u 2) t]) := by
    cases i <;> apply fF6
    · simpa [u, AffineMap.lineMap_apply] using ht.1.ne'
    · simpa [u, AffineMap.lineMap_apply, sub_eq_add_neg, add_comm] using
        (sub_pos.mpr ht.2).ne'
  have h := href.map' E.toAffineMap E.injective
  convert h using 1
  funext k
  cases i <;> fin_cases k <;>
    simp [E]
noncomputable def c8q
    (b : Qu (Fin 3) ℝ (Qa ℝ (Fin 2)))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (i : Bool) :
    Qu (Fin 3) ℝ (Qa ℝ (Fin 2)) :=
  a9Z
    (if i then ![b 0, AffineMap.lineMap (b 1) (b 2) t, b 2]
      else ![b 0, b 1, AffineMap.lineMap (b 1) (b 2) t]) (tbh b ht i)
@[simp] theorem kQ9
    (b : Qu (Fin 3) ℝ (Qa ℝ (Fin 2)))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (i : Bool) (k : Fin 3) :
    c8q b ht i k =
      (if i then ![b 0, AffineMap.lineMap (b 1) (b 2) t, b 2]
        else ![b 0, b 1, AffineMap.lineMap (b 1) (b 2) t]) k := rfl
theorem hq6
    (b : Qu (Fin 3) ℝ (Qa ℝ (Fin 2)))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (i : Bool) :
    convexHull ℝ (range (c8q b ht i)) ⊆ convexHull ℝ (range b) := by
  apply convexHull_min _ (convex_convexHull ℝ (range b))
  rintro _ ⟨k, rfl⟩
  have hv (j : Fin 3) := subset_convexHull ℝ (range b) (mem_range_self j)
  have hq := (convex_convexHull ℝ (range b)).lineMap_mem (hv 1) (hv 2) (Ioo_subset_Icc_self ht)
  cases i <;> fin_cases k <;> first | exact hv 0 | exact hv 1 | exact hv 2 | exact hq
section tbi
variable {S : Type*} [Qb S]
  [Qd (Qa ℝ (Fin 2)) S] [Qe (𝓡 2) ∞ S]
  (g : RiemannianMetric 2 S)
  (F : Qk (Qa ℝ (Fin 2)) S)
  (b l r : Qu (Fin 3) ℝ (Qa ℝ (Fin 2)))
  (hF : Qf (𝓡 2) (𝓡 2) ∞ F F.source)
  (hFi : Qf (𝓡 2) (𝓡 2) ∞ F.symm F.target)
  (hb : convexHull ℝ (range b) ⊆ F.source)
  (hl : convexHull ℝ (range l) ⊆ F.source)
  (hr : convexHull ℝ (range r) ⊆ F.source)
  {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
  (hl0 : l 0 = b 0) (hl1 : l 1 = b 1)
  (hl2 : l 2 = AffineMap.lineMap (b 1) (b 2) t)
  (hr0 : r 0 = b 0) (hr1 : r 1 = l 2) (hr2 : r 2 = b 2)
include hF hFi hb hl hr ht hl0 hl1 hl2 hr0 hr1 hr2
theorem tbj :
    au8 g F l 0 + au8 g F r 0 =
      au8 g F b 0 := by
  let L := mfderiv (𝓡 2) (𝓡 2) F (b 0)
  have hne := cPg F l hF hFi hl
    (i := 0) (j := 2) (by decide)
  dsimp only [TangentSpace] at hne ⊢
  rw [bzY F l hF hl, hl0, hl2] at hne
  have hv : AffineMap.lineMap (b 1) (b 2) t - b 0 =
      (1 - t) • (b 1 - b 0) + t • (b 2 - b 0) := by
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    module
  rw [hv, map_add, map_smul, map_smul] at hne
  have hangle := g.jlO (F (b 0))
    (L (b 1 - b 0)) (L (b 2 - b 0)) (sub_nonneg.mpr ht.2.le) ht.1.le hne
  change g.agT (F (l 0)) (anp F l 0 1)
      (anp F l 0 2) +
    g.agT (F (r 0)) (anp F r 0 1)
      (anp F r 0 2) =
    g.agT (F (b 0)) (anp F b 0 1)
      (anp F b 0 2)
  simp only [bzY F l hF hl,
    bzY F r hF hr,
    bzY F b hF hb, hl0, hl1, hr0, hr1, hr2, hl2,
    hv, map_add, map_smul]
  rw [hl0, hr0]
  exact hangle.symm
omit hFi hb in
theorem tbk :
    au8 g F l 2 + au8 g F r 1 = Real.pi := by
  let q := l 2
  let L := mfderiv (𝓡 2) (𝓡 2) F q
  have hleft : b 1 - q = -t • (b 2 - b 1) := by
    dsimp only [q]
    rw [hl2]
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    module
  have hright : b 2 - q = (1 - t) • (b 2 - b 1) := by
    dsimp only [q]
    rw [hl2]
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    module
  change g.agT (F (l 2)) (anp F l 2 0)
      (anp F l 2 1) +
    g.agT (F (r 1)) (anp F r 1 0)
      (anp F r 1 2) = _
  simp only [bzY F l hF hl,
    bzY F r hF hr, hl0, hl1, hr0, hr1, hr2]
  rw [hr1]
  change g.agT (F q) (L (b 0 - q)) (L (b 1 - q)) +
    g.agT (F q) (L (b 0 - q)) (L (b 2 - q)) = _
  rw [hleft, hright, map_smul, map_smul, neg_smul,
    g.eJQ, g.cPf _ _ _ ht.1,
    g.cPf _ _ _ (sub_pos.mpr ht.2)]
  ring
end tbi
variable {S : Type*} [Qb S]
  [Qd (Qa ℝ (Fin 2)) S] [Qe (𝓡 2) ∞ S]
theorem tbl (g : RiemannianMetric 2 S)
    (F : Qk (Qa ℝ (Fin 2)) S)
    (b : Qu (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (hF : Qf (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qf (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hb : convexHull ℝ (range b) ⊆ F.source)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (au8 g F (c8q b ht false) 0 +
      au8 g F (c8q b ht true) 0 =
        au8 g F b 0) ∧
    (au8 g F (c8q b ht false) 2 +
      au8 g F (c8q b ht true) 1 = Real.pi) := by
  have hl := (hq6 b ht false).trans hb
  have hr := (hq6 b ht true).trans hb
  exact ⟨tbj g F b _ _ hF hFi hb hl hr ht
      rfl rfl rfl rfl rfl rfl,
    tbk g F b _ _ hF hl hr ht rfl rfl rfl rfl rfl rfl⟩
theorem tbm (g : RiemannianMetric 2 S)
    (F : Qk (Qa ℝ (Fin 2)) S)
    (b : Qu (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (hF : Qf (𝓡 2) (𝓡 2) ∞ F F.source)
    (hb : convexHull ℝ (range b) ⊆ F.source)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    au8 g F (c8q b ht false) 1 =
        au8 g F b 1 ∧
      au8 g F (c8q b ht true) 2 =
        au8 g F b 2 := by
  have hl := (hq6 b ht false).trans hb
  have hr := (hq6 b ht true).trans hb
  have hv1 : AffineMap.lineMap (b 1) (b 2) t - b 1 = t • (b 2 - b 1) := by
    simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  have hv2 : AffineMap.lineMap (b 1) (b 2) t - b 2 = (1 - t) • (b 1 - b 2) := by
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    module
  constructor
  · change g.agT (F (b 1))
      (anp F (c8q b ht false) 1 0)
      (anp F (c8q b ht false) 1 2) =
      g.agT (F (b 1)) (anp F b 1 0)
        (anp F b 1 2)
    simp only [bzY F _ hF hl,
      bzY F b hF hb, kQ9]
    change g.agT (F (b 1)) (mfderiv (𝓡 2) (𝓡 2) F (b 1) (b 0 - b 1))
      (mfderiv (𝓡 2) (𝓡 2) F (b 1) (AffineMap.lineMap (b 1) (b 2) t - b 1)) = _
    rw [hv1, map_smul, g.cPf _ _ _ ht.1]
  · change g.agT (F (b 2))
      (anp F (c8q b ht true) 2 0)
      (anp F (c8q b ht true) 2 1) =
      g.agT (F (b 2)) (anp F b 2 0)
        (anp F b 2 1)
    simp only [bzY F _ hF hr,
      bzY F b hF hb, kQ9]
    change g.agT (F (b 2)) (mfderiv (𝓡 2) (𝓡 2) F (b 2) (b 0 - b 2))
      (mfderiv (𝓡 2) (𝓡 2) F (b 2) (AffineMap.lineMap (b 1) (b 2) t - b 2)) = _
    rw [hv2, map_smul, g.cPf _ _ _ (sub_pos.mpr ht.2)]
end PoincareMT.Topology.Surface
end
section
noncomputable section
open Set Metric Filter TopologicalSpace
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.ahp
open Poincare.Geometry.Manifold.ahV
private abbrev E1 := Qa Real (Fin 1)
private abbrev E2 := Qa Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : Qa Real (Fin 3)) 1
local notation "Iprod" => ModelWithCorners.prod (𝓡 1) 𝓘(Real, Real)
local notation "IR2" => 𝓘(Real, Real × Real)
private instance : Fact (Module.finrank Real E2 = 1 + 1) := ⟨by simp⟩
private theorem zMp
    {G : Real × Real -> S2} {s : Set (Real × Real)} (hs : IsOpen s)
    (hG : Qf IR2 (𝓡 2) ∞ G s) (hinj : InjOn G s)
    (hbij : ∀ z ∈ s, Function.Bijective (mfderiv IR2 (𝓡 2) G z)) :
    ∃ e : Qk (Real × Real) S2,
      e.source = s ∧ (e : Real × Real -> S2) = G ∧
      Qf IR2 (𝓡 2) ∞ e e.source ∧
      Qf (𝓡 2) IR2 ∞ e.symm e.target := by
  let U : Opens (Real × Real) := ⟨s, hs⟩
  have hGu : Qj IR2 (𝓡 2) ∞ (fun z : U => G z) := by
    intro z
    exact (hG.contMDiffAt (hs.mem_nhds z.property)).comp z (contMDiff_subtype_val z)
  have hbu (z : U) : Function.Bijective (mfderiv IR2 (𝓡 2) (fun w : U => G w) z) := by
    rw [djr U G
      ((hG.contMDiffAt (hs.mem_nhds z.property)).mdifferentiableAt (by simp))]
    exact hbij z z.property
  have hopen : IsOpenMap (fun z : U => G z) := by
    apply IsOpenMap.of_nhds_le
    intro z
    exact (Poincare.Geometry.Manifold.fCp
      (hGu z) (hbu z)).ge
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict
    (hinj.toPartialEquiv G s) hG.continuousOn hopen hs
  refine ⟨e, rfl, rfl, hG, ?_⟩
  intro y hy
  have hx : e.symm y ∈ s := e.map_target hy
  have hleft : ∀ᶠ z in 𝓝 (e.symm y), e.symm (G z) = z := by
    filter_upwards [hs.mem_nhds hx] with z hz
    exact e.left_inv hz
  have hInv := Poincare.Geometry.Manifold.gkx
    (hG.contMDiffAt (hs.mem_nhds hx)) (hbij _ hx) hleft
  rw [show G (e.symm y) = y from e.right_inv hy] at hInv
  exact hInv.contMDiffWithinAt
theorem zMa
    {H : S2 -> Real} (hH : Qj (𝓡 2) 𝓘(Real, Real) ∞ H)
    (c : Real) (hreg : ∀ q, H q = c -> mfderiv (𝓡 2) 𝓘(Real, Real) H q ≠ 0)
    (p : S2) (hp : H p = c) (γ : Real -> S2)
    (hγ : Qj 𝓘(Real, Real) (𝓡 2) ∞ γ) (cQW : Function.Injective γ)
    (fqS : ∀ t, Function.Injective (mfderiv 𝓘(Real, Real) (𝓡 2) γ t))
    (hγC : range γ ⊆ connectedComponentIn (H ⁻¹' {c}) p) :
    ∃ ε : Real, 0 < ε ∧ ∃ e : Qk (Real × Real) S2,
      e.source = univ ×ˢ Ioo (-ε) ε ∧
      Qf IR2 (𝓡 2) ∞ e e.source ∧
      Qf (𝓡 2) IR2 ∞ e.symm e.target ∧
      (∀ s, e (s, 0) = γ s) ∧
      ∀ s t, t ∈ Ioo (-ε) ε -> H (e (s, t)) = c + t := by
  obtain ⟨ε, hε, F, hFs, hF, hFi, ju, agO⟩ :=
    qtT hH c hreg p hp
  have hs0 (q : S1) : (q, (0 : Real)) ∈ F.source := by
    rw [hFs]
    exact ⟨mem_univ _, by constructor <;> linarith⟩
  have muM (s : Real) : γ s ∈ F.target := by
    obtain ⟨q, hq⟩ := agO.symm ▸ hγC (mem_range_self s)
    rw [← hq]
    exact F.map_source (hs0 q)
  let k : Real -> S1 := fun s => (F.symm (γ s)).1
  have hpair (s : Real) : F.symm (γ s) = (k s, 0) := by
    obtain ⟨q, hq⟩ := agO.symm ▸ hγC (mem_range_self s)
    apply Prod.ext
    · rfl
    · rw [← hq, F.left_inv (hs0 q)]
  have wL (s : Real) : F (k s, 0) = γ s := by
    rw [← hpair s, F.right_inv (muM s)]
  have hk : Qj 𝓘(Real, Real) (𝓡 1) ∞ k := by
    intro s
    exact contMDiffAt_fst.comp s
      ((hFi.contMDiffAt (F.open_target.mem_nhds (muM s))).comp s (hγ s))
  have hki : Function.Injective k := by
    intro s t hst
    apply cQW
    rw [← wL s, ← wL t, hst]
  have hkd (s : Real) : Function.Injective (mfderiv 𝓘(Real, Real) (𝓡 1) k s) := by
    have heq : γ = F ∘ (fun s => (k s, (0 : Real))) := funext fun s => (wL s).symm
    have hdγ := fqS s
    rw [heq, mfderiv_comp s
      ((hF.contMDiffAt (F.open_source.mem_nhds (hs0 (k s)))).mdifferentiableAt (by simp))
      (((hk.prodMk contMDiff_const) s).mdifferentiableAt (by simp)),
      mfderiv_prodMk (hk.mdifferentiable (by simp) s) mdifferentiableAt_const,
      mfderiv_const] at hdγ
    intro u v huv
    apply hdγ
    exact congrArg (mfderiv Iprod (𝓡 2) F (k s, 0)) (Prod.ext huv rfl)
  let Q : Real × Real -> S1 × Real := Prod.map k id
  have hQ : Qj IR2 Iprod ∞ Q := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hk.prodMap (contMDiff_id (I := 𝓘(Real, Real)))
  have hQi : Function.Injective Q := by
    intro z w hzw
    change (k z.1, z.2) = (k w.1, w.2) at hzw
    have hh := Prod.mk.inj hzw
    exact Prod.ext (hki hh.1) hh.2
  have hQd (z : Real × Real) : Function.Bijective (mfderiv IR2 Iprod Q z) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    dsimp only [Q]
    rw [mfderiv_prodMap (hk.mdifferentiable (by simp) z.1) mdifferentiableAt_id, mfderiv_id]
    have hsurj : Function.Surjective (mfderiv 𝓘(Real, Real) (𝓡 1) k z.1) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (V := Real) (V₂ := E1) (by simp)).mp (hkd z.1)
    constructor
    · intro u v huv
      change (mfderiv 𝓘(Real, Real) (𝓡 1) k z.1 u.1, u.2) =
        (mfderiv 𝓘(Real, Real) (𝓡 1) k z.1 v.1, v.2) at huv
      exact Prod.ext (hkd z.1 (Prod.mk.inj huv).1) (Prod.mk.inj huv).2
    · rintro ⟨u, v⟩
      obtain ⟨w, hw⟩ := hsurj u
      exact ⟨(w, v), Prod.ext hw rfl⟩
  let s : Set (Real × Real) := univ ×ˢ Ioo (-ε) ε
  have hs : IsOpen s := isOpen_univ.prod isOpen_Ioo
  have hQs : MapsTo Q s F.source := by
    intro z hz
    rw [hFs]
    exact ⟨mem_univ _, hz.2⟩
  have hG : Qf IR2 (𝓡 2) ∞ (F ∘ Q) s := hF.comp hQ.contMDiffOn hQs
  have hGi : InjOn (F ∘ Q) s := by
    intro z hz w hw heq
    exact hQi (F.injOn (hQs hz) (hQs hw) heq)
  have hFd : F.MDifferentiable Iprod (𝓡 2) :=
    ⟨hF.mdifferentiableOn (by simp), hFi.mdifferentiableOn (by simp)⟩
  have hGd (z : Real × Real) (hz : z ∈ s) :
      Function.Bijective (mfderiv IR2 (𝓡 2) (F ∘ Q) z) := by
    rw [mfderiv_comp z (hFd.mdifferentiableAt (hQs hz)) (hQ.mdifferentiable (by simp) z)]
    exact (hFd.mfderiv_bijective (hQs hz)).comp (hQd z)
  obtain ⟨e, hes, heq, he, hei⟩ :=
    zMp hs hG hGi hGd
  refine ⟨ε, hε, e, hes, he, hei, ?_, ?_⟩
  · intro t
    rw [heq]
    exact wL t
  · intro u t ht
    rw [heq]
    exact ju (k u) t ht
end Poincare.Manifold.kG.ahp
end
end
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E1 := Qa Real (Fin 1)
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
local notation "Iprod" => ModelWithCorners.prod (𝓡 1) 𝓘(Real, Real)
theorem qt0
    (F : Qk (S1 × Real) S2) {a b c : Real}
    (hFs : F.source = univ ×ˢ Ioo a b)
    (hF : Qf Iprod (𝓡 2) ∞ F F.source)
    (hFi : Qf (𝓡 2) Iprod ∞ F.symm F.target)
    {h : S2 -> Real} (ju : ∀ q t, t ∈ Ioo a b -> h (F (q, t)) = t)
    (hc : c ∈ Ioo a b)
    (γ : S1 -> S2) (hγ : Qj (𝓡 1) (𝓡 2) ∞ γ)
    (hinj : ∀ q, Function.Injective (mfderiv (𝓡 1) (𝓡 2) γ q))
    (htarget : range γ ⊆ F.target) (zIR : ∀ q, h (γ q) = c) :
    range γ = range (fun q : S1 => F (q, c)) := by
  let : Qo S1 := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (E := E2) (by rw [← Module.finrank_eq_rank]; norm_num)
      0 zero_le_one)
  let k : S1 -> S1 := fun q => (F.symm (γ q)).1
  have aae : Qj (𝓡 1) Iprod ∞ (fun q => F.symm (γ q)) := by
    intro q
    exact (hFi.contMDiffAt (F.open_target.mem_nhds (htarget (mem_range_self q)))).comp q (hγ q)
  have hk : Qj (𝓡 1) (𝓡 1) ∞ k := contMDiff_fst.comp aae
  have kJ (q : S1) : (F.symm (γ q)).2 = c := by
    have hs := F.map_target (htarget (mem_range_self q))
    rw [hFs] at hs
    have hh := ju (F.symm (γ q)).1 (F.symm (γ q)).2 hs.2
    rw [F.right_inv (htarget (mem_range_self q)), zIR] at hh
    exact hh.symm
  have xg (q : S1) : F (k q, c) = γ q := by
    rw [← kJ q]
    exact F.right_inv (htarget (mem_range_self q))
  have hsource (q : S1) : (k q, c) ∈ F.source := by
    rw [hFs]
    exact ⟨mem_univ _, hc⟩
  have zIS (q : S1) : Function.Bijective (mfderiv (𝓡 1) (𝓡 1) k q) := by
    have hkd := (hk q).mdifferentiableAt (by simp)
    have hconst : Qy (𝓡 1) 𝓘(Real, Real) (fun _ : S1 => c) q :=
      mdifferentiableAt_const
    have by6 := hkd.prodMk hconst
    have hchain := mfderiv_comp q
      ((hF.contMDiffAt (F.open_source.mem_nhds (hsource q))).mdifferentiableAt (by simp)) by6
    have heq : (F ∘ fun p : S1 => (k p, c)) = γ := funext xg
    rw [heq, mfderiv_prodMk hkd hconst, mfderiv_const] at hchain
    have hki : Function.Injective (mfderiv (𝓡 1) (𝓡 1) k q) := by
      intro u w huw
      apply hinj q
      rw [hchain]
      change mfderiv Iprod (𝓡 2) F (k q, c) (mfderiv (𝓡 1) (𝓡 1) k q u, 0) =
        mfderiv Iprod (𝓡 2) F (k q, c) (mfderiv (𝓡 1) (𝓡 1) k q w, 0)
      rw [huw]
    exact ⟨hki, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (V := E1) (V₂ := E1) rfl).mp hki⟩
  have hsurj := Poincare.Geometry.Manifold.nL7 hk zIS
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨k q, xg q⟩
  · rintro ⟨q, rfl⟩
    obtain ⟨u, hu⟩ := hsurj q
    exact ⟨u, (xg u).symm.trans (congrArg (fun z => F (z, c)) hu)⟩
end Poincare.Manifold.kG
end
end
