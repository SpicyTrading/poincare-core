/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Data.Set.Finite.List
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Topology.Order.IsLUB
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Sequences
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import PoincareCore.Part074
import PoincareCore.Part073
import PoincareCore.Part075
import PoincareCore.Part076
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TangentSpace
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => ContMDiffOn
local notation:max "Qe" => ChartedSpace
local notation:max "Qf" => IsManifold
local notation:max "Qg" => DifferentiableAt
local notation:max "Qh" => IsCompact
local notation:max "Qi" => MeasurableSpace
local notation:max "Qj" => ContDiffAt
local notation:max "Ql" => HasDerivAt
local notation:max "Qm" => NormedAddCommGroup
local notation:max "Qn" => OpenPartialHomeomorph
local notation:max "Qo" => MeasurableSet
local notation:max "Qp" => TendstoUniformlyOn
local notation:max "Qq" => ContinuousOn
local notation:max "Qr" => BorelSpace
local notation:max "Qs" => Continuous
local notation:max "Qt" => ConnectedSpace
local notation:max "Qu" => NormedSpace
local notation:max "Qv" => Diffeomorph
local notation:max "Qw" => ContDiffOn
local notation:max "Qx" => ContMDiff
local notation:max "Qy" => ContDiff
local notation:max "Qz" => MDifferentiableAt
local notation:max "Ja" => IntervalIntegrable
local notation:max "Jb" => HasCompactSupport
local notation:max "Jc" => IsContinuousRiemannianBundle
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
set_option maxHeartbeats 1800000
open scoped Manifold ContDiff Bundle Topology
open Set
universe u
namespace PoincareMT.bY.Local
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
section v5o
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 800000
open scoped BigOperators
open Bundle Manifold Filter
theorem o3h
    {n : ℕ} {M : Type u} [Qc M]
    [Qe (Qa ℝ (Fin n)) M]
    [Qf (𝓡 n) ∞ M]
    {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (F : bY n M (Ico 0 T))
    (G : bY n M (Ico T (T + δ)))
    (qO : ∀ x0 : M,
      let V := Qa ℝ (Fin n)
      let c := chartAt V x0
      let e := trivializationAt V (Qb (𝓡 n)) x0
      let E := e.localFrame (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      let f := fun (s : ℝ) (i j : Fin n) (z : V) =>
        (F.metric s).inner (c.symm z) (E i (c.symm z)) (E j (c.symm z))
      let g := fun (i j : Fin n) (z : V) =>
        (G.metric T).inner (c.symm z) (E i (c.symm z)) (E j (c.symm z))
      ∀ q : ℕ, ∀ K : Set V, Qh K → K ⊆ c.target →
        ∀ i j : Fin n,
          Qp (fun s z => iteratedFDeriv ℝ q (f s i j) z)
            (iteratedFDeriv ℝ q (g i j)) (𝓝[<] T) K) :
    ∃ H : bY n M (Ico 0 (T + δ)),
      EqOn F.metric H.metric (Ico 0 T) ∧
      EqOn G.metric H.metric (Ico T (T + δ)) := by
  classical
  let V := Qa ℝ (Fin n)
  let data : ℝ → Σ h : RiemannianMetric n M, aO h :=
    fun t => if t < T then ⟨F.metric t, F.connection t⟩ else ⟨G.metric t, G.connection t⟩
  let g : ℝ → RiemannianMetric n M := fun t => (data t).1
  let D : (t : ℝ) → aO (g t) := fun t => (data t).2
  have hgl (t : ℝ) (ht : t < T) : g t = F.metric t := by simp only [g, data, if_pos ht]
  have hgr (t : ℝ) (ht : T ≤ t) : g t = G.metric t := by
    simp only [g, data, if_neg (not_lt.mpr ht)]
  have hDl (t : ℝ) (ht : t < T) (x : M) (v w : Qb (𝓡 n) x) :
      (D t).e4 x v w = (F.connection t).e4 x v w := by
    exact congrArg (fun p : Σ h : RiemannianMetric n M, aO h =>
      p.2.e4 x v w)
      (show data t = ⟨F.metric t, F.connection t⟩ by simp only [data, if_pos ht])
  have hDr (t : ℝ) (ht : T ≤ t) (x : M) (v w : Qb (𝓡 n) x) :
      (D t).e4 x v w = (G.connection t).e4 x v w := by
    exact congrArg (fun p : Σ h : RiemannianMetric n M, aO h =>
      p.2.e4 x v w)
      (show data t = ⟨G.metric t, G.connection t⟩ by simp only [data, if_neg (not_lt.mpr ht)])
  have lC {J : Set ℝ} (a : ℝ → RiemannianMetric n M)
      (ha : RiemannianMetric.ahF a J) (x0 : M) :
      let c := chartAt V x0
      let e := trivializationAt V (Qb (𝓡 n)) x0
      let E := e.localFrame (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      ∀ i j : Fin n, Qw ℝ ∞
        (fun p : ℝ × V => (a p.1).inner (c.symm p.2)
          (E i (c.symm p.2)) (E j (c.symm p.2))) (J ×ˢ c.target) := by
    let c := chartAt V x0
    let e := trivializationAt V (Qb (𝓡 n)) x0
    let cb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let E := e.localFrame cb
    dsimp only
    intro i j
    have hE (k : Fin n) : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞
        (T% (E k)) e.baseSet := e.contMDiffOn_localFrame_baseSet (I := 𝓡 n) ∞ cb k
    have hc : Qd (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
        (fun p : ℝ × V => (p.1, c.symm p.2)) (J ×ˢ c.target) :=
      contMDiffOn_fst.prodMk ((contMDiffOn_chart_symm (I := 𝓡 n) (n := ∞)
        (x := x0)).comp contMDiffOn_snd (fun _ hp => hp.2))
    have hh := (contMDiffOn_family_metric_pair ha (E i) (E j) (hE i) (hE j)).comp hc
      (fun p hp => ⟨hp.1, by
        simpa only [e, TangentBundle.trivializationAt_baseSet] using c.map_target hp.2⟩)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hh
    exact hh.contDiffOn
  have hmid (x0 : M) :
      let c := chartAt V x0
      let e := trivializationAt V (Qb (𝓡 n)) x0
      let E := e.localFrame (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      ∀ i j : Fin n, Qw ℝ ∞
        (fun p : ℝ × V => (g p.1).inner (c.symm p.2)
          (E i (c.symm p.2)) (E j (c.symm p.2)))
        (Ioo (T / 2) (T + δ) ×ˢ c.target) := by
    let c := chartAt V x0
    let e := trivializationAt V (Qb (𝓡 n)) x0
    let cb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let E := e.localFrame cb
    let a := fun (t : ℝ) (i : Fin n × Fin n) (z : V) =>
      (F.metric t).inner (c.symm z) (E i.1 (c.symm z)) (E i.2 (c.symm z))
    let b := fun (t : ℝ) (i : Fin n × Fin n) (z : V) =>
      (G.metric t).inner (c.symm z) (E i.1 (c.symm z)) (E i.2 (c.symm z))
    let f := fun (i : Fin n × Fin n) (t : ℝ) (z : V) =>
      (g t).inner (c.symm z) (E i.1 (c.symm z)) (E i.2 (c.symm z))
    let r := fun (i : Fin n × Fin n) (t : ℝ) (z : V) =>
      -2 * (D t).e4 (c.symm z) (E i.1 (c.symm z)) (E i.2 (c.symm z))
    have hfl (i : Fin n × Fin n) (t : ℝ) (ht : t < T) : f i t = a t i := by
      funext z
      dsimp only [f, a]
      rw [hgl t ht]
    have hfr (i : Fin n × Fin n) (t : ℝ) (ht : T ≤ t) : f i t = b t i := by
      funext z
      dsimp only [f, b]
      rw [hgr t ht]
    have o9u (i : Fin n × Fin n) : Qw ℝ ∞
        (fun p : ℝ × V => a p.1 i p.2) (Ico 0 T ×ˢ c.target) :=
      lC F.metric F.smooth x0 i.1 i.2
    have o9v (i : Fin n × Fin n) : Qw ℝ ∞
        (fun p : ℝ × V => b p.1 i p.2) (Ico T (T + δ) ×ˢ c.target) :=
      lC G.metric G.smooth x0 i.1 i.2
    have haJ (i : Fin n × Fin n) (q : ℕ) :=
      o3o c.open_target
        (fun t => a t i) (o9u i) q
    have hbJ (i : Fin n × Fin n) (q : ℕ) :=
      o3o c.open_target
        (fun t => b t i) (o9v i) q
    have ag1 (i : Fin n × Fin n) (t : ℝ) : Qw ℝ ∞ (f i t) c.target := by
      have hconst : RiemannianMetric.ahF (fun _ : ℝ => g t) univ :=
        ((g t).contMDiff.comp contMDiff_snd).contMDiffOn
      exact (lC (fun _ : ℝ => g t) hconst x0 i.1 i.2).comp
        (contDiffOn_const.prodMk contDiffOn_id) (fun z hz => ⟨mem_univ (0 : ℝ), hz⟩)
    have afe (i : Fin n × Fin n) (q : ℕ) : Qq
        (fun p : ℝ × V => iteratedFDeriv ℝ q (f i p.1) p.2)
        (Ioo (T / 2) (T + δ) ×ˢ c.target) := by
      intro p hp
      by_cases hpt : p.1 = T
      · obtain ⟨t, z⟩ := p
        dsimp only at hpt hp
        subst t
        obtain ⟨K, hK, hzK, hKU⟩ := exists_compact_subset c.open_target hp.2
        have hleft : ContinuousWithinAt
            (fun p : ℝ × V => iteratedFDeriv ℝ q (f i p.1) p.2)
            (Ioo (T / 2) T ×ˢ c.target) (T, z) := by
          let l := 𝓝[Ioo (T / 2) T ×ˢ c.target] (T, z)
          have ht : Tendsto (fun p : ℝ × V => p.1) l (𝓝[<] T) := by
            apply tendsto_nhdsWithin_iff.mpr
            refine ⟨continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
            filter_upwards [self_mem_nhdsWithin] with p hp
            exact hp.1.2
          have hz : Tendsto (fun p : ℝ × V => p.2) l (𝓝[K] z) := by
            apply tendsto_nhdsWithin_iff.mpr
            have hh : Tendsto (fun p : ℝ × V => p.2) l (𝓝 z) :=
              continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            exact ⟨hh, hh (mem_interior_iff_mem_nhds.mp hzK)⟩
          have hu : Qp
              (fun p : ℝ × V => iteratedFDeriv ℝ q (a p.1 i))
              (iteratedFDeriv ℝ q (b T i)) l K := by
            intro u hu
            exact ht (qO x0 q K hK hKU i.1 i.2 u hu)
          have csB : ContinuousAt (iteratedFDeriv ℝ q (b T i)) z := by
            have hh := (hbJ i q).continuousOn.comp
              (continuousOn_const.prodMk continuousOn_id)
              (fun y hy => ⟨⟨le_rfl, by linarith⟩, hy⟩)
            exact hh.continuousAt (c.open_target.mem_nhds hp.2)
          have hh := hu.tendsto_comp csB.continuousWithinAt hz
          change Tendsto (fun p : ℝ × V => iteratedFDeriv ℝ q (f i p.1) p.2)
            l (𝓝 (iteratedFDeriv ℝ q (f i T) z))
          rw [hfr i T le_rfl]
          apply hh.congr'
          filter_upwards [self_mem_nhdsWithin] with p hp
          rw [hfl i p.1 hp.1.2]
        have hright : ContinuousWithinAt
            (fun p : ℝ × V => iteratedFDeriv ℝ q (f i p.1) p.2)
            (Ico T (T + δ) ×ˢ c.target) (T, z) := by
          apply ((hbJ i q).continuousOn (T, z) ⟨⟨le_rfl, by linarith⟩, hp.2⟩).congr
          · intro p hp
            rw [hfr i p.1 hp.1.1]
          · rw [hfr i T le_rfl]
        apply (hleft.union hright).mono
        intro p hp
        by_cases h : p.1 < T
        · exact Or.inl ⟨⟨hp.1.1, h⟩, hp.2⟩
        · exact Or.inr ⟨⟨le_of_not_gt h, hp.1.2⟩, hp.2⟩
      · rcases lt_or_gt_of_ne hpt with hlt | hgt
        · have hn : Ico 0 T ×ˢ c.target ∈ 𝓝 p :=
            prod_mem_nhds (Ico_mem_nhds (by linarith [hp.1.1]) hlt)
              (c.open_target.mem_nhds hp.2)
          apply ((haJ i q).continuousOn.continuousAt hn).congr_of_eventuallyEq
              (show _ =ᶠ[𝓝 p] _ from ?_) |>.continuousWithinAt
          filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
            (isOpen_Iio.mem_nhds hlt)] with p hp
          rw [hfl i p.1 hp]
        · have hn : Ico T (T + δ) ×ˢ c.target ∈ 𝓝 p :=
            prod_mem_nhds (Ico_mem_nhds hgt hp.1.2) (c.open_target.mem_nhds hp.2)
          apply ((hbJ i q).continuousOn.continuousAt hn).congr_of_eventuallyEq
              (show _ =ᶠ[𝓝 p] _ from ?_) |>.continuousWithinAt
          filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
            (isOpen_Ioi.mem_nhds hgt)] with p hp
          rw [hfr i p.1 hp.le]
    have htime (i : Fin n × Fin n) (q : ℕ) (t : ℝ)
        (ht : t ∈ Ioo (T / 2) (T + δ)) (htT : t ≠ T)
        (z : V) (hz : z ∈ c.target) : Ql
          (fun s => iteratedFDeriv ℝ q (f i s) z)
          (iteratedFDeriv ℝ q (r i t) z) t := by
      rcases lt_or_gt_of_ne htT with hlt | hgt
      · have hsm : Qw ℝ ∞ (fun p : ℝ × V => a p.1 i p.2)
            (Ioo 0 T ×ˢ c.target) :=
          (o9u i).mono (prod_mono Ioo_subset_Ico_self subset_rfl)
        have hd := jGT isOpen_Ioo c.open_target
          (fun s => a s i) hsm q ⟨by linarith [ht.1], hlt⟩ hz
        have hr : (fun y => deriv (fun s => a s i y) t) =ᶠ[𝓝 z] r i t := by
          filter_upwards [c.open_target.mem_nhds hz] with y hy
          have hh := (F.equation t ⟨by linarith [ht.1], hlt⟩
            (c.symm y) (E i.1 (c.symm y)) (E i.2 (c.symm y))).hasDerivAt
              (Ico_mem_nhds (by linarith [ht.1]) hlt)
          dsimp only [r]
          rw [hDl t hlt]
          exact hh.deriv
        rw [(hr.iteratedFDeriv (𝕜 := ℝ) q).eq_of_nhds] at hd
        apply hd.congr_of_eventuallyEq
        filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs
        rw [hfl i s hs]
      · have hsm : Qw ℝ ∞ (fun p : ℝ × V => b p.1 i p.2)
            (Ioo T (T + δ) ×ˢ c.target) :=
          (o9v i).mono (prod_mono Ioo_subset_Ico_self subset_rfl)
        have hd := jGT isOpen_Ioo c.open_target
          (fun s => b s i) hsm q ⟨hgt, ht.2⟩ hz
        have hr : (fun y => deriv (fun s => b s i y) t) =ᶠ[𝓝 z] r i t := by
          filter_upwards [c.open_target.mem_nhds hz] with y hy
          have hh := (G.equation t ⟨hgt.le, ht.2⟩
            (c.symm y) (E i.1 (c.symm y)) (E i.2 (c.symm y))).hasDerivAt
              (Ico_mem_nhds hgt ht.2)
          dsimp only [r]
          rw [hDr t hgt.le]
          exact hh.deriv
        rw [(hr.iteratedFDeriv (𝕜 := ℝ) q).eq_of_nhds] at hd
        apply hd.congr_of_eventuallyEq
        filter_upwards [isOpen_Ioi.mem_nhds hgt] with s hs
        rw [hfr i s hs.le]
    have hr (k : ℕ)
        (hf : ∀ i q, Qw ℝ k
          (fun p : ℝ × V => iteratedFDeriv ℝ q (f i p.1) p.2)
          (Ioo (T / 2) (T + δ) ×ˢ c.target)) :
        ∀ i q, Qw ℝ k
          (fun p : ℝ × V => iteratedFDeriv ℝ q (r i p.1) p.2)
          (Ioo (T / 2) (T + δ) ×ˢ c.target) := by
      have m5 := vS0
        g D isOpen_Ioo x0 k (fun q i j => hf (i, j) q)
      let L : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft
        (R₁ := ℝ) (M₁ := ℝ) (Units.mk0 (-2 : ℝ) (by norm_num))
      intro i q
      have he (t : ℝ) : r i t = L ∘ (fun z =>
          (D t).e4 (c.symm z) (E i.1 (c.symm z)) (E i.2 (c.symm z))) := rfl
      have hh := ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ
        (fun _ : Fin q => V) ℝ ℝ) L.toContinuousLinearMap).contDiff.comp_contDiffOn
          (m5 q i.1 i.2)
      apply hh.congr
      intro p hp
      rw [he, L.iteratedFDeriv_comp_left]
      rfl
    have hh := vOb c.open_target
      (show T / 2 < T by linarith) (show T < T + δ by linarith) f r
      (fun i t _ => ag1 i t) afe htime hr
    exact fun i j => hh.2.1 (i, j)
  have kL (x0 : M) :
      let c := chartAt V x0
      let e := trivializationAt V (Qb (𝓡 n)) x0
      let E := e.localFrame (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      ∀ i j : Fin n, Qw ℝ ∞
        (fun p : ℝ × V => (g p.1).inner (c.symm p.2)
          (E i (c.symm p.2)) (E j (c.symm p.2)))
        (Ico 0 (T + δ) ×ˢ c.target) := by
    let c := chartAt V x0
    let e := trivializationAt V (Qb (𝓡 n)) x0
    let E := e.localFrame (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    dsimp only
    intro i j p hp
    by_cases ht : p.1 < T
    · have hn : Ico 0 T ×ˢ c.target ∈ 𝓝[Ico 0 (T + δ) ×ˢ c.target] p := by
        have iJ : ∀ᶠ q : ℝ × V in 𝓝 p, q.1 < T :=
          (continuous_fst.tendsto p) (Iio_mem_nhds ht)
        filter_upwards [self_mem_nhdsWithin,
          Filter.Eventually.filter_mono nhdsWithin_le_nhds iJ] with y hy hyt
        exact ⟨⟨hy.1.1, hyt⟩, hy.2⟩
      apply ((lC F.metric F.smooth x0 i j p ⟨⟨hp.1.1, ht⟩, hp.2⟩).mono_of_mem_nhdsWithin
        hn).congr_of_eventuallyEq_of_mem _ hp
      filter_upwards [hn] with y hy
      rw [hgl y.1 hy.1.2]
    · by_cases he : p.1 = T
      · have hn : Ioo (T / 2) (T + δ) ×ˢ c.target ∈ 𝓝 p :=
          prod_mem_nhds (isOpen_Ioo.mem_nhds ⟨by rw [he]; linarith, hp.1.2⟩)
            (c.open_target.mem_nhds hp.2)
        exact ((hmid x0 i j).contDiffAt hn).contDiffWithinAt
      · have hgt : T < p.1 := lt_of_le_of_ne (le_of_not_gt ht) (Ne.symm he)
        have hn : Ico T (T + δ) ×ˢ c.target ∈ 𝓝[Ico 0 (T + δ) ×ˢ c.target] p := by
          have iJ : ∀ᶠ q : ℝ × V in 𝓝 p, T < q.1 :=
            (continuous_fst.tendsto p) (Ioi_mem_nhds hgt)
          filter_upwards [self_mem_nhdsWithin,
            Filter.Eventually.filter_mono nhdsWithin_le_nhds iJ] with y hy hyt
          exact ⟨⟨hyt.le, hy.1.2⟩, hy.2⟩
        apply ((lC G.metric G.smooth x0 i j p ⟨⟨hgt.le, hp.1.2⟩, hp.2⟩).mono_of_mem_nhdsWithin
          hn).congr_of_eventuallyEq_of_mem _ hp
        filter_upwards [hn] with y hy
        rw [hgr y.1 hy.1.1]
  have hsmooth : RiemannianMetric.ahF g (Ico 0 (T + δ)) := by
    intro p hp
    let x0 := p.2
    let c := chartAt V x0
    let e := trivializationAt V (Qb (𝓡 n)) x0
    let cb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let E := e.localFrame cb
    let BC := fun q : ℝ × M => ContinuousLinearMap.inCoordinates V (Qb (𝓡 n))
      (V →L[ℝ] ℝ) (fun y => Qb (𝓡 n) y →L[ℝ] ℝ)
      x0 q.2 x0 q.2 ((g q.1).inner q.2)
    let P : Fin n → Fin n → V →L[ℝ] V →L[ℝ] ℝ :=
      fun i j => (EuclideanSpace.proj i).smulRight (EuclideanSpace.proj j)
    have hx0 : x0 ∈ e.baseSet := mem_baseSet_trivializationAt V (Qb (𝓡 n)) x0
    have bXk {y : M} (hy : y ∈ e.baseSet) (i : Fin n) :
        E i y = e.symmL ℝ y (cb i) := by
      dsimp only [E]
      rw [e.localFrame_apply_of_mem_baseSet cb hy]
      simp only [Trivialization.basisAt, Module.Basis.map_apply,
        Trivialization.linearEquivAt_symm_apply]
      exact (Trivialization.symmL_apply (R := ℝ) e hy (cb i)).symm
    have imn {y : M} (hy : y ∈ e.baseSet) (v : V) :
        e.symmL ℝ y v = ∑ i : Fin n, v i • E i y := by
      have hv : v = ∑ i : Fin n, v i • cb i := by
        simpa only [cb, EuclideanSpace.basisFun_repr, OrthonormalBasis.coe_toBasis] using
          ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v).symm
      calc
        _ = e.symmL ℝ y (∑ i : Fin n, v i • cb i) := congrArg (e.symmL ℝ y) hv
        _ = _ := by simp only [map_sum, map_smul, bXk hy]
    have lB3 (q : ℝ × M) (hy : q.2 ∈ e.baseSet) :
        BC q = ∑ i : Fin n, ∑ j : Fin n,
          (g q.1).inner q.2 (E i q.2) (E j q.2) • P i j := by
      ext v w
      dsimp only [BC]
      rw [inCoordinates_apply_eq₂ (F₁ := V) (F₂ := V) (F₃ := ℝ)
        (E₁ := TangentSpace (𝓡 n)) (E₂ := TangentSpace (𝓡 n))
        (E₃ := fun _ : M => ℝ) hy hy (by simp)]
      rw [← Trivialization.symmL_apply (R := ℝ) e hy v,
        ← Trivialization.symmL_apply (R := ℝ) e hy w]
      simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
        LinearMap.id_coe, id_eq]
      rw [imn hy, imn hy]
      simp only [map_sum, map_smul, sum_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, smul_eq_mul, Finset.mul_sum, P]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      change w j * (v i * (g q.1).inner q.2 (E i q.2) (E j q.2)) =
        (g q.1).inner q.2 (E i q.2) (E j q.2) * (v i * w j)
      ring
    have hscalar (i j : Fin n) : Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M => (g q.1).inner q.2 (E i q.2) (E j q.2))
        (Ico 0 (T + δ) ×ˢ e.baseSet) := by
      have hc : Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) ∞
          (fun q : ℝ × M => (q.1, c q.2)) (Ico 0 (T + δ) ×ˢ c.source) :=
        contMDiffOn_fst.prodMk ((contMDiffOn_chart (I := 𝓡 n) (n := ∞) (x := x0)).comp
          contMDiffOn_snd (fun _ hq => hq.2))
      have aox : Qd (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, ℝ) ∞
          (fun q : ℝ × V => (g q.1).inner (c.symm q.2)
            (E i (c.symm q.2)) (E j (c.symm q.2)))
          (Ico 0 (T + δ) ×ˢ c.target) := by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact (kL x0 i j).contMDiffOn
      have hh := aox.comp hc
        (fun q hq => ⟨hq.1, c.map_source hq.2⟩)
      have hh' : Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
          (fun q : ℝ × M => (g q.1).inner q.2 (E i q.2) (E j q.2))
          (Ico 0 (T + δ) ×ˢ c.source) :=
        hh.congr (fun q hq => by dsimp only [Function.comp_def]; rw [c.left_inv hq.2])
      simpa only [e, TangentBundle.trivializationAt_baseSet] using hh'
    have hsum : Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, V →L[ℝ] V →L[ℝ] ℝ) ∞
        (fun q : ℝ × M => ∑ i : Fin n, ∑ j : Fin n,
          (g q.1).inner q.2 (E i q.2) (E j q.2) • P i j)
        (Ico 0 (T + δ) ×ˢ e.baseSet) :=
      contMDiffOn_finsetSum (fun i _ => contMDiffOn_finsetSum (fun j _ =>
        (hscalar i j).smul contMDiffOn_const))
    have cQ : Ico 0 (T + δ) ×ˢ e.baseSet ∈ 𝓝[Ico 0 (T + δ) ×ˢ univ] p := by
      have iJ : ∀ᶠ q : ℝ × M in 𝓝 p, q.2 ∈ e.baseSet :=
        (continuous_snd.tendsto p) (e.open_baseSet.mem_nhds hx0)
      filter_upwards [self_mem_nhdsWithin,
        Filter.Eventually.filter_mono nhdsWithin_le_nhds iJ] with q hq hy
      exact ⟨hq.1, hy⟩
    have hBC : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, V →L[ℝ] V →L[ℝ] ℝ) ∞
        BC (Ico 0 (T + δ) ×ˢ univ) p :=
      ((hsum.congr (fun q hq => lB3 q hq.2)) p ⟨hp.1, hx0⟩).mono_of_mem_nhdsWithin cQ
    exact (contMDiffWithinAt_hom_bundle (fun q : ℝ × M =>
      (TotalSpace.mk' (V →L[ℝ] V →L[ℝ] ℝ) q.2 ((g q.1).inner q.2) :
        TotalSpace (V →L[ℝ] V →L[ℝ] ℝ)
          (fun x : M => Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x →L[ℝ] ℝ)))).mpr
      ⟨contMDiffWithinAt_snd, hBC⟩
  have bVO (t : ℝ) (ht : t ∈ Ico 0 (T + δ))
      (x : M) (v w : Qb (𝓡 n) x) :
      HasDerivWithinAt (fun s => (g s).inner x v w)
        (-2 * (D t).e4 x v w) (Ico 0 (T + δ)) t := by
    by_cases hlt : t < T
    · have hn : Ico 0 T ∈ 𝓝[Ico 0 (T + δ)] t := by
        have iJ : ∀ᶠ s : ℝ in 𝓝 t, s < T := Iio_mem_nhds hlt
        filter_upwards [self_mem_nhdsWithin,
          Filter.Eventually.filter_mono nhdsWithin_le_nhds iJ] with s hs hsT
        exact ⟨hs.1, hsT⟩
      rw [hDl t hlt]
      apply ((F.equation t ⟨ht.1, hlt⟩ x v w).mono_of_mem_nhdsWithin hn).congr_of_eventuallyEq_of_mem _ ht
      filter_upwards [hn] with s hs
      rw [hgl s hs.2]
    · by_cases he : t = T
      · subst t
        let c := chartAt V x
        let e := trivializationAt V (Qb (𝓡 n)) x
        let cb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        let E := e.localFrame cb
        have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt V (Qb (𝓡 n)) x
        let b := e.basisAt cb hx
        have hcx : c.symm (c x) = x := c.left_inv (mem_chart_source V x)
        have euI : c x ∈ c.target := c.map_source (mem_chart_source V x)
        have hE (i : Fin n) : E i x = b i := e.localFrame_apply_of_mem_baseSet cb hx
        have hd (i j : Fin n) : Qg ℝ
            (fun s => (g s).inner x (b i) (b j)) T := by
          have hn : Ioo (T / 2) (T + δ) ×ˢ c.target ∈ 𝓝 (T, c x) :=
            prod_mem_nhds (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
              (c.open_target.mem_nhds euI)
          have hh : Qj ℝ ∞ (fun s => (g s).inner (c.symm (c x))
              (E i (c.symm (c x))) (E j (c.symm (c x)))) T :=
            ((hmid x i j).contDiffAt hn).comp T (contDiffAt_id.prodMk contDiffAt_const)
          apply (hh.differentiableAt (by simp)).congr_of_eventuallyEq
          apply Eventually.of_forall
          intro s
          symm
          calc
            _ = (g s).inner x (E i x) (E j x) :=
              congrArg (fun y : M => (g s).inner y (E i y) (E j y)) hcx
            _ = _ := by rw [hE i, hE j]
        have hexpand (s : ℝ) : (g s).inner x v w =
            ∑ j : Fin n, ∑ i : Fin n,
              b.repr w j * (b.repr v i * (g s).inner x (b i) (b j)) := by
          calc
            _ = (g s).inner x (∑ i : Fin n, b.repr v i • b i)
                (∑ j : Fin n, b.repr w j • b j) := by rw [b.sum_repr, b.sum_repr]
            _ = _ := by simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
              Finset.mul_sum]
        have hdiff : Qg ℝ (fun s => (g s).inner x v w) T := by
          have hh : Qg ℝ (fun s => ∑ j : Fin n, ∑ i : Fin n,
              b.repr w j * (b.repr v i * (g s).inner x (b i) (b j))) T :=
            DifferentiableAt.fun_sum (fun j _ => DifferentiableAt.fun_sum (fun i _ =>
              ((hd i j).const_mul _).const_mul _))
          exact hh.congr_of_eventuallyEq (Eventually.of_forall hexpand)
        have hright : HasDerivWithinAt (fun s => (g s).inner x v w)
            (-2 * (G.connection T).e4 x v w) (Ico T (T + δ)) T := by
          apply (G.equation T ⟨le_rfl, by linarith⟩ x v w).congr_of_mem
          · intro s hs
            rw [hgr s hs.1]
          · exact ⟨le_rfl, by linarith⟩
        have heq := UniqueDiffWithinAt.eq_deriv (Ico T (T + δ))
          (uniqueDiffOn_Ico T (T + δ) T ⟨le_rfl, by linarith⟩)
          hright hdiff.hasDerivAt.hasDerivWithinAt
        rw [hDr T le_rfl]
        exact (hdiff.hasDerivAt.congr_deriv heq.symm).hasDerivWithinAt
      · have hgt : T < t := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm he)
        have hn : Ico T (T + δ) ∈ 𝓝[Ico 0 (T + δ)] t := by
          have iJ : ∀ᶠ s : ℝ in 𝓝 t, T < s := Ioi_mem_nhds hgt
          filter_upwards [self_mem_nhdsWithin,
            Filter.Eventually.filter_mono nhdsWithin_le_nhds iJ] with s hs hsT
          exact ⟨hsT.le, hs.2⟩
        rw [hDr t hgt.le]
        apply ((G.equation t ⟨hgt.le, ht.2⟩ x v w).mono_of_mem_nhdsWithin hn).congr_of_eventuallyEq_of_mem _ ht
        filter_upwards [hn] with s hs
        rw [hgr s hs.1]
  let H : bY n M (Ico 0 (T + δ)) :=
    { metric := g
      connection := D
      interval := ordConnected_Ico
      nontrivial := ⟨0, ⟨le_rfl, by linarith⟩, T, ⟨hT.le, by linarith⟩, hT.ne⟩
      smooth := hsmooth
      equation := bVO }
  refine ⟨H, ?_, ?_⟩
  · intro t ht
    exact (hgl t ht.2).symm
  · intro t ht
    exact (hgr t ht.1).symm
theorem vNq
    {n : ℕ} {M : Type u} [Qc M]
    [Qe (Qa ℝ (Fin n)) M]
    [Qf (𝓡 n) ∞ M]
    {δ : ℝ} (hδ : 0 < δ) (R : bY n M (Ico 0 δ)) (T : ℝ) :
    ∃ G : bY n M (Ico T (T + δ)), ∀ t, G.metric t = R.metric (t - T) := by
  have hmap : MapsTo (fun s : ℝ => s - T) (Ico T (T + δ)) (Ico 0 δ) := by
    intro s hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  let G : bY n M (Ico T (T + δ)) :=
    { metric := fun t => R.metric (t - T)
      connection := fun t => R.connection (t - T)
      interval := ordConnected_Ico
      nontrivial := ⟨T, ⟨le_rfl, by linarith⟩, T + δ / 2,
        ⟨by linarith, by linarith⟩, by linarith⟩
      smooth := by
        have hsm : Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
            (fun p : ℝ × M => (p.1 - T, p.2)) (Ico T (T + δ) ×ˢ univ) :=
          (contMDiffOn_fst.sub contMDiffOn_const).prodMk contMDiffOn_snd
        exact R.smooth.comp hsm (fun p hp => ⟨hmap hp.1, hp.2⟩)
      equation := by
        intro t ht x v w
        have hh := (R.equation (t - T) (hmap ht) x v w).comp t
          ((hasDerivAt_id t).sub_const T).hasDerivWithinAt hmap
        simpa only [Function.comp_def, id_eq, mul_one] using hh }
  exact ⟨G, fun _ => rfl⟩
end v5o
end PoincareMT.bY.Local
end
section
set_option maxHeartbeats 1200000
open scoped Manifold ContDiff Bundle Topology BigOperators
open Set
universe u
namespace PoincareMT.bY.Local
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem vPP
    {g : RiemannianMetric n M} (D : aO g)
    {U : Set M} (hU : IsOpen U)
    (X Y B C : (x : M) → Qb (𝓡 n) x)
    (hX : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) U)
    (hY : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) U)
    (hB : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% B) U)
    (hC : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% C) U)
    {x : M} (hx : x ∈ U) :
    let a4r := fun
        (A B C : (y : M) → Qb (𝓡 n) y) (y : M) =>
      mvfderiv (𝓡 n) (fun z => D.e4 z (B z) (C z)) y (A y) -
        D.e4 y (D.connection B y (A y)) (C y) -
        D.e4 y (B y) (D.connection C y (A y))
    let bPF := fun
        (P Q A B : (y : M) → Qb (𝓡 n) y) (y : M) =>
      mvfderiv (𝓡 n) (fun z => a4r Q A B z) y (P y) -
        a4r (fun z => D.connection Q z (P z)) A B y -
        a4r Q (fun z => D.connection A z (P z)) B y -
        a4r Q A (fun z => D.connection B z (P z)) y
    bPF X Y B C x - bPF Y X B C x =
      -D.e4 x (D.abO X Y B x) (C x) -
        D.e4 x (B x) (D.abO X Y C x) := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qf (𝓡 n) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡 n) ∞ M)
  let : Qf (𝓡 n) (minSmoothness ℝ 2) M :=
    IsManifold.of_le (n := ∞) (by
      simpa only [minSmoothness_of_isRCLikeNormedField] using
        (ENat.LEInfty.out (m := (2 : ℕ∞ω))))
  let ι := Fin (Module.finrank ℝ (Qb (𝓡 n) x))
  let b : Module.Basis ι ℝ (Qb (𝓡 n) x) := (g.orthonormalBasis x).toBasis
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) x
  have he : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let b0 := b.map (e.linearEquivAt (R := ℝ) x he)
  let V := U ∩ e.baseSet
  have hV : IsOpen V := hU.inter e.open_baseSet
  have hxV : x ∈ V := ⟨hx, he⟩
  let E := fun i => FiberBundle.extend (Qa ℝ (Fin n)) (b i)
  let N := fun (A B : (y : M) → Qb (𝓡 n) y) y =>
    D.connection B y (A y)
  let L := VectorField.mlieBracket (𝓡 n) (M := M)
  let R := fun (A B C : (y : M) → Qb (𝓡 n) y) y =>
    D.abO A B C y
  let K := fun (A B C W : (y : M) → Qb (𝓡 n) y) y =>
    N A (R B C W) y - R (N A B) C W y -
      R B (N A C) W y - R B C (N A W) y
  let H := fun (A B C : (y : M) → Qb (𝓡 n) y) y =>
    mvfderiv (𝓡 n) (fun z => D.e4 z (B z) (C z)) y (A y) -
      D.e4 y (N A B y) (C y) - D.e4 y (B y) (N A C y)
  let J := fun (P Q A B C : (y : M) → Qb (𝓡 n) y) y =>
    N P (K Q A B C) y - K (N P Q) A B C y -
      K Q (N P A) B C y - K Q A (N P B) C y - K Q A B (N P C) y
  let I2 := fun (P Q A B : (y : M) → Qb (𝓡 n) y) y =>
    mvfderiv (𝓡 n) (H Q A B) y (P y) -
      H (N P Q) A B y - H Q (N P A) B y - H Q A (N P B) y
  let S := fun W : (y : M) → Qb (𝓡 n) y =>
    Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% W) V
  have hXV : S X := hX.mono inter_subset_left
  have hYV : S Y := hY.mono inter_subset_left
  have hBV : S B := hB.mono inter_subset_left
  have hCV : S C := hC.mono inter_subset_left
  have hN (A B : (y : M) → Qb (𝓡 n) y)
      (hA : S A) (hB : S B) : S (N A B) :=
    D.baN hV A B hA hB
  have hL (A B : (y : M) → Qb (𝓡 n) y)
      (hA : S A) (hB : S B) : S (L A B) := by
    intro y hy
    exact ((hA.contMDiffAt (hV.mem_nhds hy)).mlieBracket_vectorField
      (hB.contMDiffAt (hV.mem_nhds hy)) (m := ⊤) (n := ⊤) (by simp)).contMDiffWithinAt
  have hR (A B C : (y : M) → Qb (𝓡 n) y)
      (hA : S A) (hB : S B) (hC : S C) : S (R A B C) :=
    ((hN A _ hA (hN B C hB hC)).sub_section
      (hN B _ hB (hN A C hA hC))).sub_section
        (hN _ C (hL A B hA hB) hC)
  have bXk (i : ι) {y : M} (hy : y ∈ e.baseSet) :
      E i y = e.basisAt b0 hy i := by
    simp only [E, FiberBundle.extend, Bundle.Trivialization.basisAt, b0,
      Module.Basis.map_apply, Bundle.Trivialization.linearEquivAt_apply,
      Bundle.Trivialization.linearEquivAt_symm_apply]
    rfl
  have hE (i : ι) : S (E i) := by
    apply ((e.contMDiffOn_localFrame_baseSet (I := 𝓡 n) ∞ b0 i).mono
      (inter_subset_right : V ⊆ e.baseSet)).congr
    intro y hy
    change (⟨y, E i y⟩ : Bundle.TotalSpace (Qa ℝ (Fin n))
      (Qb (𝓡 n))) = ⟨y, e.localFrame b0 i y⟩
    rw [bXk i hy.2, e.localFrame_apply_of_mem_baseSet b0 hy.2]
  have lza (i : ι) : E i x = b i :=
    FiberBundle.extend_apply_self (Qa ℝ (Fin n)) (b i)
  let c := b.coord
  have hc (v : Qb (𝓡 n) x) (i : ι) :
      c i v = b.repr v i := rfl
  obtain ⟨T, hT⟩ := cmH D x
  have heval (A B C : (y : M) → Qb (𝓡 n) y)
      (hA : S A) (hB : S B) (hC : S C) :
      R A B C x = T (A x) (B x) (C x) :=
    ((hT (A x) (B x) (C x)).trans
      (bSd D hV A B C hA hB hC hxV)).symm
  have htrace (A B : (y : M) → Qb (𝓡 n) y)
      (hA : S A) (hB : S B) :
      D.e4 x (A x) (B x) = ∑ i, c i (R (E i) A B x) := by
    rw [cR3 D x (A x) (B x) b]
    apply Finset.sum_congr rfl
    intro i _
    rw [hc]
    apply congrArg (fun v => b.repr v i)
    simpa only [lza] using
      (bSd D hV (E i) A B (hE i) hA hB hxV)
  have o4e := jG9
    D hV X Y B C hXV hYV hBV hCV hxV b
  have o4f := jG9
    D hV Y X B C hYV hXV hBV hCV hxV b
  change I2 X Y B C x = ∑ i, c i (J X Y (E i) B C x) at o4e
  change I2 Y X B C x = ∑ i, c i (J Y X (E i) B C x) at o4f
  let A0 := T (X x) (Y x)
  let B0 := ((T.flip (B x)).flip (C x))
  have hrow
      (A0 B0 : Qb (𝓡 n) x →ₗ[ℝ] Qb (𝓡 n) x)
      (i : ι) :
      c i (A0 (B0 (b i))) =
        ∑ j, c j (B0 (b i)) * c i (A0 (b j)) := by
    conv_lhs => rw [← b.sum_repr (B0 (b i))]
    simp only [map_sum, map_smul, smul_eq_mul]
    simp only [hc]
  have hcancel
      (A0 B0 : Qb (𝓡 n) x →ₗ[ℝ] Qb (𝓡 n) x) :
      (∑ i, c i (A0 (B0 (b i)))) = ∑ i, c i (B0 (A0 (b i))) := by
    simp_rw [hrow]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  have eRn (i : ι) :
      R X Y (R (E i) B C) x = A0 (B0 (b i)) := by
    rw [heval X Y _ hXV hYV (hR _ B C (hE i) hBV hCV),
      heval (E i) B C (hE i) hBV hCV, lza]
    rfl
  have anc (i : ι) :
      R (R X Y (E i)) B C x = B0 (A0 (b i)) := by
    rw [heval _ B C (hR X Y _ hXV hYV (hE i)) hBV hCV,
      heval X Y (E i) hXV hYV (hE i), lza]
    rfl
  have a2z (i : ι) :
      c i (J X Y (E i) B C x - J Y X (E i) B C x) =
        c i (A0 (B0 (b i))) - c i (B0 (A0 (b i))) -
          c i (R (E i) (R X Y B) C x) - c i (R (E i) B (R X Y C) x) := by
    have hh := o33
      D hV X Y (E i) B C hXV hYV (hE i) hBV hCV hxV
    change J X Y (E i) B C x - J Y X (E i) B C x =
      R X Y (R (E i) B C) x - R (R X Y (E i)) B C x -
        R (E i) (R X Y B) C x - R (E i) B (R X Y C) x at hh
    rw [eRn i, anc i] at hh
    simpa only [map_sub] using congrArg (c i) hh
  have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ)
    rfl (fun i _ => a2z i)
  simp only [map_sub, Finset.sum_sub_distrib] at hsum
  rw [hcancel A0 B0] at hsum
  change I2 X Y B C x - I2 Y X B C x =
    -D.e4 x (R X Y B x) (C x) - D.e4 x (B x) (R X Y C x)
  rw [o4e, o4f, htrace (R X Y B) C (hR X Y B hXV hYV hBV) hCV,
    htrace B (R X Y C) hBV (hR X Y C hXV hYV hCV)]
  linarith only [hsum]
end PoincareMT.bY.Local
section vQg
set_option maxHeartbeats 4000000
namespace PoincareMT.bY.Local.ap6
def aX9 {V : Type*} {k : ℕ} (P : V) (Z : Fin (k + 3) → V)
    (z : V) (ends : Fin 4 → V) : (Fin (k + 5) ⊕ Fin 4) → V :=
  Sum.elim (Fin.cons P (Fin.snoc Z z)) ends
def bXl (k : ℕ) : (Fin 4 ⊕ Fin (k + 5)) ≃ (Fin (k + 5) ⊕ Fin 4) where
  toFun
    | .inl i => ![.inl 0, .inr 0, .inr 2, .inl (Fin.last (k + 4))] i
    | .inr i => (Fin.cons (Sum.inr 1)
        (Fin.snoc (fun j : Fin (k + 3) => Sum.inl j.castSucc.succ) (Sum.inr 3)) :
          Fin (k + 5) → Fin (k + 5) ⊕ Fin 4) i
  invFun
    | .inl i => (Fin.cons (Sum.inl 0)
        (Fin.snoc (fun j : Fin (k + 3) => Sum.inr j.castSucc.succ) (Sum.inl 3)) :
          Fin (k + 5) → Fin 4 ⊕ Fin (k + 5)) i
    | .inr i => ![.inl 1, .inr 0, .inl 2, .inr (Fin.last (k + 4))] i
  left_inv := by
    intro s
    rcases s with i | i
    · fin_cases i <;> simp
    · refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · refine Fin.lastCases ?_ (fun l => ?_) j <;> simp
  right_inv := by
    intro s
    rcases s with i | i
    · refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · refine Fin.lastCases ?_ (fun l => ?_) j <;> simp
    · fin_cases i <;> simp
def cR4 (k : ℕ) : (Fin 5 ⊕ Fin (k + 4)) ≃ (Fin (k + 5) ⊕ Fin 4) where
  toFun
    | .inl i => ![.inr 0, .inl 0, .inr 1, .inr 2, .inl (Fin.last (k + 4))] i
    | .inr i => (Fin.snoc (fun j : Fin (k + 3) => Sum.inl j.castSucc.succ)
        (Sum.inr 3) : Fin (k + 4) → Fin (k + 5) ⊕ Fin 4) i
  invFun
    | .inl i => (Fin.cons (Sum.inl 1)
        (Fin.snoc (fun j : Fin (k + 3) => Sum.inr j.castSucc) (Sum.inl 4)) :
          Fin (k + 5) → Fin 5 ⊕ Fin (k + 4)) i
    | .inr i => ![.inl 0, .inl 2, .inl 3, .inr (Fin.last (k + 3))] i
  left_inv := by
    intro s
    rcases s with i | i
    · fin_cases i <;> simp
    · refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  right_inv := by
    intro s
    rcases s with i | i
    · refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · refine Fin.lastCases ?_ (fun l => ?_) j <;> simp
    · fin_cases i <;> simp
def fQ9 (k : ℕ) : (Fin 4 ⊕ Fin (k + 5)) ≃ (Fin (k + 5) ⊕ Fin 4) :=
  ((Equiv.swap (.inl 2) (.inr 0)).trans
    (Equiv.swap (.inl 3) (.inr (Fin.last (k + 4))))).trans (bXl k)
def dCT (k : ℕ) : (Fin 4 ⊕ Fin (k + 5)) ≃ (Fin (k + 5) ⊕ Fin 4) :=
  (Equiv.swap (.inl 1) (.inr 0)).trans (bXl k)
def eRo (k : ℕ) (l : Fin (k + 3)) :
    (Fin 4 ⊕ Fin (k + 5)) ≃ (Fin (k + 5) ⊕ Fin 4) :=
  ((Equiv.swap (.inl 2) (.inr l.castSucc.succ)).trans
    (Equiv.swap (.inl 3) (.inr (Fin.last (k + 4))))).trans (bXl k)
def eRp (k : ℕ) (l : Fin (k + 3)) :
    (Fin 4 ⊕ Fin (k + 5)) ≃ (Fin (k + 5) ⊕ Fin 4) :=
  ((Equiv.swap (.inl 2) (.inr l.castSucc.succ)).trans
    (Equiv.swap (.inl 3) (.inr (Fin.last (k + 4))))).trans (dCT k)
def doN (k : ℕ) (l : Fin (k + 3)) :
    (Fin 5 ⊕ Fin (k + 4)) ≃ (Fin (k + 5) ⊕ Fin 4) :=
  ((Equiv.swap (.inl 3) (.inr l.castSucc)).trans
    (Equiv.swap (.inl 4) (.inr (Fin.last (k + 3))))).trans (cR4 k)
def ikJ : Equiv.Perm (Fin 5) where
  toFun := ![1, 0, 3, 4, 2]
  invFun := ![1, 0, 4, 2, 3]
  left_inv := by intro j; fin_cases j <;> rfl
  right_inv := by intro j; fin_cases j <;> rfl
def ikK : Equiv.Perm (Fin 5) where
  toFun := ![3, 0, 4, 1, 2]
  invFun := ![1, 3, 4, 0, 2]
  left_inv := by intro j; fin_cases j <;> rfl
  right_inv := by intro j; fin_cases j <;> rfl
def ikL : Equiv.Perm (Fin 5) where
  toFun := ![4, 0, 1, 3, 2]
  invFun := ![1, 2, 4, 3, 0]
  left_inv := by intro j; fin_cases j <;> rfl
  right_inv := by intro j; fin_cases j <;> rfl
def fiR {m r k : ℕ} (p : Equiv.Perm (Fin m))
    (e : (Fin m ⊕ Fin r) ≃ (Fin (k + 5) ⊕ Fin 4)) :
    (Fin m ⊕ Fin r) ≃ (Fin (k + 5) ⊕ Fin 4) :=
  (Equiv.sumCongr p (Equiv.refl _)).trans e
def jHi (k : ℕ) := fiR ikJ (cR4 k)
def jHj (k : ℕ) := fiR ikK (cR4 k)
def jHk (k : ℕ) := fiR ikL (cR4 k)
def jHl (k : ℕ) (l : Fin (k + 3)) := fiR ikJ (doN k l)
def jHm (k : ℕ) (l : Fin (k + 3)) := fiR ikK (doN k l)
def jHn (k : ℕ) (l : Fin (k + 3)) := fiR ikL (doN k l)
def co1 (k : ℕ) : ap6 (k + 1) := ⟨0, k + 1, 1, bXl k⟩
def co2 (k : ℕ) : ap6 (k + 1) := ⟨0, k + 1, -1, fQ9 k⟩
def co3 (k : ℕ) : ap6 (k + 1) := ⟨0, k + 1, 1, dCT k⟩
def co4 (k : ℕ) (l : Fin (k + 3)) : ap6 (k + 1) :=
  ⟨0, k + 1, -1, eRo k l⟩
def co5 (k : ℕ) : ap6 (k + 1) := ⟨1, k, 1, cR4 k⟩
def co6 (k : ℕ) (l : Fin (k + 3)) : ap6 (k + 1) :=
  ⟨0, k + 1, -1, eRp k l⟩
def co7 (k : ℕ) (l : Fin (k + 3)) : ap6 (k + 1) :=
  ⟨1, k, -1, doN k l⟩
def jHt (k : ℕ) : ap6 (k + 1) := ⟨1, k, -1, jHi k⟩
def jHu (k : ℕ) : ap6 (k + 1) := ⟨1, k, -1, jHj k⟩
def jHv (k : ℕ) : ap6 (k + 1) := ⟨1, k, 1, jHk k⟩
def gA6 (k : ℕ) (l : Fin (k + 3)) : ap6 (k + 1) :=
  ⟨1, k, 1, jHl k l⟩
def gA7 (k : ℕ) (l : Fin (k + 3)) : ap6 (k + 1) :=
  ⟨1, k, 1, jHm k l⟩
def gA8 (k : ℕ) (l : Fin (k + 3)) : ap6 (k + 1) :=
  ⟨1, k, -1, jHn k l⟩
theorem vQh {V : Type*} {k : ℕ} (P : V) (Z : Fin (k + 3) → V)
    (z : V) (ends : Fin 4 → V) :
    (fun j => aX9 P Z z ends (bXl k (.inl j))) =
      ![P, ends 0, ends 2, z] ∧
    (fun j => aX9 P Z z ends (bXl k (.inr j))) =
      Fin.cons (ends 1) (Fin.snoc Z (ends 3)) := by
  constructor
  · funext j
    fin_cases j <;> simp [aX9, bXl]
  · funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [aX9, bXl]
    · refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [aX9, bXl]
theorem vQi {V : Type*} {k : ℕ} (P : V) (Z : Fin (k + 3) → V)
    (z : V) (ends : Fin 4 → V) :
    (fun j => aX9 P Z z ends (fQ9 k (.inl j))) =
      ![P, ends 0, ends 1, ends 3] ∧
    (fun j => aX9 P Z z ends (fQ9 k (.inr j))) =
      Fin.cons (ends 2) (Fin.snoc Z z) := by
  constructor
  · funext j
    fin_cases j <;> simp [aX9, fQ9, bXl, Equiv.swap_apply_def]
  · funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [aX9, fQ9, bXl, Equiv.swap_apply_def]
    · refine Fin.lastCases ?_ (fun j => ?_) j <;>
        simp [aX9, fQ9, bXl, Equiv.swap_apply_def]
theorem vQj {V : Type*} {k : ℕ} (P : V) (Z : Fin (k + 3) → V)
    (z : V) (ends : Fin 4 → V) :
    (fun j => aX9 P Z z ends (dCT k (.inl j))) =
      ![P, ends 1, ends 2, z] ∧
    (fun j => aX9 P Z z ends (dCT k (.inr j))) =
      Fin.cons (ends 0) (Fin.snoc Z (ends 3)) := by
  constructor
  · funext j
    fin_cases j <;> simp [aX9, dCT, bXl, Equiv.swap_apply_def]
  · funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [aX9, dCT, bXl]
    · refine Fin.lastCases ?_ (fun j => ?_) j <;>
        simp [aX9, dCT, bXl, Equiv.swap_apply_def]
theorem vQk {V : Type*} {k : ℕ} (l : Fin (k + 3)) (P : V)
    (Z : Fin (k + 3) → V) (z : V) (ends : Fin 4 → V) :
    (fun j => aX9 P Z z ends (eRo k l (.inl j))) =
      ![P, ends 0, Z l, ends 3] ∧
    (fun j => aX9 P Z z ends (eRo k l (.inr j))) =
      Fin.cons (ends 1) (Fin.snoc (Function.update Z l (ends 2)) z) := by
  have hlast : (Fin.last (k + 4) : Fin (k + 5)) ≠ l.castSucc.succ := by
    intro h
    exact Fin.castSucc_ne_last l (Fin.succ_inj.mp h.symm)
  constructor
  · funext j
    fin_cases j <;> simp [aX9, eRo, bXl, Equiv.swap_apply_def]
  · funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [aX9, eRo, bXl, Equiv.swap_apply_def,
        (Fin.succ_ne_zero l.castSucc).symm]
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simp [aX9, eRo, bXl, Equiv.swap_apply_def, hlast,
          (Fin.castSucc_ne_last l).symm]
      · by_cases hj : j = l
        · subst j
          simp [aX9, eRo, bXl, Equiv.swap_apply_def]
        · simp [aX9, eRo, bXl, Equiv.swap_apply_def, hj]
theorem jHw {V : Type*} {k : ℕ} (P : V) (Z : Fin (k + 3) → V)
    (z : V) (ends : Fin 4 → V) :
    (fun j => aX9 P Z z ends (cR4 k (.inl j))) =
      ![ends 0, P, ends 1, ends 2, z] ∧
    (fun j => aX9 P Z z ends (cR4 k (.inr j))) =
      Fin.snoc Z (ends 3) := by
  constructor
  · funext j
    fin_cases j <;> simp [aX9, cR4]
  · funext j
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [aX9, cR4]
theorem vQl {V : Type*} {k : ℕ} (l : Fin (k + 3)) (P : V)
    (Z : Fin (k + 3) → V) (z : V) (ends : Fin 4 → V) :
    (fun j => aX9 P Z z ends (eRp k l (.inl j))) =
      ![P, ends 1, Z l, ends 3] ∧
    (fun j => aX9 P Z z ends (eRp k l (.inr j))) =
      Fin.cons (ends 0) (Fin.snoc (Function.update Z l (ends 2)) z) := by
  have hlast : (Fin.last (k + 4) : Fin (k + 5)) ≠ l.castSucc.succ := by
    intro h
    exact Fin.castSucc_ne_last l (Fin.succ_inj.mp h.symm)
  constructor
  · funext j
    fin_cases j <;> simp [aX9, eRp, dCT, bXl, Equiv.swap_apply_def]
  · funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [aX9, eRp, dCT, bXl, Equiv.swap_apply_def,
        (Fin.succ_ne_zero l.castSucc).symm]
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simp [aX9, eRp, dCT, bXl, Equiv.swap_apply_def, hlast,
          (Fin.castSucc_ne_last l).symm]
      · by_cases hj : j = l
        · subst j
          simp [aX9, eRp, dCT, bXl, Equiv.swap_apply_def]
        · simp [aX9, eRp, dCT, bXl, Equiv.swap_apply_def, hj]
theorem jHx {V : Type*} {k : ℕ} (l : Fin (k + 3)) (P : V)
    (Z : Fin (k + 3) → V) (z : V) (ends : Fin 4 → V) :
    (fun j => aX9 P Z z ends (doN k l (.inl j))) =
      ![ends 0, P, ends 1, Z l, ends 3] ∧
    (fun j => aX9 P Z z ends (doN k l (.inr j))) =
      Fin.snoc (Function.update Z l (ends 2)) z := by
  constructor
  · funext j
    fin_cases j <;> simp [aX9, doN, cR4, Equiv.swap_apply_def]
  · funext j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [aX9, doN, cR4, Equiv.swap_apply_def,
        (Fin.castSucc_ne_last l).symm]
    · by_cases hj : j = l
      · subst j
        simp [aX9, doN, cR4, Equiv.swap_apply_def]
      · simp [aX9, doN, cR4, Equiv.swap_apply_def, hj]
theorem gA9 {V : Type*} {m r k : ℕ} (p : Equiv.Perm (Fin m))
    (e : (Fin m ⊕ Fin r) ≃ (Fin (k + 5) ⊕ Fin 4))
    (f : (Fin (k + 5) ⊕ Fin 4) → V) (L : Fin m → V) (R : Fin r → V)
    (h : (fun j => f (e (.inl j))) = L ∧ (fun j => f (e (.inr j))) = R) :
    (fun j => f (fiR p e (.inl j))) = (fun j => L (p j)) ∧
    (fun j => f (fiR p e (.inr j))) = R :=
  ⟨funext (fun j => congrFun h.1 (p j)), h.2⟩
theorem o4g {V : Type*} (a b c d e : V) :
    (fun j => ![a, b, c, d, e] (ikJ j)) = ![b, a, d, e, c] := by
  funext j
  fin_cases j <;> rfl
theorem o4h {V : Type*} (a b c d e : V) :
    (fun j => ![a, b, c, d, e] (ikK j)) = ![d, a, e, b, c] := by
  funext j
  fin_cases j <;> rfl
theorem o4i {V : Type*} (a b c d e : V) :
    (fun j => ![a, b, c, d, e] (ikL j)) = ![e, a, b, d, c] := by
  funext j
  fin_cases j <;> rfl
theorem vQm {V : Type*} {k : ℕ} (P : V) (Z : Fin (k + 3) → V)
    (z : V) (ends : Fin 4 → V) :
    (fun j => aX9 P Z z ends (jHi k (.inl j))) =
      ![P, ends 0, ends 2, z, ends 1] ∧
    (fun j => aX9 P Z z ends (jHi k (.inr j))) = Fin.snoc Z (ends 3) := by
  have h := gA9 ikJ (cR4 k) (aX9 P Z z ends) _ _
    (jHw P Z z ends)
  exact ⟨h.1.trans (o4g _ _ _ _ _), h.2⟩
theorem vQn {V : Type*} {k : ℕ} (P : V) (Z : Fin (k + 3) → V)
    (z : V) (ends : Fin 4 → V) :
    (fun j => aX9 P Z z ends (jHj k (.inl j))) =
      ![ends 2, ends 0, z, P, ends 1] ∧
    (fun j => aX9 P Z z ends (jHj k (.inr j))) = Fin.snoc Z (ends 3) := by
  have h := gA9 ikK (cR4 k) (aX9 P Z z ends) _ _
    (jHw P Z z ends)
  exact ⟨h.1.trans (o4h _ _ _ _ _), h.2⟩
theorem vQo {V : Type*} {k : ℕ} (P : V) (Z : Fin (k + 3) → V)
    (z : V) (ends : Fin 4 → V) :
    (fun j => aX9 P Z z ends (jHk k (.inl j))) =
      ![z, ends 0, P, ends 2, ends 1] ∧
    (fun j => aX9 P Z z ends (jHk k (.inr j))) = Fin.snoc Z (ends 3) := by
  have h := gA9 ikL (cR4 k) (aX9 P Z z ends) _ _
    (jHw P Z z ends)
  exact ⟨h.1.trans (o4i _ _ _ _ _), h.2⟩
theorem vQp {V : Type*} {k : ℕ} (l : Fin (k + 3)) (P : V)
    (Z : Fin (k + 3) → V) (z : V) (ends : Fin 4 → V) :
    (fun j => aX9 P Z z ends (jHl k l (.inl j))) =
      ![P, ends 0, Z l, ends 3, ends 1] ∧
    (fun j => aX9 P Z z ends (jHl k l (.inr j))) =
      Fin.snoc (Function.update Z l (ends 2)) z := by
  have h := gA9 ikJ (doN k l) (aX9 P Z z ends) _ _
    (jHx l P Z z ends)
  exact ⟨h.1.trans (o4g _ _ _ _ _), h.2⟩
theorem vQq {V : Type*} {k : ℕ} (l : Fin (k + 3)) (P : V)
    (Z : Fin (k + 3) → V) (z : V) (ends : Fin 4 → V) :
    (fun j => aX9 P Z z ends (jHm k l (.inl j))) =
      ![Z l, ends 0, ends 3, P, ends 1] ∧
    (fun j => aX9 P Z z ends (jHm k l (.inr j))) =
      Fin.snoc (Function.update Z l (ends 2)) z := by
  have h := gA9 ikK (doN k l) (aX9 P Z z ends) _ _
    (jHx l P Z z ends)
  exact ⟨h.1.trans (o4h _ _ _ _ _), h.2⟩
theorem vQr {V : Type*} {k : ℕ} (l : Fin (k + 3)) (P : V)
    (Z : Fin (k + 3) → V) (z : V) (ends : Fin 4 → V) :
    (fun j => aX9 P Z z ends (jHn k l (.inl j))) =
      ![ends 3, ends 0, P, Z l, ends 1] ∧
    (fun j => aX9 P Z z ends (jHn k l (.inr j))) =
      Fin.snoc (Function.update Z l (ends 2)) z := by
  have h := gA9 ikL (doN k l) (aX9 P Z z ends) _ _
    (jHx l P Z z ends)
  exact ⟨h.1.trans (o4i _ _ _ _ _), h.2⟩
theorem dCU {ι V : Type*} [Fintype ι] {p q k : ℕ}
    (c : ℤ) (slots : (Fin (p + 4) ⊕ Fin (q + 4)) ≃ (Fin (k + 4) ⊕ Fin 4))
    (a : ι → ι → ℝ) (low : (m : ℕ) → (Fin (m + 4) → V) → ℝ)
    (E : ι → V) (X : Fin (k + 4) → V)
    (L : (Fin 4 → V) → Fin (p + 4) → V)
    (R : (Fin 4 → V) → Fin (q + 4) → V)
    (aAc : ∀ ends, (fun j => Sum.elim X ends (slots (.inl j))) = L ends ∧
      (fun j => Sum.elim X ends (slots (.inr j))) = R ends) :
    evaluate (⟨p, q, c, slots⟩ : ap6 k) a low E X =
      (c : ℝ) * ∑ γ : Fin 4 → ι, (a (γ 0) (γ 1) * a (γ 2) (γ 3)) *
        (low p (L (fun j => E (γ j))) * low q (R (fun j => E (γ j)))) := by
  unfold evaluate
  congr 1
  apply Finset.sum_congr rfl
  intro γ _
  rw [(aAc (fun j => E (γ j))).1, (aAc (fun j => E (γ j))).2]
section Evaluation
variable {ι V : Type*} [Fintype ι]
variable (k : ℕ) (a : ι → ι → ℝ)
  (low : (m : ℕ) → (Fin (m + 4) → V) → ℝ) (E : ι → V)
  (P : V) (Z : Fin (k + 3) → V) (z : V)
theorem vO9 :
    evaluate (co1 k) a low E (Fin.cons P (Fin.snoc Z z)) =
      (∑ γ : Fin 4 → ι, (a (γ 0) (γ 1) * a (γ 2) (γ 3)) *
        (low 0 (![P, E (γ 0), E (γ 2), z]) *
          low (k + 1) (Fin.cons (E (γ 1)) (Fin.snoc Z (E (γ 3)))))) := by
  simpa only [co1, Int.cast_one, one_mul] using
    (dCU (p := 0) (q := k + 1) (k := k + 1)
      (1) (bXl k) a low E (Fin.cons P (Fin.snoc Z z))
      (fun ends => ![P, ends 0, ends 2, z])
      (fun ends => Fin.cons (ends 1) (Fin.snoc Z (ends 3)))
      (fun ends => vQh P Z z ends))
theorem vPa :
    evaluate (co2 k) a low E (Fin.cons P (Fin.snoc Z z)) =
      -(∑ γ : Fin 4 → ι, (a (γ 0) (γ 1) * a (γ 2) (γ 3)) *
        (low 0 (![P, E (γ 0), E (γ 1), E (γ 3)]) *
          low (k + 1) (Fin.cons (E (γ 2)) (Fin.snoc Z z)))) := by
  simpa only [co2, Int.cast_neg, Int.cast_one, neg_one_mul] using
    (dCU (p := 0) (q := k + 1) (k := k + 1)
      (-1) (fQ9 k) a low E (Fin.cons P (Fin.snoc Z z))
      (fun ends => ![P, ends 0, ends 1, ends 3])
      (fun ends => Fin.cons (ends 2) (Fin.snoc Z z))
      (fun ends => vQi P Z z ends))
theorem vPb :
    evaluate (co3 k) a low E (Fin.cons P (Fin.snoc Z z)) =
      (∑ γ : Fin 4 → ι, (a (γ 0) (γ 1) * a (γ 2) (γ 3)) *
        (low 0 (![P, E (γ 1), E (γ 2), z]) *
          low (k + 1) (Fin.cons (E (γ 0)) (Fin.snoc Z (E (γ 3)))))) := by
  simpa only [co3, Int.cast_one, one_mul] using
    (dCU (p := 0) (q := k + 1) (k := k + 1)
      (1) (dCT k) a low E (Fin.cons P (Fin.snoc Z z))
      (fun ends => ![P, ends 1, ends 2, z])
      (fun ends => Fin.cons (ends 0) (Fin.snoc Z (ends 3)))
      (fun ends => vQj P Z z ends))
theorem vPc (l : Fin (k + 3)) :
    evaluate (co4 k l) a low E (Fin.cons P (Fin.snoc Z z)) =
      -(∑ γ : Fin 4 → ι, (a (γ 0) (γ 1) * a (γ 2) (γ 3)) *
        (low 0 (![P, E (γ 0), Z l, E (γ 3)]) *
          low (k + 1) (Fin.cons (E (γ 1)) (Fin.snoc (Function.update Z l (E (γ 2))) z)))) := by
  simpa only [co4, Int.cast_neg, Int.cast_one, neg_one_mul] using
    (dCU (p := 0) (q := k + 1) (k := k + 1)
      (-1) (eRo k l) a low E (Fin.cons P (Fin.snoc Z z))
      (fun ends => ![P, ends 0, Z l, ends 3])
      (fun ends => Fin.cons (ends 1) (Fin.snoc (Function.update Z l (ends 2)) z))
      (fun ends => vQk l P Z z ends))
theorem vPd :
    evaluate (co5 k) a low E (Fin.cons P (Fin.snoc Z z)) =
      (∑ γ : Fin 4 → ι, (a (γ 0) (γ 1) * a (γ 2) (γ 3)) *
        (low 1 (![E (γ 0), P, E (γ 1), E (γ 2), z]) *
          low (k) (Fin.snoc Z (E (γ 3))))) := by
  simpa only [co5, Int.cast_one, one_mul] using
    (dCU (p := 1) (q := k) (k := k + 1)
      (1) (cR4 k) a low E (Fin.cons P (Fin.snoc Z z))
      (fun ends => ![ends 0, P, ends 1, ends 2, z])
      (fun ends => Fin.snoc Z (ends 3))
      (fun ends => jHw P Z z ends))
theorem vPe (l : Fin (k + 3)) :
    evaluate (co6 k l) a low E (Fin.cons P (Fin.snoc Z z)) =
      -(∑ γ : Fin 4 → ι, (a (γ 0) (γ 1) * a (γ 2) (γ 3)) *
        (low 0 (![P, E (γ 1), Z l, E (γ 3)]) *
          low (k + 1) (Fin.cons (E (γ 0)) (Fin.snoc (Function.update Z l (E (γ 2))) z)))) := by
  simpa only [co6, Int.cast_neg, Int.cast_one, neg_one_mul] using
    (dCU (p := 0) (q := k + 1) (k := k + 1)
      (-1) (eRp k l) a low E (Fin.cons P (Fin.snoc Z z))
      (fun ends => ![P, ends 1, Z l, ends 3])
      (fun ends => Fin.cons (ends 0) (Fin.snoc (Function.update Z l (ends 2)) z))
      (fun ends => vQl l P Z z ends))
theorem vPf (l : Fin (k + 3)) :
    evaluate (co7 k l) a low E (Fin.cons P (Fin.snoc Z z)) =
      -(∑ γ : Fin 4 → ι, (a (γ 0) (γ 1) * a (γ 2) (γ 3)) *
        (low 1 (![E (γ 0), P, E (γ 1), Z l, E (γ 3)]) *
          low (k) (Fin.snoc (Function.update Z l (E (γ 2))) z))) := by
  simpa only [co7, Int.cast_neg, Int.cast_one, neg_one_mul] using
    (dCU (p := 1) (q := k) (k := k + 1)
      (-1) (doN k l) a low E (Fin.cons P (Fin.snoc Z z))
      (fun ends => ![ends 0, P, ends 1, Z l, ends 3])
      (fun ends => Fin.snoc (Function.update Z l (ends 2)) z)
      (fun ends => jHx l P Z z ends))
theorem vPi :
    evaluate (jHt k) a low E (Fin.cons P (Fin.snoc Z z)) =
      -(∑ γ : Fin 4 → ι, (a (γ 0) (γ 1) * a (γ 2) (γ 3)) *
        (low 1 (![P, E (γ 0), E (γ 2), z, E (γ 1)]) *
          low (k) (Fin.snoc Z (E (γ 3))))) := by
  simpa only [jHt, Int.cast_neg, Int.cast_one, neg_one_mul] using
    (dCU (p := 1) (q := k) (k := k + 1)
      (-1) (jHi k) a low E (Fin.cons P (Fin.snoc Z z))
      (fun ends => ![P, ends 0, ends 2, z, ends 1])
      (fun ends => Fin.snoc Z (ends 3))
      (fun ends => vQm P Z z ends))
theorem vPj :
    evaluate (jHu k) a low E (Fin.cons P (Fin.snoc Z z)) =
      -(∑ γ : Fin 4 → ι, (a (γ 0) (γ 1) * a (γ 2) (γ 3)) *
        (low 1 (![E (γ 2), E (γ 0), z, P, E (γ 1)]) *
          low (k) (Fin.snoc Z (E (γ 3))))) := by
  simpa only [jHu, Int.cast_neg, Int.cast_one, neg_one_mul] using
    (dCU (p := 1) (q := k) (k := k + 1)
      (-1) (jHj k) a low E (Fin.cons P (Fin.snoc Z z))
      (fun ends => ![ends 2, ends 0, z, P, ends 1])
      (fun ends => Fin.snoc Z (ends 3))
      (fun ends => vQn P Z z ends))
theorem vPk :
    evaluate (jHv k) a low E (Fin.cons P (Fin.snoc Z z)) =
      (∑ γ : Fin 4 → ι, (a (γ 0) (γ 1) * a (γ 2) (γ 3)) *
        (low 1 (![z, E (γ 0), P, E (γ 2), E (γ 1)]) *
          low (k) (Fin.snoc Z (E (γ 3))))) := by
  simpa only [jHv, Int.cast_one, one_mul] using
    (dCU (p := 1) (q := k) (k := k + 1)
      (1) (jHk k) a low E (Fin.cons P (Fin.snoc Z z))
      (fun ends => ![z, ends 0, P, ends 2, ends 1])
      (fun ends => Fin.snoc Z (ends 3))
      (fun ends => vQo P Z z ends))
theorem vPl (l : Fin (k + 3)) :
    evaluate (gA6 k l) a low E (Fin.cons P (Fin.snoc Z z)) =
      (∑ γ : Fin 4 → ι, (a (γ 0) (γ 1) * a (γ 2) (γ 3)) *
        (low 1 (![P, E (γ 0), Z l, E (γ 3), E (γ 1)]) *
          low (k) (Fin.snoc (Function.update Z l (E (γ 2))) z))) := by
  simpa only [gA6, Int.cast_one, one_mul] using
    (dCU (p := 1) (q := k) (k := k + 1)
      (1) (jHl k l) a low E (Fin.cons P (Fin.snoc Z z))
      (fun ends => ![P, ends 0, Z l, ends 3, ends 1])
      (fun ends => Fin.snoc (Function.update Z l (ends 2)) z)
      (fun ends => vQp l P Z z ends))
theorem vPm (l : Fin (k + 3)) :
    evaluate (gA7 k l) a low E (Fin.cons P (Fin.snoc Z z)) =
      (∑ γ : Fin 4 → ι, (a (γ 0) (γ 1) * a (γ 2) (γ 3)) *
        (low 1 (![Z l, E (γ 0), E (γ 3), P, E (γ 1)]) *
          low (k) (Fin.snoc (Function.update Z l (E (γ 2))) z))) := by
  simpa only [gA7, Int.cast_one, one_mul] using
    (dCU (p := 1) (q := k) (k := k + 1)
      (1) (jHm k l) a low E (Fin.cons P (Fin.snoc Z z))
      (fun ends => ![Z l, ends 0, ends 3, P, ends 1])
      (fun ends => Fin.snoc (Function.update Z l (ends 2)) z)
      (fun ends => vQq l P Z z ends))
theorem vPn (l : Fin (k + 3)) :
    evaluate (gA8 k l) a low E (Fin.cons P (Fin.snoc Z z)) =
      -(∑ γ : Fin 4 → ι, (a (γ 0) (γ 1) * a (γ 2) (γ 3)) *
        (low 1 (![E (γ 3), E (γ 0), P, Z l, E (γ 1)]) *
          low (k) (Fin.snoc (Function.update Z l (E (γ 2))) z))) := by
  simpa only [gA8, Int.cast_neg, Int.cast_one, neg_one_mul] using
    (dCU (p := 1) (q := k) (k := k + 1)
      (-1) (jHn k l) a low E (Fin.cons P (Fin.snoc Z z))
      (fun ends => ![ends 3, ends 0, P, Z l, ends 1])
      (fun ends => Fin.snoc (Function.update Z l (ends 2)) z)
      (fun ends => vQr l P Z z ends))
end Evaluation
def iko (k : ℕ) : List (ap6 (k + 1)) :=
  [co1 k, co2 k] ++
    (List.finRange (k + 3)).map (co4 k) ++
    [co5 k, co3 k] ++
    (List.finRange (k + 3)).map (co6 k) ++
    (List.finRange (k + 3)).map (co7 k)
def ikp (k : ℕ) : List (ap6 (k + 1)) :=
  [jHt k, jHu k, jHv k] ++
    (List.finRange (k + 3)).flatMap
      (fun l => [gA6 k l, gA7 k l, gA8 k l])
def o3U (k : ℕ) : List (ap6 (k + 1)) :=
  ikp k ++ iko k
def o3T {k : ℕ} (ps : List (ap6 k)) :
    List (ap6 (k + 1)) :=
  ps.flatMap (fun r => [d9w r, d9x r])
def o3S (k : ℕ) (ps : List (ap6 k)) :
    List (ap6 (k + 1)) :=
  o3T ps ++ o3U k
theorem vO8 (k : ℕ) (ev : ap6 (k + 1) → ℝ) :
    ((iko k).map ev).sum =
      ev (co1 k) + ev (co2 k) + (∑ l, ev (co4 k l)) +
        ev (co5 k) + ev (co3 k) + (∑ l, ev (co6 k l)) + ∑ l, ev (co7 k l) := by
  simp only [iko, List.map_append, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, List.map_map, Function.comp_def,
    ← Fin.sum_univ_def]
  ring
theorem vPh (k : ℕ) (ev : ap6 (k + 1) → ℝ) :
    ((ikp k).map ev).sum =
      ev (jHt k) + ev (jHu k) + ev (jHv k) +
        ∑ l, (ev (gA6 k l) + ev (gA7 k l) + ev (gA8 k l)) := by
  have haux (ls : List (Fin (k + 3))) :
      ((ls.flatMap (fun l => [gA6 k l, gA7 k l, gA8 k l])).map ev).sum =
        (ls.map (fun l => ev (gA6 k l) + ev (gA7 k l) + ev (gA8 k l))).sum := by
    induction ls with
    | nil => rfl
    | cons l ls ih =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ih]
        ring
  simp only [ikp, List.map_append, List.sum_append, haux,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    ← Fin.sum_univ_def]
  ring
end PoincareMT.bY.Local.ap6
end vQg
section vQs
set_option maxHeartbeats 4000000
namespace PoincareMT.bY.Local.ap6
private abbrev S4 := Fin 4 ⊕ Fin 4
private noncomputable abbrev fiS
    (left right : Fin 4 → S4)
    (h : Function.Bijective (Sum.elim left right)) : S4 ≃ S4 :=
  Equiv.ofBijective (Sum.elim left right) h
noncomputable abbrev ikq : ap6 0 :=
  ⟨0, 0, 1, fiS
    ![.inl 0, .inl 1, .inr 2, .inr 1]
    ![.inr 0, .inr 3, .inl 2, .inl 3] (by decide)⟩
noncomputable abbrev ikr : ap6 0 :=
  ⟨0, 0, -2, fiS
    ![.inl 1, .inr 2, .inr 0, .inl 3]
    ![.inr 3, .inl 0, .inl 2, .inr 1] (by decide)⟩
noncomputable abbrev iks : ap6 0 :=
  ⟨0, 0, 2, fiS
    ![.inr 2, .inl 0, .inr 0, .inl 3]
    ![.inl 1, .inr 3, .inl 2, .inr 1] (by decide)⟩
noncomputable abbrev ikt : ap6 0 :=
  ⟨0, 0, 1, fiS
    ![.inl 0, .inl 1, .inl 2, .inr 1]
    ![.inr 0, .inr 2, .inr 3, .inl 3] (by decide)⟩
noncomputable abbrev iku : ap6 0 :=
  ⟨0, 0, -1, fiS
    ![.inl 0, .inr 2, .inr 3, .inr 1]
    ![.inr 0, .inl 1, .inl 2, .inl 3] (by decide)⟩
noncomputable abbrev ikv : ap6 0 :=
  ⟨0, 0, -1, fiS
    ![.inl 1, .inr 2, .inr 3, .inr 1]
    ![.inl 0, .inr 0, .inl 2, .inl 3] (by decide)⟩
noncomputable abbrev ikw : ap6 0 :=
  ⟨0, 0, -1, fiS
    ![.inl 2, .inr 2, .inr 3, .inr 1]
    ![.inl 0, .inl 1, .inr 0, .inl 3] (by decide)⟩
theorem lyW
    {ι β : Type*} [Fintype ι] [AddCommMonoid β]
    (f : (Fin 4 → ι) → β) :
    (∑ γ : Fin 4 → ι, f γ) =
      ∑ i0 : ι, ∑ i1 : ι, ∑ i2 : ι, ∑ i3 : ι,
        f ![i0, i1, i2, i3] := by
  let e : (ι × (ι × (ι × ι))) ≃ (Fin 4 → ι) :=
    Equiv.ofBijective
      (fun p => ![p.1, p.2.1, p.2.2.1, p.2.2.2]) (by
        constructor
        · intro x y h
          rcases x with ⟨x0, x1, x2, x3⟩
          rcases y with ⟨y0, y1, y2, y3⟩
          apply Prod.ext
          · exact congrFun h 0
          · apply Prod.ext
            · exact congrFun h 1
            · apply Prod.ext
              · exact congrFun h 2
              · exact congrFun h 3
        · intro f
          exact ⟨(f 0, f 1, f 2, f 3), by
            funext i
            fin_cases i <;> rfl⟩)
  have hs : (∑ p : ι × (ι × (ι × ι)), f ![p.1, p.2.1, p.2.2.1, p.2.2.2]) =
      ∑ γ : Fin 4 → ι, f γ := Fintype.sum_equiv e _ _ (fun _ => rfl)
  simpa only [Fintype.sum_prod_type] using hs.symm
def jHy
    {ι V : Type*} [Fintype ι]
    (a : ι → ι → ℝ)
    (low : (m : ℕ) → (Fin (m + 4) → V) → ℝ)
    (E : ι → V) (X : Fin 4 → V) : ℝ :=
  ∑ γ : Fin 4 → ι, (a (γ 0) (γ 1) * a (γ 2) (γ 3)) *
    (low 0 (fun j => Sum.elim X (fun s => E (γ s))
        (![.inl 0, .inl 1, .inr 2, .inr 1] j)) *
      low 0 (fun j => Sum.elim X (fun s => E (γ s))
        (![.inr 0, .inr 3, .inl 2, .inl 3] j)) -
    2 * (low 0 (fun j => Sum.elim X (fun s => E (γ s))
        (![.inl 1, .inr 2, .inr 0, .inl 3] j)) *
      low 0 (fun j => Sum.elim X (fun s => E (γ s))
        (![.inr 3, .inl 0, .inl 2, .inr 1] j))) +
    2 * (low 0 (fun j => Sum.elim X (fun s => E (γ s))
        (![.inr 2, .inl 0, .inr 0, .inl 3] j)) *
      low 0 (fun j => Sum.elim X (fun s => E (γ s))
        (![.inl 1, .inr 3, .inl 2, .inr 1] j))) +
    low 0 (fun j => Sum.elim X (fun s => E (γ s))
        (![.inl 0, .inl 1, .inl 2, .inr 1] j)) *
      low 0 (fun j => Sum.elim X (fun s => E (γ s))
        (![.inr 0, .inr 2, .inr 3, .inl 3] j)) -
    low 0 (fun j => Sum.elim X (fun s => E (γ s))
        (![.inl 0, .inr 2, .inr 3, .inr 1] j)) *
      low 0 (fun j => Sum.elim X (fun s => E (γ s))
        (![.inr 0, .inl 1, .inl 2, .inl 3] j)) -
    low 0 (fun j => Sum.elim X (fun s => E (γ s))
        (![.inl 1, .inr 2, .inr 3, .inr 1] j)) *
      low 0 (fun j => Sum.elim X (fun s => E (γ s))
        (![.inl 0, .inr 0, .inl 2, .inl 3] j)) -
    low 0 (fun j => Sum.elim X (fun s => E (γ s))
        (![.inl 2, .inr 2, .inr 3, .inr 1] j)) *
      low 0 (fun j => Sum.elim X (fun s => E (γ s))
        (![.inl 0, .inl 1, .inr 0, .inl 3] j)))
theorem vQt
    {ι V : Type*} [Fintype ι]
    (a : ι → ι → ℝ) (low : (m : ℕ) → (Fin (m + 4) → V) → ℝ)
    (E : ι → V) (X : Fin 4 → V) :
    evaluate ikq a low E X + evaluate ikr a low E X +
      evaluate iks a low E X + evaluate ikt a low E X +
      evaluate iku a low E X + evaluate ikv a low E X +
      evaluate ikw a low E X = jHy a low E X := by
  classical
  simp only [jHy, evaluate, ikq, ikr, iks,
    ikt, iku, ikv, ikw, fiS,
    Equiv.coe_fn_mk, Equiv.ofBijective, Sum.elim_inl, Sum.elim_inr,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro γ _
  ring
end PoincareMT.bY.Local.ap6
end vQs
end
section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter Metric
open scoped Topology SchwartzMap ContDiff LineDeriv Convolution
noncomputable section
namespace PoincareMT.bFo
open bOV
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
def a5I (u : ahl n) (v : E) (h : ℝ) : ahl n :=
  h⁻¹ • (bTu (h • v) u - u)
theorem vWs (u w : ahl n) (a : E) :
    inner ℝ (bTu a u) w = inner ℝ u (bTu (-a) w) := by
  calc
    _ = ∫ x, u (x + a) * w x := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [fRz a u] with x hx
      rw [hx]
      simp only [Real.inner_apply, mul_comm]
    _ = ∫ x, u x * w (x - a) := by
      simpa only [add_sub_cancel_right] using
        integral_add_right_eq_self (fun x => u x * w (x - a)) a
    _ = _ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [fRz (-a) w] with x hx
      rw [hx]
      simp only [Real.inner_apply, sub_eq_add_neg, mul_comm]
theorem vWt (u w : ahl n) (v : E) (h : ℝ) :
    inner ℝ (a5I u v h) w =
      -(inner ℝ u (a5I w v (-h))) := by
  simp only [a5I, real_inner_smul_left, real_inner_smul_right,
    inner_sub_left, inner_sub_right, inner_neg_right, vWs, neg_smul, inv_neg]
  ring
theorem gBE (v : E) (h : ℝ) :
    Qs (fun u : ahl n => a5I u v h) := by
  have adx : Qs (bTu (h • v) : ahl n → ahl n) :=
    (Lp.isometry_compMeasurePreserving
      (measurePreserving_add_right volume (h • v))).continuous
  change Qs (fun u : ahl n => (h⁻¹ : ℝ) • (bTu (h • v) u - u))
  exact (continuous_const : Qs (fun _ : ahl n => (h⁻¹ : ℝ))).smul
    (adx.sub continuous_id)
theorem vWu {f : E → ℝ} (v : E)
    (hf : Qy ℝ 1 f) (aCX : MemLp f 2 volume)
    (hD : MemLp (fun x => fderiv ℝ f x v) 2 volume) (h : ℝ) :
    ‖a5I (aCX.toLp f) v h‖ ≤
      ‖hD.toLp (fun x => fderiv ℝ f x v)‖ := by
  by_cases hh : h = 0
  · subst h
    simp only [a5I, inv_zero, zero_smul, norm_zero, norm_nonneg]
  · have vWv : MemLp (fun x => fderiv ℝ f x (h • v)) 2 volume := by
      simpa only [map_smul, smul_eq_mul] using hD.const_mul h
    have zQ := vWw hf aCX (h • v) vWv
    simp only [map_smul, smul_eq_mul, mul_pow, integral_const_mul] at zQ
    rw [← eqI hD] at zQ
    have hnorm : ‖bTu (h • v) (aCX.toLp f) - aCX.toLp f‖ ≤
        |h| * ‖hD.toLp (fun x => fderiv ℝ f x v)‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _))).mp
      simpa only [mul_pow, sq_abs] using zQ
    calc
      _ = |h⁻¹| * ‖bTu (h • v) (aCX.toLp f) - aCX.toLp f‖ := by
        rw [a5I, norm_smul, Real.norm_eq_abs]
      _ ≤ |h⁻¹| * (|h| * ‖hD.toLp (fun x => fderiv ℝ f x v)‖) :=
        mul_le_mul_of_nonneg_left hnorm (abs_nonneg _)
      _ = _ := by
        rw [← mul_assoc, ← abs_mul, inv_mul_cancel₀ hh, abs_one, one_mul]
theorem vWx {α β : Type*} [Qc β]
    (e : α → β) (he : DenseRange e) (U D : β → ahl n)
    (hU : Qs U) (hD : Qs D) (v : E)
    (hbound : ∀ a h, ‖a5I (U (e a)) v h‖ ≤ ‖D (e a)‖)
    (z : β) (h : ℝ) : ‖a5I (U z) v h‖ ≤ ‖D z‖ := by
  exact he.induction_on z
    (isClosed_le ((gBE v h).comp hU).norm hD.norm)
    (fun a => hbound a h)
theorem bLz (u : ahl n) (φ : 𝓢(E, ℝ)) :
    inner ℝ u (φ.toLp 2 volume) = ∫ x, u x * φ x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [φ.coeFn_toLp 2 volume] with x hx
  rw [hx]
  simp only [Real.inner_apply, mul_comm]
theorem vWy (u : ahl n) (v : E) (h : ℝ)
    (φ : 𝓢(E, ℝ)) :
    inner ℝ (bTu (h • v) u) (φ.toLp 2 volume) =
      ∫ x, u x * φ (x - h • v) := by
  rw [bLz]
  calc
    _ = ∫ x, u (x + h • v) * φ x := by
      apply integral_congr_ae
      filter_upwards [fRz (h • v) u] with x hx
      rw [hx]
    _ = _ := by
      simpa only [add_sub_cancel_right] using
        integral_add_right_eq_self (fun x => u x * φ (x - h • v)) (h • v)
theorem vWz (u : ahl n) (v : E) (h : ℝ)
    (φ : 𝓢(E, ℝ)) :
    inner ℝ (a5I u v h) (φ.toLp 2 volume) =
      h⁻¹ * ((∫ x, u x * φ (x - h • v)) - ∫ x, u x * φ x) := by
  rw [a5I, real_inner_smul_left, inner_sub_left,
    vWy, bLz]
theorem vWA (u : ahl n) (v : E)
    (φ : 𝓢(E, ℝ)) (hφ : Jb φ) :
    Ql (fun h : ℝ => ∫ x, u x * φ (x - h • v))
      (-(∫ x, u x * fderiv ℝ φ x v)) 0 := by
  have hD : Qs (fun x => fderiv ℝ φ x v) :=
    ((φ.smooth 1).continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨B, hB⟩ := (hφ.fderiv_apply ℝ v).exists_bound_of_continuous hD
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  obtain ⟨R, hR, hsupport⟩ := hφ.isBounded.exists_pos_norm_le
  let K : Set E := closedBall 0 (R + ‖v‖)
  let A : ℝ → E → ℝ := fun h x => u x * φ (x - h • v)
  let A' : ℝ → E → ℝ := fun h x => -(u x * fderiv ℝ φ (x - h • v) v)
  let euK : E → ℝ := K.indicator (fun x => ‖u x‖ * B)
  have hK : Qh K := isCompact_closedBall _ _
  have hloc : IntegrableOn (fun x => ‖u x‖ * B) K volume :=
    (((Lp.memLp u).locallyIntegrable (by norm_num)).integrableOn_isCompact hK).norm.mul_const B
  have hbound : Integrable euK volume := hloc.integrable_indicator hK.measurableSet
  have hmeas (h : ℝ) : AEStronglyMeasurable (A h) volume :=
    (Lp.memLp u).aestronglyMeasurable.mul
      (φ.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  have hA0 : Integrable (A 0) volume := by
    convert! (Lp.memLp u).integrable_mul (φ.memLp 2 volume) using 1 <;>
      first | rfl | (funext x; simp only [A, zero_smul, sub_zero, Pi.mul_apply])
  have lAt : AEStronglyMeasurable (A' 0) volume := by
    convert! ((Lp.memLp u).aestronglyMeasurable.mul hD.aestronglyMeasurable).neg using 1 <;>
      first | rfl | (funext x; simp only [A', zero_smul, sub_zero, Pi.neg_apply, Pi.mul_apply])
  have hderiv (h : ℝ) (x : E) : Ql (fun t => A t x) (A' h x) h := by
    have abf : Ql (fun t : ℝ => x - t • v) (-v) h := by
      convert! (hasDerivAt_const h x).sub ((hasDerivAt_id h).smul_const v) using 1 <;>
        first | rfl | simp only [one_smul, zero_sub, Pi.sub_apply, id_eq]
    have af3 : Ql (fun t : ℝ => φ (x - t • v))
        (fderiv ℝ φ (x - h • v) (-v)) h :=
      (φ.differentiable (x - h • v)).hasFDerivAt.comp_hasDerivAt h abf
    simpa only [A, A', map_neg, mul_neg] using af3.const_mul (u x)
  have hdom (x : E) (h : ℝ) (hh : h ∈ Ioo (-1 : ℝ) 1) : ‖A' h x‖ ≤ euK x := by
    by_cases hx : x ∈ K
    · dsimp only [euK]
      rw [indicator_of_mem hx]
      simp only [A', norm_neg, norm_mul]
      exact mul_le_mul_of_nonneg_left (hB (x - h • v)) (norm_nonneg _)
    · have hnot : x - h • v ∉ tsupport φ := by
        intro hs
        apply hx
        change ‖x - 0‖ ≤ R + ‖v‖
        rw [sub_zero]
        have hhv : ‖h • v‖ ≤ ‖v‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ⟨hh.1.le, hh.2.le⟩)
        calc
          ‖x‖ = ‖(x - h • v) + h • v‖ := by rw [sub_add_cancel]
          _ ≤ ‖x - h • v‖ + ‖h • v‖ := norm_add_le _ _
          _ ≤ R + ‖v‖ := add_le_add (hsupport _ hs) hhv
      dsimp only [euK]
      rw [indicator_of_notMem hx]
      simp only [A', fderiv_of_notMem_tsupport ℝ hnot,
        ContinuousLinearMap.zero_apply, mul_zero, neg_zero, norm_zero, le_refl]
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := A) (F' := A') (bound := euK)
    (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
    (Eventually.of_forall hmeas) hA0 lAt
    (Eventually.of_forall hdom) hbound
    (Eventually.of_forall (fun x h _ => hderiv h x))
  simpa only [A, A', zero_smul, sub_zero, integral_neg] using h.2
theorem jIf (u : ahl n) {K : Set E}
    (hK : Qh K) (huK : ∀ᵐ x ∂volume, x ∉ K → u x = 0) :
    Integrable (u : E → ℝ) volume := by
  have hloc : IntegrableOn (u : E → ℝ) K volume :=
    ((Lp.memLp u).locallyIntegrable (by norm_num)).integrableOn_isCompact hK
  exact hloc.integrable_of_ae_notMem_eq_zero huK
theorem vWB (u : ahl n)
    (hu : Integrable (u : E → ℝ) volume) (v : E) (φ : 𝓢(E, ℝ)) :
    Ql (fun h : ℝ => ∫ x, u x * φ (x - h • v))
      (-(∫ x, u x * fderiv ℝ φ x v)) 0 := by
  let B : ℝ := SchwartzMap.seminorm ℝ 0 0 (∂_{v} φ)
  have hB (x : E) : ‖fderiv ℝ φ x v‖ ≤ B := by
    simpa only [B, SchwartzMap.lineDerivOp_apply_eq_fderiv] using
      (∂_{v} φ).norm_le_seminorm ℝ x
  have hD : Qs (fun x => fderiv ℝ φ x v) :=
    ((φ.smooth 1).continuous_fderiv one_ne_zero).clm_apply continuous_const
  let A : ℝ → E → ℝ := fun h x => u x * φ (x - h • v)
  let A' : ℝ → E → ℝ := fun h x => -(u x * fderiv ℝ φ (x - h • v) v)
  let euK : E → ℝ := fun x => ‖u x‖ * B
  have hbound : Integrable euK volume := hu.norm.mul_const B
  have hmeas (h : ℝ) : AEStronglyMeasurable (A h) volume :=
    (Lp.memLp u).aestronglyMeasurable.mul
      (φ.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  have hA0 : Integrable (A 0) volume := by
    convert! (Lp.memLp u).integrable_mul (φ.memLp 2 volume) using 1 <;>
      first | rfl | (funext x; simp only [A, zero_smul, sub_zero, Pi.mul_apply])
  have lAt : AEStronglyMeasurable (A' 0) volume := by
    convert! ((Lp.memLp u).aestronglyMeasurable.mul hD.aestronglyMeasurable).neg using 1 <;>
      first | rfl | (funext x; simp only [A', zero_smul, sub_zero, Pi.neg_apply, Pi.mul_apply])
  have hderiv (h : ℝ) (x : E) : Ql (fun t => A t x) (A' h x) h := by
    have abf : Ql (fun t : ℝ => x - t • v) (-v) h := by
      convert! (hasDerivAt_const h x).sub ((hasDerivAt_id h).smul_const v) using 1 <;>
        first | rfl | simp only [one_smul, zero_sub, Pi.sub_apply, id_eq]
    have af3 : Ql (fun t : ℝ => φ (x - t • v))
        (fderiv ℝ φ (x - h • v) (-v)) h :=
      (φ.differentiable (x - h • v)).hasFDerivAt.comp_hasDerivAt h abf
    simpa only [A, A', map_neg, mul_neg] using af3.const_mul (u x)
  have hdom (x : E) (h : ℝ) (_hh : h ∈ Ioo (-1 : ℝ) 1) : ‖A' h x‖ ≤ euK x := by
    simp only [A', euK, norm_neg, norm_mul]
    exact mul_le_mul_of_nonneg_left (hB (x - h • v)) (norm_nonneg _)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := A) (F' := A') (bound := euK)
    (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
    (Eventually.of_forall hmeas) hA0 lAt
    (Eventually.of_forall hdom) hbound
    (Eventually.of_forall (fun x h _ => hderiv h x))
  simpa only [A, A', zero_smul, sub_zero, integral_neg] using h.2
theorem vWC (u : ahl n)
    (hu : Integrable (u : E → ℝ) volume) (v : E) (φ : 𝓢(E, ℝ)) :
    Tendsto (fun h => inner ℝ (a5I u v h) (φ.toLp 2 volume))
      (𝓝[≠] (0 : ℝ)) (𝓝 (-(∫ x, u x * fderiv ℝ φ x v))) := by
  have heq : (fun h : ℝ => inner ℝ (a5I u v h) (φ.toLp 2 volume)) =
      slope (fun h : ℝ => ∫ x, u x * φ (x - h • v)) 0 := by
    funext h
    rw [vWz, slope_def_field]
    simp only [zero_smul, sub_zero, div_eq_mul_inv]
    ring
  rw [heq]
  exact (vWB u hu v φ).tendsto_slope
theorem vWD
    (u : ahl n) (hu : Integrable (u : E → ℝ) volume) (v : E) {C : ℝ}
    (hbound : ∀ᶠ h in 𝓝[≠] (0 : ℝ), ‖a5I u v h‖ ≤ C) :
    ∃ d : ahl n, ‖d‖ ≤ C ∧ ∀ φ : 𝓢(E, ℝ),
      inner ℝ d (φ.toLp 2 volume) = -(∫ x, u x * fderiv ℝ φ x v) := by
  let ell : ℝ → WeakDual ℝ (ahl n) := fun h =>
    StrongDual.toWeakDual (InnerProductSpace.toDual ℝ (ahl n)
      (a5I u v h))
  have hmem : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      ell h ∈ WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ (ahl n)) C := by
    filter_upwards [hbound] with h hh
    simpa only [mem_preimage, mem_closedBall, dist_zero_right, ell,
      StrongDual.toStrongDual_toWeakDual, LinearIsometryEquiv.norm_map] using hh
  have hcompact : Qh
      (WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ (ahl n)) C) :=
    WeakDual.isCompact_closedBall (0 : StrongDual ℝ (ahl n)) C
  obtain ⟨L, hL, fjd⟩ :=
    hcompact.exists_mapClusterPt (Filter.tendsto_principal.mpr hmem)
  let d : ahl n := (InnerProductSpace.toDual ℝ (ahl n)).symm
    (WeakDual.toStrongDual L)
  refine ⟨d, ?_, ?_⟩
  · simpa only [mem_preimage, mem_closedBall, dist_zero_right, d,
      LinearIsometryEquiv.norm_map] using hL
  · intro φ
    have af3 : MapClusterPt (L (φ.toLp 2 volume)) (𝓝[≠] (0 : ℝ))
        (fun h => inner ℝ (a5I u v h) (φ.toLp 2 volume)) := by
      simpa only [Function.comp_def, ell, StrongDual.toWeakDual_apply,
        InnerProductSpace.toDual_apply_apply] using
          MapClusterPt.continuousAt_comp
            (WeakDual.eval_continuous (φ.toLp 2 volume)).continuousAt fjd
    have heq : L (φ.toLp 2 volume) = -(∫ x, u x * fderiv ℝ φ x v) :=
      eq_of_nhds_neBot (af3.clusterPt.mono
        (vWC u hu v φ)).neBot
    simpa only [d, InnerProductSpace.toDual_symm_apply, WeakDual.toStrongDual_apply] using heq
theorem vWE
    (u : ahl n) (hu : Integrable (u : E → ℝ) volume) (j : Fin n) {C : ℝ}
    (hbound : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      ‖a5I u (EuclideanSpace.single j 1) h‖ ≤ C) :
    ∃ d : ahl n, ‖d‖ ≤ C ∧ ∀ φ : 𝓢(E, ℝ),
      inner ℝ d (φ.toLp 2 volume) =
        -(∫ x, u x * fderiv ℝ φ x (EuclideanSpace.single j 1)) :=
  vWD u hu
    (EuclideanSpace.single j 1) hbound
section WeakApproximation
open b99
variable {ε : ℝ}
theorem jtg (hε : 0 < ε) (u : ahl n) (x : E) :
    aW5 hε u x = ∫ y, aKO hε y * u (x - y) := by
  simpa only [Lp.toLp_coeFn] using o6n hε (Lp.memLp u) x
theorem o6o (hε : 0 < ε) (u : ahl n) (x : E) :
    aW5 hε u x = ∫ y, u y * aKO hε (y - x) := by
  have adx := (eqx (n := n) hε).comp_measurePreserving
    (measurePreserving_add_right volume (-x))
  change inner ℝ (Lp.compMeasurePreserving (fun y : E => y + -x)
    (measurePreserving_add_right volume (-x))
    ((eqx hε).toLp (aKO hε))) u = _
  rw [Lp.toLp_compMeasurePreserving, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [adx.coeFn_toLp] with y hy
  rw [hy]
  simp only [Function.comp_apply, sub_eq_add_neg, Real.inner_apply, mul_comm]
private theorem vWF (hε : 0 < ε) (u : ahl n) (x : E) :
    Integrable (fun y => aKO hε y * (u (x - y) - u x)) volume := by
  have hshift := (Lp.memLp u).comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
  have hm : Integrable (fun y => aKO hε y * u (x - y)) volume := by
    convert! (eqx hε).integrable_mul hshift using 1
  have h := hm.sub ((d58 hε).mul_const (u x))
  convert! h using 1
  funext y
  simp only [Pi.sub_apply, mul_sub]
private theorem vWG (hε : 0 < ε) (u : ahl n) (x : E) :
    Integrable (fun y => aKO hε y * (u (x - y) - u x) ^ 2) volume := by
  obtain ⟨B, hB⟩ := (fJh (n := n) hε).exists_bound_of_continuous
    (fJg hε)
  have hshift := (Lp.memLp u).comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
  have hm : Integrable (fun y => aKO hε y * u (x - y)) volume := by
    convert! (eqx hε).integrable_mul hshift using 1
  have hs : Integrable (fun y => aKO hε y * u (x - y) ^ 2) volume :=
    hshift.integrable_sq.bdd_mul (fJg hε).aestronglyMeasurable
      (Eventually.of_forall hB)
  have h := (hs.sub (hm.const_mul (2 * u x))).add
    ((d58 hε).mul_const (u x ^ 2))
  apply h.congr
  exact Eventually.of_forall (fun y => by simp only [Pi.add_apply, Pi.sub_apply]; ring)
theorem vWH (hε : 0 < ε) (u : ahl n) (x : E) :
    aW5 hε u x - u x = ∫ y, aKO hε y * (u (x - y) - u x) := by
  have hshift := (Lp.memLp u).comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
  have hm : Integrable (fun y => aKO hε y * u (x - y)) volume := by
    convert! (eqx hε).integrable_mul hshift using 1
  rw [jtg]
  simp_rw [mul_sub]
  rw [integral_sub hm ((d58 hε).mul_const (u x)),
    integral_mul_const, eMf, one_mul]
theorem o6p (hε : 0 < ε) (u : ahl n) (x : E) :
    (aW5 hε u x - u x) ^ 2 ≤
      ∫ y, aKO hε y * (u (x - y) - u x) ^ 2 := by
  rw [vWH]
  exact o6q (d58 hε)
    (vWF hε u x) (vWG hε u x)
    (d57 hε) (eMf hε)
theorem o6r (u : ahl n) (y : E) :
    (∫ x, (u (x - y) - u x) ^ 2) = ‖bTu (-y) u - u‖ ^ 2 := by
  rw [fJE]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (bTu (-y) u) u, fRz (-y) u]
    with x hsub adx
  rw [hsub]
  change (u (x - y) - u x) ^ 2 = (bTu (-y) u x - u x) ^ 2
  rw [adx]
  simp only [sub_eq_add_neg]
theorem o6s (hε : 0 < ε) (u : ahl n) :
    Integrable (fun p : E × E => aKO hε p.1 * (u (p.2 - p.1) - u p.2) ^ 2)
      (volume.prod volume) := by
  have hm : StronglyMeasurable
      (fun p : E × E => aKO hε p.1 * (u (p.2 - p.1) - u p.2) ^ 2) :=
    ((fJg hε).stronglyMeasurable.comp_measurable measurable_fst).mul
      ((((Lp.stronglyMeasurable u).comp_measurable (measurable_snd.sub measurable_fst)).sub
        ((Lp.stronglyMeasurable u).comp_measurable measurable_snd)).pow 2)
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · apply Eventually.of_forall
    intro y
    have hd := ((Lp.memLp u).comp_measurePreserving
      (measurePreserving_add_right volume (-y))).sub (Lp.memLp u)
    simpa only [Function.comp_apply, Pi.sub_apply, sub_eq_add_neg] using
      hd.integrable_sq.const_mul (aKO hε y)
  · have heq : (fun y : E => ∫ x, ‖aKO hε y * (u (x - y) - u x) ^ 2‖) =
        (fun y : E => aKO hε y * ‖bTu (-y) u - u‖ ^ 2) := by
      funext y
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (d57 hε y),
        abs_pow, sq_abs, integral_const_mul, o6r]
    rw [heq]
    exact gte hε
      ((((jIg u).comp continuous_neg).sub continuous_const).norm.pow 2)
theorem o6t (hε : 0 < ε) (u : ahl n) :
    MemLp (fun x => aW5 hε u x - u x) 2 volume := by
  have hm := (o6u hε u).aestronglyMeasurable.sub (Lp.aestronglyMeasurable u)
  apply (memLp_two_iff_integrable_sq hm).mpr
  apply (o6s hε u).integral_prod_right.mono'
    (hm.pow 2)
  apply Eventually.of_forall
  intro x
  change ‖(aW5 hε u x - u x) ^ 2‖ ≤ _
  rw [Real.norm_eq_abs, abs_pow, sq_abs]
  exact o6p hε u x
theorem o6v (hε : 0 < ε) (u : ahl n) : MemLp (aW5 hε u) 2 volume := by
  have h := (o6t hε u).add (Lp.memLp u)
  convert! h using 1
  funext x
  simp only [Pi.add_apply, sub_add_cancel]
def bCt (hε : 0 < ε) (u : ahl n) : ahl n :=
  (o6v hε u).toLp (aW5 hε u)
theorem c9H (hε : 0 < ε) (u : ahl n) :
    bCt hε u =ᵐ[volume] aW5 hε u := (o6v hε u).coeFn_toLp
theorem vWI (hε : 0 < ε) (u : ahl n) :
    ‖bCt hε u - u‖ ^ 2 ≤
      ∫ y, aKO hε y * ‖bTu (-y) u - u‖ ^ 2 := by
  have hi := o6s hε u
  calc
    _ = ∫ x, (aW5 hε u x - u x) ^ 2 := by
      rw [fJE]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (bCt hε u) u, c9H hε u]
        with x hsub hm
      simp only [hsub, Pi.sub_apply, hm]
    _ ≤ ∫ x, ∫ y, aKO hε y * (u (x - y) - u x) ^ 2 :=
      integral_mono (o6t hε u).integrable_sq hi.integral_prod_right
        (o6p hε u)
    _ = ∫ y, ∫ x, aKO hε y * (u (x - y) - u x) ^ 2 :=
      (integral_integral_swap hi).symm
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun y => by
        dsimp only
        rw [integral_const_mul, o6r])
theorem vWJ (hε : 0 < ε) (u : ahl n)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hbound : ∀ y : E, ‖y‖ ≤ ε → ‖bTu (-y) u - u‖ ≤ δ) :
    ‖bCt hε u - u‖ ≤ δ := by
  apply (sq_le_sq₀ (norm_nonneg _) hδ).mp
  apply (vWI hε u).trans
  calc
    _ ≤ ∫ y, aKO hε y * δ ^ 2 := by
      apply integral_mono
        (gte hε
          ((((jIg u).comp continuous_neg).sub continuous_const).norm.pow 2))
        ((d58 hε).mul_const _)
      intro y
      by_cases hy : aKO hε y = 0
      · simp only [hy, zero_mul, le_refl]
      · exact mul_le_mul_of_nonneg_left
          ((sq_le_sq₀ (norm_nonneg _) hδ).mpr
            (hbound y (h5A hε hy))) (d57 hε y)
    _ = δ ^ 2 := by rw [integral_mul_const, eMf, one_mul]
theorem vWK (u : ahl n) : bTu (0 : E) u = u := by
  apply Lp.ext
  simpa only [add_zero] using fRz (0 : E) u
theorem dzU (eps : ℕ → ℝ) (oQ : ∀ j, 0 < eps j)
    (bfj : Tendsto eps atTop (𝓝 0)) (u : ahl n) :
    Tendsto (fun j => bCt (oQ j) u) atTop (𝓝 u) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  have hc : Qs (fun y : E => ‖bTu (-y) u - u‖) :=
    (((jIg u).comp continuous_neg).sub continuous_const).norm
  have hz : ‖bTu (-(0 : E)) u - u‖ = 0 := by
    rw [neg_zero, vWK, sub_self, norm_zero]
  have iJ : ∀ᶠ y in 𝓝 (0 : E), ‖bTu (-y) u - u‖ < δ / 2 :=
    (hc.continuousAt.tendsto.eventually (gt_mem_nhds (by rw [hz]; linarith)))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp iJ
  filter_upwards [bfj.eventually (gt_mem_nhds hr)] with j hj
  rw [dist_eq_norm]
  apply (vWJ (oQ j) u (by linarith) ?_).trans_lt
    (half_lt_self hδ)
  intro y hy
  exact (hball (by simpa only [Metric.mem_ball, dist_zero_right] using hy.trans_lt hj)).le
theorem eqm (hε : 0 < ε) (u : ahl n) :
    Qy ℝ ∞ (aW5 hε u) := by
  have heq : aW5 hε u =
      (aKO hε ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (u : E → ℝ)) := by
    funext x
    rw [jtg]
    rfl
  rw [heq]
  exact (fJh hε).contDiff_convolution_left _
    (gtb hε) ((Lp.memLp u).locallyIntegrable (by norm_num))
theorem vWL (hε : 0 < ε) (u : ahl n) {K : Set E}
    (huK : ∀ᵐ y ∂volume, y ∉ K → u y = 0) {x : E} (hx : x ∉ cthickening ε K) :
    aW5 hε u x = 0 := by
  rw [jtg]
  apply integral_eq_zero_of_ae
  have hshift := (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae huK
  filter_upwards [hshift] with y hy
  change aKO hε y * u (x - y) = 0
  by_cases hρ : aKO hε y = 0
  · rw [hρ, zero_mul]
  · have hnot : x - y ∉ K := by
      intro hK
      apply hx
      apply mem_cthickening_of_dist_le x (x - y) ε K hK
      have heq : x - (x - y) = y := by abel
      rw [dist_eq_norm, heq]
      exact h5A hε hρ
    rw [hy hnot, mul_zero]
theorem jti (hε : 0 < ε) (u : ahl n) {K : Set E}
    (huK : ∀ᵐ y ∂volume, y ∉ K → u y = 0) :
    tsupport (aW5 hε u) ⊆ cthickening ε K := by
  apply closure_minimal _ isClosed_cthickening
  intro x hx
  by_contra hxK
  exact hx (vWL hε u huK hxK)
theorem jth (hε : 0 < ε) (u : ahl n) {K : Set E}
    (hK : Qh K) (huK : ∀ᵐ y ∂volume, y ∉ K → u y = 0) :
    Jb (aW5 hε u) :=
  (hK.cthickening (r := ε)).of_isClosed_subset (isClosed_tsupport _)
    (jti hε u huK)
def dzX (hε : 0 < ε) (u : ahl n) {K : Set E}
    (hK : Qh K) (huK : ∀ᵐ y ∂volume, y ∉ K → u y = 0) : 𝓢(E, ℝ) :=
  (jth hε u hK huK).toSchwartzMap (eqm hε u)
theorem ooN (hε : 0 < ε) (u : ahl n) {K : Set E}
    (hK : Qh K) (huK : ∀ᵐ y ∂volume, y ∉ K → u y = 0) :
    (dzX hε u hK huK).toLp 2 volume = bCt hε u := by
  apply Lp.ext
  exact ((dzX hε u hK huK).coeFn_toLp 2 volume).trans
    (c9H hε u).symm
theorem fJn (hε : 0 < ε) (u d : ahl n) (v : E)
    (aaj : ∀ φ : 𝓢(E, ℝ),
      inner ℝ d (φ.toLp 2 volume) = -(∫ y, u y * fderiv ℝ φ y v)) (x : E) :
    fderiv ℝ (aW5 hε u) x v = aW5 hε d x := by
  let φ : 𝓢(E, ℝ) := SchwartzMap.compSubConstCLM ℝ x
    ((fJh hε).toSchwartzMap (gtb hε))
  have hφ (y : E) : φ y = aKO hε (y - x) := rfl
  have aNB : inner ℝ d (φ.toLp 2 volume) = aW5 hε d x := by
    rw [bLz, o6o]
    rfl
  have heq : (fun t : ℝ => ∫ y, u y * φ (y - t • v)) =
      (fun t : ℝ => aW5 hε u (x + t • v)) := by
    funext t
    rw [o6o]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro y
    dsimp only
    rw [hφ]
    congr 2
    abel
  have vWM : Jb φ :=
    (fJh hε).comp_homeomorph (Homeomorph.subRight x)
  have hd := vWA u v φ vWM
  rw [heq, ← aaj φ, aNB] at hd
  have hc : Ql (fun t : ℝ => aW5 hε u (x + t • v))
      (fderiv ℝ (aW5 hε u) x v) 0 := by
    convert!
      (((eqm hε u).differentiable (by simp))
        (x + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 (o6w x v 0)
      using 1 <;> first | rfl | simp only [zero_smul, add_zero]
  exact hc.unique hd
theorem vWN (hε : 0 < ε) (u d : ahl n)
    (hu : Integrable (u : E → ℝ) volume) (v : E)
    (aaj : ∀ φ : 𝓢(E, ℝ),
      inner ℝ d (φ.toLp 2 volume) = -(∫ y, u y * fderiv ℝ φ y v)) (x : E) :
    fderiv ℝ (aW5 hε u) x v = aW5 hε d x :=
  fJn hε u d v aaj x
theorem k36 (hε : 0 < ε) (u d : ahl n)
    {K : Set E} (hK : Qh K) (huK : ∀ᵐ y ∂volume, y ∉ K → u y = 0)
    (v : E) (aaj : ∀ φ : 𝓢(E, ℝ),
      inner ℝ d (φ.toLp 2 volume) = -(∫ y, u y * fderiv ℝ φ y v)) :
    (∂_{v} (dzX hε u hK huK)).toLp 2 volume = bCt hε d := by
  apply Lp.ext
  filter_upwards [(∂_{v} (dzX hε u hK huK)).coeFn_toLp 2 volume,
    c9H hε d] with x hleft hright
  rw [hleft, hright, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  change fderiv ℝ (aW5 hε u) x v = aW5 hε d x
  exact vWN hε u d
    (jIf u hK huK) v aaj x
theorem t6q
    (u : ahl n) (d : Fin n → ahl n) {K : Set E}
    (hK : Qh K) (huK : ∀ᵐ y ∂volume, y ∉ K → u y = 0)
    (aaj : ∀ i (φ : 𝓢(E, ℝ)),
      inner ℝ (d i) (φ.toLp 2 volume) =
        -(∫ y, u y * fderiv ℝ φ y (EuclideanSpace.single i 1)))
    {r : ℝ} (hr : 0 < r) :
    ∃ S : ℕ → 𝓢(E, ℝ),
      (∀ j, Jb (S j) ∧ tsupport (S j) ⊆ cthickening r K) ∧
      Tendsto (fun j => (S j).toLp 2 volume) atTop (𝓝 u) ∧
      ∀ i : Fin n, Tendsto (fun j => (∂_{EuclideanSpace.single i (1 : ℝ)} (S j)).toLp 2 volume)
        atTop (𝓝 (d i)) := by
  let eps : ℕ → ℝ := fun j => r / ((j : ℝ) + 1)
  have oQ (j : ℕ) : 0 < eps j := div_pos hr (by positivity)
  have bxZ (j : ℕ) : eps j ≤ r := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (j : ℝ) + 1)).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have bfj : Tendsto eps atTop (𝓝 0) := by
    simpa only [eps, mul_one_div, mul_zero] using
      (tendsto_const_nhds (x := r)).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let S : ℕ → 𝓢(E, ℝ) := fun j => dzX (oQ j) u hK huK
  refine ⟨S, ?_, ?_, ?_⟩
  · intro j
    refine ⟨jth (oQ j) u hK huK, ?_⟩
    exact (jti (oQ j) u huK).trans (cthickening_mono (bxZ j) K)
  · simpa only [S, ooN] using dzU eps oQ bfj u
  · intro i
    have heq : (fun j => (∂_{EuclideanSpace.single i (1 : ℝ)} (S j)).toLp 2 volume) =
        (fun j => bCt (oQ j) (d i)) := by
      funext j
      exact k36 (oQ j) u (d i) hK huK
        (EuclideanSpace.single i 1) (aaj i)
    rw [heq]
    exact dzU eps oQ bfj (d i)
def a3b : List (Fin n) → 𝓢(E, ℝ) → 𝓢(E, ℝ)
  | [], φ => φ
  | i :: w, φ => ∂_{EuclideanSpace.single i (1 : ℝ)} (a3b w φ)
theorem vWO (w v : List (Fin n)) (φ : 𝓢(E, ℝ)) :
    a3b (w ++ v) φ =
      a3b w (a3b v φ) := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [List.cons_append, a3b, ih]
theorem o6x (q : List (Fin n) → ahl n) (k : ℕ)
    (aaj : ∀ w : List (Fin n), w.length < k → ∀ i (φ : 𝓢(E, ℝ)),
      inner ℝ (q (i :: w)) (φ.toLp 2 volume) =
        -inner ℝ (q w) ((∂_{EuclideanSpace.single i (1 : ℝ)} φ).toLp 2 volume))
    (w : List (Fin n)) (hw : w.length ≤ k) (φ : 𝓢(E, ℝ)) :
    inner ℝ (q w) (φ.toLp 2 volume) = (-1 : ℝ) ^ w.length *
      inner ℝ (q []) ((a3b w.reverse φ).toLp 2 volume) := by
  induction w generalizing φ with
  | nil => simp only [List.length_nil, pow_zero, one_mul, List.reverse_nil,
      a3b]
  | cons i w ih =>
    have hwk : w.length < k := by simp only [List.length_cons] at hw; omega
    rw [aaj w hwk i φ, ih (by omega)]
    simp only [List.length_cons, List.reverse_cons, vWO,
      a3b, pow_succ]
    ring
theorem vWP
    (hε : 0 < ε) (q : List (Fin n) → ahl n) (k : ℕ)
    {K : Set E} (hK : Qh K) (hqK : ∀ᵐ y ∂volume, y ∉ K → q [] y = 0)
    (aaj : ∀ w : List (Fin n), w.length < k → ∀ i (φ : 𝓢(E, ℝ)),
      inner ℝ (q (i :: w)) (φ.toLp 2 volume) =
        -(∫ y, q w y * fderiv ℝ φ y (EuclideanSpace.single i 1)))
    (w : List (Fin n)) (hw : w.length ≤ k) (x : E) :
    a3b w (dzX hε (q []) hK hqK) x =
      aW5 hε (q w) x := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    have hwk : w.length < k := by simp only [List.length_cons] at hw; omega
    have heq : (a3b w (dzX hε (q []) hK hqK) : E → ℝ) =
        aW5 hε (q w) := funext (fun y => ih (by omega) y)
    change fderiv ℝ
      (a3b w (dzX hε (q []) hK hqK)) x
        (EuclideanSpace.single i (1 : ℝ)) = _
    rw [heq]
    exact fJn hε (q w) (q (i :: w))
      (EuclideanSpace.single i 1) (aaj w hwk i) x
theorem vWQ
    (hε : 0 < ε) (q : List (Fin n) → ahl n) (k : ℕ)
    {K : Set E} (hK : Qh K) (hqK : ∀ᵐ y ∂volume, y ∉ K → q [] y = 0)
    (aaj : ∀ w : List (Fin n), w.length < k → ∀ i (φ : 𝓢(E, ℝ)),
      inner ℝ (q (i :: w)) (φ.toLp 2 volume) =
        -(∫ y, q w y * fderiv ℝ φ y (EuclideanSpace.single i 1)))
    (w : List (Fin n)) (hw : w.length ≤ k) :
    (a3b w (dzX hε (q []) hK hqK)).toLp 2 volume =
      bCt hε (q w) := by
  apply Lp.ext
  filter_upwards
    [(a3b w (dzX hε (q []) hK hqK)).coeFn_toLp 2 volume,
      c9H hε (q w)] with x hleft hright
  rw [hleft, hright]
  exact vWP hε q k hK hqK aaj w hw x
theorem ilq
    (q : List (Fin n) → ahl n) (k : ℕ)
    {K : Set E} (hK : Qh K) (hqK : ∀ᵐ y ∂volume, y ∉ K → q [] y = 0)
    (aaj : ∀ w : List (Fin n), w.length < k → ∀ i (φ : 𝓢(E, ℝ)),
      inner ℝ (q (i :: w)) (φ.toLp 2 volume) =
        -(∫ y, q w y * fderiv ℝ φ y (EuclideanSpace.single i 1)))
    {r : ℝ} (hr : 0 < r) :
    ∃ S : ℕ → 𝓢(E, ℝ),
      (∀ j, Jb (S j) ∧ tsupport (S j) ⊆ cthickening r K) ∧
      ∀ w : List (Fin n), w.length ≤ k →
        Tendsto (fun j => (a3b w (S j)).toLp 2 volume)
          atTop (𝓝 (q w)) := by
  let eps : ℕ → ℝ := fun j => r / ((j : ℝ) + 1)
  have oQ (j : ℕ) : 0 < eps j := div_pos hr (by positivity)
  have bxZ (j : ℕ) : eps j ≤ r := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (j : ℝ) + 1)).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have bfj : Tendsto eps atTop (𝓝 0) := by
    simpa only [eps, mul_one_div, mul_zero] using
      (tendsto_const_nhds (x := r)).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let S : ℕ → 𝓢(E, ℝ) := fun j => dzX (oQ j) (q []) hK hqK
  refine ⟨S, ?_, ?_⟩
  · intro j
    refine ⟨jth (oQ j) (q []) hK hqK, ?_⟩
    exact (jti (oQ j) (q []) hqK).trans (cthickening_mono (bxZ j) K)
  · intro w hw
    have heq : (fun j => (a3b w (S j)).toLp 2 volume) =
        fun j => bCt (oQ j) (q w) := by
      funext j
      exact vWQ (oQ j) q k hK hqK aaj w hw
    rw [heq]
    exact dzU eps oQ bfj (q w)
end WeakApproximation
theorem vWR
    {X : Type*} [Qm X] [Qu ℝ X] [CompleteSpace X]
    (U : X →L[ℝ] ahl n) (w : List (Fin n))
    (hex : ∀ z : X, ∃ d : ahl n, ∀ φ : 𝓢(E, ℝ),
      inner ℝ d (φ.toLp 2 volume) = (-1 : ℝ) ^ w.length *
        inner ℝ (U z) ((a3b w.reverse φ).toLp 2 volume)) :
    ∃ D : X →L[ℝ] ahl n, ∀ z : X, ∀ φ : 𝓢(E, ℝ),
      inner ℝ (D z) (φ.toLp 2 volume) = (-1 : ℝ) ^ w.length *
        inner ℝ (U z) ((a3b w.reverse φ).toLp 2 volume) := by
  classical
  choose d hd using hex
  have hext {a b : ahl n}
      (h : ∀ φ : 𝓢(E, ℝ), inner ℝ a (φ.toLp 2 volume) =
        inner ℝ b (φ.toLp 2 volume)) : a = b :=
    (SchwartzMap.denseRange_toLpCLM (F := ℝ) (μ := (volume : Measure E))
      (by norm_num : (2 : ENNReal) ≠ ⊤)).eq_of_inner_left ℝ h
  let D : X →ₗ[ℝ] ahl n := {
    toFun := d
    map_add' := by
      intro x y
      apply hext
      intro φ
      rw [hd, map_add, inner_add_left, inner_add_left, hd, hd, mul_add]
    map_smul' := by
      intro c x
      apply hext
      intro φ
      simp only [hd, map_smul, real_inner_smul_left, RingHom.id_apply]
      ring }
  have hD : Qs D := by
    apply D.continuous_of_seq_closed_graph
    intro z x y hz hy
    apply hext
    intro φ
    have hleft : Tendsto (fun j => inner ℝ (D (z j)) (φ.toLp 2 volume))
        atTop (𝓝 (inner ℝ y (φ.toLp 2 volume))) :=
      hy.inner tendsto_const_nhds
    have hright : Tendsto (fun j => (-1 : ℝ) ^ w.length *
        inner ℝ (U (z j)) ((a3b w.reverse φ).toLp 2 volume))
        atTop (𝓝 ((-1 : ℝ) ^ w.length *
          inner ℝ (U x) ((a3b w.reverse φ).toLp 2 volume))) :=
      tendsto_const_nhds.mul (((U.continuous.tendsto x).comp hz).inner tendsto_const_nhds)
    have hpair : (fun j => inner ℝ (D (z j)) (φ.toLp 2 volume)) =
        fun j => (-1 : ℝ) ^ w.length *
          inner ℝ (U (z j)) ((a3b w.reverse φ).toLp 2 volume) :=
      funext (fun j => hd (z j) φ)
    rw [← hpair] at hright
    exact (tendsto_nhds_unique hleft hright).trans (hd x φ).symm
  exact ⟨⟨D, hD⟩, hd⟩
end PoincareMT.bFo
end
end
section
set_option maxHeartbeats 1000000
open scoped Manifold ContDiff Bundle Topology BigOperators
open Bundle Manifold Set
universe u
namespace PoincareMT.bY.Local
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem vSI
    {J : Set ℝ} (F : bY n M J) {t : ℝ} (ht : t ∈ interior J)
    {U : Set M} (hU : IsOpen U)
    (Y Z : (x : M) → Qb (𝓡 n) x)
    (hY : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) U)
    (hZ : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) U)
    (x₀ : M) {y : Qa ℝ (Fin n)}
    (hy : y ∈ (extChartAt (𝓡 n) x₀).target)
    (hyU : (extChartAt (𝓡 n) x₀).symm y ∈ U)
    (w : Qa ℝ (Fin n)) :
    let c := extChartAt (𝓡 n) x₀
    let G := fun s z => (F.metric s).inner (c.symm z)
      (Y (c.symm z)) (Z (c.symm z))
    let Q := fun z => -2 * (F.connection t).e4 (c.symm z)
      (Y (c.symm z)) (Z (c.symm z))
    Ql (fun s => fderiv ℝ (G s) y w) (fderiv ℝ Q y w) t := by
  dsimp only
  let c := extChartAt (𝓡 n) x₀
  let H : ℝ × Qa ℝ (Fin n) → ℝ := fun p =>
    (F.metric p.1).inner (c.symm p.2) (Y (c.symm p.2)) (Z (c.symm p.2))
  let Q := fun z => -2 * (F.connection t).e4 (c.symm z)
    (Y (c.symm z)) (Z (c.symm z))
  change Ql (fun s => fderiv ℝ (fun z => H (s, z)) y w)
    (fderiv ℝ Q y w) t
  have hpair := contMDiffOn_family_metric_pair F.smooth Y Z hY hZ
  have aT8 := hpair.mono (show interior J ×ˢ U ⊆ J ×ˢ U from
    fun _ hp => ⟨interior_subset hp.1, hp.2⟩)
  have hc (z : Qa ℝ (Fin n)) (hz : z ∈ c.target) :
      ContMDiffAt 𝓘(ℝ, Qa ℝ (Fin n)) (𝓡 n) ∞ c.symm z :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 n) x₀).contMDiffAt
      (extChartAt_target_mem_nhds' hz)
  have hH (s : ℝ) (hs : s ∈ interior J) (z : Qa ℝ (Fin n))
      (hz : z ∈ c.target) (hzU : c.symm z ∈ U) : Qj ℝ ∞ H (s, z) := by
    have hp := (aT8 (s, c.symm z) ⟨hs, hzU⟩).contMDiffAt
      ((isOpen_interior.prod hU).mem_nhds ⟨hs, hzU⟩)
    have hh := hp.comp (s, z)
      (contMDiffAt_fst.prodMk ((hc z hz).comp (s, z) contMDiffAt_snd))
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hh
    exact hh.contDiffAt
  have o42 := hH t ht y hy hyU
  have hD : Qg ℝ (fderiv ℝ H) (t, y) :=
    (o42.fderiv_right (m := 1)
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).differentiableAt (by norm_num)
  have eux (z : Qa ℝ (Fin n)) :
      Ql (fun s : ℝ => (s, z)) (1, 0) t := by
    simpa using ((hasFDerivAt_id (𝕜 := ℝ) t).prodMk
      (hasFDerivAt_const (𝕜 := ℝ) z t)).hasDerivAt
  have oD (s : ℝ) (hs : s ∈ interior J) :
      fderiv ℝ (fun z => H (s, z)) y w = fderiv ℝ H (s, y) (0, w) := by
    have hsH := (hH s hs y hy hyU).differentiableAt (by simp)
    have hd := hsH.hasFDerivAt.comp y
      ((hasFDerivAt_const (𝕜 := ℝ) s y).prodMk (hasFDerivAt_id y))
    have hv := congrArg (fun L => L w) hd.fderiv
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, zero_apply, ContinuousLinearMap.id_apply] using hv
  have htime : Ql (fun s => fderiv ℝ H (s, y) (0, w))
      (fderiv ℝ (fderiv ℝ H) (t, y) (1, 0) (0, w)) t := by
    have hd := hD.hasFDerivAt.comp_hasDerivAt t (eux y)
    simpa only [Function.comp_def, map_zero, add_zero] using
      hd.clm_apply (hasDerivAt_const t (0, w))
  have fQ0 : fderiv ℝ (fun z => fderiv ℝ H (t, z) (1, 0)) y w =
      fderiv ℝ (fderiv ℝ H) (t, y) (0, w) (1, 0) := by
    have hd := hD.hasFDerivAt.comp y
      ((hasFDerivAt_const (𝕜 := ℝ) t y).prodMk (hasFDerivAt_id y))
    have ha := hd.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (1, (0 : Qa ℝ (Fin n))) y)
    have hv := congrArg (fun L => L w) ha.fderiv
    simpa only [Function.comp_def, add_apply, ContinuousLinearMap.comp_apply,
      zero_apply, map_zero, zero_add,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply] using hv
  have vSJ : c.symm ⁻¹' U ∈ 𝓝 y :=
    (hc y hy).continuousAt.preimage_mem_nhds (hU.mem_nhds hyU)
  have hQ : (fun z => fderiv ℝ H (t, z) (1, 0)) =ᶠ[𝓝 y] Q := by
    filter_upwards [extChartAt_target_mem_nhds' hy, vSJ] with z hz hzU
    have hd := ((hH t ht z hz hzU).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      (eux z)
    have he := (F.equation t (interior_subset ht) (c.symm z)
      (Y (c.symm z)) (Z (c.symm z))).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)
    exact hd.unique he
  have sO : (fun s => fderiv ℝ (fun z => H (s, z)) y w) =ᶠ[𝓝 t]
      (fun s => fderiv ℝ H (s, y) (0, w)) := by
    filter_upwards [isOpen_interior.mem_nhds ht] with s hs
    exact oD s hs
  apply (htime.congr_of_eventuallyEq sO).congr_deriv
  have hsymm := o42.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  rw [hsymm.eq (1, 0) (0, w), ← fQ0, hQ.fderiv_eq]
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 800000
theorem vPL
    {g : RiemannianMetric n M} (D : aO g) (k : ℕ) (x0 : M) :
    let V := Qa ℝ (Fin n)
    let e := trivializationAt V (Qb (𝓡 n)) x0
    let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let E := e.localFrame b
    let G := fun y : M => ContinuousLinearMap.inCoordinates V
      (Qb (𝓡 n)) (V →L[ℝ] ℝ)
      (fun z => Qb (𝓡 n) z →L[ℝ] ℝ) x0 y x0 y (g.inner y)
    let a := fun (y : M) (i j : Fin n) =>
      (ContinuousLinearMap.inverse (G y) (EuclideanSpace.proj j)) i
    let N := fun (P Q : (y : M) → Qb (𝓡 n) y) y => D.connection Q y (P y)
    let K := fun m => arL D m
    let pair := fun (y : M) (S T : (Fin (k + 3) → Fin n) → Qb (𝓡 n) y) =>
      ∑ α : Fin (k + 3) → Fin n, ∑ β : Fin (k + 3) → Fin n,
        (∏ r, a y (α r) (β r)) * g.inner y (S α) (T β)
    let k0 := fun α : Fin (k + 3) → Fin n => K k (fun r => E (α r))
    let k1 := fun i (α : Fin (k + 3) → Fin n) =>
      K (k + 1) (Fin.cons (E i) (fun r => E (α r)))
    let k2 := fun i j (α : Fin (k + 3) → Fin n) =>
      K (k + 2) (Fin.cons (E i) (Fin.cons (E j) (fun r => E (α r))))
    let q := fun y => pair y (fun α => k0 α y) (fun α => k0 α y)
    let d := fun (P : (y : M) → Qb (𝓡 n) y) (f : M → ℝ) y =>
      mvfderiv (𝓡 n) f y (P y)
    ∀ {x : M}, x ∈ e.baseSet →
      (∑ i, ∑ j, a x i j * (d (E i) (d (E j) q) x - d (N (E i) (E j)) q x)) =
        2 * (∑ i, ∑ j, a x i j * pair x (fun α => k1 i α x) (fun α => k1 j α x)) +
        2 * (∑ i, ∑ j, a x i j * pair x (fun α => k2 i j α x) (fun α => k0 α x)) := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qf (𝓡 n) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡 n) ∞ M)
  let : Qf (𝓡 n) (minSmoothness ℝ 2) M :=
    IsManifold.of_le (n := ∞) (by
      simpa only [minSmoothness_of_isRCLikeNormedField] using
        (ENat.LEInfty.out (m := (2 : ℕ∞ω))))
  let : ContMDiffMul 𝓘(ℝ, ℝ) ∞ ℝ :=
    { contMDiff_mul := by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact contDiff_mul.contMDiff }
  let V := Qa ℝ (Fin n)
  let c := chartAt V x0
  let e := trivializationAt V (Qb (𝓡 n)) x0
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let E := e.localFrame b
  let theta := e.localFrameCoeff (𝓡 n) b
  let G := fun y : M => ContinuousLinearMap.inCoordinates V
    (Qb (𝓡 n)) (V →L[ℝ] ℝ)
    (fun z => Qb (𝓡 n) z →L[ℝ] ℝ) x0 y x0 y (g.inner y)
  let a := fun (y : M) (i j : Fin n) =>
    (ContinuousLinearMap.inverse (G y) (EuclideanSpace.proj j)) i
  let N := fun (P Q : (y : M) → Qb (𝓡 n) y) y => D.connection Q y (P y)
  let K := fun m => arL D m
  let Gamma := fun y i j p => theta p y (N (E i) (E j) y)
  let d := fun (P : (y : M) → Qb (𝓡 n) y) (f : M → ℝ) y =>
    mvfderiv (𝓡 n) f y (P y)
  let S := fun W : (y : M) → Qb (𝓡 n) y =>
    Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% W) e.baseSet
  let C := fun f : M → ℝ => Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ f e.baseSet
  have hmd (W : (y : M) → Qb (𝓡 n) y) (hW : S W)
      {y : M} (hy : y ∈ e.baseSet) :
      Qz (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) (T% W) y :=
    (hW.contMDiffAt (e.open_baseSet.mem_nhds hy)).mdifferentiableAt (by simp)
  have cs3 (f : M → ℝ) (hf : C f) {y : M} (hy : y ∈ e.baseSet) :
      Qz (𝓡 n) 𝓘(ℝ, ℝ) f y :=
    (hf.contMDiffAt (e.open_baseSet.mem_nhds hy)).mdifferentiableAt (by simp)
  have hE (i : Fin n) : S (E i) :=
    e.contMDiffOn_localFrame_baseSet (I := 𝓡 n) ∞ b i
  have hN (P Q : (y : M) → Qb (𝓡 n) y) (hP : S P) (hQ : S Q) :
      S (N P Q) := D.baN e.open_baseSet P Q hP hQ
  have hK (m : ℕ) (X : Fin (m + 3) → (y : M) → Qb (𝓡 n) y)
      (hX : ∀ r, S (X r)) : S (K m X) :=
    cBg D e.open_baseSet m X hX
  have hinner (A B : (y : M) → Qb (𝓡 n) y) (hA : S A) (hB : S B) :
      C (fun y => g.inner y (A y) (B y)) := hA.inner_bundle hB
  have ha (i j : Fin n) : C (fun y => a y i j) := by
    have hf : RiemannianMetric.ahF (fun _ : ℝ => g) univ :=
      (g.contMDiff.comp contMDiff_snd).contMDiffOn
    have hi := (bI5 hf x0).2.2
    have hs := hi.comp
      (show ContMDiffOn (𝓡 n) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
        (fun y : M => ((0 : ℝ), y)) e.baseSet from
        contMDiffOn_const.prodMk contMDiffOn_id)
      (fun y hy => ⟨mem_univ (0 : ℝ), hy⟩)
    exact (contMDiffOn_const (c := EuclideanSpace.proj i)).clm_apply
      (hs.clm_apply (contMDiffOn_const (c := EuclideanSpace.proj j)))
  have lC (f : M → ℝ) (hf : C f) {z : V} (hz : z ∈ c.target) (i : Fin n) :
      d (E i) f (c.symm z) =
        fderiv ℝ (fun w => f (c.symm w)) z (EuclideanSpace.single i 1) := by
    let x := c.symm z
    have hx : x ∈ e.baseSet := by
      simpa only [e, TangentBundle.trivializationAt_baseSet] using c.map_target hz
    have hcs : Qz 𝓘(ℝ, V) (𝓡 n) c.symm z :=
      ((contMDiffOn_chart_symm (I := 𝓡 n) (n := ∞) (x := x0)).contMDiffAt
        (c.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
    have he : e.symmL ℝ x = mfderiv 𝓘(ℝ, V) (𝓡 n) c.symm z := by
      have hh := TangentBundle.symmL_trivializationAt (I := 𝓡 n) (x₀ := x0)
        (c.map_target hz)
      simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, Function.comp_def, id_eq, Set.range_id,
        mfderivWithin_univ] at hh
      change e.symmL ℝ x = mfderiv 𝓘(ℝ, V) (𝓡 n) c.symm (c x) at hh
      rwa [c.right_inv hz] at hh
    have hframe : E i x = e.symmL ℝ x (EuclideanSpace.single i 1) := by
      calc
        E i x = e.basisAt b hx i := e.localFrame_apply_of_mem_baseSet b hx
        _ = e.symm x (EuclideanSpace.single i 1) := by
          simp only [Trivialization.basisAt, Module.Basis.map_apply, b,
            OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
            Trivialization.linearEquivAt_symm_apply]
        _ = e.symmL ℝ x (EuclideanSpace.single i 1) := (e.symmL_apply hx _).symm
    have hfd : fderiv ℝ (fun w => f (c.symm w)) z (EuclideanSpace.single i 1) =
        mvfderiv (𝓡 n) f x (e.symmL ℝ x (EuclideanSpace.single i 1)) := by
      rw [← mfderiv_eq_fderiv]
      change mvfderiv 𝓘(ℝ, V) (f ∘ c.symm) z (EuclideanSpace.single i 1) = _
      erw [mvfderiv_comp_apply z (cs3 f hf hx) hcs (EuclideanSpace.single i 1), ← he]
      rfl
    exact (congrArg (mvfderiv (𝓡 n) f x) hframe).trans hfd.symm
  have hda {x : M} (hx : x ∈ e.baseSet) (i j l : Fin n) :
      d (E i) (fun y => a y j l) x =
        -(∑ p, (Gamma x i p j * a x p l + Gamma x i p l * a x j p)) := by
    have hxc : x ∈ c.source := by
      simpa only [e, TangentBundle.trivializationAt_baseSet] using hx
    have hh := ikF D x0 (c x) (c.map_source hxc) i j l
    have he := lC (fun y => a y j l) (ha j l) (c.map_source hxc) i
    rw [c.left_inv hxc] at hh he
    exact he.trans hh
  have iky {x : M} (hx : x ∈ e.baseSet) (i j : Fin n) : a x i j = a x j i := by
    have hi := cR0 g x0 x hx i j
    have hj := cR0 g x0 x hx j i
    change a x i j = _ at hi
    change a x j i = _ at hj
    rw [hi, hj]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  have hrec (W : (y : M) → Qb (𝓡 n) y)
      {y : M} (hy : y ∈ e.baseSet) : W y = ∑ i, theta i y (W y) • E i y :=
    e.eq_sum_localFrameCoeff_smul (I := 𝓡 n) (b := b) hy
  have aFt (m : ℕ) {x : M} (hx : x ∈ e.baseSet)
      (X : Fin (m + 3) → (y : M) → Qb (𝓡 n) y) (hX : ∀ r, S (X r))
      (r : Fin (m + 3)) (W : (y : M) → Qb (𝓡 n) y) (hW : S W) :
      K m (Function.update X r W) x =
        ∑ p, theta p x (W x) • K m (Function.update X r (E p)) x := by
    obtain ⟨T, hT⟩ := cR1 D m x
    have hev (Z : (y : M) → Qb (𝓡 n) y) (hZ : S Z) :
        T (Function.update (fun j => X j x) r (Z x)) = K m (Function.update X r Z) x := by
      have hz : ∀ j, S (Function.update X r Z j) := by
        intro j
        by_cases hj : j = r
        · subst j
          simpa only [Function.update_self] using hZ
        · simpa only [Function.update_of_ne hj] using hX j
      have he : (fun j => Function.update X r Z j x) =
          Function.update (fun j => X j x) r (Z x) := by
        funext j
        by_cases hj : j = r
        · subst j
          simp only [Function.update_self]
        · simp only [Function.update_of_ne hj]
      rw [← he]
      exact hT e.open_baseSet _ hz hx
    calc
      _ = T (Function.update (fun j => X j x) r (W x)) := (hev W hW).symm
      _ = T (Function.update (fun j => X j x) r (∑ p, theta p x (W x) • E p x)) :=
        congrArg (fun z => T (Function.update (fun j => X j x) r z)) (hrec W hx)
      _ = ∑ p, theta p x (W x) • T (Function.update (fun j => X j x) r (E p x)) := by
        rw [T.map_update_sum]
        simp only [T.map_update_smul]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro p _
        rw [hev (E p) (hE p)]
  have bCc (m : ℕ) (α : Fin (m + 3) → Fin n) (r : Fin (m + 3)) (p : Fin n) :
      Function.update (fun j => E (α j)) r (E p) =
        (fun j => E (Function.update α r p j)) := by
    funext j
    by_cases hj : j = r
    · subst j
      simp only [Function.update_self]
    · simp only [Function.update_of_ne hj]
  have hcons (m : ℕ) (i : Fin n) (α : Fin (m + 3) → Fin n) :
      (fun r : Fin (m + 4) => E (Fin.cons (α := fun _ => Fin n) i α r)) =
        Fin.cons (E i) (fun r => E (α r)) :=
    Fin.comp_cons E i α
  have hk (m : ℕ) {x : M} (hx : x ∈ e.baseSet)
      (i : Fin n) (α : Fin (m + 3) → Fin n) :
      N (E i) (K m (fun r => E (α r))) x =
        K (m + 1) (Fin.cons (E i) (fun r => E (α r))) x +
          ∑ r, ∑ p, Gamma x i (α r) p • K m (fun j => E (Function.update α r p j)) x := by
    have hs (r : Fin (m + 3)) :
        K m (Function.update (fun j => E (α j)) r (N (E i) (E (α r)))) x =
          ∑ p, Gamma x i (α r) p • K m (fun j => E (Function.update α r p j)) x := by
      calc
        _ = ∑ p, theta p x (N (E i) (E (α r)) x) •
            K m (Function.update (fun j => E (α j)) r (E p)) x :=
          aFt m hx (fun j => E (α j)) (fun j => hE (α j)) r
            (N (E i) (E (α r))) (hN _ _ (hE i) (hE (α r)))
        _ = _ := Finset.sum_congr rfl fun p _ =>
          congrArg (fun Z => Gamma x i (α r) p • K m Z x) (bCc m α r p)
    have he : K (m + 1) (Fin.cons (E i) (fun r => E (α r))) x =
        N (E i) (K m (fun r => E (α r))) x -
          ∑ r, K m (Function.update (fun j => E (α j)) r (N (E i) (E (α r)))) x := by
      rfl
    calc
      _ = K (m + 1) (Fin.cons (E i) (fun r => E (α r))) x +
          ∑ r, K m (Function.update (fun j => E (α j)) r (N (E i) (E (α r)))) x :=
        (eq_sub_iff_add_eq.mp he).symm
      _ = _ := congrArg
        (fun z => K (m + 1) (Fin.cons (E i) (fun r => E (α r))) x + z)
        (Finset.sum_congr rfl fun r _ => hs r)
  let k0 := fun α : Fin (k + 3) → Fin n => K k (fun r => E (α r))
  let k1 := fun i (α : Fin (k + 3) → Fin n) =>
    K (k + 1) (Fin.cons (E i) (fun r => E (α r)))
  let k2 := fun i j (α : Fin (k + 3) → Fin n) =>
    K (k + 2) (Fin.cons (E i) (Fin.cons (E j) (fun r => E (α r))))
  let act := fun (x : M) (i : Fin n)
      (U : (Fin (k + 3) → Fin n) → Qb (𝓡 n) x) (α : Fin (k + 3) → Fin n) =>
    ∑ r, ∑ p, Gamma x i (α r) p • U (Function.update α r p)
  have hk0 {x : M} (hx : x ∈ e.baseSet) (i : Fin n) (α : Fin (k + 3) → Fin n) :
      N (E i) (k0 α) x = k1 i α x + act x i (fun β => k0 β x) α :=
    hk k hx i α
  have hk1 {x : M} (hx : x ∈ e.baseSet) (i j : Fin n) (α : Fin (k + 3) → Fin n) :
      N (E i) (k1 j α) x = k2 i j α x +
        (∑ p, Gamma x i j p • k1 p α x) + act x i (fun β => k1 j β x) α := by
    have hh := hk (k + 1) hx i (Fin.cons j α)
    rw [Fin.sum_univ_succ] at hh
    simpa only [Fin.cons_zero, Fin.cons_succ, Fin.update_cons_zero,
      ← Fin.cons_update, hcons, k1, k2, act, add_assoc] using hh
  let w := fun (y : M) (α β : Fin (k + 3) → Fin n) => ∏ r, a y (α r) (β r)
  let pair := fun (y : M) (U W : (Fin (k + 3) → Fin n) → Qb (𝓡 n) y) =>
    ∑ α, ∑ β, w y α β * g.inner y (U α) (W β)
  have hw (α β : Fin (k + 3) → Fin n) : C (fun y => w y α β) :=
    contMDiffOn_finsetProd fun r _ => ha (α r) (β r)
  have hpair (U W : (Fin (k + 3) → Fin n) → (y : M) → Qb (𝓡 n) y)
      (hU : ∀ α, S (U α)) (hW : ∀ α, S (W α)) :
      C (fun y => pair y (fun α => U α y) (fun α => W α y)) :=
    contMDiffOn_finsetSum fun α _ => contMDiffOn_finsetSum fun β _ =>
      (hw α β).mul (hinner (U α) (W β) (hU α) (hW β))
  have erh {ι : Type} [Fintype ι] {x : M} (hx : x ∈ e.baseSet)
      (P : (y : M) → Qb (𝓡 n) y) (f : ι → M → ℝ) (hf : ∀ i, C (f i)) :
      d P (fun y => ∑ i, f i y) x = ∑ i, d P (f i) x := by
    have aux (s : Finset ι) :
        d P (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, d P (f i) x := by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty, d, mvfderiv_const, zero_apply]
      | @insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        dsimp only [d] at ih ⊢
        rw [mvfderiv_fun_add (cs3 _ (hf i) hx)
          (cs3 _ (contMDiffOn_finsetSum fun j _ => hf j) hx), add_apply, ih]
    exact aux Finset.univ
  have hdprod {x : M} (hx : x ∈ e.baseSet) (i : Fin n) (α β : Fin (k + 3) → Fin n) :
      d (E i) (fun y => w y α β) x =
        ∑ r : Fin (k + 3), (∏ s ∈ Finset.univ.erase r, a x (α s) (β s)) *
          d (E i) (fun y => a y (α r) (β r)) x := by
    have aux (s : Finset (Fin (k + 3))) :
        d (E i) (fun y => ∏ r ∈ s, a y (α r) (β r)) x =
          ∑ r ∈ s, (∏ t ∈ s.erase r, a x (α t) (β t)) *
            d (E i) (fun y => a y (α r) (β r)) x := by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.prod_empty, Finset.sum_empty, d, mvfderiv_const, zero_apply]
      | @insert r s hr ih =>
        simp only [Finset.prod_insert hr, Finset.sum_insert hr, Finset.erase_insert hr]
        have hmul := congrArg (fun L => L (E i x)) (mvfderiv_fun_mul
          (cs3 _ (ha (α r) (β r)) hx)
          (cs3 _ (contMDiffOn_finsetProd (t := s) fun t _ => ha (α t) (β t)) hx))
        change d (E i) (fun y => a y (α r) (β r) * ∏ t ∈ s, a y (α t) (β t)) x = _
        simp only [add_apply, smul_apply, smul_eq_mul] at hmul
        change d (E i) (fun y => a y (α r) (β r) * ∏ t ∈ s, a y (α t) (β t)) x =
          a x (α r) (β r) * d (E i) (fun y => ∏ t ∈ s, a y (α t) (β t)) x +
            (∏ t ∈ s, a x (α t) (β t)) * d (E i) (fun y => a y (α r) (β r)) x at hmul
        rw [hmul, ih, add_comm, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro t ht
        rw [Finset.erase_insert_of_ne (ne_of_mem_of_not_mem ht hr).symm,
          Finset.prod_insert (by simp [hr])]
        ring
    exact aux Finset.univ
  have vSK {x : M} (hx : x ∈ e.baseSet) (i : Fin n)
      (U W : (Fin (k + 3) → Fin n) → (y : M) → Qb (𝓡 n) y)
      (hU : ∀ α, S (U α)) (hW : ∀ α, S (W α)) :
      d (E i) (fun y => pair y (fun α => U α y) (fun α => W α y)) x =
        ∑ α, ∑ β, (
          w x α β * (g.inner x (N (E i) (U α) x) (W β x) +
            g.inner x (U α x) (N (E i) (W β) x)) +
          d (E i) (fun y => w y α β) x * g.inner x (U α x) (W β x)) := by
    dsimp only [pair]
    rw [erh hx (E i) (fun α y => ∑ β, w y α β * g.inner y (U α y) (W β y))
      (fun α => contMDiffOn_finsetSum (t := Finset.univ) fun β _ =>
      (hw α β).mul (hinner (U α) (W β) (hU α) (hW β)))]
    apply Finset.sum_congr rfl
    intro α _
    rw [erh hx (E i) (fun β y => w y α β * g.inner y (U α y) (W β y))
      (fun β => (hw α β).mul (hinner (U α) (W β) (hU α) (hW β)))]
    apply Finset.sum_congr rfl
    intro β _
    have hh := congrArg (fun L => L (E i x)) (mvfderiv_fun_mul
      (cs3 _ (hw α β) hx) (cs3 _ (hinner (U α) (W β) (hU α) (hW β)) hx))
    dsimp only [d, N]
    simpa only [add_apply, smul_apply, smul_eq_mul,
      D.cbs (E i) (U α) (W β) (hmd _ (hU α) hx) (hmd _ (hW β) hx),
      mul_comm] using hh
  have o43 (r : Fin (k + 3)) (f : (Fin (k + 3) → Fin n) → Fin n → ℝ) :
      (∑ α, ∑ p, f α p) = ∑ α, ∑ p, f (Function.update α r p) (α r) := by
    let swap := fun q : (Fin (k + 3) → Fin n) × Fin n => (Function.update q.1 r q.2, q.1 r)
    have hs : Function.Involutive swap := by
      intro q
      apply Prod.ext
      · funext j
        by_cases hj : j = r
        · subst j
          simp [swap]
        · simp [swap, Function.update_of_ne hj]
      · simp [swap]
    let eqv : ((Fin (k + 3) → Fin n) × Fin n) ≃ ((Fin (k + 3) → Fin n) × Fin n) :=
      { toFun := swap, invFun := swap, left_inv := hs, right_inv := hs }
    have hh := (eqv.sum_comp (fun q => f q.1 q.2)).symm
    change (∑ q : (Fin (k + 3) → Fin n) × Fin n, f q.1 q.2) =
      ∑ q : (Fin (k + 3) → Fin n) × Fin n, f (Function.update q.1 r q.2) (q.1 r) at hh
    simpa only [Fintype.sum_prod_type] using hh
  have vSL (a G : Fin n → Fin n → ℝ)
      (F : (Fin (k + 3) → Fin n) → (Fin (k + 3) → Fin n) → ℝ) :
      let W := fun α β : Fin (k + 3) → Fin n => ∏ r, a (α r) (β r)
      let w := fun r (α β : Fin (k + 3) → Fin n) =>
        ∏ s ∈ Finset.univ.erase r, a (α s) (β s)
      (∑ α, ∑ β, ∑ r, w r α β *
        (∑ p, (G p (α r) * a p (β r) + G p (β r) * a (α r) p)) * F α β) =
        ∑ α, ∑ β, W α β *
          ((∑ r, ∑ p, G (α r) p * F (Function.update α r p) β) +
            ∑ r, ∑ p, G (β r) p * F α (Function.update β r p)) := by
    dsimp only
    let W := fun α β : Fin (k + 3) → Fin n => ∏ r, a (α r) (β r)
    let w := fun r (α β : Fin (k + 3) → Fin n) =>
      ∏ s ∈ Finset.univ.erase r, a (α s) (β s)
    have hWL (r : Fin (k + 3)) (α β : Fin (k + 3) → Fin n) (p : Fin n) :
        W (Function.update α r p) β = w r α β * a p (β r) := by
      dsimp only [W, w]
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ r)]
      simp only [Function.update_self]
      congr 1
      apply Finset.prod_congr rfl
      intro s hs
      rw [Function.update_of_ne (Finset.mem_erase.mp hs).1]
    have hWR (r : Fin (k + 3)) (α β : Fin (k + 3) → Fin n) (p : Fin n) :
        W α (Function.update β r p) = w r α β * a (α r) p := by
      dsimp only [W, w]
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ r)]
      simp only [Function.update_self]
      congr 1
      apply Finset.prod_congr rfl
      intro s hs
      rw [Function.update_of_ne (Finset.mem_erase.mp hs).1]
    have hL (r : Fin (k + 3)) (β : Fin (k + 3) → Fin n) :
        (∑ α, ∑ p, W α β * (G (α r) p * F (Function.update α r p) β)) =
          ∑ α, ∑ p, w r α β * (G p (α r) * a p (β r)) * F α β := by
      rw [o43 r]
      apply Finset.sum_congr rfl
      intro α _
      apply Finset.sum_congr rfl
      intro p _
      rw [hWL]
      simp only [Function.update_self, Function.update_idem, Function.update_eq_self]
      ring
    have hR (r : Fin (k + 3)) (α : Fin (k + 3) → Fin n) :
        (∑ β, ∑ p, W α β * (G (β r) p * F α (Function.update β r p))) =
          ∑ β, ∑ p, w r α β * (G p (β r) * a (α r) p) * F α β := by
      rw [o43 r]
      apply Finset.sum_congr rfl
      intro β _
      apply Finset.sum_congr rfl
      intro p _
      rw [hWR]
      simp only [Function.update_self, Function.update_idem, Function.update_eq_self]
      ring
    have reorder (f : (Fin (k + 3) → Fin n) → (Fin (k + 3) → Fin n) →
        Fin (k + 3) → Fin n → ℝ) :
        (∑ α, ∑ β, ∑ r, ∑ p, f α β r p) = ∑ r, ∑ β, ∑ α, ∑ p, f α β r p := by
      calc
        _ = ∑ β, ∑ α, ∑ r, ∑ p, f α β r p := Finset.sum_comm
        _ = ∑ β, ∑ r, ∑ α, ∑ p, f α β r p := by
          apply Finset.sum_congr rfl
          intro β _
          exact Finset.sum_comm
        _ = _ := Finset.sum_comm
    change (∑ α, ∑ β, ∑ r, w r α β *
        (∑ p, (G p (α r) * a p (β r) + G p (β r) * a (α r) p)) * F α β) =
      ∑ α, ∑ β, W α β *
        ((∑ r, ∑ p, G (α r) p * F (Function.update α r p) β) +
          ∑ r, ∑ p, G (β r) p * F α (Function.update β r p))
    simp only [Finset.mul_sum, Finset.sum_mul, mul_add, add_mul, Finset.sum_add_distrib]
    congr 1
    · calc
        _ = ∑ r, ∑ β, ∑ α, ∑ p,
            w r α β * (G p (α r) * a p (β r)) * F α β := reorder _
        _ = ∑ r, ∑ β, ∑ α, ∑ p,
            W α β * (G (α r) p * F (Function.update α r p) β) := by
          apply Finset.sum_congr rfl
          intro r _
          apply Finset.sum_congr rfl
          intro β _
          exact (hL r β).symm
        _ = _ := (reorder _).symm
    · calc
        _ = ∑ α, ∑ r, ∑ β, ∑ p,
            w r α β * (G p (β r) * a (α r) p) * F α β := by
          apply Finset.sum_congr rfl
          intro α _
          exact Finset.sum_comm
        _ = ∑ α, ∑ r, ∑ β, ∑ p,
            W α β * (G (β r) p * F α (Function.update β r p)) := by
          apply Finset.sum_congr rfl
          intro α _
          apply Finset.sum_congr rfl
          intro r _
          exact (hR r α).symm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro α _
          exact Finset.sum_comm
  have dmw {x : M} (hx : x ∈ e.baseSet) (i : Fin n)
      (U W : (Fin (k + 3) → Fin n) → (y : M) → Qb (𝓡 n) y)
      (U' W' : (Fin (k + 3) → Fin n) → Qb (𝓡 n) x)
      (hU : ∀ α, S (U α)) (hW : ∀ α, S (W α))
      (hNU : ∀ α, N (E i) (U α) x = U' α + act x i (fun β => U β x) α)
      (hNW : ∀ α, N (E i) (W α) x = W' α + act x i (fun β => W β x) α) :
      d (E i) (fun y => pair y (fun α => U α y) (fun α => W α y)) x =
        pair x U' (fun α => W α x) + pair x (fun α => U α x) W' := by
    have aiL := vSL (a x) (Gamma x i)
      (fun α β => g.inner x (U α x) (W β x))
    have hcancel : (∑ α, ∑ β, d (E i) (fun y => w y α β) x *
        g.inner x (U α x) (W β x)) =
        -(pair x (act x i (fun α => U α x)) (fun α => W α x) +
          pair x (fun α => U α x) (act x i (fun α => W α x))) := by
      simp_rw [hdprod hx i, hda hx i]
      simp only [mul_neg, Finset.sum_neg_distrib, neg_mul, Finset.sum_mul]
      rw [aiL]
      simp only [pair, w, act, map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul,
        mul_add, Finset.sum_add_distrib]
    rw [vSK hx i U W hU hW]
    simp only [Finset.sum_add_distrib]
    rw [hcancel]
    simp only [hNU, hNW, pair, map_add, add_apply, mul_add, Finset.sum_add_distrib]
    ring
  have o44 {x : M} (hx : x ∈ e.baseSet)
      (U W : (Fin (k + 3) → Fin n) → Qb (𝓡 n) x) :
      pair x U W = pair x W U := by
    dsimp only [pair]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro α _
    apply Finset.sum_congr rfl
    intro β _
    rw [g.symm]
    congr 1
    exact Finset.prod_congr rfl (fun r _ => iky hx _ _)
  have vSM (x : M) (U V W : (Fin (k + 3) → Fin n) → Qb (𝓡 n) x) :
      pair x (fun α => U α + V α) W = pair x U W + pair x V W := by
    simp only [pair, map_add, add_apply, mul_add, Finset.sum_add_distrib]
  have vSN (x : M) (f : Fin n → ℝ)
      (U : Fin n → (Fin (k + 3) → Fin n) → Qb (𝓡 n) x)
      (W : (Fin (k + 3) → Fin n) → Qb (𝓡 n) x) :
      pair x (fun α => ∑ p, f p • U p α) W = ∑ p, f p * pair x (U p) W := by
    simp only [pair, map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul,
      Finset.mul_sum]
    calc
      _ = ∑ α, ∑ p, ∑ β, w x α β * (f p * g.inner x (U p α) (W β)) := by
        apply Finset.sum_congr rfl
        intro α _
        exact Finset.sum_comm
      _ = ∑ p, ∑ α, ∑ β, w x α β * (f p * g.inner x (U p α) (W β)) :=
        Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro p _
        apply Finset.sum_congr rfl
        intro α _
        apply Finset.sum_congr rfl
        intro β _
        ring
  have hS0 (α : Fin (k + 3) → Fin n) : S (k0 α) := hK k _ (fun r => hE (α r))
  have hS1 (i : Fin n) (α : Fin (k + 3) → Fin n) : S (k1 i α) := by
    have hs := hK (k + 1)
      (fun r => E (Fin.cons (α := fun _ => Fin n) i α r))
      (fun r => hE (Fin.cons (α := fun _ => Fin n) i α r))
    exact (congrArg S (congrArg (K (k + 1)) (hcons k i α))).mp hs
  let q := fun y => pair y (fun α => k0 α y) (fun α => k0 α y)
  have fO {x : M} (hx : x ∈ e.baseSet) (i : Fin n) :
      d (E i) q x = 2 * pair x (fun α => k1 i α x) (fun α => k0 α x) := by
    change d (E i) (fun y => pair y (fun α => k0 α y) (fun α => k0 α y)) x = _
    rw [dmw hx i k0 k0 _ _ hS0 hS0 (hk0 hx i) (hk0 hx i),
      o44 hx (fun α => k0 α x) (fun α => k1 i α x)]
    ring
  have kJ {x : M} (hx : x ∈ e.baseSet) (i j : Fin n) :
      d (E i) (fun y => pair y (fun α => k1 j α y) (fun α => k0 α y)) x =
        pair x (fun α => k2 i j α x) (fun α => k0 α x) +
          (∑ p, Gamma x i j p * pair x (fun α => k1 p α x) (fun α => k0 α x)) +
          pair x (fun α => k1 j α x) (fun α => k1 i α x) := by
    rw [dmw hx i (k1 j) k0 _ _ (hS1 j) hS0 (hk1 hx i j) (hk0 hx i),
      vSM, vSN]
  have ckE {x : M} (hx : x ∈ e.baseSet)
      (P : (y : M) → Qb (𝓡 n) y) (f : M → ℝ) (hf : C f) :
      d P (fun y => 2 * f y) x = 2 * d P f x := by
    have heq : (fun y => 2 * f y) = f + f := by
      funext y
      exact two_mul _
    rw [heq]
    dsimp only [d]
    rw [mvfderiv_add (cs3 f hf hx) (cs3 f hf hx)]
    simp only [add_apply, two_mul]
  have dxe {x : M} (hx : x ∈ e.baseSet) (i j : Fin n) :
      d (E i) (d (E j) q) x - d (N (E i) (E j)) q x =
        2 * pair x (fun α => k1 i α x) (fun α => k1 j α x) +
          2 * pair x (fun α => k2 i j α x) (fun α => k0 α x) := by
    have heq : d (E j) q =ᶠ[𝓝 x]
        (fun y => 2 * pair y (fun α => k1 j α y) (fun α => k0 α y)) :=
      Filter.eventuallyEq_of_mem (e.open_baseSet.mem_nhds hx) (fun y hy => fO hy j)
    have hd : d (E i) (d (E j) q) x =
        d (E i) (fun y => 2 * pair y (fun α => k1 j α y) (fun α => k0 α y)) x := by
      change (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (d (E j) q) x) (E i x) =
        (mfderiv (𝓡 n) 𝓘(ℝ, ℝ)
          (fun y => 2 * pair y (fun α => k1 j α y) (fun α => k0 α y)) x) (E i x)
      exact congrArg (fun L => L (E i x)) (heq.mfderiv_eq (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ)))
    have hdir : d (N (E i) (E j)) q x =
        2 * ∑ p, Gamma x i j p * pair x (fun α => k1 p α x) (fun α => k0 α x) := by
      dsimp only [d]
      rw [hrec (N (E i) (E j)) hx, map_sum]
      simp only [map_smul, smul_eq_mul]
      change (∑ p, Gamma x i j p * d (E p) q x) = _
      simp_rw [fO hx]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      ring
    rw [hd, ckE hx (E i) _ (hpair (k1 j) k0 (hS1 j) hS0), kJ hx i j, hdir,
      o44 hx (fun α => k1 j α x) (fun α => k1 i α x)]
    ring
  change ∀ {x : M}, x ∈ e.baseSet →
    (∑ i, ∑ j, a x i j * (d (E i) (d (E j) q) x - d (N (E i) (E j)) q x)) =
      2 * (∑ i, ∑ j, a x i j * pair x (fun α => k1 i α x) (fun α => k1 j α x)) +
      2 * (∑ i, ∑ j, a x i j * pair x (fun α => k2 i j α x) (fun α => k0 α x))
  intro x hx
  simp_rw [dxe hx]
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;>
    apply Finset.sum_congr rfl <;> intro j _ <;> ring
theorem vOp
    {g : RiemannianMetric n M} (D : aO g) (k : ℕ) (x0 : M) {x : M}
    (hx : x ∈ (trivializationAt (Qa ℝ (Fin n))
      (Qb (𝓡 n)) x0).baseSet) :
    let V := Qa ℝ (Fin n)
    let e := trivializationAt V (Qb (𝓡 n)) x0
    let E := e.localFrame (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let G := ContinuousLinearMap.inCoordinates V (Qb (𝓡 n))
      (V →L[ℝ] ℝ) (fun y => Qb (𝓡 n) y →L[ℝ] ℝ) x0 x x0 x (g.inner x)
    let a := fun i j : Fin n => (G.inverse (EuclideanSpace.proj j)) i
    let K := arL D (k + 1)
    let pair := fun (U W : (Fin (k + 3) → Fin n) → Qb (𝓡 n) x) =>
      ∑ α, ∑ β, (∏ r, a (α r) (β r)) * g.inner x (U α) (W β)
    let k1 := fun i (α : Fin (k + 3) → Fin n) =>
      K (Fin.cons (E i) (fun r => E (α r))) x
    let b := g.orthonormalBasis x
    let ext := fun i => FiberBundle.extend V (b i)
    let kb := fun γ : Fin (k + 4) → Fin (Module.finrank ℝ (Qb (𝓡 n) x)) =>
      K (fun r => ext (γ r)) x
    let fRh := ∑ i, ∑ j, a i j * pair (k1 i) (k1 j)
    fRh = (∑ γ, g.inner x (kb γ) (kb γ)) ∧ 0 ≤ fRh := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let V := Qa ℝ (Fin n)
  let e := trivializationAt V (Qb (𝓡 n)) x0
  let E := e.localFrame (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let G := ContinuousLinearMap.inCoordinates V (Qb (𝓡 n))
    (V →L[ℝ] ℝ) (fun y => Qb (𝓡 n) y →L[ℝ] ℝ) x0 x x0 x (g.inner x)
  let a := fun i j : Fin n => (G.inverse (EuclideanSpace.proj j)) i
  let K := arL D (k + 1)
  let pair := fun (U W : (Fin (k + 3) → Fin n) → Qb (𝓡 n) x) =>
    ∑ α, ∑ β, (∏ r, a (α r) (β r)) * g.inner x (U α) (W β)
  let k1 := fun i (α : Fin (k + 3) → Fin n) =>
    K (Fin.cons (E i) (fun r => E (α r))) x
  let A := fun α : Fin (k + 4) → Fin n => K (fun r => E (α r)) x
  let b := g.orthonormalBasis x
  let ext := fun i => FiberBundle.extend V (b i)
  let kb := fun γ : Fin (k + 4) → Fin (Module.finrank ℝ (Qb (𝓡 n) x)) =>
    K (fun r => ext (γ r)) x
  let fRh := ∑ i, ∑ j, a i j * pair (k1 i) (k1 j)
  let full := ∑ α : Fin (k + 4) → Fin n, ∑ β : Fin (k + 4) → Fin n,
    (∏ r, a (α r) (β r)) * g.inner x (A α) (A β)
  change fRh = (∑ γ, g.inner x (kb γ) (kb γ)) ∧ 0 ≤ fRh
  have o45 (f : (Fin (k + 4) → Fin n) → ℝ) :
      (∑ α, f α) = ∑ i, ∑ α : Fin (k + 3) → Fin n, f (Fin.cons i α) := by
    have hh := (Fin.consEquiv (fun _ : Fin (k + 4) => Fin n)).sum_comp f
    change (∑ p : Fin n × (Fin (k + 3) → Fin n), f (Fin.cons p.1 p.2)) = ∑ α, f α at hh
    simpa only [Fintype.sum_prod_type] using hh.symm
  have hA (i : Fin n) (α : Fin (k + 3) → Fin n) : A (Fin.cons i α) = k1 i α := by
    exact congrArg (fun X => K X x) (Fin.comp_cons E i α)
  have hprod (i j : Fin n) (α β : Fin (k + 3) → Fin n) :
      (∏ r : Fin (k + 4), a (Fin.cons (α := fun _ => Fin n) i α r)
        (Fin.cons (α := fun _ => Fin n) j β r)) =
        a i j * ∏ r, a (α r) (β r) := by
    rw [Fin.prod_univ_succ]
    rfl
  have hsplit : full = fRh := by
    dsimp only [full, fRh]
    rw [o45]
    apply Finset.sum_congr rfl
    intro i _
    simp_rw [o45]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [pair]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro α _
    apply Finset.sum_congr rfl
    intro β _
    rw [hprod, hA, hA]
    ring
  have hframe : full = ∑ γ, g.inner x (kb γ) (kb γ) :=
    lyH D (k + 1) x0 hx
  have heq := hsplit.symm.trans hframe
  refine ⟨heq, ?_⟩
  rw [heq]
  apply Finset.sum_nonneg
  intro γ _
  by_cases hv : kb γ = 0
  · simp [hv]
  · exact le_of_lt (g.pos x (kb γ) hv)
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 800000 in
theorem vPs
    {g : RiemannianMetric n M} (D : aO g) (x0 : M) (k : ℕ) :
    let V := Qa ℝ (Fin n)
    let e := trivializationAt V (Qb (𝓡 n)) x0
    let E := e.localFrame (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let G := fun y : M => ContinuousLinearMap.inCoordinates V
      (Qb (𝓡 n)) (V →L[ℝ] ℝ)
      (fun z => Qb (𝓡 n) z →L[ℝ] ℝ) x0 y x0 y (g.inner y)
    let a := fun (y : M) (i j : Fin n) => (G y).inverse (EuclideanSpace.proj j) i
    let K := arL D
    let R := fun (P Q Z : (y : M) → Qb (𝓡 n) y) y =>
      D.abO P Q Z y
    let low := fun r (Z : Fin (r + 4) → (y : M) → Qb (𝓡 n) y) y =>
      g.inner y (K r (Fin.init Z) y) (Z (Fin.last (r + 3)) y)
    let Co := fun (P A C : (y : M) → Qb (𝓡 n) y)
      (Y : Fin (k + 3) → (y : M) → Qb (𝓡 n) y) y =>
      R P A (K (k + 1) (Fin.cons C Y)) y -
      K (k + 1) (Fin.cons (R P A C) Y) y -
      (∑ l, K (k + 1) (Fin.cons C (Function.update Y l (R P A (Y l)))) y) +
      K 1 ![A, P, C, K k Y] y +
      R P C (K (k + 1) (Fin.cons A Y)) y -
      (∑ l, K (k + 1) (Fin.cons A (Function.update Y l (R P C (Y l)))) y) -
      ∑ l, K k (Function.update Y l (K 1 ![A, P, C, Y l])) y
    ∀ (P : (y : M) → Qb (𝓡 n) y)
      (Y : Fin (k + 3) → (y : M) → Qb (𝓡 n) y)
      (z : (y : M) → Qb (𝓡 n) y),
      Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% P) e.baseSet →
      (∀ l, Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% (Y l)) e.baseSet) →
      Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% z) e.baseSet →
      ∀ {x : M}, x ∈ e.baseSet →
      g.inner x (∑ i, ∑ j, a x i j • Co P (E i) (E j) Y x) (z x) =
        ∑ i, ∑ j, ∑ u, ∑ v, (a x i j * a x u v) *
          (low 0 ![P, E i, E u, z] x *
              low (k + 1) (Fin.snoc (Fin.cons (E j) Y) (E v)) x -
            low 0 ![P, E i, E j, E v] x *
              low (k + 1) (Fin.snoc (Fin.cons (E u) Y) z) x -
            (∑ l, low 0 ![P, E i, Y l, E v] x *
              low (k + 1) (Fin.snoc (Fin.cons (E j) (Function.update Y l (E u))) z) x) +
            low 1 ![E i, P, E j, E u, z] x * low k (Fin.snoc Y (E v)) x +
            low 0 ![P, E j, E u, z] x *
              low (k + 1) (Fin.snoc (Fin.cons (E i) Y) (E v)) x -
            (∑ l, low 0 ![P, E j, Y l, E v] x *
              low (k + 1) (Fin.snoc (Fin.cons (E i) (Function.update Y l (E u))) z) x) -
            ∑ l, low 1 ![E i, P, E j, Y l, E v] x *
              low k (Fin.snoc (Function.update Y l (E u)) z) x) := by
  classical
  dsimp only
  let V := Qa ℝ (Fin n)
  let e := trivializationAt V (Qb (𝓡 n)) x0
  let E := e.localFrame (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let G := fun y : M => ContinuousLinearMap.inCoordinates V
    (Qb (𝓡 n)) (V →L[ℝ] ℝ)
    (fun z => Qb (𝓡 n) z →L[ℝ] ℝ) x0 y x0 y (g.inner y)
  let a := fun (y : M) (i j : Fin n) => (G y).inverse (EuclideanSpace.proj j) i
  let K := arL D
  let R := fun (A B C : (y : M) → Qb (𝓡 n) y) y =>
    D.abO A B C y
  let low := fun r (Z : Fin (r + 4) → (y : M) → Qb (𝓡 n) y) y =>
    g.inner y (K r (Fin.init Z) y) (Z (Fin.last (r + 3)) y)
  intro P Y z hP hY hz x hx
  let S := fun Q : (y : M) → Qb (𝓡 n) y =>
    Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% Q) e.baseSet
  have hE (i : Fin n) : S (E i) :=
    e.contMDiffOn_localFrame_baseSet (I := 𝓡 n) ∞ _ i
  have hcons {r : ℕ} (A : (y : M) → Qb (𝓡 n) y)
      (Z : Fin r → (y : M) → Qb (𝓡 n) y)
      (hA : S A) (hZ : ∀ j, S (Z j)) :
      ∀ j, S ((Fin.cons A Z : Fin (r + 1) → (y : M) → Qb (𝓡 n) y) j) := by
    intro j
    refine Fin.cases ?_ (fun l => ?_) j
    · simpa only [Fin.cons_zero] using hA
    · simpa only [Fin.cons_succ] using hZ l
  have jG3 {r : ℕ} (Z : Fin r → (y : M) → Qb (𝓡 n) y)
      (hZ : ∀ j, S (Z j)) :
      ∀ j, S ((Fin.snoc Z z : Fin (r + 1) → (y : M) → Qb (𝓡 n) y) j) := by
    intro j
    refine Fin.lastCases ?_ (fun l => ?_) j
    · simpa only [Fin.snoc_last] using hz
    · simpa only [Fin.snoc_castSucc] using hZ l
  have aGy (A B C : (y : M) → Qb (𝓡 n) y)
      (hA : S A) (hB : S B) (hC : S C) : ∀ j, S (![A, B, C] j) := by
    intro j
    fin_cases j
    · exact hA
    · exact hB
    · exact hC
  have aCV (A B C W : (y : M) → Qb (𝓡 n) y)
      (hA : S A) (hB : S B) (hC : S C) (hW : S W) :
      ∀ j, S (![A, B, C, W] j) := by
    intro j
    fin_cases j
    · exact hA
    · exact hB
    · exact hC
    · exact hW
  have lzK (A B C W : (y : M) → Qb (𝓡 n) y) :
      Function.update (![A, B, C] : Fin 3 → (y : M) → Qb (𝓡 n) y) 2 W =
        ![A, B, W] := by
    funext j
    fin_cases j <;> simp
  have lzL (A B C Z W : (y : M) → Qb (𝓡 n) y) :
      Function.update (![A, B, C, Z] : Fin 4 → (y : M) → Qb (𝓡 n) y) 3 W =
        ![A, B, C, W] := by
    funext j
    fin_cases j <;> simp
  have hK0 (A B C : (y : M) → Qb (𝓡 n) y) :
      K 0 ![A, B, C] = R A B C := rfl
  have bVI (p q : ℕ)
      (Z : Fin (p + 3) → (y : M) → Qb (𝓡 n) y)
      (W : Fin (q + 3) → (y : M) → Qb (𝓡 n) y)
      (s : Fin (p + 3)) (hZ : ∀ j, S (Z j)) (hW : ∀ j, S (W j)) :
      g.inner x (K p (Function.update Z s (K q W)) x) (z x) =
        ∑ u, ∑ v, a x u v *
          (low q (Fin.snoc W (E v)) x *
            low p (Fin.snoc (Function.update Z s (E u)) z) x) := by
    have hh := vQU D p q x0
      (Fin.snoc Z z) W s (jG3 Z hZ) hW hx
    simpa only [← Fin.snoc_update, low, Fin.init_snoc, Fin.snoc_last] using hh
  have hout (i j : Fin n) :
      g.inner x (R P (E i) (K (k + 1) (Fin.cons (E j) Y)) x) (z x) =
        ∑ u, ∑ v, a x u v *
          (low 0 ![P, E i, E u, z] x *
            low (k + 1) (Fin.snoc (Fin.cons (E j) Y) (E v)) x) := by
    have hh := bVI 0 (k + 1) ![P, E i, P] (Fin.cons (E j) Y) 2
      (aGy P (E i) P hP (hE i) hP) (hcons (E j) Y (hE j) hY)
    simpa only [lzK, hK0, Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty, mul_comm] using hh
  have vSO (i j : Fin n) :
      g.inner x (K (k + 1) (Fin.cons (R P (E i) (E j)) Y) x) (z x) =
        ∑ u, ∑ v, a x u v *
          (low 0 ![P, E i, E j, E v] x *
            low (k + 1) (Fin.snoc (Fin.cons (E u) Y) z) x) := by
    have hh := bVI (k + 1) 0 (Fin.cons P Y) ![P, E i, E j] 0
      (hcons P Y hP hY) (aGy P (E i) (E j) hP (hE i) (hE j))
    simpa only [Fin.update_cons_zero, hK0, Matrix.Fin.snoc_vecCons,
      Matrix.Fin.snoc_vecEmpty] using hh
  have hin (i j : Fin n) (l : Fin (k + 3)) :
      g.inner x (K (k + 1)
          (Fin.cons (E j) (Function.update Y l (R P (E i) (Y l)))) x) (z x) =
        ∑ u, ∑ v, a x u v *
          (low 0 ![P, E i, Y l, E v] x *
            low (k + 1) (Fin.snoc (Fin.cons (E j) (Function.update Y l (E u))) z) x) := by
    have hh := bVI (k + 1) 0 (Fin.cons (E j) Y) ![P, E i, Y l] l.succ
      (hcons (E j) Y (hE j) hY) (aGy P (E i) (Y l) hP (hE i) (hY l))
    simpa only [← Fin.cons_update, hK0, Matrix.Fin.snoc_vecCons,
      Matrix.Fin.snoc_vecEmpty] using hh
  have eNd (i j : Fin n) :
      g.inner x (K 1 ![E i, P, E j, K k Y] x) (z x) =
        ∑ u, ∑ v, a x u v *
          (low 1 ![E i, P, E j, E u, z] x * low k (Fin.snoc Y (E v)) x) := by
    have hh := bVI 1 k ![E i, P, E j, P] Y 3
      (aCV (E i) P (E j) P (hE i) hP (hE j) hP) hY
    simpa only [lzL, Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty, mul_comm] using hh
  have ik0 (i j : Fin n) (l : Fin (k + 3)) :
      g.inner x (K k (Function.update Y l (K 1 ![E i, P, E j, Y l])) x) (z x) =
        ∑ u, ∑ v, a x u v *
          (low 1 ![E i, P, E j, Y l, E v] x *
            low k (Fin.snoc (Function.update Y l (E u)) z) x) := by
    have hh := bVI k 1 Y ![E i, P, E j, Y l] l hY
      (aCV (E i) P (E j) (Y l) (hE i) hP (hE j) (hY l))
    simpa only [Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty] using hh
  have hsum (f : Fin (k + 3) → Fin n → Fin n → ℝ) :
      (∑ l, ∑ u, ∑ v, f l u v) = ∑ u, ∑ v, ∑ l, f l u v := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_comm]
  change g.inner x (∑ i, ∑ j, a x i j •
    (R P (E i) (K (k + 1) (Fin.cons (E j) Y)) x -
      K (k + 1) (Fin.cons (R P (E i) (E j)) Y) x -
      (∑ l, K (k + 1) (Fin.cons (E j) (Function.update Y l (R P (E i) (Y l)))) x) +
      K 1 ![E i, P, E j, K k Y] x +
      R P (E j) (K (k + 1) (Fin.cons (E i) Y)) x -
      (∑ l, K (k + 1) (Fin.cons (E i) (Function.update Y l (R P (E j) (Y l)))) x) -
      ∑ l, K k (Function.update Y l (K 1 ![E i, P, E j, Y l])) x)) (z x) = _
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [map_sub, map_add, map_sum, sub_apply, add_apply, sum_apply,
    hout, vSO, hin, eNd, ik0]
  simp only [hsum, mul_add, mul_sub, Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, mul_assoc]
  simp only [a, G, E, e, V, low, K]
end PoincareMT.bY.Local
end
section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.acL
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 800000 in
theorem eWk {A E : Type*} [Qi A]
    [Qm E] [Qu ℝ E] {μ : Measure A}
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
theorem iBg {H : Type*} [Qm H] [Qu ℝ H]
    (Qk : ℕ → H →L[ℝ] H →L[ℝ] ℝ) (Q : H →L[ℝ] H →L[ℝ] ℝ)
    (v : ℕ → H) (w : H) (hQ : Tendsto Qk atTop (𝓝 Q)) (hv : Tendsto v atTop (𝓝 w)) :
    Tendsto (fun k ↦ Qk k (v k) (v k)) atTop (𝓝 (Q w w)) := by
  have heval : Qs (fun z : (H →L[ℝ] H →L[ℝ] ℝ) × H ↦ z.1 z.2 z.2) :=
    (continuous_fst.clm_apply continuous_snd).clm_apply continuous_snd
  exact (heval.tendsto (Q, w)).comp (hQ.prodMk_nhds hv)
variable {n : ℕ} {M : Type u} [MetricSpace M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem mi8 {a b : ℝ} (hab : a < b) (x : M)
    (γ : ℝ → M) (hγ : Qq γ (Icc a b))
    (hsrc : MapsTo γ (Icc a b) (chartAt (Qa ℝ (Fin n)) x).source)
    (w : axc (Qa ℝ (Fin n)) a b)
    (anz : ∀ s ∈ Icc a b,
      extChartAt (𝓡 n) x (γ s) = extChartAt (𝓡 n) x (γ a) + ∫ r in a..s, w r) :
    ∃ (α : ℕ → ℝ → M) (d : ℕ → ℝ → Qa ℝ (Fin n))
      (a6q : ∀ k, MemLp (d k) 2 (volume.restrict (Icc a b))) (K : Set M),
      Qh K ∧ K ⊆ (chartAt (Qa ℝ (Fin n)) x).source ∧
      MapsTo γ (Icc a b) K ∧
      (∀ k, Qx (𝓘(ℝ, ℝ)) (𝓡 n) ∞ (α k) ∧
        α k a = γ a ∧ α k b = γ b ∧
        (α k =ᶠ[𝓝 a] fun _ ↦ γ a) ∧ (α k =ᶠ[𝓝 b] fun _ ↦ γ b) ∧
        (∀ s, s ≤ a → α k s = γ a) ∧ (∀ s, b ≤ s → α k s = γ b) ∧
        MapsTo (α k) (Icc a b) K ∧
        ∀ s, Ql ((extChartAt (𝓡 n) x) ∘ α k) (d k s) s) ∧
      Qp α γ atTop (Icc a b) ∧
      Tendsto (fun k ↦ (a6q k).toLp (d k)) atTop (𝓝 w) := by
  classical
  let e := extChartAt (𝓡 n) x
  let u : ℝ → Qa ℝ (Fin n) := e ∘ γ
  have aG9 : MapsTo γ (Icc a b) e.source := by
    simpa only [e, extChartAt_source] using hsrc
  have hu : Qq u (Icc a b) :=
    (continuousOn_extChartAt (I := 𝓡 n) x).comp hγ aG9
  have mi9 : u '' Icc a b ⊆ e.target := by
    rintro z ⟨s, hs, rfl⟩
    exact e.map_source (aG9 hs)
  obtain ⟨C, hC, huC, bXX⟩ := exists_compact_between
    (isCompact_Icc.image_of_continuousOn hu) (isOpen_extChartAt_target (I := 𝓡 n) x) mi9
  have eXo : MapsTo u (Icc a b) C :=
    fun s hs ↦ interior_subset (huC (mem_image_of_mem u hs))
  obtain ⟨f, d, a6q, hf, hunif, a6o⟩ :=
    yX9 hab u w anz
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
  have hK : Qh K := hC.image_of_continuousOn
    ((continuousOn_extChartAt_symm (I := 𝓡 n) x).mono bXX)
  have hγK : MapsTo γ (Icc a b) K := by
    intro s hs
    exact ⟨u s, eXo hs, e.left_inv (aG9 hs)⟩
  have heq (k : ℕ) : e ∘ α k = f (k + N) := by
    funext s
    exact e.right_inv (bXX (eXp k s))
  have hα (k : ℕ) : Qx (𝓘(ℝ, ℝ)) (𝓡 n) ∞ (α k) := by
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
  have hshift : StrictMono (fun k : ℕ ↦ k + N) := fun _ _ h ↦ Nat.add_lt_add_right h N
  have mjb : Qp (fun k ↦ f (k + N)) u atTop (Icc a b) := by
    intro U hU
    exact hshift.tendsto_atTop.eventually (hunif U hU)
  have mjc : Qp α γ atTop (Icc a b) := by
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
    change Ql (e ∘ α k) _ s
    rw [heq]
    exact (hf (k + N)).2.2.2.1 s
theorem f0f {a b : ℝ} (hab : a ≤ b) (x : M)
    (γ : ℝ → M) (hγ : Qq γ (Icc a b))
    (hsrc : MapsTo γ (Icc a b) (chartAt (Qa ℝ (Fin n)) x).source)
    (w : axc (Qa ℝ (Fin n)) a b)
    (anz : ∀ s ∈ Icc a b,
      extChartAt (𝓡 n) x (γ s) = extChartAt (𝓡 n) x (γ a) + ∫ r in a..s, w r) :
    ∃ (α : ℕ → ℝ → M) (d : ℕ → ℝ → Qa ℝ (Fin n))
      (a6q : ∀ k, MemLp (d k) 2 (volume.restrict (Icc a b))) (K : Set M),
      Qh K ∧ K ⊆ (chartAt (Qa ℝ (Fin n)) x).source ∧
      MapsTo γ (Icc a b) K ∧
      (∀ k, Qx (𝓘(ℝ, ℝ)) (𝓡 n) ∞ (α k) ∧
        α k a = γ a ∧ α k b = γ b ∧
        (α k =ᶠ[𝓝 a] fun _ ↦ γ a) ∧ (α k =ᶠ[𝓝 b] fun _ ↦ γ b) ∧
        (∀ s, s ≤ a → α k s = γ a) ∧ (∀ s, b ≤ s → α k s = γ b) ∧
        MapsTo (α k) (Icc a b) K ∧
        ∀ s, Ql ((extChartAt (𝓡 n) x) ∘ α k) (d k s) s) ∧
      Qp α γ atTop (Icc a b) ∧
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
    (jo : kD.{u}) (T : ℝ) {a b : ℝ} (hab : a ≤ b)
    (x : M) (α : ℝ → M) (hα : Qq α (Icc a b))
    (hreg : Qd (𝓘(ℝ, ℝ)) (𝓡 n) 1 α (Ioo a b))
    (hsrc : MapsTo α (Icc a b) (chartAt (Qa ℝ (Fin n)) x).source)
    (htime : ∀ s ∈ Icc a b, T - s ^ 2 ∈ J)
    (v : axc (Qa ℝ (Fin n)) a b)
    (hv : (v : ℝ → Qa ℝ (Fin n)) =ᵐ[volume.restrict (Icc a b)]
      deriv ((extChartAt (𝓡 n) x) ∘ α)) :
    Ja (axb F T α) volume a b := by
  let E := Qa ℝ (Fin n)
  let μ := volume.restrict (Icc a b)
  let B : ℝ → E →L[ℝ] E →L[ℝ] ℝ := fun s ↦ a4H F T x (s, α s)
  have bka : Qq B (Icc a b) :=
    (cT4 F T x htime (Subset.rfl)).comp
      (continuousOn_id.prodMk hα) (fun s hs ↦ ⟨hs, hsrc hs⟩)
  have hB : MemLp B (⊤ : ENNReal) μ :=
    bJE (f := B) (a := a) (b := b) bka
  have aOh : Integrable (fun s ↦ B s (v s) (v s)) μ :=
    eWk B hB v
  let V := fun s ↦ 2 * s ^ 2 * (F.connection (T - s ^ 2)).aF (α s)
  have hV : Qq V (Icc a b) :=
    (eed F jo T (K := univ) htime).comp
      (continuousOn_id.prodMk hα) (fun s hs ↦ ⟨hs, mem_univ _⟩)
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
    (jo : kD.{u}) (T : ℝ) {a b : ℝ} (hab : a ≤ b)
    (x : M) {K : Set M} (hK : Qh K)
    (hsrc : K ⊆ (chartAt (Qa ℝ (Fin n)) x).source)
    (htime : ∀ s ∈ Icc a b, T - s ^ 2 ∈ J)
    (α : ℕ → ℝ → M) (γ : ℝ → M)
    (hα : ∀ k, Qq (α k) (Icc a b)) (hγ : Qq γ (Icc a b))
    (hαK : ∀ k, MapsTo (α k) (Icc a b) K) (hγK : MapsTo γ (Icc a b) K)
    (hlim : Qp α γ atTop (Icc a b))
    (v : ℕ → axc (Qa ℝ (Fin n)) a b)
    (w : axc (Qa ℝ (Fin n)) a b) (hv : Tendsto v atTop (𝓝 w)) :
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
  have aoW (z : axc (Qa ℝ (Fin n)) a b) :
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
  have hV : Qq V (Icc a b ×ˢ K) := eed F jo T htime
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
end PoincareMT.acL
end
section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [ed5 : Qc M]
  [ed6 : Qe (Qa ℝ (Fin n)) M]
  [ed7 : Qf (𝓡 n) ∞ M] [ed8 : Qt M] [mT3 : T3Space M]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 800000 in
theorem mhP {J : Set ℝ} {F : bY n M J}
    {T iE τ₁ τ₂ : ℝ} (jo : kD.{u})
    (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T))
    (hτ₁ : 0 ≤ τ₁) (aj4 : τ₁ < τ₂) (hτ₂ : τ₂ ≤ iE) (p₁ p₂ : M)
    (p : ℕ → adA F T τ₁ τ₂)
    (hanti : Antitone (fun k ↦ ag4 F T τ₁ τ₂ (p k).curve))
    (hmin : Tendsto (fun k ↦ ag4 F T τ₁ τ₂ (p k).curve)
      atTop (𝓝 (sInf (cvE F T τ₁ τ₂ p₁ p₂))))
    (γ : ℝ → M) (hγ : Qs γ)
    (hlim : letI : MetricSpace M := byY (F.metric T)
      Qp (fun k ↦ aB2 (p k).curve) γ atTop
        (Icc (Real.sqrt τ₁) (Real.sqrt τ₂)))
    {m : ℕ} (t : Fin (m + 1) → ℝ) (ht : Monotone t)
    (hta : t 0 = Real.sqrt τ₁) (htb : t (Fin.last m) = Real.sqrt τ₂)
    (x : Fin m → M) (K : Fin m → Set M)
    (hK : ∀ i, Qh (K i) ∧
      γ '' Icc (t i.castSucc) (t i.succ) ⊆ interior (K i) ∧
      K i ⊆ (chartAt (Qa ℝ (Fin n)) (x i)).source) :
    ∃ w : ∀ i : Fin m, axc (Qa ℝ (Fin n)) (t i.castSucc) (t i.succ),
      (∀ i s, s ∈ Icc (t i.castSucc) (t i.succ) →
        extChartAt (𝓡 n) (x i) (γ s) = extChartAt (𝓡 n) (x i) (γ (t i.castSucc)) +
          ∫ r in t i.castSucc..s, w i r) ∧
      (∑ i, ((∫ s in t i.castSucc..t i.succ,
          a4H F T (x i) (s, γ s) (w i s) (w i s)) +
        ∫ s in t i.castSucc..t i.succ,
          2 * s ^ 2 * (F.connection (T - s ^ 2)).aF (γ s))) ≤
        sInf (cvE F T τ₁ τ₂ p₁ p₂) := by
  classical
  letI : MetricSpace M := byY (F.metric T)
  let a := Real.sqrt τ₁
  let b := Real.sqrt τ₂
  have hab : a < b := Real.sqrt_lt_sqrt hτ₁ aj4
  have hta : t 0 = a := hta
  have htb : t (Fin.last m) = b := htb
  have hsubset (i : Fin m) : Icc (t i.castSucc) (t i.succ) ⊆ Icc a b := by
    rw [← hta, ← htb]
    exact Icc_subset_Icc (ht (Fin.zero_le _)) (ht (Fin.le_last _))
  have fpT (i : Fin m) : ∀ᶠ k in atTop,
      MapsTo (aB2 (p k).curve) (Icc (t i.castSucc) (t i.succ)) (K i) := by
    obtain ⟨δ, hδ, aby⟩ :=
      (isCompact_Icc.image hγ).exists_cthickening_subset_open isOpen_interior (hK i).2.1
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim δ hδ] with k hk s hs
    apply interior_subset (aby ?_)
    exact Metric.mem_cthickening_of_dist_le _ (γ s) _ _
      (mem_image_of_mem γ hs) (by simpa only [dist_comm] using (hk s (hsubset i hs)).le)
  obtain ⟨N, htail⟩ := eventually_atTop.mp (Filter.eventually_all.mpr fpT)
  have acW (i : Fin m) : t i.castSucc ≤ t i.succ := ht (Fin.castSucc_le_succ i)
  have hleft (i : Fin m) : a ≤ t i.castSucc := by
    rw [← hta]
    exact ht (Fin.zero_le _)
  have hright (i : Fin m) : t i.succ ≤ b := by
    rw [← htb]
    exact ht (Fin.le_last _)
  have hsub (i : Fin m) : Icc (t i.castSucc) (t i.succ) ⊆ Icc a b :=
    Icc_subset_Icc (hleft i) (hright i)
  have eXm (i : Fin m) : Ioo (t i.castSucc) (t i.succ) ⊆ Ioo a b :=
    Ioo_subset_Ioo (hleft i) (hright i)
  have husub (i : Fin m) : uIcc (t i.castSucc) (t i.succ) ⊆ uIcc a b := by
    simpa only [uIcc_of_le (acW i), uIcc_of_le hab.le] using hsub i
  let q : ℕ → adA F T τ₁ τ₂ := fun k ↦ p (k + N)
  let α : ℕ → ℝ → M := fun k ↦ aB2 (q k).curve
  have hshift : StrictMono (fun k : ℕ ↦ k + N) := fun _ _ hij ↦ Nat.add_lt_add_right hij N
  have eyq : Qp α γ atTop (Icc a b) := by
    intro U hU
    exact hshift.tendsto_atTop.eventually (hlim U hU)
  have hα (i : Fin m) (k : ℕ) : Qq (α k) (Icc (t i.castSucc) (t i.succ)) :=
    (cug (q k)).mono (hsub i)
  have hreg (i : Fin m) (k : ℕ) :
      Qd (𝓘(ℝ, ℝ)) (𝓡 n) 1 (α k) (Ioo (t i.castSucc) (t i.succ)) :=
    (j1H (q k)).mono (eXm i)
  have hαK (i : Fin m) (k : ℕ) : MapsTo (α k) (Icc (t i.castSucc) (t i.succ)) (K i) :=
    htail (k + N) (Nat.le_add_left N k) i
  have hγK (i : Fin m) : MapsTo γ (Icc (t i.castSucc) (t i.succ)) (K i) :=
    fun s hs ↦ interior_subset ((hK i).2.1 (mem_image_of_mem γ hs))
  have htime (i : Fin m) (s : ℝ) (hs : s ∈ Icc (t i.castSucc) (t i.succ)) :
      T - s ^ 2 ∈ J := by
    apply (p 0).agF
    have hsab := hsub i hs
    have hsn : 0 ≤ s := (Real.sqrt_nonneg τ₁).trans hsab.1
    constructor
    · simpa only [a, Real.sq_sqrt hτ₁] using
        (sq_le_sq₀ (Real.sqrt_nonneg τ₁) hsn).mpr hsab.1
    · simpa only [b, Real.sq_sqrt (hτ₁.trans aj4.le)] using
        (sq_le_sq₀ hsn (Real.sqrt_nonneg τ₂)).mpr hsab.2
  obtain ⟨R, hR, hRm⟩ := acn.2
  let C := 2 * (Real.exp (2 * (n : ℝ) * R * iE) *
    (ag4 F T τ₁ τ₂ (p 0).curve +
      (Real.sqrt τ₂ * (n : ℝ) ^ 2 * R) * (τ₂ - τ₁)))
  have hE (k : ℕ) : Ja
      (apu (F.metric T) (α k)) volume a b ∧
      (∫ s in a..b, apu (F.metric T) (α k) s) ≤ C := by
    have href := mhI jo ko hR hRm (q k) hτ₂
    have aek := f1j (q k) (F.metric T) href.1
    refine ⟨aek.1, ?_⟩
    rw [aek.2]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
    apply href.2.trans
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    exact add_le_add (hanti (Nat.zero_le (k + N))) le_rfl
  have iEB (i : Fin m) (k : ℕ) : Ja
      (apu (F.metric T) (α k)) volume (t i.castSucc) (t i.succ) :=
    (hE k).1.mono_set (husub i)
  have b4C (i : Fin m) (k : ℕ) :
      (∫ s in t i.castSucc..t i.succ, apu (F.metric T) (α k) s) ≤ C := by
    apply le_trans _ (hE k).2
    exact intervalIntegral.integral_mono_interval (hleft i) (acW i) (hright i)
      (Eventually.of_forall (bX3 _ _)) (hE k).1
  obtain ⟨v, w, B, φ, hφ, hv, anz, aaj⟩ :=
    j19 (F.metric T) (fun i ↦ t i.castSucc) (fun i ↦ t i.succ) acW
      x K (fun i ↦ (hK i).1) (fun i ↦ (hK i).2.2) α γ hα hreg hαK hγK
      (fun i s hs ↦ eyq.tendsto_at (hsub i hs)) iEB (fun _ ↦ C) b4C
  have miS (i : Fin m) : Qp (fun k ↦ α (φ k)) γ atTop
      (Icc (t i.castSucc) (t i.succ)) := by
    intro U hU
    exact hφ.tendsto_atTop.eventually ((eyq.mono (hsub i)) U hU)
  have zQ (k : ℕ) :
      (∑ i : Fin m,
        ((∫ s in t i.castSucc..t i.succ,
          a4H F T (x i) (s, α (φ k) s) (v i (φ k) s) (v i (φ k) s)) +
          ∫ s in t i.castSucc..t i.succ,
            2 * s ^ 2 * (F.connection (T - s ^ 2)).aF (α (φ k) s))) ≤
        ag4 F T τ₁ τ₂ (q (φ k)).curve := by
    have afT := fpj (q (φ k))
    have aiE (i : Fin m) := eWB F jo T (acW i) (x i) (α (φ k))
      (hα i (φ k)) (hreg i (φ k))
      (fun s hs ↦ (hK i).2.2 (hαK i (φ k) hs)) (htime i)
      (afT.1.mono_set (husub i)) (v i (φ k)) (hv i (φ k)).2
    simp only [aiE]
    have hsum := (dd7 t (axb F T (α (φ k)))
      (fun i ↦ afT.1.mono_set (husub i))).2
    rw [hsum, hta, htb]
    exact afT.2.le
  have yX0 :
      (∑ i : Fin m, ((∫ s in t i.castSucc..t i.succ,
        a4H F T (x i) (s, γ s) (w i s) (w i s)) +
        ∫ s in t i.castSucc..t i.succ,
          2 * s ^ 2 * (F.connection (T - s ^ 2)).aF (γ s))) ≤
        sInf (cvE F T τ₁ τ₂ p₁ p₂) :=
    @j2a n M ed5 ed6 ed7 ed8 mT3 J F jo T
    (Fin m) inferInstance
    (fun i ↦ t i.castSucc) (fun i ↦ t i.succ) acW
    x K (fun i ↦ (hK i).1) (fun i ↦ (hK i).2.2) htime (fun k ↦ α (φ k)) γ
    (fun i k ↦ hα i (φ k)) (fun _ ↦ hγ.continuousOn)
    (fun i k ↦ hαK i (φ k)) hγK miS (fun i k ↦ v i (φ k)) w B
    (fun i ↦ (norm_nonneg (v i 0)).trans (hv i 0).1)
    (fun i k ↦ (hv i (φ k)).1) aaj
    (fun k ↦ ag4 F T τ₁ τ₂ (q (φ k)).curve) _
    ((hmin.comp hshift.tendsto_atTop).comp hφ.tendsto_atTop) zQ
  exact ⟨w, anz, yX0⟩
end PoincareMT.acL
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [T3Space M] [Qi M] [Qr M]
theorem y36 (g : RiemannianMetric n M) (p : M) :
    0 < m7 g univ := by
  let e := (chartAt (Qa ℝ (Fin n)) p).symm
  have he : Qd (𝓡 n) (𝓡 n) 1 e e.source := contMDiffOn_chart_symm
  have hei : Qd (𝓡 n) (𝓡 n) 1 e.symm e.target := contMDiffOn_chart
  have heD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn one_ne_zero, hei.mdifferentiableOn one_ne_zero⟩
  have hsource : e.source.Nonempty :=
    ⟨chartAt (Qa ℝ (Fin n)) p p,
      (chartAt (Qa ℝ (Fin n)) p).map_source (mem_chart_source _ _)⟩
  have hj : AEMeasurable (fun y ↦ ENNReal.ofReal (asc g e y))
      (volume.restrict e.source) :=
    (ENNReal.continuous_ofReal.comp_continuousOn (fun y hy ↦
      (dbU g (he.contMDiffAt
        (e.open_source.mem_nhds hy))).continuousWithinAt)).aemeasurable
      e.open_source.measurableSet
  have al5 : 0 < ∫⁻ y in e.source, ENNReal.ofReal (asc g e y) := by
    apply bot_lt_iff_ne_bot.mpr
    intro hz
    obtain ⟨y, hy, hzero⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (e.open_source.measure_ne_zero volume hsource) ((lintegral_eq_zero_iff' hj).mp hz)
    have hpos := ENNReal.ofReal_pos.mpr
      (evZ g (heD.mfderiv_bijective hy).injective)
    exact hpos.ne' hzero
  have himage := cBa g e he hei
    e.open_source.measurableSet (Subset.refl e.source)
  rw [← himage] at al5
  exact al5.trans_le (measure_mono (subset_univ _))
end PoincareMT.abG
end
section
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem qen (g : RiemannianMetric n M)
    {f : Qa ℝ (Fin n) → M} {y : Qa ℝ (Fin n)} {k : ℕ∞ω}
    (hB : Qj ℝ k (axQ g f) y)
    (hD : Function.Injective (mfderiv (𝓡 n) (𝓡 n) f y)) :
    Qj ℝ k (asc g f) y := by
  let A := fun z ↦ (fun i j : Fin n ↦ axQ g f z
    (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j))
  have hA : Qj ℝ k A y :=
    contDiffAt_pi.mpr (fun _ ↦ contDiffAt_pi.mpr (fun _ ↦
      (hB.clm_apply contDiffAt_const).clm_apply contDiffAt_const))
  have hdet : Qj ℝ k (fun z ↦ Matrix.det (A z)) y := by
    have h := (fpA (ι := Fin n)).contDiff.contDiffAt.comp y hA
    apply h.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun z ↦ (gLn (A z)).symm)
  have hpos : 0 < Matrix.det (A y) := Real.sqrt_pos.mp (evZ g hD)
  exact hdet.sqrt hpos.ne'
set_option backward.isDefEq.respectTransparency false in
theorem j2C (g : RiemannianMetric n M) (q₀ : M) :
    Qw ℝ ∞ (asc g (extChartAt (𝓡 n) q₀).symm)
      (extChartAt (𝓡 n) q₀).target := by
  intro y hy
  apply ContDiffAt.contDiffWithinAt
  apply qen g
    ((euD g q₀).contDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) q₀).mem_nhds hy))
  obtain ⟨L, hL⟩ := gMt q₀ hy
  rw [← hL]
  exact L.injective
set_option backward.isDefEq.respectTransparency false in
theorem j0x (g : RiemannianMetric n M)
    {f : Qa ℝ (Fin n) → M} {y : Qa ℝ (Fin n)}
    (hD : (mfderiv (𝓡 n) (𝓡 n) f y).IsInvertible) :
    ∃ C : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n),
      ∀ v, mfderiv (𝓡 n) (𝓡 n) f y (C v) = apY g (f y) v := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨L, hL⟩ := hD
  refine ⟨(apY g (f y)).toContinuousLinearEquiv.trans L.symm, ?_⟩
  intro v
  rw [← hL]
  exact L.apply_symm_apply _
end PoincareMT.abG
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [T3Space M] [Qi M] [Qr M]
theorem j2K (g : RiemannianMetric n M)
    (e : Qn (Qa ℝ (Fin n)) M)
    (he : Qd (𝓡 n) (𝓡 n) 1 e e.source)
    (hei : Qd (𝓡 n) (𝓡 n) 1 e.symm e.target) :
    ((volume.withDensity (fun y ↦ ENNReal.ofReal (asc g e y))).restrict
      e.source).map e = (m7 g).restrict e.target := by
  let ν := volume.withDensity (fun y ↦ ENNReal.ofReal (asc g e y))
  have hmeas : AEMeasurable e (ν.restrict e.source) :=
    e.continuousOn.aemeasurable e.open_source.measurableSet
  ext B hB
  rw [Measure.map_apply_of_aemeasurable hmeas hB,
    Measure.restrict_apply' e.open_source.measurableSet, Measure.restrict_apply hB]
  have hsub : Qo ((Subtype.val : e.source → Qa ℝ (Fin n)) ⁻¹'
      (e ⁻¹' B)) := hB.preimage e.continuousOn.domRestrict.measurable
  have hA : Qo (e ⁻¹' B ∩ e.source) := by
    simpa only [Subtype.range_coe] using
      (MeasurableEmbedding.subtype_coe e.open_source.measurableSet).measurableSet_preimage.mp hsub
  have himage := j0y g e he hei hA inter_subset_right
  rw [image_preimage_inter, e.image_source_eq_target] at himage
  exact himage.symm
end PoincareMT.abG
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.abG
noncomputable section
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
local instance afrv : Qm
    (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afrw : Qu ℝ
    (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
set_option backward.isDefEq.respectTransparency false in
theorem qde (g : RiemannianMetric n M) (q₀ : M)
    {C : ℝ} (hC : 0 ≤ C) :
    let e := extChartAt (𝓡 n) q₀
    let B := axQ g e.symm
    ∃ S : ℝ, 1 ≤ S ∧ C ≤ S ∧ ∀ᶠ y in 𝓝 (e q₀),
      y ∈ e.target ∧ ‖B y‖ ≤ S ∧ ‖fderiv ℝ B y‖ ≤ S ∧ ‖(B y).inverse‖ ≤ S := by
  let e := extChartAt (𝓡 n) q₀
  let B := axQ g e.symm
  have htarget : e.target ∈ 𝓝 (e q₀) := extChartAt_target_mem_nhds (I := 𝓡 n) q₀
  have hB : Qj ℝ ∞ B (e q₀) :=
    (euD g q₀).contDiffAt htarget
  have hi : (B (e q₀)).IsInvertible := f1O _
    (fun _ hv ↦ gMu g q₀ (mem_of_mem_nhds htarget) hv)
  let A := fun y ↦ ‖B y‖ + ‖fderiv ℝ B y‖ + ‖(B y).inverse‖
  have hA : ContinuousAt A (e q₀) :=
    (hB.continuousAt.norm.add (hB.continuousAt_fderiv (by simp)).norm).add
      (hi.contDiffAt_map_inverse.comp (e q₀) hB).continuousAt.norm
  have agt (y : EuclideanSpace ℝ (Fin n)) : 0 ≤ A y := by dsimp only [A]; positivity
  let S := C + A (e q₀) + 1
  have hS : 1 ≤ S := by dsimp only [S]; linarith [agt (e q₀)]
  have hCS : C ≤ S := by dsimp only [S]; linarith [agt (e q₀)]
  have hbound : ∀ᶠ y in 𝓝 (e q₀), A y < A (e q₀) + 1 :=
    hA (eventually_lt_nhds (lt_add_one _))
  refine ⟨S, hS, hCS, ?_⟩
  filter_upwards [htarget, hbound] with y hy hAy
  refine ⟨hy, ?_, ?_, ?_⟩ <;>
    dsimp only [A] at hAy <;> dsimp only [S] <;>
    linarith [norm_nonneg (B y), norm_nonneg (fderiv ℝ B y), norm_nonneg ((B y).inverse)]
end
end PoincareMT.abG
end
section
open Set Filter Bundle
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem y09 (g : RiemannianMetric n M)
    (f : Qa ℝ (Fin n) → M) (y v w : Qa ℝ (Fin n)) :
    axQ g f y v w = axQ g f y w v :=
  g.symm _ _ _
theorem dya {E : Type*} [Qm E] [Qu ℝ E]
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {y : E} (hB : Qg ℝ B y)
    (d v w : E) :
    fderiv ℝ (fun z ↦ B z v w) y d = fderiv ℝ B y d v w := by
  have hd := (hB.hasFDerivAt.clm_apply (hasFDerivAt_const v y)).clm_apply
    (hasFDerivAt_const w y)
  have heq := congrArg (fun L : E →L[ℝ] ℝ ↦ L d) hd.fderiv
  simpa only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply] using heq
theorem y1a (g : RiemannianMetric n M)
    {f : Qa ℝ (Fin n) → M} {y : Qa ℝ (Fin n)}
    (hB : Qg ℝ (axQ g f) y)
    (d v w : Qa ℝ (Fin n)) :
    fderiv ℝ (axQ g f) y d v w =
      fderiv ℝ (axQ g f) y d w v := by
  rw [← dya hB d v w, ← dya hB d w v]
  congr 2
  funext z
  exact y09 g f z v w
set_option backward.isDefEq.respectTransparency false in
theorem j2B (g : RiemannianMetric n M) (q₀ : M)
    {y : Qa ℝ (Fin n)} (hy : y ∈ (extChartAt (𝓡 n) q₀).target)
    (d v w : Qa ℝ (Fin n)) :
    fderiv ℝ (axQ g (extChartAt (𝓡 n) q₀).symm) y d v w =
      mvfderiv (𝓡 n) (fun q ↦ g.inner q
        (FiberBundle.extend (Qa ℝ (Fin n)) (E := Qb (𝓡 n)) (x := q₀) v q)
        (FiberBundle.extend (Qa ℝ (Fin n)) (E := Qb (𝓡 n)) (x := q₀) w q))
        ((extChartAt (𝓡 n) q₀).symm y)
        (FiberBundle.extend (Qa ℝ (Fin n)) (E := Qb (𝓡 n)) (x := q₀) d
          ((extChartAt (𝓡 n) q₀).symm y)) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let e := extChartAt (𝓡 n) q₀
  let m := fun q ↦ g.inner q
    (FiberBundle.extend (Qa ℝ (Fin n)) (E := Qb (𝓡 n)) (x := q₀) v q)
    (FiberBundle.extend (Qa ℝ (Fin n)) (E := Qb (𝓡 n)) (x := q₀) w q)
  have hq : e.symm y ∈ (chartAt (Qa ℝ (Fin n)) q₀).source := by
    simpa only [e, extChartAt_source] using e.map_target hy
  have hm : Qz (𝓡 n) (𝓘(ℝ, ℝ)) m (e.symm y) :=
    ((eXx q₀ v hq).inner_bundle
      (eXx q₀ w hq)).mdifferentiableAt (by simp)
  have hB := ((euD g q₀).contDiffAt
    ((isOpen_extChartAt_target (I := 𝓡 n) q₀).mem_nhds hy)).differentiableAt (by simp)
  have heq : (fun z ↦ axQ g e.symm z v w) =ᶠ[𝓝 y] m ∘ e.symm := by
    filter_upwards [(isOpen_extChartAt_target (I := 𝓡 n) q₀).mem_nhds hy] with z hz
    exact gBb g q₀ hz v w
  rw [← dya hB d v w, heq.fderiv_eq]
  have h := gMs q₀ d hq hm
  rw [e.right_inv hy] at h
  exact h
end PoincareMT.abG
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
universe u v
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [Qt M] [T3Space M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
set_option backward.isDefEq.respectTransparency false in
theorem y3F
    (G : alj F T iE p) (hcomplete : mC (F.metric T))
    {ι : Type v} (Z : ι → Qb (𝓡 n) p) (τ : ι → ℝ) {b K : ℝ}
    (hb : 0 < b) (hbmax : b < iE) (hτ : ∀ i, 0 < τ i) (hτb : ∀ i, τ i ≤ b)
    (hK : 0 ≤ K)
    (zQ : ∀ i, (∫ s in 0..Real.sqrt (τ i), eek G (Z i) s) ≤ K) :
    ∃ C : Set M, Qh C ∧ ∀ i, G.gamma (Z i) (τ i) ∈ C := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let : Jc (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨(F.metric T).inner, (F.metric T).toContinuousRiemannianMetric.continuous,
      fun _ _ _ ↦ rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let : CompleteSpace M := hcomplete
  let : MetricSpace M := EMetricSpace.toMetricSpace cOd
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡 n)
  have hmod (i : ι) (a c : ℝ) (ha : 0 ≤ a) (hac : a ≤ c)
      (hc : c ≤ Real.sqrt (τ i)) :
      dist (G.wJ (Z i) a) (G.wJ (Z i) c) ≤
        Real.sqrt (K * (c - a)) := by
    apply (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp
    rw [← edist_dist]
    exact y3K G (Z i) (hτ i) ((hτb i).trans_lt hbmax)
      (zQ i) ha hac hc
  obtain ⟨C, hC, j6⟩ := y3H
    (γ := fun i ↦ G.wJ (Z i)) (S := fun i ↦ Real.sqrt (τ i))
    (Real.sqrt_nonneg b) (fun i ↦ Real.sqrt_nonneg (τ i))
    (fun i ↦ Real.sqrt_le_sqrt (hτb i)) hK hmod p (by
      intro i
      rw [G.azL (Z i) 0 ⟨le_rfl, Real.sqrt_pos.mpr (hb.trans hbmax)⟩]
      simpa using G.bfQ (Z i))
  refine ⟨C, hC, fun i ↦ ?_⟩
  have hi := j6 i
  rw [G.azL (Z i) (Real.sqrt (τ i))
    ⟨Real.sqrt_nonneg _, Real.sqrt_lt_sqrt (hτ i).le ((hτb i).trans_lt hbmax)⟩,
    Real.sq_sqrt (hτ i).le] at hi
  exact hi
end PoincareMT.abG
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [Qt M] [T3Space M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
theorem j2G
    (hL : an6 F T iE) (G : alj F T iE p)
    (acn : azg F (Icc (T - iE) T))
    {τ : ℝ} (hτ : 0 < τ) (hmax : τ < iE) :
    BddBelow (range (fun q ↦ aat F T p q τ)) := by
  obtain ⟨C, _, hC⟩ := qd9 hL G acn
  refine ⟨-C * τ / 3, ?_⟩
  rintro _ ⟨q, rfl⟩
  exact hC τ hτ hmax q
theorem y3A
    (hL : an6 F T iE) (G : alj F T iE p)
    (hmax : 0 < iE) (hT : T ∈ J) (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T)) :
    Tendsto (fun τ : ℝ ↦ sInf (range (fun q ↦ aat F T p q τ)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := qd9 hL G acn
  let Z := apY (F.metric T) p (0 : Qa ℝ (Fin n))
  have hlo : Tendsto (fun τ : ℝ ↦ -C * τ / 3) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (((tendsto_id : Tendsto (id : ℝ → ℝ) (𝓝 0) (𝓝 0)).const_mul
      (-C)).div_const 3).mono_left nhdsWithin_le_nhds
  have hhi : Tendsto (fun τ : ℝ ↦ G.toapa.action Z τ / (2 * Real.sqrt τ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      y2M                                G hmax hT ko acn 0
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [Ioo_mem_nhdsGT hmax] with τ hτ
    apply le_csInf ⟨aat F T p p τ, mem_range_self p⟩
    rintro _ ⟨q, rfl⟩
    exact hC τ hτ.1 hτ.2 q
  · filter_upwards [Ioo_mem_nhdsGT hmax] with τ hτ
    exact (csInf_le (j2G hL G acn hτ.1 hτ.2)
      (mem_range_self (G.gamma Z τ))).trans
        (iE0 hL G Z τ hτ.1 hτ.2)
end PoincareMT.abG
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [Qt M] [T3Space M] [Qi M] [Qr M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ}
theorem y0E
    (hL : an6 F T iE)
    (akk : aKl F T iE)
    (ko : Icc (T - iE) T ⊆ J) (p : M)
    {τ : ℝ} (hτ : 0 < τ) (hmax : τ < iE) :
    m7 (F.metric (T - τ))
      {q | ¬ Qz (𝓡 n) (𝓘(ℝ, ℝ))
        (fun x ↦ aat F T p x τ) q} = 0 := by
  obtain ⟨G⟩ := akk.euq p
  let : SecondCountableTopology M := qc7 hL G hτ hmax
  apply y0z (F.metric (T - τ))
  exact y0F (F.metric T)
    (y0G hL akk ko p hτ hmax)
end PoincareMT.abG
end
section
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.aO
private theorem qjC
    (f g : Fin 3 → Fin 3 → ℝ)
    (hf : ∀ a b, f a b = -f b a) (hg : ∀ a b, g a b = -g b a)
    (h : ∀ i, f (i + 1) (i + 2) = g (i + 1) (i + 2)) (a b : Fin 3) :
    f a b = g a b := by
  have h12 : f 1 2 = g 1 2 := h 0
  have h20 : f 2 0 = g 2 0 := h 1
  have h01 : f 0 1 = g 0 1 := h 2
  fin_cases a <;> fin_cases b
  · change f 0 0 = g 0 0
    linarith only [hf 0 0, hg 0 0]
  · exact h01
  · change f 0 2 = g 0 2
    linarith only [hf 0 2, hg 0 2, h20]
  · change f 1 0 = g 1 0
    linarith only [hf 1 0, hg 1 0, h01]
  · change f 1 1 = g 1 1
    linarith only [hf 1 1, hg 1 1]
  · exact h12
  · exact h20
  · change f 2 1 = g 2 1
    linarith only [hf 2 1, hg 2 1, h12]
  · change f 2 2 = g 2 2
    linarith only [hf 2 2, hg 2 2]
private theorem zjl
    (R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (fO : ∀ i j k l, R i j k l = -R j i k l)
    (hlast : ∀ i j k l, R i j k l = -R i j l k)
    (hpair : ∀ i j k l, R i j k l = R k l i j) (i j k l : Fin 3) :
    let C := fun a b => ∑ p, R a p b p
    R i j k l =
      (if i = k then C j l else 0) + (if j = l then C i k else 0) -
      (if i = l then C j k else 0) - (if j = k then C i l else 0) -
      ((∑ a, C a a) / 2) *
        ((if i = k ∧ j = l then 1 else 0) - (if i = l ∧ j = k then 1 else 0)) := by
  let C := fun a b => ∑ p, R a p b p
  let S := fun i j k l : Fin 3 =>
    (if i = k then C j l else 0) + (if j = l then C i k else 0) -
      (if i = l then C j k else 0) - (if j = k then C i l else 0) -
      ((∑ a, C a a) / 2) *
        ((if i = k ∧ j = l then 1 else 0) - (if i = l ∧ j = k then 1 else 0))
  change R i j k l = S i j k l
  have ick (i j k l) : S i j k l = -S j i k l := by
    simp only [S, and_comm]
    ring
  have icl (i j k l) : S i j k l = -S i j l k := by
    simp only [S]
    ring
  apply qjC (fun i j => R i j k l) (fun i j => S i j k l)
    (fun i j => fO i j k l) (fun i j => ick i j k l)
  intro a
  apply qjC _ _ (hlast (a + 1) (a + 2)) (icl (a + 1) (a + 2))
  intro b
  have bIb (i k l) : R i i k l = 0 := by linarith [fO i i k l]
  have dOk (i j k) : R i j k k = 0 := by linarith [hlast i j k k]
  have h10 k l := fO 1 0 k l
  have h20 k l := fO 2 0 k l
  have h21 k l := fO 2 1 k l
  have jwv i j := hlast i j 1 0
  have zjm i j := hlast i j 2 0
  have jww i j := hlast i j 2 1
  have hp₁ := hpair 0 2 0 1
  have hp₂ := hpair 1 2 0 1
  have hp₃ := hpair 1 2 0 2
  fin_cases a <;> fin_cases b <;>
    simp +decide [S, C, Fin.sum_univ_succ, bIb, dOk,
      h10, h20, h21, jwv, zjm, jww, hp₁, hp₂, hp₃] <;>
    ring
private theorem zjn
    (R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (fO : ∀ i j k l, R i j k l = -R j i k l)
    (hlast : ∀ i j k l, R i j k l = -R i j l k)
    (hpair : ∀ i j k l, R i j k l = R k l i j) :
    let C := fun a b => ∑ p, R a p b p
    let scalar := ∑ a, C a a
    let normSq := ∑ a, ∑ b, (C a b) ^ 2
    (∑ i, ∑ j, C i j * (∑ a, ∑ b, R i a j b * C a b)) =
      (5 / 2 : ℝ) * scalar * normSq - (1 / 2 : ℝ) * scalar ^ 3 -
        2 * (∑ i, ∑ j, ∑ k, C i j * C j k * C k i) := by
  let C := fun a b => ∑ p, R a p b p
  have hC (i j) : C i j = C j i := by
    apply Finset.sum_congr rfl
    intro k _
    exact hpair i k j k
  have hrec (i j k l) : R i j k l =
      (if i = k then C j l else 0) + (if j = l then C i k else 0) -
      (if i = l then C j k else 0) - (if j = k then C i l else 0) -
      ((∑ a, C a a) / 2) *
        ((if i = k ∧ j = l then 1 else 0) - (if i = l ∧ j = k then 1 else 0)) :=
    zjl R fO hlast hpair i j k l
  change (∑ i, ∑ j, C i j * (∑ a, ∑ b, R i a j b * C a b)) = _
  simp_rw [hrec]
  have h10 := hC 1 0
  have h20 := hC 2 0
  have h21 := hC 2 1
  simp +decide [Fin.sum_univ_succ, h10, h20, h21]
  ring
universe u
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [T2Space M] {g : RiemannianMetric 3 M}
theorem pE2
    (D : aO g) (hD : D.adt) (x : M) :
    let b := g.orthonormalBasis x
    (∑ i, ∑ j, D.e4 x (b i) (b j) * (∑ a, ∑ c,
      D.jW x (b i) (b a) (b j) (b c) * D.e4 x (b a) (b c))) =
      (5 / 2 : ℝ) * D.aF x * D.z6 x -
        (1 / 2 : ℝ) * D.aF x ^ 3 -
        2 * (∑ i, ∑ j, ∑ k,
          D.e4 x (b i) (b j) * D.e4 x (b j) (b k) * D.e4 x (b k) (b i)) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hd : Module.finrank ℝ (Qb (𝓡 3) x) = 3 := by
    rw [VectorBundle.finrank_eq ℝ (EuclideanSpace ℝ (Fin 3)), finrank_euclideanSpace]
    simp
  let b := (g.orthonormalBasis x).reindex (finCongr hd)
  let R := fun i j k l : Fin 3 => D.jW x (b i) (b j) (b k) (b l)
  have fO (i j k l) : R i j k l = -R j i k l := by
    dsimp only [R]
    rw [(hD.2.2.2.1 x (b i) (b j) (b k) (b l)).2.1,
      (hD.2.2.2.1 x (b k) (b l) (b i) (b j)).1,
      (hD.2.2.2.1 x (b k) (b l) (b j) (b i)).2.1]
  have hlast (i j k l) : R i j k l = -R i j l k :=
    (hD.2.2.2.1 x (b i) (b j) (b k) (b l)).1
  have hpair (i j k l) : R i j k l = R k l i j :=
    (hD.2.2.2.1 x (b i) (b j) (b k) (b l)).2.1
  have awc (i j) : (∑ p, R i p j p) = D.e4 x (b i) (b j) :=
    (D.gKQ hD x b (b i) (b j)).symm
  have h := zjn R fO hlast hpair
  dsimp only at h
  simp_rw [awc] at h
  simpa only [R, b, OrthonormalBasis.reindex_apply,
    ← Equiv.sum_comp (finCongr hd).symm, aF, z6] using h
end PoincareMT.aO
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.bY.Splitting
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {N : Type u} [Qc N]
  [Qe (Qa ℝ (Fin 2)) N] [Qf (𝓡 2) ∞ N]
local instance : Qe (Qa ℝ (Fin 2) × ℝ) (N × ℝ) :=
  prodChartedSpace (Qa ℝ (Fin 2)) N ℝ ℝ
local instance : Qe (Qa ℝ (Fin (2 + 1))) (N × ℝ) :=
  RiemannianMetric.aAN (n := 2) (M := N)
local instance : Qf (𝓡 (2 + 1)) ∞ (N × ℝ) :=
  RiemannianMetric.aKB (n := 2) (M := N)
omit [Qf (𝓡 2) ∞ N] in
private theorem ziQ
    (I J : ModelWithCorners ℝ (Qa ℝ (Fin 2) × ℝ)
      (Qa ℝ (Fin 2) × ℝ)) (hIJ : I = J)
    (f : (N × ℝ) ≃ₘ⟮I, 𝓡 (2 + 1)⟯ (N × ℝ)) (p : N × ℝ) :
    (cast (congrArg (fun K => (N × ℝ) ≃ₘ⟮K, 𝓡 (2 + 1)⟯ (N × ℝ)) hIJ) f) p = f p := by
  subst J
  rfl
private theorem mm7 (p : N × ℝ) :
    RiemannianMetric.bN9 (n := 2) (M := N) p = p := by
  unfold RiemannianMetric.bN9
  exact ziQ _ _ modelWithCornersSelf_prod _ p
private theorem j4b (p : N × ℝ) :
    (RiemannianMetric.bN9 (n := 2) (M := N)).symm p = p := by
  let a := RiemannianMetric.bN9 (n := 2) (M := N)
  exact (mm7 (a.symm p)).symm.trans (a.apply_symm_apply p)
private theorem ziR :
    (RiemannianMetric.bN9 (n := 2) (M := N) : N × ℝ → N × ℝ) = id :=
  funext mm7
private theorem ziS :
    ((RiemannianMetric.bN9 (n := 2) (M := N)).symm : N × ℝ → N × ℝ) = id :=
  funext j4b
private def deO (p : N × ℝ) :
    Qb (𝓡 3) p →L[ℝ] (Qb (𝓡 2) p.1 × ℝ) :=
  mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ))
    (RiemannianMetric.bN9 (n := 2) (M := N)).symm p
private theorem ziT (p : N × ℝ)
    (v : Qb (𝓡 3) p) :
    (deO p v).1 =
      mfderiv (𝓡 3) (𝓡 2) (Prod.fst : N × ℝ → N) p v := by
  let a := RiemannianMetric.bN9 (n := 2) (M := N)
  have h := mfderiv_comp p mdifferentiableAt_fst
    (a.symm.contMDiff.mdifferentiable (by simp) p)
  rw [mfderiv_fst] at h
  have hid : (Prod.fst : N × ℝ → N) ∘ a.symm = Prod.fst := by
    funext z
    rw [Function.comp_apply, j4b]
  rw [hid] at h
  exact (congrArg (fun L => L v) h).symm
private theorem ziU (p : N × ℝ)
    (v : Qb (𝓡 3) p) :
    (deO p v).2 =
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (Prod.snd : N × ℝ → ℝ) p v := by
  let a := RiemannianMetric.bN9 (n := 2) (M := N)
  have h := mfderiv_comp p mdifferentiableAt_snd
    (a.symm.contMDiff.mdifferentiable (by simp) p)
  rw [mfderiv_snd] at h
  have hid : (Prod.snd : N × ℝ → ℝ) ∘ a.symm = Prod.snd := by
    funext z
    rw [Function.comp_apply, j4b]
  rw [hid] at h
  exact (congrArg (fun L => L v) h).symm
private theorem ziV (p : N × ℝ) :
    Function.Surjective (deO p) := by
  let a := RiemannianMetric.bN9 (n := 2) (M := N)
  exact (a.symm.isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) p).surjective
private theorem ziW (h : RiemannianMetric 2 N)
    (p : N × ℝ) (u v : Qb (𝓡 3) p) :
    h.c69.inner p u v =
      h.inner p.1 (deO p u).1 (deO p v).1 +
        (deO p u).2 * (deO p v).2 := by
  change (RiemannianMetric.product h RiemannianMetric.jjk).inner
    ((RiemannianMetric.bN9 (n := 2) (M := N)).symm p)
    (deO p u) (deO p v) = _
  rw [RiemannianMetric.kNY]
  rw [j4b]
  change h.inner p.1 (deO p u).1 (deO p v).1 +
    inner ℝ (deO p u).2 (deO p v).2 = _
  simp only [RCLike.inner_apply, conj_trivial]
  ring
variable {P : Type u} [Qc P]
  [Qe (Qa ℝ (Fin 3)) P] [Qf (𝓡 3) ∞ P]
def mm3
    (s : N ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ)
    (h : ℝ → RiemannianMetric 2 N) (D : ∀ t, aO (h t))
    (aeV : ∀ t, t < 0 → aC7 (h t) (D t))
    (hinner : ∀ t, t < 0 → ∀ (p : N) (u v : Qb (𝓡 2) p),
      (h t).inner p u v = (-2 * t) * inner ℝ
        (mfderiv (𝓡 2) (𝓡 3) (fun x : N => (s x).1) p u)
        (mfderiv (𝓡 2) (𝓡 3) (fun x : N => (s x).1) p v))
    (e : P ≃ₘ⟮𝓡 3, (𝓡 2).prod 𝓘(ℝ, ℝ)⟯ (N × ℝ)) :
    bMS (P := P) where
  surface := N
  aFT := inferInstance
  a0Z := inferInstance
  a4F := inferInstance
  aEC := s
  cC3 := h
  qhF := D
  zdn := aeV
  gKS := hinner
  aUV := RiemannianMetric.aAN (n := 2) (M := N)
  aZ7 := RiemannianMetric.aKB (n := 2) (M := N)
  dVy := by
    simpa only [ziS] using
      (RiemannianMetric.bN9 (n := 2) (M := N)).symm.contMDiff
  eXP := by
    simpa only [ziR] using
      (RiemannianMetric.bN9 (n := 2) (M := N)).contMDiff
  bMR t := (h t).c69
  f0B t := RiemannianMetric.abj ((h t).c69)
  orientation := ziX s
  cTS := e.trans (RiemannianMetric.bN9 (n := 2) (M := N))
  cKu p v := (deO p v).1
  cTT p v := (deO p v).2
  f0A := ziT
  gMW := ziU
  zdo := ziV
  kNY_formula t _ := ziW (h t)
@[simp] theorem aftI
    (s : N ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ)
    (h : ℝ → RiemannianMetric 2 N) (D : ∀ t, aO (h t))
    (aeV : ∀ t, t < 0 → aC7 (h t) (D t))
    (hinner : ∀ t, t < 0 → ∀ (p : N) (u v : Qb (𝓡 2) p),
      (h t).inner p u v = (-2 * t) * inner ℝ
        (mfderiv (𝓡 2) (𝓡 3) (fun x : N => (s x).1) p u)
        (mfderiv (𝓡 2) (𝓡 3) (fun x : N => (s x).1) p v))
    (e : P ≃ₘ⟮𝓡 3, (𝓡 2).prod 𝓘(ℝ, ℝ)⟯ (N × ℝ)) (p : P) :
    (mm3 s h D aeV hinner e).cTS p = e p :=
  mm7 (e p)
variable [Qi P] [Qr P] [T2Space P] [T3Space P]
  [SecondCountableTopology P] [Qt P]
def ziY
    {S : akq 3 P} (G : apL S)
    (s : N ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ)
    (h : ℝ → RiemannianMetric 2 N) (D : ∀ t, aO (h t))
    (aeV : ∀ t, t < 0 → aC7 (h t) (D t))
    (hinner : ∀ t, t < 0 → ∀ (p : N) (u v : Qb (𝓡 2) p),
      (h t).inner p u v = (-2 * t) * inner ℝ
        (mfderiv (𝓡 2) (𝓡 3) (fun x : N => (s x).1) p u)
        (mfderiv (𝓡 2) (𝓡 3) (fun x : N => (s x).1) p v))
    (e : P ≃ₘ⟮𝓡 3, (𝓡 2).prod 𝓘(ℝ, ℝ)⟯ (N × ℝ))
    (an1 : ∀ t, t < 0 → ∀ (p : P) (u v : Qb (𝓡 3) p),
      (G.flow.metric t).inner p u v =
        (h t).inner (e p).1
          (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) e p u).1
          (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) e p v).1 +
        (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) e p u).2 *
          (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) e p v).2) :
    dFU G where
  tobMS := mm3 s h D aeV hinner e
  jZF t ht p u v := by
    let a := RiemannianMetric.bN9 (n := 2) (M := N)
    change (G.flow.metric t).inner p u v = (h t).c69.inner ((a ∘ e) p)
      (mfderiv (𝓡 3) (𝓡 3) (a ∘ e) p u) (mfderiv (𝓡 3) (𝓡 3) (a ∘ e) p v)
    rw [mfderiv_comp p (a.contMDiff.mdifferentiable (by simp) (e p))
      (e.contMDiff.mdifferentiable (by simp) p)]
    exact (an1 t ht p u v).trans
      (RiemannianMetric.eHa (h t) (e p)
        (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) e p u)
        (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) e p v)).symm
end PoincareMT.bY.Splitting
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.ahf
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t3Space d5.abd
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [Qi M] [Qr M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qt M]
  {K : oz n M} {S : afq K}
theorem jLc (G : ahf S)
    (hcompact : CompactSpace G.limit.carrier.carrier) :
    ∀ᶠ k in atTop, G.exhaustion k = univ := by
  let : CompactSpace G.limit.carrier.carrier := hcompact
  obtain ⟨j, hj⟩ := G.aoZ isCompact_univ
  have hmono : Monotone G.exhaustion := monotone_nat_of_le_succ G.aM9
  filter_upwards [eventually_ge_atTop j] with k hk
  exact eq_univ_of_univ_subset (hj.trans (hmono hk))
theorem zkX
    (G : ahf S) (hcompact : CompactSpace G.limit.carrier.carrier)
    (k : ℕ) (hk : G.exhaustion k = univ) {t : ℝ}
    (ht : t ∈ a9r k) :
    ∃ φ : G.limit.carrier.carrier ≃ₘ⟮𝓡 n, 𝓡 n⟯ M,
      ∀ x, φ x = ((G.embedding k).toFun (t, x)).2 := by
  let : CompactSpace G.limit.carrier.carrier := hcompact
  let f : G.limit.carrier.carrier → M := fun x => ((G.embedding k).toFun (t, x)).2
  have hmem (x : G.limit.carrier.carrier) : x ∈ G.exhaustion k := hk ▸ mem_univ x
  have hf : Qx (𝓡 n) (𝓡 n) ∞ f := fun x =>
    (G.embedding k).aVQ (G.ae9 k) ht (hmem x)
  have hderiv : ∀ x, Function.Bijective (mfderiv (𝓡 n) (𝓡 n) f x) := fun x =>
    (G.embedding k).dcy (G.ae9 k) ht (hmem x)
  have hlocal := Poincare.cd8 hf hderiv
  have hinj : Function.Injective f := by
    intro x y hxy
    have hpair : (G.embedding k).toFun (t, x) = (G.embedding k).toFun (t, y) := by
      apply Prod.ext
      · rw [(G.embedding k).bv0, (G.embedding k).bv0]
      · exact hxy
    exact congrArg Prod.snd ((G.embedding k).dDu ⟨ht, hmem x⟩
      ⟨ht, hmem y⟩ hpair)
  have hc : IsCompact (range f) := by simpa using isCompact_univ.image hf.continuous
  have hu : range f = univ :=
    (show IsClopen (range f) from ⟨hc.isClosed, hlocal.isOpenMap.isOpen_range⟩).eq_univ
      ⟨f G.limit.base, mem_range_self G.limit.base⟩
  have hsurj : Function.Surjective f := range_eq_univ.mp hu
  exact ⟨hlocal.diffeomorphOfBijective ⟨hinj, hsurj⟩, fun _ => rfl⟩
theorem p3C
    (G : ahf S) (hcompact : CompactSpace G.limit.carrier.carrier) :
    ∀ᶠ k in atTop, ∃ φ : G.limit.carrier.carrier ≃ₘ⟮𝓡 n, 𝓡 n⟯ M,
      ∀ x, φ x = ((G.embedding k).toFun (-1, x)).2 := by
  filter_upwards [G.jLc hcompact] with k hk
  exact G.zkX hcompact k hk (G.fpk k)
end PoincareMT.ahf
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
variable {g0 : k5} {K : agd}
  {P : aEX} {slice : ℝ → l5.{u}}
  {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {T : ℝ}
theorem x8C
    (E : amG g0 K P slice metric T) (i : Fin E.w6)
    {z : E.terminal.carrier}
    (hz : z ∈ (E.vP i).b9.region (-(E.vP i).b9.epsilon⁻¹) 0) :
    E.aaA.inverse z ∈ interior E.acu := by
  let U := E.aBF ∩ E.aaA.map ⁻¹'
    (E.vP i).b9.region (-(E.vP i).b9.epsilon⁻¹) 0
  have hopen : IsOpen U := E.aaA.agA.continuousOn.isOpen_inter_preimage
    E.aBF_open (M36.bXK _ _ _)
  have hsub : U ⊆ E.acu := by
    intro x hx
    obtain ⟨y, hy, heq⟩ := E.cSM i hx.2
    have hxy : x = y := by
      have h := congrArg E.aaA.inverse heq
      rw [E.aaA.tA (E.bjp hy),
        E.aaA.tA hx.1] at h
      exact h.symm
    exact hxy.symm ▸ hy
  apply interior_maximal hsub hopen
  refine ⟨E.aaA.axZ.subset ⟨z, mem_univ _, rfl⟩, ?_⟩
  change E.aaA.map (E.aaA.inverse z) ∈
    (E.vP i).b9.region (-(E.vP i).b9.epsilon⁻¹) 0
  rwa [E.aaA.z7 (mem_univ z)]
theorem x8D
    (E : amG g0 K P slice metric T) (i : Fin E.w6)
    {y : (slice T).carrier} (hy : y ∈ (E.caps i).carrier) :
    ∃ x ∈ interior E.acu,
      E.abT.map x ∈ connectedComponent y := by
  obtain ⟨e⟩ := (E.ah7 i).gGO
  let : Qt (E.ah7 i).output.carrier :=
    (e.trans Homeomorph.ulift).connectedSpace_iff.mpr inferInstance
  have hc : IsConnected (range (E.atJ i)) :=
    isConnected_range (E.bJh i).continuous
  have hyc : y ∈ range (E.atJ i) := by
    rw [← E.b6F i] at hy
    obtain ⟨w, _, rfl⟩ := hy
    exact mem_range_self _
  obtain ⟨z, hz⟩ := M49.l6r (E.vP i).b9
  refine ⟨E.aaA.inverse z, x8C E i hz, ?_⟩
  rw [← E.cJr i z hz]
  exact hc.subset_connectedComponent hyc (mem_range_self _)
theorem x8E
    (E : amG g0 K P slice metric T) (y : (slice T).carrier) :
    ∃ x ∈ interior E.acu,
      E.abT.map x ∈ connectedComponent y := by
  obtain ⟨z, hz, hzy⟩ := M49.l6s E y
  rw [← E.abT.aoi] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  by_cases hint : x ∈ interior E.acu
  · exact ⟨x, hint, hzy⟩
  have cW : x ∈ frontier E.acu := by
    rw [frontier, E.bq8.isClosed.closure_eq]
    exact ⟨hx, hint⟩
  rw [E.bm0] at cW
  obtain ⟨i, hi⟩ := mem_iUnion.mp cW
  have cQ4 : E.abT.map x ∈ frontier (E.caps i).carrier := by
    rw [← E.cJp i]
    exact mem_image_of_mem _ hi
  have hcap := (E.caps i).cBG.isClosed.frontier_subset cQ4
  obtain ⟨w, hw, hcomp⟩ := x8D E i hcap
  exact ⟨w, hw, (connectedComponent_eq hzy) ▸ hcomp⟩
end PoincareMT
end
section
open Set Filter
open scoped Topology
universe u
namespace PoincareMT.Proofs.je
def cCi (F : kW.{u})
    (O : adG F) (r : ℝ) : Set ℝ :=
  {t | t ∈ abg O ∧
    ∃ x : (F.slice t).carrier,
      r⁻¹ ^ 2 ≤ (F.connection t).aF x ∧
      ¬ ajR F t x F.parameters.epsilon F.parameters.C}
theorem xlI
    (F : kW.{u}) (O : adG F) (r : ℝ) :
    (cCi F O r).Nonempty ↔
      ¬ apl F (abg O) r := by
  constructor
  · rintro ⟨t, ht, x, hscalar, hbad⟩ ae8
    exact hbad (ae8 t ht (O.adn ht) x hscalar)
  · intro aKA
    by_contra hnone
    apply aKA
    intro t ht _ x hscalar
    by_contra hbad
    exact hnone ⟨t, ht, x, hscalar, hbad⟩
theorem pEj
    {F : kW.{u}} {O : adG F} {T0 r : ℝ}
    (hold : apl F (Ico 0 T0) r) :
    ∀ t ∈ cCi F O r, T0 ≤ t := by
  rintro t ⟨ht, x, hscalar, hbad⟩
  apply le_of_not_gt
  intro aeP
  exact hbad (hold t ⟨ht.1, aeP⟩ (O.adn ht) x hscalar)
theorem xlJ
    {F : kW.{u}} {O : adG F} {T0 r : ℝ}
    (hT0 : 0 ≤ T0) (hold : apl F (Ico 0 T0) r)
    (aKA : ¬ apl F (abg O) r) :
    ∃ t ∈ Ico T0 O.H, t ∈ F.vO ∧
      apl F (Ico 0 t) r ∧
      ∃ times : ℕ → ℝ, Antitone times ∧ Tendsto times atTop (𝓝 t) ∧
        ∀ n, times n ∈ cCi F O r := by
  have hnonempty := (xlI F O r).mpr aKA
  have hbound := pEj (O := O) hold
  have hbounded : BddBelow (cCi F O r) := ⟨T0, hbound⟩
  have nW : T0 ≤ sInf (cCi F O r) := le_csInf hnonempty hbound
  obtain ⟨k1O, dPe⟩ := hnonempty
  have tW : sInf (cCi F O r) < O.H :=
    (csInf_le hbounded dPe).trans_lt dPe.1.2
  refine ⟨sInf (cCi F O r), ⟨nW, tW⟩,
    O.adn ⟨hT0.trans nW, tW⟩, ?_, ?_⟩
  · intro t ht _ x hscalar
    by_contra hbad
    have hmem : t ∈ cCi F O r :=
      ⟨⟨ht.1, ht.2.trans tW⟩, x, hscalar, hbad⟩
    exact (not_le_of_gt ht.2) (csInf_le hbounded hmem)
  · exact exists_seq_tendsto_sInf ⟨k1O, dPe⟩ hbounded
end PoincareMT.Proofs.je
end
section
open Set
universe u
namespace PoincareMT.Proofs.je
theorem xlR {r Q : ℝ}
    (hr : 0 < r) (hscalar : r⁻¹ ^ 2 ≤ Q) :
    0 < Q ∧ 0 < Q⁻¹ ∧ Q⁻¹ ≤ r ^ 2 := by
  have ap3 : 0 < r⁻¹ ^ 2 := pow_pos (inv_pos.mpr hr) 2
  have hQ : 0 < Q := ap3.trans_le hscalar
  refine ⟨hQ, inv_pos.mpr hQ, ?_⟩
  have hi := (inv_le_inv₀ hQ ap3).mpr hscalar
  simpa only [← inv_pow, inv_inv] using hi
theorem lVA
    {K : agd} (p : afC K)
    {t r Q : ℝ} (hr : 0 < r) (akr : r ≤ p.r (Fin.last p.i))
    (ht : wO p.i ≤ t) (hscalar : r⁻¹ ^ 2 ≤ Q) :
    wO (p.i - 1) < t - Q⁻¹ := by
  have a1V := (xlR hr hscalar).2.2
  have azm : r ≤ 1 / 200 :=
    akr.trans ((p.bd5 _).trans (p.setup.a3g.trans (min_le_left _ _)))
  have bOk : r ^ 2 < (1 / 32 : ℝ) := by
    have hsq := pow_le_pow_left₀ hr.le azm 2
    norm_num at hsq
    linarith
  have b4o : 1 / 32 ≤ wO (p.i - 1) :=
    div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      (by norm_num)
  have cBM : wO p.i = 2 * wO (p.i - 1) := by
    calc
      wO p.i = wO (p.i - 1 + 1) := by
        rw [Nat.sub_add_cancel p.i_pos]
      _ = 2 * wO (p.i - 1) := by
        unfold wO
        rw [pow_succ]
        ring
  rw [cBM] at ht
  linarith
end PoincareMT.Proofs.je
end
section
open Set Filter
open scoped Topology
universe u
namespace PoincareMT.je
variable {X : Type*} [Qc X]
def ix3 (h : X ≃ₜ (aSh × ℝ)) : Set X :=
  h.symm '' ((univ : Set aSh) ×ˢ Icc (-2 : ℝ) 2)
def jVd (h : X ≃ₜ (aSh × ℝ))
    (p : aSh × Ioo (-1 : ℝ) 1) : X :=
  h.symm (p.1, p.2.val)
theorem xNC (h : X ≃ₜ (aSh × ℝ)) :
    Qh (ix3 h) := by
  exact (isCompact_univ.prod isCompact_Icc).image h.symm.continuous
theorem xND
    (h : X ≃ₜ (aSh × ℝ)) :
    Topology.IsOpenEmbedding (jVd h) := by
  exact h.symm.isOpenEmbedding.comp
    (Topology.IsOpenEmbedding.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal)
theorem xNE
    (h : X ≃ₜ (aSh × ℝ))
    (p : aSh × Ioo (-1 : ℝ) 1) :
    jVd h p ∈ ix3 h := by
  refine ⟨(p.1, p.2.val), ⟨mem_univ _, ?_⟩, rfl⟩
  constructor <;> linarith [p.2.property.1, p.2.property.2]
theorem xNF
    (h : X ≃ₜ (aSh × ℝ)) {U : Set X} (hU : IsOpen U)
    (hcover : ix3 h ⊆ U) :
    Topology.IsOpenEmbedding (fun p : aSh × Ioo (-1 : ℝ) 1 =>
      (⟨jVd h p,
        hcover (xNE h p)⟩ : U)) := by
  exact Topology.IsOpenEmbedding.of_comp _ hU.isOpenEmbedding_subtypeVal
    (xND h)
theorem xNG {J : Set ℝ}
    {L : akC.{u} J} (E : ix4 L)
    {B : Set L.rS.carrier} (hB : Qh B) :
    ∀ᶠ k : ℕ in atTop, B ⊆ E.space k := by
  obtain ⟨k, hk⟩ := hB.elim_directed_cover E.space E.ak0
    (by rw [E.bDj]; exact subset_univ _) (by
      intro i j
      exact ⟨max i j, E.avu (le_max_left _ _),
        E.avu (le_max_right _ _)⟩)
  exact eventually_atTop.2 ⟨k, fun j hj => hk.trans (E.avu hj)⟩
theorem xNH {J : Set ℝ}
    {L : akC.{u} J} (E : ix4 L)
    (h : L.rS.carrier ≃ₜ (aSh × ℝ)) :
    ∃ k, ix3 h ⊆ E.space k :=
  (xNG E (xNC h)).exists
end PoincareMT.je
end
section
open Set Filter
open scoped Topology
universe u
namespace PoincareMT.je
theorem xtD (eUS : ℕ → ℕ → Prop) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∀ j,
      (∀ᶠ k in atTop, eUS j (sigma k)) ∨
      (∀ᶠ k in atTop, ¬ eUS j (sigma k)) := by
  classical
  let : Qc Bool := ⊥
  let : DiscreteTopology Bool := ⟨rfl⟩
  let value (j k : ℕ) : Bool := decide (eUS j k)
  obtain ⟨a, _, sigma, oO, hlim⟩ :=
    Poincare.lHI
      value (fun _ => univ) (fun _ => isCompact_univ)
      (fun _ => Eventually.of_forall (fun _ => mem_univ _))
  refine ⟨sigma, oO, ?_⟩
  intro j
  have heq : ∀ᶠ k in atTop, value j (sigma k) = a j :=
    (hlim j).eventually ((isOpen_discrete ({a j} : Set Bool)).mem_nhds rfl)
  cases ha : a j with
  | false =>
    right
    filter_upwards [heq] with k hk
    exact of_decide_eq_false (by simpa only [value, ha] using hk)
  | true =>
    left
    filter_upwards [heq] with k hk
    exact of_decide_eq_true (by simpa only [value, ha] using hk)
theorem xtE
    {ι : Type*} [Encodable ι] (eUS : ι → ℕ → Prop) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∀ j,
      (∀ᶠ k in atTop, eUS j (sigma k)) ∨
      (∀ᶠ k in atTop, ¬ eUS j (sigma k)) := by
  let Q (n k : ℕ) := match Encodable.decode (α := ι) n with
    | some j => eUS j k
    | none => True
  obtain ⟨sigma, oO, h⟩ := xtD Q
  refine ⟨sigma, oO, fun j => ?_⟩
  simpa only [Q, Encodable.encodek] using h (Encodable.encode j)
def fmS (V : aew.{u}) : Prop :=
  ∀ (q : ℚ) (b a m : ℕ),
    (∀ᶠ k in atTop, Nonempty
      (aJN V k (a + 1) q b (1 / (m + 1)))) ∨
    (∀ᶠ k in atTop, ¬ Nonempty
      (aJN V k (a + 1) q b (1 / (m + 1))))
theorem xqT (V : aew.{u}) :
    ∃ sigma : ℕ → ℕ, ∃ oO : StrictMono sigma,
      fmS (bJA V sigma oO) := by
  let eUS (j : ℚ × ℕ × ℕ × ℕ) (k : ℕ) := Nonempty
    (aJN V k (j.2.2.1 + 1) j.1 j.2.1 (1 / (j.2.2.2 + 1)))
  obtain ⟨sigma, oO, h⟩ := xtE eUS
  refine ⟨sigma, oO, fun q b a m => ?_⟩
  simpa only [jTv] using h (q, b, a, m)
end PoincareMT.je
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {g₀ : k5} {K : agd}
  {P : aEX} {slice : ℝ → l5.{u}}
  {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {T : ℝ}
  {E : amG g₀ K P slice metric T}
theorem amG.pGo
    (E : amG g₀ K P slice metric T)
    {x : E.terminal.carrier} (hC : Qh (connectedComponent x)) :
    E.aaA.inverse '' connectedComponent x =
      connectedComponent (E.aaA.inverse x) := by
  let : LocallyConnectedSpace E.terminal.carrier :=
    ChartedSpace.locallyConnectedSpace (Qa ℝ (Fin 3)) E.terminal.carrier
  have hg : Qs E.aaA.inverse :=
    continuousOn_univ.1 E.aaA.yF.continuousOn
  have hgU (z : E.terminal.carrier) : E.aaA.inverse z ∈ E.aBF := by
    exact E.aaA.axZ.subset ⟨z, Set.mem_univ z, rfl⟩
  have hset : E.aaA.inverse '' connectedComponent x =
      E.aBF ∩ E.aaA.map ⁻¹' connectedComponent x := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hgU y, by
        simpa only [Set.mem_preimage, E.aaA.z7 (Set.mem_univ y)] using hy⟩
    · rintro ⟨hz, hfz⟩
      exact ⟨E.aaA.map z, hfz, E.aaA.tA hz⟩
  have hopen : IsOpen (E.aaA.inverse '' connectedComponent x) := by
    rw [hset]
    exact E.aaA.agA.continuousOn.isOpen_inter_preimage
      E.aBF_open isOpen_connectedComponent
  have hcompact := hC.image hg
  have hconnected := (isConnected_connectedComponent (x := x)).image E.aaA.inverse
    hg.continuousOn
  have hx : E.aaA.inverse x ∈ E.aaA.inverse '' connectedComponent x :=
    ⟨x, mem_connectedComponent, rfl⟩
  exact Set.Subset.antisymm (hconnected.subset_connectedComponent hx)
    ((show IsClopen _ from ⟨hcompact.isClosed, hopen⟩).connectedComponent_subset hx)
theorem chc.lV3
    (policy : chc E)
    {x : E.terminal.carrier} (hC : Qh (connectedComponent x))
    (nW : ∃ y ∈ connectedComponent x,
      E.aZZ.aF y ≤ (P.delta T * P.r T)⁻¹ ^ 2) :
    connectedComponent (E.aaA.inverse x) ⊆ interior E.acu := by
  let : LocallyConnectedSpace (slice E.kQ).carrier :=
    ChartedSpace.locallyConnectedSpace (Qa ℝ (Fin 3)) (slice E.kQ).carrier
  apply isOpen_connectedComponent.subset_interior_iff.2
  rw [← E.pGo hC]
  rintro z ⟨y, hy, rfl⟩
  obtain ⟨w, hw, hwy⟩ := policy.xsm hC nW hy
  rw [← hwy, E.aaA.tA (E.bjp hw)]
  exact hw
theorem chc.pEX
    (policy : chc E)
    {x : E.terminal.carrier} (hC : Qh (connectedComponent x))
    (nW : ∃ y ∈ connectedComponent x,
      E.aZZ.aF y ≤ (P.delta T * P.r T)⁻¹ ^ 2)
    (i : Fin E.w6) :
    Disjoint (E.abT.map '' connectedComponent (E.aaA.inverse x))
      (E.caps i).carrier := by
  have hD := policy.lV3 hC nW
  refine Set.disjoint_left.2 ?_
  rintro z ⟨y, hy, rfl⟩ hcap
  have dT0 := interior_subset (hD hy)
  have hpost : E.abT.map y ∈ E.at5 := by
    exact E.abT.aoi.subset ⟨y, dT0, rfl⟩
  have fq : E.abT.map y ∈ frontier (E.caps i).carrier := by
    rw [← E.bTK i]
    exact ⟨hpost, hcap⟩
  rw [← E.cJp i] at fq
  obtain ⟨w, hw, heq⟩ := fq
  have chA : w ∈ frontier E.acu := by
    rw [E.bm0]
    exact Set.mem_iUnion.2 ⟨i, hw⟩
  have xsn : w ∈ E.acu :=
    E.bq8.isClosed.closure_eq ▸ frontier_subset_closure chA
  have hwy : w = y := by
    have := congrArg E.abT.inverse heq
    simpa only [E.abT.tA xsn, E.abT.tA dT0] using this
  subst w
  exact (mem_frontier_iff_notMem_interior dT0).1 chA (hD hy)
theorem chc.xn5
    (policy : chc E)
    {x : E.terminal.carrier} (hC : Qh (connectedComponent x))
    (nW : ∃ y ∈ connectedComponent x,
      E.aZZ.aF y ≤ (P.delta T * P.r T)⁻¹ ^ 2) :
    E.abT.map '' connectedComponent (E.aaA.inverse x) =
      connectedComponent (E.abT.map (E.aaA.inverse x)) := by
  let : LocallyConnectedSpace (slice E.kQ).carrier :=
    ChartedSpace.locallyConnectedSpace (Qa ℝ (Fin 3)) (slice E.kQ).carrier
  let O : Set (slice T).carrier := (⋃ i, (E.caps i).carrier)ᶜ
  have hO : IsOpen O :=
    (isClosed_iUnion_of_finite fun i => (E.caps i).cBG.isClosed).isOpen_compl
  have pGp : O ⊆ E.at5 := by
    intro z hz
    have hcover : z ∈ E.at5 ∪ (⋃ i, (E.caps i).carrier) := by
      rw [E.b13]
      exact Set.mem_univ z
    exact hcover.resolve_right hz
  have hD : connectedComponent (E.aaA.inverse x) ⊆ E.acu :=
    (policy.lV3 hC nW).trans interior_subset
  have ha := E.abT.agA.continuousOn.mono hD
  have hset : E.abT.map '' connectedComponent (E.aaA.inverse x) =
      O ∩ E.abT.inverse ⁻¹' connectedComponent (E.aaA.inverse x) := by
    ext z
    constructor
    · intro hz
      obtain ⟨y, hy, rfl⟩ := hz
      constructor
      · intro hcap
        obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hcap
        exact Set.disjoint_left.1
          (policy.pEX hC nW i) ⟨y, hy, rfl⟩ hi
      · simpa only [Set.mem_preimage, E.abT.tA (hD hy)] using hy
    · rintro ⟨hzO, hzD⟩
      exact ⟨E.abT.inverse z, hzD, E.abT.z7 (pGp hzO)⟩
  have hopen : IsOpen (E.abT.map '' connectedComponent (E.aaA.inverse x)) := by
    rw [hset]
    exact (E.abT.yF.continuousOn.mono pGp).isOpen_inter_preimage
      hO isOpen_connectedComponent
  have lWJ : Qh (connectedComponent (E.aaA.inverse x)) := by
    rw [← E.pGo hC]
    exact hC.image (continuousOn_univ.1 E.aaA.yF.continuousOn)
  have hcompact := lWJ.image_of_continuousOn ha
  have hconnected := (isConnected_connectedComponent
    (x := E.aaA.inverse x)).image E.abT.map ha
  have hx : E.abT.map (E.aaA.inverse x) ∈
      E.abT.map '' connectedComponent (E.aaA.inverse x) :=
    ⟨E.aaA.inverse x, mem_connectedComponent, rfl⟩
  exact Set.Subset.antisymm (hconnected.subset_connectedComponent hx)
    ((show IsClopen _ from ⟨hcompact.isClosed, hopen⟩).connectedComponent_subset hx)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Poincare.Gluing
open scoped Manifold ContDiff Topology
namespace PoincareMT.je
open adN
theorem xsa
    {ι : Type*} {n : ℕ}
    (U : ι → Set (Qa ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
    (O : avO (fun i => Piece U i)) (hs : buN U hU O)
    (i j : ι) (gi : a7w U hU i) (gj : a7w U hU j)
    (A B : Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hgi : letI := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      letI := (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
      ∀ (x : Piece U i) v w, gi.inner x v w = A x v w)
    (hgj : letI := (hU j).isOpenEmbedding_subtypeVal.singletonChartedSpace
      letI := (hU j).isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
      ∀ (x : Piece U j) v w, gj.inner x v w = B x v w)
    (hcoeff : let f := azr U hU (O.transition i j)
      ∀ x ∈ Subtype.val '' (O.transition i j).source, ∀ v w,
        B (f x) (fderiv ℝ f x v) (fderiv ℝ f x w) = A x v w) :
    letI : ∀ l, Qe (Qa ℝ (Fin n)) (Piece U l) :=
      fun l => (hU l).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI : ∀ l, Qf (𝓡 n) ∞ (Piece U l) :=
      fun l => (hU l).isOpenEmbedding_subtypeVal.isManifold_singleton
    ∀ x ∈ (O.transition i j).source, ∀ v w,
      gi.inner x v w = gj.inner (O.transition i j x)
        (mfderiv (𝓡 n) (𝓡 n) (O.transition i j) x v)
        (mfderiv (𝓡 n) (𝓡 n) (O.transition i j) x w) := by
  let : ∀ l, Qe (Qa ℝ (Fin n)) (Piece U l) :=
    fun l => (hU l).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ∀ l, Qf (𝓡 n) ∞ (Piece U l) :=
    fun l => (hU l).isOpenEmbedding_subtypeVal.isManifold_singleton
  intro x hx v w
  have hm := hcoeff x (mem_image_of_mem Subtype.val hx) v w
  have ht := (hs i j).contMDiffAt ((O.transition i j).open_source.mem_nhds hx)
  have hd := pGm U hU x (ht.mdifferentiableAt (by simp))
  simp only [hgi, hgj, hd]
  rw [dBD] at hm
  convert hm.symm using 1
  rfl
end PoincareMT.je
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u v
namespace PoincareMT
def fNk {X : Type u} {Y : Type v}
    [Qc X] [Qc Y]
    {x : X} {y : Y} {n : ℕ} (f : ContinuousMap X Y) (h : f x = y)
    (gamma : GenLoop (Fin n) X x) : GenLoop (Fin n) Y y :=
  ⟨f.comp gamma.1, fun z hz => by
    change f (gamma z) = y
    have hg : gamma z = x := gamma.2 z hz
    simpa [hg] using h⟩
def aBg {X : Type u} {Y : Type v}
    [Qc X] [Qc Y]
    {x : X} {y : Y} {n : ℕ} (f : ContinuousMap X Y) (h : f x = y) :
    HomotopyGroup.Pi n X x → HomotopyGroup.Pi n Y y :=
  Quotient.map (fNk f h)
    (fun _ _ hab => hab.comp_continuousMap f)
noncomputable def dq6 (X : Type u) [Qc X] :
    ModuleCat.{u} ℤ :=
  (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 3).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))
noncomputable def dri {X Y : Type u}
    [Qc X] [Qc Y] (f : ContinuousMap X Y) :
    dq6 X →ₗ[ℤ] dq6 Y :=
  (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 3).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom f)).hom
structure aAY (A : l5.{u}) where
  carrier : l5.{u}
  basepoint : carrier.carrier
  inclusion : carrier.carrier → A.carrier
  inverse : A.carrier → carrier.carrier
  bSV : Topology.IsOpenEmbedding inclusion
  aBh : Qx (𝓡 3) (𝓡 3) ∞ inclusion
  yF : Qd (𝓡 3) (𝓡 3) ∞ inverse (Set.range inclusion)
  tA : Function.LeftInverse inverse inclusion
  cRh : Set.range inclusion = connectedComponent (inclusion basepoint)
  compact : Qh (Set.univ : Set carrier.carrier)
  connected : IsConnected (Set.univ : Set carrier.carrier)
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem ba0 (G : uO.{u}) (b : G.alS) :
    (G.box b).interval ⊆ G.interval := by
  obtain ⟨U, _, hU⟩ := (G.box b).bi9
  rw [hU]
  exact Set.inter_subset_left
structure aG8
    (G : uO.{u}) (F : kW.{u}) where
  afN : G.interval ⊆ F.vO
  forward : ∀ t : ℝ, t ∈ G.interval → (G.slice t).carrier → (F.slice t).carrier
  inverse : ∀ t : ℝ, t ∈ G.interval → (F.slice t).carrier → (G.slice t).carrier
  az5 : ∀ t ht, Topology.IsOpenEmbedding (forward t ht)
  aa6 : ∀ t ht, Qx (𝓡 3) (𝓡 3) ∞ (forward t ht)
  yF : ∀ t ht,
    Qd (𝓡 3) (𝓡 3) ∞ (inverse t ht) (Set.range (forward t ht))
  tA : ∀ t ht, Function.LeftInverse (inverse t ht) (forward t ht)
  z7 : ∀ t ht,
    Set.LeftInvOn (forward t ht) (inverse t ht) (Set.range (forward t ht))
  amg : ∀ t ht x v w,
    (F.metric t).inner (forward t ht x)
      (mfderiv (𝓡 3) (𝓡 3) (forward t ht) x v)
      (mfderiv (𝓡 3) (𝓡 3) (forward t ht) x w) =
        (G.metric t).inner x v w
  aNd : ∀ q a b hab hJ habs,
    ∀ s t : ℝ, ∀ hs : s ∈ Set.Icc a b, ∀ ht : t ∈ Set.Icc a b,
    ∀ hs' : s ∈ (G.box q).interval, ∀ ht' : t ∈ (G.box q).interval,
    ∀ x : (G.box q).carrier.carrier,
      (F.am3 a b hab hJ habs).transport ⟨s, hs⟩ ⟨t, ht⟩
        (forward s (ba0 G q hs') ((G.box q).forward s hs' x)) =
      forward t (ba0 G q ht') ((G.box q).forward t ht' x)
  bcA : ∀ q t (ht : t ∈ (G.box q).interval),
    ∀ (hT : t ∈ F.lG) [Nonempty (F.slice t).carrier],
      (∃ s ∈ (G.box q).interval, s < t) → ∀ x : (G.box q).carrier.carrier,
        forward t (ba0 G q ht) ((G.box q).forward t ht x) ∈
          interior (F.event t hT).at5
  aVR : ∀ q t (_ht : t ∈ (G.box q).interval),
    ∀ (hT : t ∈ F.lG) [Nonempty (F.slice t).carrier],
    ∀ s (hs : s ∈ (G.box q).interval),
    ∀ hs' : s ∈ Set.Ico (F.event t hT).kQ t,
    ∀ x : (G.box q).carrier.carrier,
      ((F.event t hT).abr ⟨s, hs'⟩).symm
        (forward s (ba0 G q hs) ((G.box q).forward s hs x)) ∈
          interior (F.event t hT).acu
  aY5 : ∀ q t (ht : t ∈ (G.box q).interval),
    ∀ (hT : t ∈ F.lG) [Nonempty (F.slice t).carrier],
    ∀ s (hs : s ∈ (G.box q).interval),
    ∀ hs' : s ∈ Set.Ico (F.event t hT).kQ t,
    ∀ x : (G.box q).carrier.carrier,
      (F.event t hT).abT.map
        (((F.event t hT).abr ⟨s, hs'⟩).symm
          (forward s (ba0 G q hs) ((G.box q).forward s hs x))) =
        forward t (ba0 G q ht) ((G.box q).forward t ht x)
structure aRq (F : kW.{u}) (T : ℝ) where
  start : ℝ
  ea6 : start ∈ F.vO
  start_lt : start < T
  lKu : start = 0 ∨ start ∈ F.lG
  afN : Set.Ico start T ⊆ F.vO
  dD8 : Disjoint F.lG (Set.Ioo start T)
  flow : bY 3 (F.slice start).carrier (Set.Ico start T)
  identify : ∀ t : Set.Ico start T,
    Qv (𝓡 3) (𝓡 3) (F.slice start).carrier (F.slice t.1).carrier ∞
  bqI : ∀ x, identify ⟨start, ⟨le_rfl, start_lt⟩⟩ x = x
  amg : ∀ t x v w,
    (F.metric t.1).inner (identify t x)
      (mfderiv (𝓡 3) (𝓡 3) (identify t) x v)
      (mfderiv (𝓡 3) (𝓡 3) (identify t) x w) =
        (flow.metric t.1).inner x v w
  ea3 : ∀ a b hab hJ habs,
    ∀ s t : ℝ, ∀ hs : s ∈ Set.Icc a b, ∀ ht : t ∈ Set.Icc a b,
    ∀ hs' : s ∈ Set.Ico start T, ∀ ht' : t ∈ Set.Ico start T, ∀ x,
      (F.am3 a b hab hJ habs).transport ⟨s, hs⟩ ⟨t, ht⟩
        (identify ⟨s, hs'⟩ x) = identify ⟨t, ht'⟩ x
  ip2 : ∀ L : ℝ, ∀ s : ℝ, s < T →
    ∃ t ∈ Set.Ioo (max start s) T, ∃ x : (F.slice start).carrier,
      L < (flow.connection t).iQ x
inductive l6N (X : Type u) (core : Set X) : Prop where
  | nonempty : core.Nonempty → l6N X core
  | empty : core = ∅ → l6N X core
structure aGo (F : kW.{u}) (T : ℝ) where
  a6V : 0 < T
  azJ : F.vO = Set.Ico 0 T
  akS : aRq F T
  admissible : ayj F
  amQ : ai7 F
  canonical : evO F
  asd : evP F
  rho : ℝ
  fou : rho = F.parameters.delta T * F.parameters.r T
  rho_pos : 0 < rho
  iAa : rho < F.parameters.r T
  r₀ : ℝ
  cnQ : 0 < r₀
  fZB : rho < r₀
  bjz : Set (F.slice akS.start).carrier
  pUZ : l6N (F.slice akS.start).carrier bjz
  gJG : F.parameters.delta T ≤ F.aj5.a2X
  pU2 : F.parameters.h T ≤ F.aj5.R₀ ^ (-1 / 2 : ℝ)
  l6O : F.parameters.h T ≤ rho * F.parameters.delta T
  pU3 : F.parameters.h T ≤ rho / (2 * F.parameters.C)
structure aGO
    {M : Type u} [Qc M]
    [Qe (Qa ℝ (Fin 3)) M]
    [Qf (𝓡 3) ∞ M] [Qi M] [Qr M]
    [T2Space M] [T3Space M] [SecondCountableTopology M]
    {G : uO.{u}} {T : ℝ}
    (H : zX G T M)
    (L : bjx H)
    (N : btY H)
    {F : kW.{u}} (I : aGo F T) where
  cKf : aKf.{u}
  eV3 : anJ * H.epsilon ≤ cKf.l8
  l6P : 1 ≤ H.constant
  history : aG8 G F
  cvk : I.akS.start < H.reference.kQ
  aL3 : ∀ t : Set.Ico H.reference.kQ T,
    Qv (𝓡 3) (𝓡 3) (F.slice t.1).carrier M ∞
  pU4 : ∀ t : Set.Ico H.reference.kQ T, ∀ x : M,
    history.forward t.1 (H.reference.bwm t.2)
      (H.reference.forward t.1 t.2 x) = (aL3 t).symm x
  pU5 : ∀ t x v w,
    let s : Set.Ico I.akS.start T :=
      ⟨t.1, cvk.le.trans t.2.1, t.2.2⟩
    (H.reference.flow.metric t.1).inner
        (aL3 t (I.akS.identify s x))
      (mfderiv (𝓡 3) (𝓡 3) (aL3 t)
        (I.akS.identify s x)
        (mfderiv (𝓡 3) (𝓡 3) (I.akS.identify s) x v))
      (mfderiv (𝓡 3) (𝓡 3) (aL3 t)
        (I.akS.identify s x)
        (mfderiv (𝓡 3) (𝓡 3) (I.akS.identify s) x w)) =
        (I.akS.flow.metric t.1).inner x v w
  pU6 : ∀ t x,
    let s : Set.Ico I.akS.start T :=
      ⟨t.1, cvk.le.trans t.2.1, t.2.2⟩
    (H.reference.flow.connection t.1).aF
        (aL3 t (I.akS.identify s x)) =
      (I.akS.flow.connection t.1).aF x
  pU7 : ∀ a b hab hJ habs,
    ∀ s t : ℝ, ∀ hs : s ∈ Set.Icc a b, ∀ ht : t ∈ Set.Icc a b,
    ∀ hs' : s ∈ Set.Ico H.reference.kQ T,
    ∀ ht' : t ∈ Set.Ico H.reference.kQ T,
    ∀ x : (F.slice s).carrier,
      aL3 ⟨t, ht'⟩
          ((F.am3 a b hab hJ habs).transport
            ⟨s, hs⟩ ⟨t, ht⟩ x) = aL3 ⟨s, hs'⟩ x
  x9Q : N.limit.extension = L.extension
  fZB : I.rho < H.r₀
  bhE : (F.slice I.akS.start).carrier → M
  l6Q : ∀ x,
    bhE x = aL3
      ⟨H.reference.kQ, ⟨le_rfl, H.reference.ag9⟩⟩
      (I.akS.identify
        ⟨H.reference.kQ, cvk.le, H.reference.ag9⟩ x)
  fUx : bhE '' I.bjz =
    {y | y ∈ H.reference.anV ∧
      ∃ z : (N.limit.extension.extended.slice T).carrier,
        N.limit.bek z = y ∧
          N.limit.arD z ≤ I.rho⁻¹ ^ 2}
  pU8 : I.bjz.Nonempty ↔
    (∃ y ∈ H.reference.anV,
      ∃ z : (N.limit.extension.extended.slice T).carrier,
        N.limit.bek z = y ∧
          N.limit.arD z ≤ I.rho⁻¹ ^ 2)
  x9R : H.epsilon = F.parameters.epsilon
  pU9 : H.constant = F.parameters.C
  l6J : H.r₀ = I.r₀
  pVa :
    ∀ J : aPV F.aj5 (N.limit.extension.extended.metric T),
      Nonempty (aCQ F.n5 J)
  pVb :
    ∀ (horn : apt N.limit.extension (anJ * H.epsilon)),
    cJ9 horn (I.rho / (2 * H.constant)) →
      Nonempty (fnN N.limit.extension
        (anJ * H.epsilon) H.constant I.rho (F.parameters.delta T)
        horn (F.parameters.h T))
structure iz8
    {F : kW.{u}} {T : ℝ}
    (I : aGo F T)
    (E : aC8 F)
    (hT : T ∈ E.extended.lG)
    (hpost : Nonempty (E.extended.slice T).carrier) where
  dd0 : ℝ
  fZC : dd0 ∈ Set.Ico I.akS.start T
  eV5 : ℝ
  l6R : 0 < eV5
  l6S : eV5 = F.parameters.h T
  l6T : T - eV5 ^ 2 < dd0
  event : amG E.extended.n5 E.extended.aj5
    E.extended.parameters E.extended.slice E.extended.metric T
  fgd : event = E.extended.event T hT
  a6U : chc event
  ae7y_mem : event.kQ ∈ F.vO
  ae7y_slab_mem : event.kQ ∈ Set.Ico I.akS.start T
  ae7y_eq_reference :
    event.kQ = dd0
  aL3 : Qv (𝓡 3) (𝓡 3)
    (F.slice I.akS.start).carrier
    (E.extended.slice dd0).carrier ∞
  l6U : ∀ x,
      aL3 x =
      E.identify dd0
        (I.akS.afN fZC)
        (I.akS.identify ⟨dd0, fZC⟩ x)
  at5 : Set (E.extended.slice T).carrier
  x9S : at5 = event.at5
  aA1 : I.bjz.Nonempty
  bXZ : Qv (𝓡 3) (𝓡 3)
    (F.slice I.akS.start).carrier
    (E.extended.slice event.kQ).carrier ∞
  l6V : ∀ x, bXZ x =
    E.identify event.kQ ae7y_mem
      (I.akS.identify ⟨event.kQ, ae7y_slab_mem⟩ x)
  l6W : ∀ x,
    aL3 x =
      cast (by rw [ae7y_eq_reference]) (bXZ x)
  l6X : ∀ (t : Set.Ico event.kQ T)
    (htF : t.1 ∈ F.vO) (htS : t.1 ∈ Set.Ico I.akS.start T) x,
    event.abr t (bXZ x) =
      E.identify t.1 htF
        (I.akS.identify ⟨t.1, htS⟩ x)
  aBF_source : Set (F.slice I.akS.start).carrier
  aBF_transport : event.aBF = bXZ '' aBF_source
  x9U : I.bjz ⊆ aBF_source
  x9V : ∀ x ∈ I.bjz,
    event.aZZ.aF
      (event.aaA.map (bXZ x)) ≤ I.rho⁻¹ ^ 2
  l6Z : ∀ (t : Set.Ico event.kQ T) x v w,
    (event.aiO.metric t).inner
        (bXZ x)
        (mfderiv (𝓡 3) (𝓡 3) bXZ x v)
        (mfderiv (𝓡 3) (𝓡 3) bXZ x w) =
      (I.akS.flow.metric t).inner
        x v w
  l60 : ∀ (t : Set.Ico event.aRp T) x,
      bXZ x ∉ interior event.acu →
      (∃ N : d9 (event.aiO.metric t),
        N.center = bXZ x ∧ N.epsilon = E.extended.parameters.epsilon) ∨
      (∃ N : nJ (event.aiO.metric t),
        bXZ x ∈ N.core ∧ N.epsilon = E.extended.parameters.epsilon ∧
          N.aan ≤ E.extended.parameters.C) ∨
      (∃ U : Set (E.extended.slice event.kQ).carrier,
        bXZ x ∈ U ∧ U = connectedComponent (bXZ x) ∧
        ∀ y ∈ U, ∀ v w : Qb (𝓡 3) y,
          aO.afl (event.aiO.metric t) y v w →
            0 < (event.aiO.connection t).oH y v w)
structure iAe
    {F : kW.{u}} {T : ℝ}
    (I : aGo F T)
    (E : aC8 F)
    (hT : T ∈ E.extended.lG)
    (hempty : IsEmpty (E.extended.slice T).carrier) where
  dd0 : ℝ
  fZC : dd0 ∈ Set.Ico I.akS.start T
  eV5 : ℝ
  l6R : 0 < eV5
  l6S : eV5 = F.parameters.h T
  l6T : T - eV5 ^ 2 < dd0
  event : aTG E.extended.parameters E.extended.slice
    E.extended.metric T
  fgd : event = E.extended.aPe T hT
  a6U : cSL event
  ae7y_mem : event.kQ ∈ F.vO
  ae7y_slab_mem : event.kQ ∈ Set.Ico I.akS.start T
  ae7y_eq_reference :
    event.kQ = dd0
  aL3 : Qv (𝓡 3) (𝓡 3)
    (F.slice I.akS.start).carrier
    (E.extended.slice dd0).carrier ∞
  l6U : ∀ x,
      aL3 x =
      E.identify dd0
        (I.akS.afN fZC)
        (I.akS.identify ⟨dd0, fZC⟩ x)
  x9W : I.bjz = ∅
  bXZ : Qv (𝓡 3) (𝓡 3)
    (F.slice I.akS.start).carrier
    (E.extended.slice event.kQ).carrier ∞
  l6V : ∀ x, bXZ x =
    E.identify event.kQ ae7y_mem
      (I.akS.identify ⟨event.kQ, ae7y_slab_mem⟩ x)
  l6W : ∀ x,
    aL3 x =
      cast (by rw [ae7y_eq_reference]) (bXZ x)
  l6X : ∀ (t : Set.Ico event.kQ T)
    (htF : t.1 ∈ F.vO) (htS : t.1 ∈ Set.Ico I.akS.start T) x,
    event.abr t (bXZ x) =
      E.identify t.1 htF
        (I.akS.identify ⟨t.1, htS⟩ x)
  l6Z : ∀ (t : Set.Ico event.kQ T) x v w,
    (event.aiO.metric t).inner
        (bXZ x)
        (mfderiv (𝓡 3) (𝓡 3) bXZ x v)
        (mfderiv (𝓡 3) (𝓡 3) bXZ x w) =
      (I.akS.flow.metric t).inner
        x v w
  l60 : ∀ (t : Set.Ico event.aRp T) x,
    (∃ N : d9 (event.aiO.metric t),
      N.center = bXZ x ∧ N.epsilon = E.extended.parameters.epsilon) ∨
    (∃ N : nJ (event.aiO.metric t),
      bXZ x ∈ N.core ∧ N.epsilon = E.extended.parameters.epsilon ∧
        N.aan ≤ E.extended.parameters.C) ∨
    (∃ U : Set (E.extended.slice event.kQ).carrier,
      bXZ x ∈ U ∧ U = connectedComponent (bXZ x) ∧
      ∀ y ∈ U, ∀ v w : Qb (𝓡 3) y,
        aO.afl (event.aiO.metric t) y v w →
          0 < (event.aiO.connection t).oH y v w)
  dVf : ∀ s, T < s → s ∈ E.extended.vO →
    s ∉ E.extended.lG
inductive iz9
    {F : kW.{u}} {T : ℝ}
    (I : aGo F T)
    (E : aC8 F)
    (hT : T ∈ E.extended.lG) where
  | nonempty (hpost : Nonempty (E.extended.slice T).carrier)
      (operation : iz8 I E hT hpost)
  | vanishing (hempty : IsEmpty (E.extended.slice T).carrier)
      (operation : iAe I E hT hempty)
structure fk1
    {F : kW.{u}} {T : ℝ}
    (I : aGo F T) where
  extension : aC8 F
  jXf : fUc extension
  b6G : ℝ≥0∞
  jNo : ENNReal.ofReal T < b6G
  azJ : extension.extended.vO =
    {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < b6G}
  eV4 : T ∈ extension.extended.lG
  gJE : iz9 I extension eV4
  pVc : I.bjz.Nonempty ↔
    Nonempty (extension.extended.slice T).carrier
  pVd : I.bjz = ∅ ↔
    IsEmpty (extension.extended.slice T).carrier
  pVe : I.bjz = ∅ → b6G = ⊤
  fot : ∃ d : ℝ, 0 < d ∧
    Set.Ioo T (T + d) ⊆ extension.extended.vO ∧
    Disjoint extension.extended.lG (Set.Ioo T (T + d))
  admissible : ayj extension.extended
  amQ : ai7 extension.extended
  bMs : ∀ s t : ℝ,
    s ∈ extension.extended.vO →
    t ∈ extension.extended.vO →
    s ≤ t →
    IsEmpty (extension.extended.slice s).carrier →
    IsEmpty (extension.extended.slice t).carrier
  dVf : ∀ t ∈ extension.extended.vO,
    T < t → t ∉ extension.extended.lG
  fUi : b6G ≠ ⊤ →
    ∃ next : aRq extension.extended b6G.toReal,
      next.start = T
structure cKg
    {F : kW.{u}} {T : ℝ}
    (I : aGo F T) where
  conclusion : fk1 I
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.amG
open a11
variable {g₀ : k5} {K : agd}
    {P : aEX} {past future : ℝ → bln.{u}} {T : ℝ}
noncomputable def dq7
    (E : amG g₀ K P (fun t => (past t).1) (fun t => (past t).2) T)
    (axr : ∀ t ∈ Set.Icc 0 T, past t = future t) :
    amG g₀ K P (fun t => (future t).1) (fun t => (future t).2) T := by
  have hm := axr E.kQ ⟨E.ayz, E.ag9.le⟩
  have hT := axr T ⟨E.ayz.trans E.ag9.le, le_rfl⟩
  refine {
    kQ := E.kQ
    ayz := E.ayz
    ag9 := E.ag9
    pnk_close := E.pnk_close
    aiO := flow hm E.aiO
    abr := fun t => diffeomorph hm
      (axr t.1 ⟨E.ayz.trans t.2.1, t.2.2.le⟩) (E.abr t)
    clU := by
      intro x
      obtain ⟨y, rfl⟩ := (identify (past E.kQ) (future E.kQ) hm).surjective x
      exact (cJw hm hm
        (E.abr ⟨E.kQ, ⟨le_rfl, E.ag9⟩⟩) y).trans
          (congrArg (identify (past E.kQ) (future E.kQ) hm) (E.clU y))
    bhk := fun t => eTl
      hm (axr t.1 ⟨E.ayz.trans t.2.1, t.2.2.le⟩)
      E.aiO t.1 (E.abr t) (E.bhk t)
    aBF := relabel (C := fun p => Set p.1.carrier) hm E.aBF
    aBF_eq := ?_
    aBF_open := ?_
    terminal := E.terminal
    aaA := dD3 hm E.terminal E.aBF Set.univ E.aaA
    ani := E.ani
    aZZ := E.aZZ
    cm7 := ?_
    acu := relabel (C := fun p => Set p.1.carrier) hm E.acu
    bq8 := ?_
    bjp := ?_
    eTa := ?_
    at5 := relabel (C := fun p => Set p.1.carrier) hT E.at5
    eaR := ?_
    abT := region hm hT E.acu E.at5 E.abT
    bTJ := ?_
    w6 := E.w6
    caps := relabel
      (C := fun p => Fin E.w6 → cm6 g₀ p.1 p.2 (P.h T)) hT E.caps
    dTJ := ?_
    b13 := ?_
    bTK := ?_
    vP := E.vP
    dD0 := E.dD0
    eTb := E.eTb
    bTL := E.bTL
    chg := E.chg
    bm0 := ?_
    cJp := ?_
    cSM := ?_
    dD1 := ?_
    ah7 := E.ah7
    atJ := relabel
      (C := fun p => ∀ i, (E.ah7 i).output.carrier → p.1.carrier) hT E.atJ
    bJh := ?_
    cJq := ?_
    chj := ?_
    cSN := ?_
    b6F := ?_
    cJr := ?_
    aRp := E.aRp
    bF7 := E.bF7
    cm8 := ?_
    b14 := ?_ }
  all_goals
    try dsimp only [flow, diffeomorph, relabel, dD3, region] at *
    generalize hval : future E.kQ = m at *
    clear hval
    subst m
    generalize hval : future T = b at *
    clear hval
    subst b
  · exact E.aBF_eq
  · exact E.aBF_open
  · exact E.cm7
  · exact E.bq8
  · exact E.bjp
  · exact E.eTa
  · exact E.eaR
  · exact E.bTJ
  · exact E.dTJ
  · exact E.b13
  · exact E.bTK
  · exact E.bm0
  · exact E.cJp
  · exact E.cSM
  · exact E.dD1
  · exact E.bJh
  · exact E.cJq
  · exact E.chj
  · exact E.cSN
  · exact E.b6F
  · exact E.cJr
  · exact E.cm8
  · exact E.b14
variable (E : amG g₀ K P (fun t => (past t).1) (fun t => (past t).2) T)
    (axr : ∀ t ∈ Set.Icc 0 T, past t = future t)
@[simp] theorem afk2 : (E.dq7 axr).kQ = E.kQ := rfl
@[simp] theorem afk3 : (E.dq7 axr).terminal = E.terminal := rfl
@[simp] theorem afk4 : (E.dq7 axr).ani = E.ani := rfl
@[simp] theorem afk5 :
    (E.dq7 axr).aZZ = E.aZZ := rfl
@[simp] theorem afk6 : (E.dq7 axr).w6 = E.w6 := rfl
@[simp] theorem afk7 : (E.dq7 axr).vP = E.vP := rfl
@[simp] theorem afk8 : (E.dq7 axr).ah7 = E.ah7 := rfl
theorem yag (t : Set.Ico E.kQ T)
    (x : (past E.kQ).1.carrier) :
    (E.dq7 axr).abr t
      (identify (past E.kQ) (future E.kQ)
        (axr E.kQ ⟨E.ayz, E.ag9.le⟩) x) =
      identify (past t.1) (future t.1)
        (axr t.1 ⟨E.ayz.trans t.2.1, t.2.2.le⟩) (E.abr t x) :=
  cJw (axr E.kQ ⟨E.ayz, E.ag9.le⟩)
    (axr t.1 ⟨E.ayz.trans t.2.1, t.2.2.le⟩) (E.abr t) x
theorem pVq :
    identify (past E.kQ) (future E.kQ) (axr E.kQ ⟨E.ayz, E.ag9.le⟩) ''
      E.acu = (E.dq7 axr).acu :=
  gEi (axr E.kQ ⟨E.ayz, E.ag9.le⟩) E.acu
theorem yah :
    identify (past T) (future T) (axr T ⟨E.ayz.trans E.ag9.le, le_rfl⟩) ''
      E.at5 = (E.dq7 axr).at5 :=
  gEi (axr T ⟨E.ayz.trans E.ag9.le, le_rfl⟩) E.at5
theorem yai (x : (past E.kQ).1.carrier) :
    (E.dq7 axr).aaA.map
      (identify (past E.kQ) (future E.kQ)
        (axr E.kQ ⟨E.ayz, E.ag9.le⟩) x) =
        E.aaA.map x :=
  jNb (axr E.kQ ⟨E.ayz, E.ag9.le⟩)
    E.terminal E.aBF Set.univ E.aaA x
theorem yaj (x : (past E.kQ).1.carrier) :
    (E.dq7 axr).abT.map
      (identify (past E.kQ) (future E.kQ)
        (axr E.kQ ⟨E.ayz, E.ag9.le⟩) x) =
      identify (past T) (future T)
        (axr T ⟨E.ayz.trans E.ag9.le, le_rfl⟩)
        (E.abT.map x) :=
  jNc (axr E.kQ ⟨E.ayz, E.ag9.le⟩)
    (axr T ⟨E.ayz.trans E.ag9.le, le_rfl⟩)
    E.acu E.at5 E.abT x
theorem yak : eTn E (E.dq7 axr) := by
  refine {
    jNd := rfl
    jNe := HEq.rfl
    jNf := HEq.rfl
    jNg := rfl
    jNh := HEq.rfl
    jNi := ?_ }
  apply heq_of_eq
  rw [← E.pVq axr, Set.image_image]
  apply Set.image_congr
  intro x _
  exact E.yai axr x
end PoincareMT.amG
end
section
universe u
namespace PoincareMT
private theorem x91
    {S0 S1 : l5.{u}}
    {g0 : RiemannianMetric 3 S0.carrier}
    {g1 : RiemannianMetric 3 S1.carrier}
    {D0 : aO g0} {D1 : aO g1}
    {n0 n1 : Nat}
    {N0 : Fin n0 -> d9 g0}
    {N1 : Fin n1 -> d9 g1}
    {R0 : Set S0.carrier} {R1 : Set S1.carrier}
    (rho : Real)
    (hS : S1 = S0) (hg : HEq g1 g0) (hD : HEq D1 D0)
    (hn : n1 = n0) (hN : HEq N1 N0) (hR : HEq R1 R0)
    (h : exists cuts : forall i, bk1 (N0 i),
      R0 = boZ D0 rho \
        (Set.iUnion fun i => (cuts i).tail)) :
    exists cuts : forall i, bk1 (N1 i),
      R1 = boZ D1 rho \
        (Set.iUnion fun i => (cuts i).tail) := by
  cases hS
  have hg' : g1 = g0 := eq_of_heq hg
  subst g1
  have hD' : D1 = D0 := eq_of_heq hD
  subst D1
  cases hn
  have hN' : N1 = N0 := eq_of_heq hN
  subst N1
  have hR' : R1 = R0 := eq_of_heq hR
  subst R1
  exact h
theorem eTn.fkY
    {g0 g1 : k5} {K0 K1 : agd}
    {P0 P1 : aEX}
    {pVj pVk : Real -> l5.{u}}
    {x92 : forall t, RiemannianMetric 3 (pVj t).carrier}
    {x93 : forall t, RiemannianMetric 3 (pVk t).carrier} {T : Real}
    {A : amG g0 K0 P0 pVj x92 T}
    {B : amG g1 K1 P1 pVk x93 T}
    (H : eTn A B) (hP : P1 = P0)
    (hA : Nonempty (chc A)) :
    Nonempty (chc B) := by
  obtain ⟨policy⟩ := hA
  obtain ⟨cuts, ahw⟩ := x91
    (P0.delta T * P0.r T)
    H.jNd H.jNe H.jNf
    H.jNg H.jNh H.jNi
    ⟨policy.cuts, policy.c2l⟩
  refine ⟨{ cuts := cuts, c2l := ?_ }⟩
  simpa only [hP] using ahw
private theorem x94
    (C₀ C₁ : l5.{u}) (a₀ a₁ T q : ℝ)
    (X₀ : bY 3 C₀.carrier (Set.Ico a₀ T))
    (X₁ : bY 3 C₁.carrier (Set.Ico a₁ T))
    (hC : C₁ = C₀) (ha : a₁ = a₀) (hX : HEq X₁ X₀)
    (h : ∀ x : C₀.carrier, ∃ L : ℝ, q < L ∧
      ∃ s ∈ Set.Ico a₀ T, ∀ t ∈ Set.Ico s T,
        L < (X₀.connection t).aF x) :
    ∀ x : C₁.carrier, ∃ L : ℝ, q < L ∧
      ∃ s ∈ Set.Ico a₁ T, ∀ t ∈ Set.Ico s T,
        L < (X₁.connection t).aF x := by
  subst C₁ a₁
  have an1 : X₁ = X₀ := eq_of_heq hX
  subst X₁
  exact h
theorem gEj.fkY
    {P₀ P₁ : aEX} {byG bhD : ℝ → l5.{u}}
    {cBL : ∀ t, RiemannianMetric 3 (byG t).carrier}
    {chm : ∀ t, RiemannianMetric 3 (bhD t).carrier} {T : ℝ}
    {A : aTG P₀ byG cBL T}
    {B : aTG P₁ bhD chm T}
    (H : gEj A B) (hP : P₁ = P₀)
    (policy : cSL A) :
    cSL B := by
  have h := x94 (byG A.kQ) (bhD B.kQ)
    A.kQ B.kQ T ((P₀.delta T * P₀.r T)⁻¹ ^ 2)
    A.aiO B.aiO H.lJX H.gEk H.lJY policy
  simpa only [cSL, hP] using h
theorem fUc.fkY
    {F : kW.{u}} {E : aC8 F}
    (H : fUc E) {J : Set Real}
    (hJ : J ⊆ F.vO) (policy : aIo F J) :
    aIo E.extended J := by
  classical
  constructor
  · intro T hTJ hT' hpost
    have hTF := hJ hTJ
    have hT := (E.bXF T hTF).mp hT'
    let : Nonempty (F.slice T).carrier :=
      ⟨(E.identify T hTF).symm (Classical.choice hpost)⟩
    exact (H.nonempty T hT hT').fkY E.a1T
      (policy.nonempty T hTJ hT)
  · intro T hTJ hT' hempty
    have hTF := hJ hTJ
    have hT := (E.bXF T hTF).mp hT'
    let : IsEmpty (F.slice T).carrier :=
      ⟨fun x => isEmptyElim (E.identify T hTF x)⟩
    exact (H.vanishing T hT hT').fkY E.a1T
      (policy.vanishing T hTJ hT)
end PoincareMT
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.alE.ajG
open a11
def pVQ {C : l5.{u}} {J : Set ℝ}
    (R : bY 3 C.carrier J) {a b : ℝ} (hab : a < b)
    (hJ : Set.Icc a b ⊆ J) :
    az4 (fun _ => C) R.metric a b where
  ordered := hab
  flow := Poincare.Geometry.bY.ad8.asr R hJ
    Set.ordConnected_Icc ⟨a, ⟨le_rfl, hab.le⟩, b, ⟨hab.le, le_rfl⟩, hab.ne⟩
  identify _ := Diffeomorph.refl (𝓡 3) C.carrier ∞
  bqI _ := rfl
  amg _ _ _ _ := by simp [Poincare.Geometry.bY.ad8.asr]
variable (F : kW.{u}) (T : ℝ) (C : l5.{u})
  {B : ℝ≥0∞} (R : bY 3 C.carrier {t : ℝ | T ≤ t ∧ ENNReal.ofReal t < B})
def family (t : ℝ) : bln.{u} :=
  if t < T then ⟨F.slice t, F.metric t⟩ else ⟨C, R.metric t⟩
theorem bA9 {t : ℝ} (ht : t < T) :
    family F T C R t = ⟨F.slice t, F.metric t⟩ := if_pos ht
theorem cnY {t : ℝ} (ht : T ≤ t) :
    family F T C R t = ⟨C, R.metric t⟩ := if_neg (not_lt.mpr ht)
def slice (t : ℝ) : l5.{u} := (family F T C R t).1
def metric (t : ℝ) : RiemannianMetric 3 (slice F T C R t).carrier :=
  (family F T C R t).2
def bel (t : ℝ) (ht : t < T) :
    Qv (𝓡 3) (𝓡 3) (F.slice t).carrier (slice F T C R t).carrier ∞ :=
  identify _ _ (bA9 F T C R ht).symm
def dFD (t : ℝ) (ht : T ≤ t) :
    Qv (𝓡 3) (𝓡 3) C.carrier (slice F T C R t).carrier ∞ :=
  identify _ _ (cnY F T C R ht).symm
def bUf : Set ℝ := insert T F.lG
theorem foy {a b : ℝ}
    (hfree : Disjoint (bUf F T) (Set.Ioc a b)) : b < T ∨ T ≤ a := by
  by_cases hb : b < T
  · exact Or.inl hb
  · right
    by_contra ha
    exact Set.disjoint_left.mp hfree (Set.mem_insert T F.lG)
      ⟨lt_of_not_ge ha, le_of_not_gt hb⟩
def bAT (hF : F.vO = Set.Ico 0 T)
    {a b : ℝ} (hab : a < b)
    (hJ : Set.Icc a b ⊆ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < B})
    (hfree : Disjoint (bUf F T) (Set.Ioc a b)) :
    az4 (slice F T C R) (metric F T C R) a b := by
  classical
  by_cases hb : b < T
  · have hold : Set.Icc a b ⊆ F.vO := by
      intro t ht
      rw [hF]
      exact ⟨(hJ ht).1, ht.2.trans_lt hb⟩
    have c3h : Disjoint F.lG (Set.Ioc a b) :=
      hfree.mono_left (Set.subset_insert T F.lG)
    let A := F.am3 a b hab hold c3h
    exact A.jXr (future := family F T C R)
      (fun t ht => (bA9 F T C R (ht.2.trans_lt hb)).symm)
  · have ha := (foy F T hfree).resolve_left hb
    have hpost : Set.Icc a b ⊆ {t : ℝ | T ≤ t ∧ ENNReal.ofReal t < B} :=
      fun t ht => ⟨ha.trans ht.1, (hJ ht).2⟩
    exact (pVQ R hab hpost).jXr (future := family F T C R)
      (fun t ht => (cnY F T C R (ha.trans ht.1)).symm)
theorem fZN (hF : F.vO = Set.Ico 0 T)
    {a b : ℝ} (hab : a < b)
    (hJ : Set.Icc a b ⊆ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < B})
    (hfree : Disjoint (bUf F T) (Set.Ioc a b)) (hb : b < T)
    (hold : Set.Icc a b ⊆ F.vO)
    (c3h : Disjoint F.lG (Set.Ioc a b))
    (s t : Set.Icc a b) (x : (F.slice s).carrier) :
    (bAT F T C R hF hab hJ hfree).transport s t
        (bel F T C R s (s.property.2.trans_lt hb) x) =
      bel F T C R t (t.property.2.trans_lt hb)
        ((F.am3 a b hab hold c3h).transport s t x) := by
  simp only [bAT, dif_pos hb]
  exact az4.pVR
    (past := fun t => ⟨F.slice t, F.metric t⟩) (future := family F T C R)
    (F.am3 a b hab hold c3h)
    (fun t ht => (bA9 F T C R (ht.2.trans_lt hb)).symm) s t x
theorem l7h (hF : F.vO = Set.Ico 0 T)
    {a b : ℝ} (hab : a < b)
    (hJ : Set.Icc a b ⊆ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < B})
    (hfree : Disjoint (bUf F T) (Set.Ioc a b)) (ha : T ≤ a)
    (s t : Set.Icc a b) (x : C.carrier) :
    (bAT F T C R hF hab hJ hfree).transport s t
        (dFD F T C R s (ha.trans s.property.1) x) =
      dFD F T C R t (ha.trans t.property.1) x := by
  have hb : ¬ b < T := not_lt.mpr (ha.trans hab.le)
  simp only [bAT, dif_neg hb]
  exact az4.pVR
    (past := fun t => ⟨C, R.metric t⟩) (future := family F T C R)
    (pVQ R hab (fun t ht => ⟨ha.trans ht.1, (hJ ht).2⟩))
    (fun t ht => (cnY F T C R (ha.trans ht.1)).symm) s t x
end PoincareMT.alE.ajG
end
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
def dnf {M : Type u} [Qc M] : Prop :=
  ¬ ∃ f : aSh × Set.Ioo (-1 : ℝ) 1 → M,
    Topology.IsOpenEmbedding f
structure byd (K : agd) where
  setup : a76 K
  epoch : ℕ → Set ℝ
  wBF : ∀ j, epoch j = auk j
  r : ℕ → ℝ
  kappa : ℕ → ℝ
  Delta : ℕ → ℝ
  r_pos : ∀ j, 0 < r j
  aqS : ∀ j, 0 < kappa j
  cna : ∀ j, 0 < Delta j
  che : Antitone r
  c2n : Antitone kappa
  dpB : Antitone Delta
  r_zero : r 0 = setup.epsilon
  bd5 : ∀ j, r j ≤ setup.epsilon
  wBz_seed : ∃ κ₀ : ℝ, 0 < κ₀ ∧ kappa 0 = κ₀
  wBH : ∃ β δ₀' K₀ D₀ : ℝ,
    0 < β ∧ β < 1 / 2 ∧ 0 < δ₀' ∧ 0 < K₀ ∧ 0 < D₀ ∧
      Delta 0 = min (β * setup.epsilon / 3)
        (min δ₀' (min K₀⁻¹ D₀⁻¹))
  lJK : ∀ j, Delta j ≤ K.a2X
  wBI : ∀ j, kappa (j + 1) ≤ kappa j
  wBJ : ∀ j, setup.selector.h
      (Delta (j + 1) * r (j + 1)) (Delta (j + 1)) ≤
    setup.selector.h (Delta j * r j) (Delta j)
structure pUN (K : agd)
    (S : byd K) (i : ℕ) where
  gJB : afC K
  bv6 : gJB.i = i
  ayk : gJB.setup = S.setup
  x85 :
    (∀ j : Fin (i + 1), gJB.r
      (Fin.cast (congrArg Nat.succ bv6).symm j) = S.r j.val) ∧
    (∀ j : Fin (i + 1), gJB.kappa
      (Fin.cast (congrArg Nat.succ bv6).symm j) = S.kappa j.val) ∧
    (∀ j : Fin (i + 1), gJB.Delta
      (Fin.cast (congrArg Nat.succ bv6).symm j) = S.Delta j.val)
structure eOz
    {M : Type u} [Qc M] [Qi M] [Qr M]
    [Qe (Qa ℝ (Fin 3)) M]
    [Qf (𝓡 3) ∞ M] [T2Space M] [T3Space M]
    [SecondCountableTopology M]
    (N : aPs (M := M)) where
  flow : kW.{u}
  schedule : byd flow.aj5
  cH1 : ℝ → ℝ
  jNk : AntitoneOn cH1 (Set.Ici 0)
  jNl : ∀ t ∈ flow.vO, 0 < cH1 t
  ipO : ∀ t ∈ flow.vO,
    flow.parameters.delta t = cH1 t
  jNm : schedule.setup.n5 = flow.n5
  ae7A_eq : flow.parameters.epsilon = schedule.setup.epsilon
  ae7B_eq : flow.parameters.C = schedule.setup.C
  azJ : flow.vO = Set.Ici 0
  cH0 : Qv (𝓡 3) (𝓡 3) M
    (flow.slice 0).carrier ∞
  aPW_pullback : ∀ x v w,
    (flow.metric 0).inner (cH0 x)
      (mfderiv (𝓡 3) (𝓡 3) cH0 x v)
      (mfderiv (𝓡 3) (𝓡 3) cH0 x w) =
        N.metric.inner x v w
  cJs : ∀ t ∈ flow.vO,
    chd (flow.slice t)
  cRf : ∀ aXg : Set ℝ, Qh aXg →
    (flow.lG ∩ aXg).Finite
  gEh : ∀ T : ℝ, T ∉ flow.lG →
    ∃ d : ℝ, 0 < d ∧
      (flow.lG ∩ Set.Ioo (T - d) (T + d)).Finite
  canonical : evO flow
  asd : evP flow
  amQ : ai7 flow
  admissible : ayj flow
  cBH : ∀ j : ℕ, ∀ t ∈ auk j,
    t ∈ flow.vO →
      flow.parameters.r t = schedule.r j ∧
      flow.parameters.kappa t = schedule.kappa j ∧
      flow.parameters.delta t ≤ schedule.Delta j ∧
      flow.parameters.h t = schedule.setup.selector.h
        (flow.parameters.delta t * flow.parameters.r t)
        (flow.parameters.delta t)
  x86 : ∀ aXg : Set ℝ, Qh aXg →
    ∃ V : ℝ≥0∞, V ≠ (⊤ : ℝ≥0∞) ∧ ∀ t ∈ flow.vO ∩ aXg,
      m7 (flow.metric t) Set.univ ≤ V
  x87 : ∀ aXg : Set ℝ, Qh aXg →
    ∃ loss : ∀ (T : ℝ) (_hT : T ∈ flow.lG)
        [Nonempty (flow.slice T).carrier], ℝ≥0∞,
      ∃ sigma : ℝ, 0 < sigma ∧
        ∀ T hT [Nonempty (flow.slice T).carrier], T ∈ aXg →
          (m7 (flow.metric T) Set.univ + loss T hT ≤
              m7 (flow.event T hT).ani Set.univ ∧
           ((loss T hT ≠ 0 ∧
            loss T hT ≤ m7 (flow.event T hT).ani Set.univ) ∨
           (loss T hT = 0 ∧ (flow.event T hT).w6 = 0)) ∧
           (0 < (flow.event T hT).w6 →
              ENNReal.ofReal sigma ≤ loss T hT))
  x88 : ∀ aXg : Set ℝ, Qh aXg →
    ∃ n : ℕ, ∀ S : Finset ℝ,
      (↑S : Set ℝ) ⊆ {T ∈ flow.lG ∩ aXg |
        ∀ (hT : T ∈ flow.lG)
          (hN : Nonempty (flow.slice T).carrier),
          letI := hN
          (flow.event T hT).w6 = 0} →
      S.card ≤ n
  x89 : ∀ aXg : Set ℝ, Qh aXg →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ,
      a ∈ flow.vO ∩ aXg → b ∈ flow.vO ∩ aXg → a ≤ b →
      m7 (flow.metric b) Set.univ ≤
        ENNReal.ofReal (Real.exp (C * (b - a))) *
          m7 (flow.metric a) Set.univ
  oL9 : ∀ s : ℝ, s ∈ flow.vO →
    IsEmpty (flow.slice s).carrier → ∀ t : ℝ, t ∈ flow.vO →
      s < t → t ∉ flow.lG
  jzF : ∀ s t : ℝ, s ∈ flow.vO → t ∈ flow.vO →
    s ≤ t → IsEmpty (flow.slice s).carrier → IsEmpty (flow.slice t).carrier
end PoincareMT
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.dpG
variable (F : kW.{u}) {a H : ℝ} (haH : a < H)
    (hI : Ico a H ⊆ F.vO)
    (hS : Disjoint F.lG (Ioo a H))
theorem dDa : RiemannianMetric.ahF
    (metric F haH hI hS) (Ico a H) := by
  unfold RiemannianMetric.ahF
  apply contMDiffOn_of_locally_contMDiffOn
  intro p hp
  let U : Set (ℝ × (F.slice a).carrier) := {q | q.1 < cutoff a H p.1}
  refine ⟨U, isOpen_Iio.preimage continuous_fst, fUe hp.1, ?_⟩
  have hf := (eTo F haH hI hS p.1).flow.smooth
  unfold RiemannianMetric.ahF at hf
  refine (hf.mono (t := (Ico a H ×ˢ univ) ∩ U) ?_).congr ?_
  · intro q hq
    exact ⟨⟨hq.1.1.1, hq.2.le⟩, mem_univ _⟩
  · intro q hq
    have hm : metric F haH hI hS q.1 = (eTo F haH hI hS p.1).flow.metric q.1 :=
      pnd F haH hI hS q.1 hq.1.1 _
        (dcJ haH p.1).1 (dcJ haH p.1).2 hq.2.le
    rw [hm]
theorem equation (t : ℝ) (ht : t ∈ Ico a H) (x : (F.slice a).carrier)
    (v w : Qb (𝓡 3) x) :
    HasDerivWithinAt (fun s => (metric F haH hI hS s).inner x v w)
      (-2 * (connection F haH hI hS t).e4 x v w) (Ico a H) t := by
  have hc : Icc a (cutoff a H t) ∈ 𝓝[Ico a H] t :=
    mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds (fUe ht)))
      (fun _ hs => ⟨hs.1.1, hs.2.le⟩)
  have he := (eTo F haH hI hS t).flow.equation t
    ⟨ht.1, (fUe ht).le⟩ x v w
  apply (he.mono_of_mem_nhdsWithin hc).congr_of_eventuallyEq_of_mem ?_ ht
  filter_upwards [self_mem_nhdsWithin, hc] with s hs hsc
  have hm : metric F haH hI hS s = (eTo F haH hI hS t).flow.metric s :=
    pnd F haH hI hS s hs _
      (dcJ haH t).1 (dcJ haH t).2 hsc.2
  rw [hm]
noncomputable def flow : bY 3 (F.slice a).carrier (Ico a H) where
  metric := metric F haH hI hS
  connection := connection F haH hI hS
  interval := ordConnected_Ico
  nontrivial := by
    obtain ⟨b, hab, hbH⟩ := exists_between haH
    exact ⟨a, ⟨le_rfl, haH⟩, b, ⟨hab.le, hbH⟩, hab.ne⟩
  smooth := dDa F haH hI hS
  equation := equation F haH hI hS
end PoincareMT.dpG
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
structure aG5 (C : ℝ) where
  duration : ℝ
  cRJ : 0 < duration
  lVL : duration ≤ 1
  bo6 : ℝ
  fWU : 1 ≤ bo6
  constant : ℝ
  an2 : 0 < constant
  delta : k5 → agd → ℝ
  avI : ∀ g₀ K, 0 < delta g₀ K
  estimate :
    ∀ (g₀ : k5) (K : agd)
      (F : kW.{u}),
      F.n5 = g₀ → F.aj5 = K →
      F.parameters.C = C → F.parameters.epsilon ≤ 1 / 200 →
      ∀ t Q : ℝ, ∀ x : (F.slice t).carrier,
        (F.connection t).aF x = Q → bo6 ≤ Q →
        Set.Icc (t - duration / Q) t ⊆ F.vO →
        (∀ s ∈ Set.Icc (t - duration / Q) t,
          aUJ (F.connection s) s) →
        (∀ s ∈ Set.Ico (t - duration / Q) t, ∀ y : (F.slice s).carrier,
          Q ≤ (F.connection s).aF y →
            ajR F s y F.parameters.epsilon C) →
        (∀ T ∈ Set.Icc (t - duration / Q) t, T ∈ F.lG →
          F.parameters.delta T ≤ delta g₀ K) →
        ∀ N : aBD (F.metric t) (F.connection t) (2 * C),
          x ∈ N.carrier →
          bhI (F.metric t) (F.connection t) x constant
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.aC8
variable {F : kW.{u}} (E : aC8 F)
  {T : ℝ} (hT : T ∈ F.lG) (hT' : T ∈ E.extended.lG)
  [Nonempty (F.slice T).carrier] [Nonempty (E.extended.slice T).carrier]
noncomputable def f0m
    (t : Ico (F.event T hT).kQ T) (ht : t.1 ∈ F.vO)
    (ht' : t.1 ∈ Ico (E.extended.event T hT').kQ T) :
    Qv (𝓡 3) (𝓡 3)
      (F.slice (F.event T hT).kQ).carrier
      (E.extended.slice (E.extended.event T hT').kQ).carrier ∞ :=
  (((F.event T hT).abr t).trans (E.identify t.1 ht)).trans
    ((E.extended.event T hT').abr ⟨t.1, ht'⟩).symm
theorem maP
    (t : Ico (F.event T hT).kQ T) (ht : t.1 ∈ F.vO)
    (ht' : t.1 ∈ Ico (E.extended.event T hT').kQ T)
    (x : (F.slice (F.event T hT).kQ).carrier) :
    E.f0m hT hT' t ht ht' x =
      ((E.extended.event T hT').abr ⟨t.1, ht'⟩).symm
        (E.identify t.1 ht ((F.event T hT).abr t x)) := rfl
theorem yr3
    (t : Ico (F.event T hT).kQ T) (ht : t.1 ∈ F.vO)
    (ht' : t.1 ∈ Ico (E.extended.event T hT').kQ T) :
    E.f0m hT hT' t ht ht' '' (F.event T hT).acu =
      (E.extended.event T hT').acu :=
  E.eaV T hT hT' t ht ht'
theorem maQ
    (t : Ico (F.event T hT).kQ T) (ht : t.1 ∈ F.vO)
    (ht' : t.1 ∈ Ico (E.extended.event T hT').kQ T) :
    E.f0m hT hT' t ht ht' '' interior (F.event T hT).acu =
      interior (E.extended.event T hT').acu := by
  rw [← E.yr3 hT hT' t ht ht']
  exact (E.f0m hT hT' t ht ht').toHomeomorph.image_interior _
theorem p1l :
    E.identify T (F.aiI hT) '' interior (F.event T hT).at5 =
      interior (E.extended.event T hT').at5 := by
  rw [← E.evS T hT hT']
  exact (E.identify T (F.aiI hT)).toHomeomorph.image_interior _
end PoincareMT.aC8
end
section
open Set
open scoped ENNReal
universe u
namespace PoincareMT.Proofs.wI
theorem pIr (i : ℕ) {t : ℝ}
    (ht : t ∈ Ico 0 (wO i)) :
    ∃ j : Fin (i + 1), t ∈ auk j.val := by
  induction i with
  | zero => exact ⟨0, by simpa [auk] using ht⟩
  | succ i ih =>
    by_cases hti : t < wO i
    · obtain ⟨j, hj⟩ := ih ⟨ht.1, hti⟩
      exact ⟨j.castSucc, hj⟩
    · refine ⟨Fin.last (i + 1), ?_⟩
      simpa [auk] using And.intro (le_of_not_gt hti) ht.2
theorem ykl {F : kW.{u}} {J : Set ℝ}
    {kappa pY9 : ℝ} (h : cBJ F J kappa)
    (hle : pY9 ≤ kappa) : cBJ F J pY9 := by
  intro t ht htF x mo r hr l9v e hbase kq
  exact (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hle (pow_nonneg hr.le 3))).trans
      (h t ht htF x mo r hr l9v e hbase kq)
theorem ixv {K : agd}
    {p : afC K} {F : kW.{u}}
    {O : adG F} (old : apF p F O)
    {kappa : ℝ} (hle : kappa ≤ p.kappa (Fin.last p.i)) :
    cBJ F (abg O ∩ cu7 p) kappa := by
  intro t ht htF x mo r hr l9v e hbase kq
  obtain ⟨j, hj⟩ := pIr p.i ht.2
  have bIF : j.val ≤ p.i := Nat.le_of_lt_succ j.isLt
  have hk : kappa ≤ p.kappa j :=
    hle.trans (p.c2n (show j.val ≤ (Fin.last p.i).val from bIF))
  exact ykl (old.asd j bIF) hk
    t ⟨ht.1, hj⟩ htF x mo r hr l9v e hbase kq
end PoincareMT.Proofs.wI
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.Proofs.wI
variable {g0 : k5} {K : agd} {P : aEX}
  {slice : ℝ → l5.{u}}
  {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {T : ℝ}
theorem ykE
    {M : Type*} [Qc M]
    [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (N : d9 g) : IsPreconnected N.carrier := by
  have heq : N.region (-N.epsilon⁻¹) N.epsilon⁻¹ = N.carrier := by
    ext x
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, (N.aa3 x hx).2⟩⟩
  rw [← heq]
  exact N.fU8 le_rfl le_rfl
theorem ykF
    {M : Type*} [Qc M]
    [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (N : d9 g) : IsConnected N.lK := by
  have hrank : 1 < Module.rank ℝ (Qa ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  let : PreconnectedSpace aZ :=
    isPreconnected_iff_preconnectedSpace.mp (isPreconnected_sphere hrank 0 1)
  refine ⟨⟨N.center, N.aay⟩, ?_⟩
  rw [N.amF]
  apply (isPreconnected_univ.prod isPreconnected_singleton).image N.cO
  apply N.acz.continuousOn.mono
  rintro ⟨z, s⟩ ⟨_, hs⟩
  have hs0 : s = 0 := hs
  subst s
  exact ⟨mem_univ _, neg_neg_of_pos (inv_pos.mpr N.epsilon_pos),
    inv_pos.mpr N.epsilon_pos⟩
def foS (event : amG g0 K P slice metric T)
    (i : Fin event.w6) : Set (slice event.kQ).carrier :=
  event.aaA.inverse '' (event.vP i).b9.lK
theorem ykG
    (event : amG g0 K P slice metric T) (i : Fin event.w6) :
    foS event i ⊆ event.acu := by
  intro x hx
  apply event.bq8.isClosed.frontier_subset
  rw [event.bm0]
  exact mem_iUnion.mpr ⟨i, hx⟩
theorem jYC
    (event : amG g0 K P slice metric T) (i : Fin event.w6) :
    IsConnected (foS event i) :=
  (ykF (event.vP i).b9).image
    event.aaA.inverse (event.aaA.yF.continuousOn.mono
      (subset_univ _))
def dVp (event : amG g0 K P slice metric T)
    (S : Set (slice event.kQ).carrier) : Set (slice T).carrier :=
  event.abT.map '' (event.acu ∩ S) ∪
    ⋃ i : {i : Fin event.w6 // foS event i ⊆ S}, (event.caps i.1).carrier
theorem pZm
    (event : amG g0 K P slice metric T)
    {S : Set (slice event.kQ).carrier} (hS : IsClosed S) :
    Qh (dVp event S) := by
  apply IsCompact.union
  · exact (event.bq8.inter_right hS).image_of_continuousOn
      (event.abT.agA.continuousOn.mono inter_subset_left)
  · exact isCompact_iUnion (fun i => (event.caps i.1).cBG)
private theorem pZn
    (event : amG g0 K P slice metric T)
    {S : Set (slice event.kQ).carrier} {i : Fin event.w6}
    (hi : foS event i ⊆ S)
    {x : (slice event.kQ).carrier} (hx : x ∈ event.acu)
    (hcap : event.abT.map x ∈ (event.caps i).carrier) : x ∈ S := by
  have hpost : event.abT.map x ∈ event.at5 :=
    event.abT.aoi.subset (mem_image_of_mem event.abT.map hx)
  have hb : event.abT.map x ∈ frontier (event.caps i).carrier := by
    rw [← event.bTK i]
    exact ⟨hpost, hcap⟩
  rw [← event.cJp i] at hb
  obtain ⟨z, hz, heq⟩ := hb
  have heq' : z = x := event.abT.tA.injOn
    (ykG event i hz) hx heq
  exact heq' ▸ hi hz
theorem pZo
    (event : amG g0 K P slice metric T)
    (S : Set (slice event.kQ).carrier) :
    Disjoint (dVp event S) (dVp event Sᶜ) := by
  apply Set.disjoint_left.mpr
  intro y hy hz
  rcases hy with ⟨x, hx, rfl⟩ | hy
  · rcases hz with ⟨z, hz, heq⟩ | hz
    · have hzx : z = x := event.abT.tA.injOn hz.1 hx.1 heq
      exact hz.2 (hzx.symm ▸ hx.2)
    · obtain ⟨⟨i, hi⟩, hcap⟩ := mem_iUnion.mp hz
      exact pZn event hi hx.1 hcap hx.2
  · obtain ⟨⟨i, hi⟩, hy⟩ := mem_iUnion.mp hy
    rcases hz with ⟨z, hz, rfl⟩ | hz
    · exact hz.2 (pZn event hi hz.1 hy)
    · obtain ⟨⟨j, hj⟩, hz⟩ := mem_iUnion.mp hz
      by_cases hij : i = j
      · subst j
        obtain ⟨x, hx⟩ := (jYC event i).nonempty
        exact hj hx (hi hx)
      · exact Set.disjoint_left.mp (event.dTJ i j hij) hy hz
theorem ykH
    (event : amG g0 K P slice metric T)
    {S : Set (slice event.kQ).carrier} (hS : IsClopen S) :
    dVp event S ∪ dVp event Sᶜ = univ := by
  apply eq_univ_of_forall
  intro y
  have hy : y ∈ event.at5 ∪ ⋃ i, (event.caps i).carrier :=
    event.b13.symm ▸ mem_univ y
  rcases hy with hy | hy
  · rw [← event.abT.aoi] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    by_cases hxS : x ∈ S
    · exact Or.inl (Or.inl ⟨x, ⟨hx, hxS⟩, rfl⟩)
    · exact Or.inr (Or.inl ⟨x, ⟨hx, hxS⟩, rfl⟩)
  · obtain ⟨i, hy⟩ := mem_iUnion.mp hy
    rcases disjoint_or_subset_of_isClopen
        (jYC event i).isPreconnected hS with hi | hi
    · have hi' : foS event i ⊆ Sᶜ := fun x hx hxs =>
        Set.disjoint_left.mp hi hx hxs
      exact Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨i, hi'⟩, hy⟩))
    · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨i, hi⟩, hy⟩))
theorem ykI
    (event : amG g0 K P slice metric T)
    {S : Set (slice event.kQ).carrier} (hS : IsClopen S) :
    IsClopen (dVp event S) := by
  have hclosed := (pZm event hS.isClosed).isClosed
  have abZ := (pZm event hS.compl.isClosed).isClosed
  have heq : (dVp event S)ᶜ = dVp event Sᶜ := by
    ext x
    constructor
    · intro hx
      have hu : x ∈ dVp event S ∪ dVp event Sᶜ :=
        (ykH event hS).symm ▸ mem_univ x
      exact hu.resolve_left hx
    · intro hx hxs
      exact Set.disjoint_left.mp (pZo event S) hxs hx
  refine ⟨hclosed, ?_⟩
  have hopen := abZ.isOpen_compl
  rwa [← heq, compl_compl] at hopen
theorem ykJ
    (event : amG g0 K P slice metric T)
    {S : Set (slice event.kQ).carrier} (hS : IsClopen S)
    (i : Fin event.w6) (hi : foS event i ⊆ S) :
    event.aaA.inverse '' (event.vP i).b9.carrier ⊆ S := by
  have hconn := (ykE (event.vP i).b9).image
    event.aaA.inverse (event.aaA.yF.continuousOn.mono
      (subset_univ _))
  apply hconn.subset_isClopen hS
  obtain ⟨x, hx⟩ := (jYC event i).nonempty
  exact ⟨x, image_mono (event.vP i).b9.abQ hx, hi hx⟩
end PoincareMT.Proofs.wI
end
section
universe u
namespace PoincareMT
structure aJk {K : agd}
    (p : afC K) (F : kW.{u})
    (O : adG F) (nO bo1 : ℝ) : Prop where
  r_eq : ∀ t ∈ abg O ∩ Set.Ici (wO p.i),
    F.parameters.r t = nO
  bcC : ∀ t ∈ abg O ∩ Set.Ici (wO p.i),
    F.parameters.delta t ≤ bo1
  h_eq : ∀ t ∈ abg O ∩ Set.Ici (wO p.i),
    F.parameters.h t = p.setup.selector.h
      (F.parameters.delta t * F.parameters.r t) (F.parameters.delta t)
def bMw {K : agd}
    (p : afC K) {F : kW.{u}}
    (O : adG F) : Prop :=
  wO p.i < O.H ∧ O.H ≤ wO (p.i + 1)
structure cbO {K : agd}
    (p : afC K) where
  bv7 : ℝ
  cutoff : ℝ → ℝ
  aqS : 0 < bv7
  lJ8 : bv7 ≤ p.kappa ⟨p.i, Nat.lt_succ_self _⟩
  dcJ : ∀ nO, 0 < nO → nO ≤ p.r ⟨p.i, Nat.lt_succ_self _⟩ →
    0 < cutoff nO ∧ cutoff nO ≤ p.Delta ⟨p.i, Nat.lt_succ_self _⟩
  asd : ∀ nO, 0 < nO → nO ≤ p.r ⟨p.i, Nat.lt_succ_self _⟩ →
    ∀ (F : kW.{u}) (O : adG F),
      bMw p O →
      apF p F O →
      ayj F →
      ai7 F →
      aIo F (abg O) →
      aJk p F O nO (cutoff nO) →
      apl F (abg O) nO →
      (∀ t ∈ abg O ∩ aOG p,
        F.parameters.delta t ≤ cutoff nO) →
      cBJ F (abg O) bv7
def cu2 (F : kW.{u})
    (J : Set ℝ) (kappa : ℝ)
    (yhW : ∀ (t : ℝ), (F.slice t).carrier → Prop) : Prop :=
  ∀ t ∈ J, t ∈ F.vO → ∀ x : (F.slice t).carrier,
    yhW t x →
    ∀ r : ℝ, 0 < r → r ≤ F.parameters.epsilon →
    ∀ e : rJ F (F.slice t) t 1
      (Set.Icc (-r ^ 2) 0) ((F.metric t).ball x r),
      (∀ (h : (0 : ℝ) ∈ Set.Icc (-r ^ 2) 0) y,
        y ∈ (F.metric t).ball x r → HEq (e.forward 0 h y) y) →
      (∀ s hs y, y ∈ (F.metric t).ball x r →
        (F.connection (t + s / 1)).iQ (e.forward s hs y) ≤
          r⁻¹ ^ 2) →
      ENNReal.ofReal (kappa * r ^ 3) ≤
        m7 (F.metric t) ((F.metric t).ball x r)
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
def cTq.jTM {S : l5.{u}}
    {eta : ℝ} {x : S.carrier} (P : cTq S eta⁻¹ x) :
    axX eta ≃ₜ P.carrier where
  toFun z := ⟨P.coordinate (z.1, z.2.1), by
    rw [← P.baW]
    exact ⟨(z.1, z.2.1), ⟨Set.mem_univ _, z.2.2⟩, rfl⟩⟩
  invFun y := ((P.inverse y.1).1, ⟨(P.inverse y.1).2, P.inverse_domain y.1 y.2⟩)
  left_inv z := by
    have h := P.aZ1
      (show (z.1, z.2.1) ∈ Set.univ ×ˢ Set.Ioo (-eta⁻¹) eta⁻¹ from
        ⟨Set.mem_univ z.1, z.2.2⟩)
    apply Prod.ext
    · change (P.inverse (P.coordinate (z.1, z.2.1))).1 = z.1
      exact congrArg (fun q : e8 => q.1) h
    · apply Subtype.ext
      change (P.inverse (P.coordinate (z.1, z.2.1))).2 = z.2.1
      exact congrArg (fun q : e8 => q.2) h
  right_inv y := Subtype.ext (P.aZ2 y.2)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact P.av5.continuousOn.comp_continuous
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      (fun z => ⟨Set.mem_univ z.1, z.2.2⟩)
  continuous_invFun := by
    have h := P.yF.continuousOn.comp_continuous continuous_subtype_val
      (fun y : P.carrier => y.2)
    exact h.fst.prodMk (h.snd.subtype_mk _)
noncomputable def a1Y.c2T {epsilon beta : ℝ}
    (I : a1Y.{u} epsilon beta)
    (hpos : 0 < beta * epsilon) (cQ : beta * epsilon < 1 / 2) :
    d9 (I.aWE.metric 0) where
  epsilon := beta * epsilon
  epsilon_pos := hpos
  aiJ := cQ
  scale := 1
  iO := by norm_num
  center := I.center
  connection := I.aWE.connection 0
  aiy := by rw [I.jT6]; norm_num
  aye := by rw [I.jT6]; simp
  carrier := I.aG7.carrier
  rO := I.aG7.rO
  coordinate := I.aG7.jTM
  cO := I.aG7.coordinate
  cO_eq := fun _ => rfl
  acz := I.aG7.av5
  dD := I.aG7.inverse
  aa3 := fun y hy => ⟨Set.mem_univ _, I.aG7.inverse_domain y hy⟩
  dD_left := fun z =>
    I.aG7.aZ1 ⟨Set.mem_univ z.1, z.2.2⟩
  dD_right := fun y hy => Subtype.ext (I.aG7.aZ2 hy)
  afX := I.aG7.yF
  lK := I.aG7.coordinate '' (Set.univ ×ˢ ({0} : Set ℝ))
  amF := rfl
  aay := by
    obtain ⟨z, hz⟩ := I.aG7.brd
    exact ⟨(z, 0), ⟨Set.mem_univ _, rfl⟩, hz⟩
  abQ := by
    rintro y ⟨⟨z, s⟩, ⟨_, hs⟩, rfl⟩
    have hs0 : s = 0 := hs
    rw [hs0, ← I.aG7.baW]
    exact ⟨(z, 0), ⟨Set.mem_univ _, by
      constructor <;> linarith [I.aG7.length_pos]⟩, rfl⟩
  aj0 := ⟨by
    have hzero : 0 ∈ Set.Icc (-I.aBI) (0 : ℝ) :=
      ⟨by linarith [I.dqI], le_rfl⟩
    obtain ⟨hsmooth, bound, hbound, nQ⟩ := I.fXS
    simpa only [inv_one, one_pow, one_mul] using
      (show acF (beta * epsilon) 0
        (oP (I.aWE.metric 0) I.aG7.coordinate) from
        ⟨hsmooth 0 hzero, bound, hbound, nQ 0 hzero⟩)⟩
end PoincareMT
end
section
open Filter
open scoped ContDiff Topology
namespace PoincareMT.M45.aSW
variable {ι E F G : Type*} [Qm E] [Qu ℝ E]
  [Qm F] [Qu ℝ F]
  [Qm G] [Qu ℝ G]
  {l : Filter ι} {x : ι → E} {f : ι → E → F}
theorem values (hf : aSW f x l) :
    Tendsto (fun i => f i (x i)) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [norm_iteratedFDeriv_zero, norm_zero] using (hf 0).norm
theorem fderiv (hf : aSW f x l) :
    aSW (fun i => _root_.fderiv ℝ (f i)) x l := by
  intro m
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [norm_iteratedFDeriv_fderiv, norm_zero] using (hf (m + 1)).norm
theorem clm (hf : aSW f x l)
    (hfs : ∀ i, Qj ℝ ∞ (f i) (x i)) (L : F →L[ℝ] G) :
    aSW (fun i => L ∘ f i) x l := by
  intro m
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _)
    (fun i => L.norm_iteratedFDeriv_comp_left (hfs i) (by exact_mod_cast le_top))
  simpa only [norm_zero, mul_zero] using ((hf m).norm.const_mul ‖L‖)
theorem sum {κ : Type*} (s : Finset κ) {f : κ → ι → E → F}
    (hf : ∀ k ∈ s, aSW (f k) x l)
    (hfs : ∀ k ∈ s, ∀ i, Qj ℝ ∞ (f k i) (x i)) :
    aSW (fun i y => ∑ k ∈ s, f k i y) x l := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro m
      simp only [Finset.sum_empty, iteratedFDeriv_fun_zero, Pi.zero_apply]
      exact tendsto_const_nhds
  | @insert k s hk ih =>
      have ht := (hf k (Finset.mem_insert_self k s)).add
        (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
          (fun j hj => hfs j (Finset.mem_insert_of_mem hj)))
        (hfs k (Finset.mem_insert_self k s))
        (fun i => ContDiffAt.sum (fun j hj => hfs j (Finset.mem_insert_of_mem hj) i))
      simpa only [Finset.sum_insert hk] using ht
end PoincareMT.M45.aSW
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
open Filter
open scoped ContDiff Topology
namespace PoincareMT.M45.aSW
variable {ι E : Type*} [Qm E] [Qu ℝ E]
set_option maxHeartbeats 800000 in
theorem lnR {l : Filter ι} {x : ι → E}
    {B : ι → E → E →L[ℝ] E →L[ℝ] ℝ} {a : ι → E → E}
    (hB : aSW B (fun i => a i (x i)) l)
    (ha : ∀ m, blq m a x l)
    (hBs : ∀ i, Qj ℝ ∞ (B i) (a i (x i)))
    (has : ∀ i, Qj ℝ ∞ (a i) (x i)) :
    aSW (fun i y => (B i (a i y)).bilinearComp
      (_root_.fderiv ℝ (a i) y) (_root_.fderiv ℝ (a i) y)) x l := by
  let T := E →L[ℝ] E →L[ℝ] ℝ
  let : Qm T := inferInstance
  let : Qu ℝ T := inferInstance
  let : Qm (E →L[ℝ] E) := inferInstance
  let : Qu ℝ (E →L[ℝ] E) := inferInstance
  let flip : T →L[ℝ] T :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  let op : T →L[ℝ] (E →L[ℝ] E) →L[ℝ] T :=
    (ContinuousLinearMap.compL ℝ (E →L[ℝ] E) T T flip).comp
      (ContinuousLinearMap.compL ℝ E E (E →L[ℝ] ℝ))
  have hop (b : T) (A : E →L[ℝ] E) : op b A = (b.comp A).flip := rfl
  have hC := hB.comp ha has hBs
  have hd (m : ℕ) : blq m (fun i => _root_.fderiv ℝ (a i)) x l :=
    (ha (m + 1)).fderiv
  have hCs (i : ι) : Qj ℝ ∞ (B i ∘ a i) (x i) := (hBs i).comp (x i) (has i)
  have hds (i : ι) : Qj ℝ ∞ (_root_.fderiv ℝ (a i)) (x i) :=
    (has i).fderiv_right (m := ∞) (by simp)
  have fO : aSW
      (fun i y => op (B i (a i y)) (_root_.fderiv ℝ (a i) y)) x l :=
    aSW.bilinear (F := T) (G := E →L[ℝ] E) (H := T)
      hC hd hCs hds op
  have gG6 (i : ι) : Qj ℝ ∞
      (fun y => op (B i (a i y)) (_root_.fderiv ℝ (a i) y)) (x i) :=
    op.isBoundedBilinearMap.contDiff.comp₂_contDiffAt (hCs i) (hds i)
  have kJ : aSW
      (fun i y => op (op (B i (a i y)) (_root_.fderiv ℝ (a i) y)) (_root_.fderiv ℝ (a i) y)) x l :=
    aSW.bilinear (F := T) (G := E →L[ℝ] E) (H := T)
      fO hd gG6 hds op
  simpa only [hop, Function.comp_apply, ContinuousLinearMap.bilinearComp] using kJ
end PoincareMT.M45.aSW
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle
open Filter Set Topology
namespace PoincareMT.adY
private theorem lUA (x v w : cZ) :
    fderiv ℝ (fun y : cZ => inner ℝ y w) x v = inner ℝ v w := by
  change fderiv ℝ ((innerSL ℝ).flip w) x v = _
  rw [ContinuousLinearMap.fderiv]
  rfl
private theorem xhP {x : cZ} (hx : x ≠ 0)
    (v : cZ) :
    fderiv ℝ (fun y : cZ => ‖y‖) x v = inner ℝ x v / ‖x‖ := by
  have hn := (differentiableAt_id (𝕜 := ℝ) (x := x)).norm ℝ hx
  have hs := congrArg (fun L : cZ →L[ℝ] ℝ => L v)
    (hn.hasFDerivAt.pow 2).fderiv
  simp only [id_eq] at hs
  rw [fderiv_norm_sq_apply] at hs
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
    Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat] at hs
  apply (eq_div_iff (norm_ne_zero_iff.mpr hx)).mpr
  nlinarith only [hs]
private theorem iuH {f : ℝ → ℝ} {x : cZ}
    (hf : Qg ℝ f ‖x‖) (hx : x ≠ 0) (v : cZ) :
    fderiv ℝ (fun y : cZ => f ‖y‖) x v =
      deriv f ‖x‖ * (inner ℝ x v / ‖x‖) := by
  change fderiv ℝ (f ∘ fun y : cZ => ‖y‖) x v = _
  rw [fderiv_comp x hf ((differentiableAt_id (𝕜 := ℝ) (x := x)).norm ℝ hx)]
  simp only [ContinuousLinearMap.comp_apply, fderiv_eq_deriv_mul]
  rw [xhP hx]
private noncomputable def bT1 (g₀ : k5) (r : ℝ) : ℝ :=
  (ai8 g₀ r - anU g₀ r) / r ^ 2
private theorem pCI (g₀ : k5) {r : ℝ}
    (hr : r ≠ 0) : Qj ℝ ∞ (bT1 g₀) r :=
  ((b2l g₀).contDiffAt.sub
    (ddm g₀).contDiffAt).div
      (contDiffAt_id.pow 2) (pow_ne_zero 2 hr)
private theorem fWM (g₀ : k5)
    {x : cZ} (hx : x ≠ 0) (v w : cZ) :
    g₀.metric.inner x v w = anU g₀ ‖x‖ * inner ℝ v w +
      bT1 g₀ ‖x‖ * inner ℝ x v * inner ℝ x w := by
  rw [iuF g₀ x hx]
  simp only [real_inner_smul_left]
  dsimp only [bT1]
  ring
private theorem jSr (g₀ : k5)
    {x : cZ} (hx : x ≠ 0) (v : cZ) :
    g₀.metric.inner x x v = ai8 g₀ ‖x‖ * inner ℝ x v := by
  rw [fWM g₀ hx, real_inner_self_eq_norm_sq]
  dsimp only [bT1]
  field_simp [norm_ne_zero_iff.mpr hx]
  ring
theorem lUB (g₀ : k5)
    {x : cZ} (hx : x ≠ 0) (v w z : cZ) :
    fderiv ℝ (fun y : cZ => g₀.metric.inner y v w) x z =
      deriv (anU g₀) ‖x‖ * (inner ℝ x z / ‖x‖) *
          inner ℝ v w +
        deriv (bT1 g₀) ‖x‖ * (inner ℝ x z / ‖x‖) *
          inner ℝ x v * inner ℝ x w +
        bT1 g₀ ‖x‖ *
          (inner ℝ z v * inner ℝ x w + inner ℝ x v * inner ℝ z w) := by
  have hn := (differentiableAt_id (𝕜 := ℝ) (x := x)).norm ℝ hx
  have hc := (ddm g₀).differentiable (by simp) ‖x‖
  have hb := (pCI g₀ (norm_ne_zero_iff.mpr hx)).differentiableAt
    (by simp)
  have hv : Qg ℝ (fun y : cZ => inner ℝ y v) x :=
    differentiableAt_id.inner ℝ (differentiableAt_const v)
  have hw : Qg ℝ (fun y : cZ => inner ℝ y w) x :=
    differentiableAt_id.inner ℝ (differentiableAt_const w)
  have he : (fun y : cZ => g₀.metric.inner y v w) =ᶠ[𝓝 x]
      (fun y => anU g₀ ‖y‖ * inner ℝ v w +
        bT1 g₀ ‖y‖ * inner ℝ y v * inner ℝ y w) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact fWM g₀ hy v w
  rw [he.fderiv_eq]
  erw [fderiv_fun_add ((hc.comp x hn).mul_const _) (((hb.comp x hn).mul hv).mul hw),
    fderiv_fun_mul ((hb.comp x hn).mul hv) hw,
    fderiv_fun_mul (hb.comp x hn) hv, fderiv_mul_const (hc.comp x hn) _]
  simp only [Function.comp_def, Pi.mul_def]
  simp only [add_apply, smul_apply,
    smul_eq_mul, iuH hc hx, iuH hb hx,
    lUA]
  ring
private noncomputable def iuI (g₀ : k5) (r : ℝ) : ℝ :=
  deriv (anU g₀) r / (2 * anU g₀ r * r)
private noncomputable def eUH (g₀ : k5) (r : ℝ) : ℝ :=
  (2 * bT1 g₀ r - deriv (anU g₀) r / r) /
    (2 * ai8 g₀ r)
private noncomputable def jSs (g₀ : k5) (r : ℝ) : ℝ :=
  (deriv (bT1 g₀) r / r -
    4 * iuI g₀ r * bT1 g₀ r) / (2 * ai8 g₀ r)
private noncomputable def cuZ (g₀ : k5)
    (x v w : cZ) : cZ :=
  iuI g₀ ‖x‖ • (inner ℝ x v • w + inner ℝ x w • v) +
    (eUH g₀ ‖x‖ * inner ℝ v w +
      jSs g₀ ‖x‖ * inner ℝ x v * inner ℝ x w) • x
private theorem gGY (v : cZ) :
    Qx (𝓡 3) ((𝓡 3).prod (𝓡 3)) ∞
      (fun x : cZ => (⟨x, v⟩ : TangentBundle (𝓡 3) cZ)) :=
  contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
private theorem pCJ (v w : cZ) :
    VectorField.mlieBracket (𝓡 3) (fun _ : cZ => v)
      (fun _ : cZ => w) = 0 := by
  unfold VectorField.mlieBracket
  erw [VectorField.mlieBracketWithin_eq_lieBracketWithin,
    VectorField.lieBracketWithin_univ]
  simp [VectorField.lieBracket]
  rfl
private theorem iuJ (g₀ : k5)
    {x : cZ} (hx : x ≠ 0) (v w : cZ) :
    g₀.connection.connection (fun _ : cZ => w) x v =
      cuZ g₀ x v w := by
  have hp (z : cZ) :
      g₀.metric.inner x (g₀.connection.connection (fun _ => w) x v) z =
        g₀.metric.inner x (cuZ g₀ x v w) z := by
    have hk := g₀.connection.glZ (fun _ : cZ => v)
      (fun _ : cZ => w) (fun _ : cZ => z)
      ((gGY v x).mdifferentiableAt (by simp))
      ((gGY w x).mdifferentiableAt (by simp))
      ((gGY z x).mdifferentiableAt (by simp))
    simp only [pCJ, Pi.zero_apply, map_zero,
      zero_apply, add_zero, sub_zero, mvfderiv, mfderiv_eq_fderiv,
      ContinuousLinearMap.comp_apply, NormedSpace.fromTangentSpace] at hk
    change 2 * g₀.metric.inner x (g₀.connection.connection (fun _ => w) x v) z =
      fderiv ℝ (fun y => g₀.metric.inner y w z) x v +
        fderiv ℝ (fun y => g₀.metric.inner y z v) x w -
        fderiv ℝ (fun y => g₀.metric.inner y v w) x z at hk
    rw [lUB g₀ hx, lUB g₀ hx,
      lUB g₀ hx] at hk
    have hterm : 2 * g₀.metric.inner x (cuZ g₀ x v w) z =
        deriv (anU g₀) ‖x‖ / ‖x‖ *
          (inner ℝ x v * inner ℝ w z + inner ℝ x w * inner ℝ v z -
            inner ℝ x z * inner ℝ v w) +
          deriv (bT1 g₀) ‖x‖ / ‖x‖ *
            inner ℝ x v * inner ℝ x w * inner ℝ x z +
          2 * bT1 g₀ ‖x‖ * inner ℝ v w * inner ℝ x z := by
      let G : cZ →L[ℝ] cZ →L[ℝ] ℝ := g₀.metric.inner x
      have hGw : G w z = anU g₀ ‖x‖ * inner ℝ w z +
          bT1 g₀ ‖x‖ * inner ℝ x w * inner ℝ x z :=
        fWM g₀ hx w z
      have hGv : G v z = anU g₀ ‖x‖ * inner ℝ v z +
          bT1 g₀ ‖x‖ * inner ℝ x v * inner ℝ x z :=
        fWM g₀ hx v z
      have hGx : G x z = ai8 g₀ ‖x‖ * inner ℝ x z :=
        jSr g₀ hx z
      change 2 * G (cuZ g₀ x v w) z = _
      simp only [cuZ, map_add, map_smul, add_apply, smul_apply,
        smul_eq_mul]
      rw [hGw, hGv, hGx]
      dsimp only [iuI, eUH, jSs]
      field_simp [(az8 g₀ ‖x‖).ne',
        (brm g₀ ‖x‖).ne', norm_ne_zero_iff.mpr hx]
      ring
    simp only [real_inner_comm] at hk hterm
    ring_nf at hk hterm
    linarith only [hk, hterm]
  let q : cZ := g₀.connection.connection (fun _ => w) x v
  change q = cuZ g₀ x v w
  by_contra hne
  have hpos := g₀.metric.pos x _ (sub_ne_zero.mpr hne)
  have hz := hp (q - cuZ g₀ x v w)
  let G : cZ →L[ℝ] cZ →L[ℝ] ℝ := g₀.metric.inner x
  change G q (q - cuZ g₀ x v w) =
    G (cuZ g₀ x v w) (q - cuZ g₀ x v w) at hz
  have hzero : g₀.metric.inner x
      (q - cuZ g₀ x v w) (q - cuZ g₀ x v w) = 0 := by
    change G (q - cuZ g₀ x v w) (q - cuZ g₀ x v w) = 0
    rw [map_sub G, sub_apply, hz, sub_self]
  exact hpos.ne' hzero
private theorem lUC (g₀ : k5)
    {x : cZ} (hx : x ≠ 0) (v w z : cZ) :
    g₀.metric.inner x (g₀.connection.connection (fun _ => w) x v) z =
      deriv (anU g₀) ‖x‖ / (2 * ‖x‖) *
        (inner ℝ x v * inner ℝ w z + inner ℝ x w * inner ℝ v z) +
      (bT1 g₀ ‖x‖ - deriv (anU g₀) ‖x‖ / (2 * ‖x‖)) *
        inner ℝ v w * inner ℝ x z +
      deriv (bT1 g₀) ‖x‖ / (2 * ‖x‖) *
        inner ℝ x v * inner ℝ x w * inner ℝ x z := by
  rw [iuJ g₀ hx]
  let G : cZ →L[ℝ] cZ →L[ℝ] ℝ := g₀.metric.inner x
  have hGw : G w z = anU g₀ ‖x‖ * inner ℝ w z +
      bT1 g₀ ‖x‖ * inner ℝ x w * inner ℝ x z :=
    fWM g₀ hx w z
  have hGv : G v z = anU g₀ ‖x‖ * inner ℝ v z +
      bT1 g₀ ‖x‖ * inner ℝ x v * inner ℝ x z :=
    fWM g₀ hx v z
  have hGx : G x z = ai8 g₀ ‖x‖ * inner ℝ x z :=
    jSr g₀ hx z
  change G (cuZ g₀ x v w) z = _
  simp only [cuZ, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  rw [hGw, hGv, hGx]
  dsimp only [iuI, eUH, jSs]
  field_simp [(az8 g₀ ‖x‖).ne',
    (brm g₀ ‖x‖).ne', norm_ne_zero_iff.mpr hx]
  ring
private theorem pCK {f : ℝ → ℝ} {x : cZ}
    (hf : Qg ℝ f ‖x‖) (hx : x ≠ 0) (v z : cZ)
    (hxv : inner ℝ x v = 0) :
    fderiv ℝ (fun y : cZ => f ‖y‖ * inner ℝ y v) x z =
      f ‖x‖ * inner ℝ z v := by
  erw [fderiv_fun_mul (hf.comp x ((differentiableAt_id (𝕜 := ℝ)).norm ℝ hx))
    (differentiableAt_id.inner ℝ (differentiableAt_const v))]
  simp only [Function.comp_def, id_eq]
  simp only [add_apply, smul_apply,
    smul_eq_mul, hxv, zero_mul, add_zero, lUA]
private theorem pCL {f : ℝ → ℝ} {x : cZ}
    (hf : Qg ℝ f ‖x‖) (hx : x ≠ 0) (v w z : cZ)
    (hxv : inner ℝ x v = 0) (hxw : inner ℝ x w = 0) :
    fderiv ℝ (fun y : cZ =>
      f ‖y‖ * (inner ℝ y w) ^ 2 * inner ℝ y v) x z = 0 := by
  have hv : Qg ℝ (fun y : cZ => inner ℝ y v) x :=
    differentiableAt_id.inner ℝ (differentiableAt_const v)
  have hw : Qg ℝ (fun y : cZ => inner ℝ y w) x :=
    differentiableAt_id.inner ℝ (differentiableAt_const w)
  erw [fderiv_fun_mul
    ((hf.comp x ((differentiableAt_id (𝕜 := ℝ)).norm ℝ hx)).mul (hw.pow 2)) hv]
  simp only [Function.comp_def, Pi.mul_def, Pi.pow_def]
  simp only [add_apply, smul_apply,
    smul_eq_mul, hxv, hxw, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul, add_zero]
set_option backward.isDefEq.respectTransparency false in
private theorem xhQ (g₀ : k5)
    {x : cZ} (hx : x ≠ 0) (v w : cZ)
    (hvv : inner ℝ v v = 1) (hww : inner ℝ w w = 1) (hvw : inner ℝ v w = 0)
    (hxv : inner ℝ x v = 0) (hxw : inner ℝ x w = 0) :
    g₀.metric.inner x (g₀.connection.curvature x v w w) v =
      bT1 g₀ ‖x‖ - deriv (anU g₀) ‖x‖ / ‖x‖ -
        ai8 g₀ ‖x‖ * (eUH g₀ ‖x‖) ^ 2 * ‖x‖ ^ 2 := by
  let d : ℝ → ℝ := fun r => deriv (anU g₀) r / (2 * r)
  let e : ℝ → ℝ := fun r => deriv (bT1 g₀) r / (2 * r)
  let X := fun _ : cZ => v
  let Y := fun _ : cZ => w
  let W := fun y => g₀.connection.connection Y y w
  let V := fun y => g₀.connection.connection Y y v
  have hX := gGY v
  have hY := gGY w
  have hW := g₀.connection.cGl isOpen_univ Y Y
    hY.contMDiffOn hY.contMDiffOn
  have hV := g₀.connection.cGl isOpen_univ X Y
    hX.contMDiffOn hY.contMDiffOn
  have hWd := (hW.contMDiffAt (x := x) (by simp)).mdifferentiableAt (by simp)
  have hVd := (hV.contMDiffAt (x := x) (by simp)).mdifferentiableAt (by simp)
  have hwv : inner ℝ w v = 0 := by rw [real_inner_comm, hvw]
  have hn0 := norm_ne_zero_iff.mpr hx
  have hb := pCI g₀ hn0
  have hc' : Qy ℝ ∞ (deriv (anU g₀)) :=
    (contDiff_infty_iff_deriv.mp (ddm g₀)).2
  have hd : Qg ℝ d ‖x‖ :=
    (hc'.contDiffAt.div (contDiffAt_const.mul contDiffAt_id)
      (mul_ne_zero (by norm_num) hn0)).differentiableAt (by simp)
  have he : Qg ℝ e ‖x‖ :=
    ((hb.derivWithin (m := ∞) (by simp)).div (contDiffAt_const.mul contDiffAt_id)
      (mul_ne_zero (by norm_num) hn0)).differentiableAt (by simp)
  have hbd : Qg ℝ (fun r => bT1 g₀ r - d r) ‖x‖ :=
    (hb.differentiableAt (by simp)).sub hd
  have hS : (fun y => g₀.metric.inner y (W y) v) =ᶠ[𝓝 x]
      (fun y => (bT1 g₀ ‖y‖ - d ‖y‖) * inner ℝ y v +
        e ‖y‖ * (inner ℝ y w) ^ 2 * inner ℝ y v) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    rw [show W y = g₀.connection.connection (fun _ => w) y w from rfl,
      lUC g₀ hy]
    simp only [hwv, hww, mul_zero, add_zero, mul_one, zero_add]
    dsimp only [d, e]
    ring
  have hT : (fun y => g₀.metric.inner y (V y) v) =ᶠ[𝓝 x]
      (fun y => d ‖y‖ * inner ℝ y w + e ‖y‖ * (inner ℝ y v) ^ 2 * inner ℝ y w) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    rw [show V y = g₀.connection.connection (fun _ => w) y v from rfl,
      lUC g₀ hy]
    simp only [hwv, hvw, hvv, mul_zero, mul_one, zero_add]
    dsimp only [d, e]
    ring
  have hSd : fderiv ℝ (fun y => g₀.metric.inner y (W y) v) x v =
      bT1 g₀ ‖x‖ - d ‖x‖ := by
    rw [hS.fderiv_eq]
    have hn := (differentiableAt_id (𝕜 := ℝ) (x := x)).norm ℝ hx
    have hl (z : cZ) :
        Qg ℝ (fun y : cZ => inner ℝ y z) x :=
      differentiableAt_id.inner ℝ (differentiableAt_const z)
    erw [fderiv_fun_add ((hbd.comp x hn).mul (hl v))
      (((he.comp x hn).mul ((hl w).pow 2)).mul (hl v))]
    simp only [Function.comp_def, Pi.mul_def, Pi.pow_def]
    simp only [add_apply, pCK hbd hx v v hxv,
      pCL he hx v w v hxv hxw, hvv, mul_one, add_zero]
  have hTd : fderiv ℝ (fun y => g₀.metric.inner y (V y) v) x w = d ‖x‖ := by
    rw [hT.fderiv_eq]
    have hn := (differentiableAt_id (𝕜 := ℝ) (x := x)).norm ℝ hx
    have hl (z : cZ) :
        Qg ℝ (fun y : cZ => inner ℝ y z) x :=
      differentiableAt_id.inner ℝ (differentiableAt_const z)
    erw [fderiv_fun_add ((hd.comp x hn).mul (hl w))
      (((he.comp x hn).mul ((hl v).pow 2)).mul (hl w))]
    simp only [Function.comp_def, Pi.mul_def, Pi.pow_def]
    simp only [add_apply, pCK hd hx w w hxw,
      pCL he hx w v w hxw hxv, hww, mul_one, add_zero]
  have hXX : g₀.connection.connection X x v = eUH g₀ ‖x‖ • x := by
    rw [iuJ g₀ hx]
    simp only [cuZ, hxv, hvv, zero_smul, add_zero, smul_zero,
      mul_one, mul_zero, zero_add]
  have hYY : W x = eUH g₀ ‖x‖ • x := by
    rw [show W x = g₀.connection.connection (fun _ => w) x w from rfl,
      iuJ g₀ hx]
    simp only [cuZ, hxw, hww, zero_smul, add_zero, smul_zero,
      mul_one, mul_zero, zero_add]
  have hXY : V x = 0 := by
    rw [show V x = g₀.connection.connection (fun _ => w) x v from rfl,
      iuJ g₀ hx]
    simp [cuZ, hxv, hxw, hvw]
  have hDW := g₀.connection.cYa X W X hWd
    ((hX x).mdifferentiableAt (by simp))
  have hDV := g₀.connection.cYa Y V X hVd
    ((hX x).mdifferentiableAt (by simp))
  simp only [mvfderiv, mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
    NormedSpace.fromTangentSpace] at hDW hDV
  change fderiv ℝ (fun y => g₀.metric.inner y (W y) v) x v =
    g₀.metric.inner x (g₀.connection.connection W x v) v +
      g₀.metric.inner x (W x) (g₀.connection.connection X x v) at hDW
  change fderiv ℝ (fun y => g₀.metric.inner y (V y) v) x w =
    g₀.metric.inner x (g₀.connection.connection V x w) v +
      g₀.metric.inner x (V x) (g₀.connection.connection X x w) at hDV
  rw [hSd, hYY, hXX] at hDW
  simp only [map_smul, smul_apply, smul_eq_mul] at hDW
  rw [jSr g₀ hx, real_inner_self_eq_norm_sq] at hDW
  rw [hTd, hXY, map_zero, zero_apply, add_zero] at hDV
  rw [← aaH.bOc g₀.connection isOpen_univ
    hX.contMDiffOn hY.contMDiffOn hY.contMDiffOn (mem_univ x)]
  change g₀.metric.inner x (g₀.connection.connection W x v -
    g₀.connection.connection V x w -
    g₀.connection.connection Y x (VectorField.mlieBracket (𝓡 3) X Y x)) v = _
  rw [show VectorField.mlieBracket (𝓡 3) X Y x = 0 by
    exact congrFun (pCJ v w) x, map_zero, sub_zero]
  simp only [map_sub, sub_apply]
  dsimp only [d] at hDW hDV
  ring_nf at hDW hDV ⊢
  linarith only [hDW, hDV]
theorem lUD (g₀ : k5)
    {r : ℝ} (hr : 0 < r) :
    g₀.connection.oH (at7 r) (ahs 1) (ahs 2) =
      (4 * ai8 g₀ r * anU g₀ r -
        (2 * anU g₀ r +
          r * deriv (anU g₀) r) ^ 2) /
      (4 * ai8 g₀ r * r ^ 2 * (anU g₀ r) ^ 2) := by
  have hnorm : ‖at7 r‖ = r := by
    rw [cTj]
    simp [ahs, norm_smul, abs_of_pos hr]
  have hx : at7 r ≠ 0 := norm_ne_zero_iff.mp (hnorm.trans_ne hr.ne')
  have hi (i j : Fin 3) : inner ℝ (ahs i) (ahs j) = if i = j then 1 else 0 := by
    simp [ahs, EuclideanSpace.inner_single_left]
  have hx1 : inner ℝ (at7 r) (ahs 1) = 0 := by
    rw [cTj, real_inner_smul_left, hi, if_neg (by decide), mul_zero]
  have hx2 : inner ℝ (at7 r) (ahs 2) = 0 := by
    rw [cTj, real_inner_smul_left, hi, if_neg (by decide), mul_zero]
  have hR := xhQ g₀ hx (ahs 1) (ahs 2)
    (by rw [hi, if_pos rfl]) (by rw [hi, if_pos rfl])
    (by rw [hi, if_neg (by decide)]) hx1 hx2
  unfold aO.oH aO.jW
  rw [hR]
  rw [← jSt, jSu]
  change (bT1 g₀ ‖at7 r‖ -
      deriv (anU g₀) ‖at7 r‖ / ‖at7 r‖ -
      ai8 g₀ ‖at7 r‖ * (eUH g₀ ‖at7 r‖) ^ 2 *
        ‖at7 r‖ ^ 2) /
    (anU g₀ r * anU g₀ r - 0 ^ 2) = _
  rw [hnorm]
  dsimp only [eUH, bT1]
  field_simp [hr.ne', (az8 g₀ r).ne',
    (brm g₀ r).ne']
  ring
theorem xhR (g₀ : k5)
    {r : ℝ} (hr : 0 < r) :
    (2 * anU g₀ r +
      r * deriv (anU g₀) r) ^ 2 ≤
        4 * ai8 g₀ r * anU g₀ r := by
  have hK : 0 ≤ g₀.connection.oH (at7 r)
      (ahs 1) (ahs 2) := by
    unfold aO.oH
    apply div_nonneg (g₀.bk5 _ _ _)
    rw [← jSt, jSu]
    change 0 ≤ anU g₀ r * anU g₀ r - 0 ^ 2
    simpa only [zero_pow (by norm_num : 2 ≠ 0), sub_zero] using
      mul_self_nonneg         (anU g₀ r)
  rw [lUD g₀ hr] at hK
  have hden : 0 < 4 * ai8 g₀ r * r ^ 2 *
      (anU g₀ r) ^ 2 := by
    have ha := az8 g₀ r
    have hc := brm g₀ r
    positivity
  exact sub_nonneg.mp (by simpa only [zero_mul] using (le_div_iff₀ hden).mp hK)
private theorem fWN (f : cZ → ℝ)
    (x v : cZ) : mvfderiv (𝓡 3) f x v = fderiv ℝ f x v := by
  simp only [mvfderiv, mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
    NormedSpace.fromTangentSpace]
  rfl
theorem fmH (g₀ : k5)
    {x : cZ} (hx : x ≠ 0) (v : cZ) :
    mvfderiv (𝓡 3) (fun y : cZ => acJ g₀ ‖y‖) x v =
      aEe g₀ ‖x‖ / ‖x‖ * inner ℝ x v := by
  rw [fWN,
    iuH (bGj g₀ ‖x‖).differentiableAt hx,
    pCM]
  ring
private theorem xhS (g₀ : k5) (r : ℝ) :
    deriv (aEe g₀) r =
      deriv (ai8 g₀) r / (2 * aEe g₀ r) := by
  exact (((b2l g₀).differentiable (by simp) r).hasDerivAt.sqrt
    (az8 g₀ r).ne').deriv
private theorem xhT (g₀ : k5) {r : ℝ}
    (hr : r ≠ 0) :
    deriv (bT1 g₀) r =
      ((deriv (ai8 g₀) r - deriv (anU g₀) r) *
        r ^ 2 - (ai8 g₀ r - anU g₀ r) *
          (2 * r)) / (r ^ 2) ^ 2 := by
  have ha := ((b2l g₀).differentiable (by simp) r).hasDerivAt
  have hc := ((ddm g₀).differentiable (by simp) r).hasDerivAt
  change deriv (fun t => (ai8 g₀ t -
    anU g₀ t) / t ^ 2) r = _
  simpa only [Pi.div_def, Pi.sub_def, Pi.pow_def, id_eq,
    Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using
    ((ha.sub hc).div ((hasDerivAt_id r).pow 2) (pow_ne_zero 2 hr)).deriv
private theorem lUE (g₀ : k5)
    {f : cZ → ℝ} {x : cZ}
    (hf : Qj ℝ ∞ f x) (v w : cZ) :
    g₀.connection.k8 f x v w =
      fderiv ℝ (fun y => fderiv ℝ f y w) x v -
        fderiv ℝ f x (g₀.connection.connection (fun _ => w) x v) := by
  have hm := hf.contMDiffAt
  have hY := (gGY w x).mdifferentiableAt (by simp)
  calc
    g₀.connection.k8 f x v w =
        g₀.connection.axg f (fun _ => v) (fun _ => w) x := by
      rw [g₀.connection.aHf hm,
        g₀.connection.gmg hm _ hY]
    _ = _ := by
      unfold aO.axg
      simp only [fWN]
private theorem xhU {f : ℝ → ℝ} {x : cZ}
    (hf : Qg ℝ f ‖x‖) (hx : x ≠ 0) (v w : cZ) :
    fderiv ℝ (fun y : cZ => f ‖y‖ * inner ℝ y w) x v =
      f ‖x‖ * inner ℝ v w +
        deriv f ‖x‖ / ‖x‖ * inner ℝ x v * inner ℝ x w := by
  erw [fderiv_fun_mul (hf.comp x ((differentiableAt_id (𝕜 := ℝ)).norm ℝ hx))
    (differentiableAt_id.inner ℝ (differentiableAt_const w))]
  simp only [Function.comp_def, id_eq]
  simp only [add_apply, smul_apply, smul_eq_mul, iuH hf hx,
    lUA]
  ring
theorem pCN (g₀ : k5)
    {x : cZ} (hx : x ≠ 0) (v w : cZ) :
    g₀.connection.k8 (fun y : cZ => acJ g₀ ‖y‖) x v w =
      (2 * anU g₀ ‖x‖ +
        ‖x‖ * deriv (anU g₀) ‖x‖) /
          (2 * ‖x‖ * anU g₀ ‖x‖ * aEe g₀ ‖x‖) *
        (g₀.metric.inner x v w -
          mvfderiv (𝓡 3) (fun y : cZ => acJ g₀ ‖y‖) x v *
          mvfderiv (𝓡 3) (fun y : cZ => acJ g₀ ‖y‖) x w) := by
  let q : ℝ → ℝ := fun r => aEe g₀ r / r
  have hn := norm_ne_zero_iff.mpr hx
  have hq : Qg ℝ q ‖x‖ :=
    ((ewQ g₀).differentiable (by simp) ‖x‖).div differentiableAt_id hn
  have hqd : deriv q ‖x‖ =
      (deriv (aEe g₀) ‖x‖ * ‖x‖ - aEe g₀ ‖x‖) / ‖x‖ ^ 2 := by
    simpa only [q, Pi.div_def, id_eq, mul_one] using
      ((((ewQ g₀).differentiable (by simp) ‖x‖).hasDerivAt).div
        (hasDerivAt_id ‖x‖) hn).deriv
  have he : (fun y : cZ =>
      fderiv ℝ (fun z : cZ => acJ g₀ ‖z‖) y w) =ᶠ[𝓝 x]
      (fun y => q ‖y‖ * inner ℝ y w) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    rw [← fWN]
    exact fmH g₀ hy w
  have jD : Qj ℝ ∞
      (fun y : cZ => acJ g₀ ‖y‖) x :=
    (bGb g₀).contDiffAt.comp x (contDiffAt_norm ℝ hx)
  erw [lUE g₀ jD v w]
  rw [he.fderiv_eq, xhU hq hx, iuJ g₀ hx]
  rw [← fWN, fmH g₀ hx,
    fmH g₀ hx,
    fmH g₀ hx, fWM g₀ hx]
  simp only [cuZ, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  rw [hqd, xhS]
  dsimp only [q, iuI, eUH, jSs]
  rw [xhT g₀ hn]
  dsimp only [bT1]
  have hs : (aEe g₀ ‖x‖) ^ 2 = ai8 g₀ ‖x‖ :=
    Real.sq_sqrt (az8 g₀ ‖x‖).le
  rw [← hs]
  field_simp [hn, (bDh g₀ ‖x‖).ne',
    (brm g₀ ‖x‖).ne']
  ring
theorem xhV (g₀ : k5)
    {x : cZ} (hx : x ≠ 0) :
    g₀.connection.gradient (fun y : cZ => acJ g₀ ‖y‖) x =
      (‖x‖ * aEe g₀ ‖x‖)⁻¹ • x := by
  apply (g₀.metric.akx x).inverse_apply_eq.mpr
  ext v
  rw [fmH g₀ hx]
  change aEe g₀ ‖x‖ / ‖x‖ * inner ℝ x v =
    g₀.metric.inner x ((‖x‖ * aEe g₀ ‖x‖)⁻¹ • x) v
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [jSr g₀ hx]
  have hs : (aEe g₀ ‖x‖) ^ 2 = ai8 g₀ ‖x‖ :=
    Real.sq_sqrt (az8 g₀ ‖x‖).le
  rw [← hs]
  field_simp [(norm_ne_zero_iff.mpr hx), (bDh g₀ ‖x‖).ne']
theorem pCO (g₀ : k5)
    {x : cZ} (hx : x ≠ 0) :
    g₀.metric.inner x
      (g₀.connection.gradient (fun y : cZ => acJ g₀ ‖y‖) x)
      (g₀.connection.gradient (fun y : cZ => acJ g₀ ‖y‖) x) =
        1 := by
  rw [g₀.connection.aha, fmH g₀ hx,
    xhV g₀ hx, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  field_simp [norm_ne_zero_iff.mpr hx, (bDh g₀ ‖x‖).ne']
theorem xhW (g₀ : k5)
    {x : cZ} (hx : x ≠ 0) (v w : cZ)
    (hvv : g₀.metric.inner x v v = 1) (hww : g₀.metric.inner x w w = 1)
    (hvw : g₀.metric.inner x v w = 0) :
    (mvfderiv (𝓡 3) (fun y : cZ => acJ g₀ ‖y‖) x v) ^ 2 +
      (mvfderiv (𝓡 3) (fun y : cZ => acJ g₀ ‖y‖) x w) ^ 2 ≤
        1 := by
  let rho := fun y : cZ => acJ g₀ ‖y‖
  let U : cZ := g₀.connection.gradient rho x
  let dv := mvfderiv (𝓡 3) rho x v
  let dw := mvfderiv (𝓡 3) rho x w
  let G : cZ →L[ℝ] cZ →L[ℝ] ℝ := g₀.metric.inner x
  have hUv : G U v = dv := g₀.connection.aha rho x v
  have hUw : G U w = dw := g₀.connection.aha rho x w
  have hvU : G v U = dv := (g₀.metric.symm x v U).trans hUv
  have hwU : G w U = dw := (g₀.metric.symm x w U).trans hUw
  have hwv : G w v = 0 := (g₀.metric.symm x w v).trans hvw
  have hUU : G U U = 1 := pCO g₀ hx
  have hnn (u : cZ) : 0 ≤ G u u := by
    by_cases hu : u = 0
    · simp only [hu, map_zero, le_refl]
    · exact (g₀.metric.pos x u hu).le
  have h := hnn (U - dv • v - dw • w)
  change G v v = 1 at hvv
  change G w w = 1 at hww
  change G v w = 0 at hvw
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
    hUU, hUv, hUw, hvU, hwU, hvv, hww, hvw, hwv] at h
  change dv ^ 2 + dw ^ 2 ≤ 1
  nlinarith only [h]
private theorem jSv {f : cZ → ℝ} {h : ℝ → ℝ}
    {x : cZ} (hf : Qg ℝ f x)
    (hh : Qg ℝ h (f x)) (v : cZ) :
    fderiv ℝ (fun y => h (f y)) x v = deriv h (f x) * fderiv ℝ f x v := by
  change fderiv ℝ (h ∘ f) x v = _
  rw [fderiv_comp x hh hf]
  simp only [ContinuousLinearMap.comp_apply, fderiv_eq_deriv_mul]
theorem gGZ (g₀ : k5)
    {x : cZ} (hx : x ≠ 0) (v w z : cZ) :
    g₀.metric.inner x (g₀.connection.connection (fun _ => w) x v) z =
      deriv (anU g₀) ‖x‖ / (2 * ‖x‖) *
        (inner ℝ x v * inner ℝ w z + inner ℝ x w * inner ℝ v z) +
      ((ai8 g₀ ‖x‖ - anU g₀ ‖x‖) / ‖x‖ ^ 2 -
        deriv (anU g₀) ‖x‖ / (2 * ‖x‖)) *
          inner ℝ v w * inner ℝ x z +
      deriv (fun r => (ai8 g₀ r - anU g₀ r) /
        r ^ 2) ‖x‖ / (2 * ‖x‖) * inner ℝ x v * inner ℝ x w * inner ℝ x z :=
  lUC g₀ hx v w z
theorem jSw {f : ℝ → ℝ} {x : cZ}
    (hf : Qg ℝ f ‖x‖) (hx : x ≠ 0) (v : cZ) :
    fderiv ℝ (fun y : cZ => f ‖y‖) x v =
      deriv f ‖x‖ * (inner ℝ x v / ‖x‖) :=
  iuH hf hx v
theorem lUF (g₀ : k5)
    {x : cZ} (hx : x ≠ 0) {F : cZ → ℝ} {h : ℝ → ℝ}
    (hh : Qy ℝ ∞ h)
    (hF : F =ᶠ[𝓝 x] fun y : cZ => h (acJ g₀ ‖y‖))
    (v : cZ) :
    mvfderiv (𝓡 3) F x v = deriv h (acJ g₀ ‖x‖) *
      mvfderiv (𝓡 3) (fun y : cZ => acJ g₀ ‖y‖) x v := by
  rw [fWN, fWN, hF.fderiv_eq]
  apply jSv
  · exact ((bGb g₀).contDiffAt.comp x
      (contDiffAt_norm ℝ hx)).differentiableAt (by simp)
  · exact hh.differentiable (by simp) _
theorem pCP (g₀ : k5)
    {x : cZ} (hx : x ≠ 0) {F : cZ → ℝ} {h : ℝ → ℝ}
    (hh : Qy ℝ ∞ h)
    (hF : F =ᶠ[𝓝 x] fun y : cZ => h (acJ g₀ ‖y‖))
    (v w : cZ) :
    g₀.connection.k8 F x v w =
      deriv h (acJ g₀ ‖x‖) *
        g₀.connection.k8 (fun y : cZ => acJ g₀ ‖y‖) x v w +
      deriv (deriv h) (acJ g₀ ‖x‖) *
        mvfderiv (𝓡 3) (fun y : cZ => acJ g₀ ‖y‖) x v *
        mvfderiv (𝓡 3) (fun y : cZ => acJ g₀ ‖y‖) x w := by
  let rho := fun y : cZ => acJ g₀ ‖y‖
  have jD {y : cZ} (hy : y ≠ 0) : Qj ℝ ∞ rho y :=
    (bGb g₀).contDiffAt.comp y (contDiffAt_norm ℝ hy)
  have dnH {y : cZ} (hy : y ≠ 0) : Qg ℝ rho y :=
    (jD hy).differentiableAt (by simp)
  have hh' := (contDiff_infty_iff_deriv.mp hh).2
  have hFs : Qj ℝ ∞ F x :=
    (hh.contDiffAt.comp x (jD hx)).congr_of_eventuallyEq hF
  have hDF (u : cZ) :
      fderiv ℝ F x u = deriv h (rho x) * fderiv ℝ rho x u := by
    rw [hF.fderiv_eq]
    exact jSv (dnH hx) (hh.differentiable (by simp) _) u
  have he : (fun y : cZ => fderiv ℝ F y w) =ᶠ[𝓝 x]
      (fun y => deriv h (rho y) * fderiv ℝ rho y w) := by
    filter_upwards [hF.fderiv (𝕜 := ℝ), isOpen_ne.mem_nhds hx] with y hy hy0
    rw [hy]
    exact jSv (dnH hy0) (hh.differentiable (by simp) _) w
  have hP : Qg ℝ (fun y => deriv h (rho y)) x :=
    (hh'.contDiffAt.comp x (jD hx)).differentiableAt (by simp)
  have hQ : Qg ℝ (fun y => fderiv ℝ rho y w) x :=
    (((jD hx).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const).differentiableAt (by simp)
  erw [lUE g₀ hFs v w]
  rw [he.fderiv_eq, hDF]
  erw [fderiv_fun_mul hP hQ]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [jSv (dnH hx) (hh'.differentiable (by simp) _) v]
  erw [lUE g₀ (jD hx) v w]
  simp only [fWN]
  change _ = deriv h (rho x) *
    (fderiv ℝ (fun y => fderiv ℝ rho y w) x v -
      fderiv ℝ rho x (g₀.connection.connection (fun _ => w) x v)) +
    deriv (deriv h) (rho x) * fderiv ℝ rho x v * fderiv ℝ rho x w
  ring
theorem xhX (g₀ : k5)
    {x : cZ} (hx : x ≠ 0) {F : cZ → ℝ} {h : ℝ → ℝ}
    (hh : Qy ℝ ∞ h)
    (hF : F =ᶠ[𝓝 x] fun y : cZ => h (acJ g₀ ‖y‖)) :
    g₀.metric.inner x (g₀.connection.gradient F x) (g₀.connection.gradient F x) =
      (deriv h (acJ g₀ ‖x‖)) ^ 2 := by
  let rho := fun y : cZ => acJ g₀ ‖y‖
  have hd : mvfderiv (𝓡 3) F x = deriv h (rho x) • mvfderiv (𝓡 3) rho x := by
    ext u
    exact lUF g₀ hx hh hF u
  have hg : g₀.connection.gradient F x =
      deriv h (rho x) • g₀.connection.gradient rho x := by
    unfold aO.gradient
    rw [hd, map_smul]
  rw [hg]
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [pCO g₀ hx]
  dsimp only [rho]
  ring
theorem xhY (g₀ : k5)
    (F : cZ → ℝ) (hFs : Qx (𝓡 3) 𝓘(ℝ, ℝ) ∞ F)
    (D' : aO (aHK g₀.metric (fun y => Real.exp (-2 * F y))
      (be1 hFs) (fun _ => Real.exp_pos _)))
    {x : cZ} (hx : x ≠ 0) {h : ℝ → ℝ} (hh : Qy ℝ ∞ h)
    (hF : F =ᶠ[𝓝 x] fun y : cZ => h (acJ g₀ ‖y‖))
    (v w : cZ)
    (hvv : g₀.metric.inner x v v = 1) (hww : g₀.metric.inner x w w = 1)
    (hvw : g₀.metric.inner x v w = 0) :
    let rho := fun y : cZ => acJ g₀ ‖y‖
    let b := (mvfderiv (𝓡 3) rho x v) ^ 2 + (mvfderiv (𝓡 3) rho x w) ^ 2
    let z := (2 * anU g₀ ‖x‖ +
      ‖x‖ * deriv (anU g₀) ‖x‖) /
        (2 * ‖x‖ * anU g₀ ‖x‖ * aEe g₀ ‖x‖)
    D'.oH x v w = Real.exp (2 * F x) *
      (g₀.connection.oH x v w + deriv h (rho x) * z * (2 - b) +
        deriv (deriv h) (rho x) * b + (deriv h (rho x)) ^ 2 * (b - 1)) := by
  dsimp only
  rw [gm2 g₀.metric g₀.connection F hFs D'
    x v w hvv hww hvw]
  rw [pCP g₀ hx hh hF,
    pCP g₀ hx hh hF,
    lUF g₀ hx hh hF,
    lUF g₀ hx hh hF,
    xhX g₀ hx hh hF,
    pCN g₀ hx,
    pCN g₀ hx, hvv, hww]
  ring
end PoincareMT.adY
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
open Filter
namespace PoincareMT.adY
theorem xje {n : ℕ} {M : Type*} [Qc M]
    [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    [T3Space M] (g : RiemannianMetric n M) (hcomplete : mC g)
    (u : ℕ → M)
    (hu : ∀ epsilon : ℝ≥0∞, 0 < epsilon →
      ∃ N : ℕ, ∀ m ≥ N, ∀ k ≥ N, g.edist (u m) (u k) < epsilon) :
    ∃ x : M, Tendsto u atTop (𝓝 x) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Jc (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous,
      fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let : CompleteSpace M := hcomplete
  exact cauchySeq_tendsto_of_complete (EMetric.cauchySeq_iff.mpr hu)
theorem xjf (g₀ : k5) :
    ¬ BddAbove (Set.range (fun n : ℕ => acJ g₀ (n : ℝ))) := by
  intro hbounded
  have hmono : Monotone (fun n : ℕ => acJ g₀ (n : ℝ)) :=
    (aRr g₀).monotone.comp (fun _ _ h => Nat.cast_le.mpr h)
  have dM2 : CauchySeq (fun n : ℕ => acJ g₀ (n : ℝ)) :=
    (tendsto_atTop_ciSup hmono hbounded).cauchySeq
  have mJ : ∀ epsilon : ℝ≥0∞, 0 < epsilon →
      ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
        g₀.metric.edist (at7 (m : ℝ)) (at7 (n : ℝ)) < epsilon := by
    intro epsilon hepsilon
    obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.mp dM2 epsilon hepsilon
    refine ⟨N, fun m hm n hn => ?_⟩
    exact (xjd g₀ _ _).trans_lt (hN m hm n hn)
  obtain ⟨x, hx⟩ := xje g₀.metric g₀.complete
    (fun n : ℕ => at7 (n : ℝ)) mJ
  have amE : Tendsto (fun n : ℕ => (n : ℝ)) atTop (𝓝 (x 0)) := by
    have hc : Qs (fun y : cZ => y 0) :=
      PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0
    simpa [Function.comp_def, at7] using hc.continuousAt.tendsto.comp hx
  exact not_tendsto_nhds_of_tendsto_atTop
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop) _ amE
theorem xjg (g₀ : k5) :
    ¬ BddAbove (Set.range (acJ g₀)) := by
  rintro ⟨B, hB⟩
  apply xjf g₀
  refine ⟨B, ?_⟩
  rintro y ⟨n, rfl⟩
  exact hB ⟨(n : ℝ), rfl⟩
theorem gGj (g₀ : k5) :
    Tendsto (acJ g₀) atTop atTop :=
  tendsto_atTop_atTop_of_monotone' (aRr g₀).monotone
    (xjg g₀)
end PoincareMT.adY
end
section
open scoped Manifold ContDiff Bundle RealInnerProductSpace
namespace PoincareMT.adY
theorem xjk (g₀ : k5)
    (x : cZ) (hx : x ≠ 0) (v : cZ) :
    ai8 g₀ ‖x‖ * (inner ℝ (‖x‖⁻¹ • x) v) ^ 2 ≤
      g₀.metric.inner x v v := by
  have hu : ‖‖x‖⁻¹ • x‖ = 1 := by simp [norm_smul, norm_ne_zero_iff.mpr hx]
  have hc := real_inner_mul_inner_self_le (‖x‖⁻¹ • x) v
  rw [real_inner_self_eq_norm_sq, hu, one_pow, one_mul] at hc
  have hnonneg := mul_nonneg (brm g₀ ‖x‖).le
    (sub_nonneg.mpr hc)
  rw [iuF g₀ x hx v v]
  nlinarith
theorem xjl (g₀ : k5)
    (x : cZ) (hx : x ≠ 0) (v : cZ) :
    |aEe g₀ ‖x‖ * inner ℝ (‖x‖⁻¹ • x) v| ≤ g₀.metric.cV x v := by
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [sq_abs, mul_pow, aEe, Real.sq_sqrt (az8 g₀ ‖x‖).le]
  change ai8 g₀ ‖x‖ * _ ≤ (Real.sqrt (g₀.metric.inner x v v)) ^ 2
  rw [Real.sq_sqrt (dMy g₀.metric x v)]
  exact xjk g₀ x hx v
theorem pDz {gamma : ℝ → cZ} {v : cZ}
    {t : ℝ} (kN : Ql gamma v t) (hne : gamma t ≠ 0) :
    Ql (fun s => ‖gamma s‖) (inner ℝ (‖gamma t‖⁻¹ • gamma t) v) t := by
  have h := kN.norm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  convert! h using 1
  rw [real_inner_smul_left]
  field_simp
theorem fUL (g₀ : k5)
    {gamma : ℝ → cZ} {v : cZ} {t : ℝ}
    (kN : Ql gamma v t) (hne : gamma t ≠ 0) :
    Ql (fun s => acJ g₀ ‖gamma s‖)
      (aEe g₀ ‖gamma t‖ * inner ℝ (‖gamma t‖⁻¹ • gamma t) v) t := by
  simpa only [Function.comp_def] using
    (bGj g₀ ‖gamma t‖).comp t (pDz kN hne)
theorem pDv (g₀ : k5)
    {gamma : ℝ → cZ} {t : ℝ}
    (kN : Qg ℝ gamma t) (hne : gamma t ≠ 0) :
    ‖deriv (fun s => acJ g₀ ‖gamma s‖) t‖ ≤
      dcQ g₀.metric gamma t := by
  rw [(fUL g₀ kN.hasDerivAt hne).deriv, Real.norm_eq_abs]
  change _ ≤ g₀.metric.cV (gamma t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) gamma t 1)
  rw [mfderiv_eq_fderiv]
  exact xjl g₀ (gamma t) hne (deriv gamma t)
end PoincareMT.adY
end
section
open Set Filter
open scoped ENNReal Topology
universe u
namespace PoincareMT.M32
noncomputable def pQv
    {S : aew.{u}} {k : ℕ} {A T T' B eta : ℝ}
    (e : aJN S k A T B eta) (h : T' ≤ T) :
    aJN S k A T' B eta := by
  have hI : Icc (-T') 0 ⊆ Icc (-T) 0 := Icc_subset_Icc (neg_le_neg h) le_rfl
  exact {
    embedding := iyH e.embedding hI
    aL2 := fun hs x hx => e.aL2 (hI hs) x hx
    apC := fun s hs x hx => e.apC s (hI hs) x hx
    bA1 := fun s hs x hx => e.bA1 s (hI hs) x hx }
theorem xVA
    (S : aew.{u}) {T B : ℝ} (hT : 0 < T) (hB : 0 ≤ B)
    (hcompact : bT0 S)
    (z9 : ∃ rho v : ℝ, 0 < rho ∧ 0 < v ∧ ∀ᶠ k in atTop,
      ENNReal.ofReal (v / (Real.sqrt (S.scale k)) ^ 3) ≤
        m7 ((S.flow k).metric (S.base k).1) (S.aj2 k rho))
    (aAA : ∀ A : ℝ, 0 < A → ∀ eta : ℝ, 0 < eta → ∀ᶠ k in atTop,
      Nonempty (aJN S k A T B eta)) :
    ddw S (ENNReal.ofReal T) where
  cSP := ENNReal.ofReal_pos.mpr hT
  bXL := hcompact
  lW6 := z9
  cylinders t _ht hbelow := by
    have htT : t ≤ T := (ENNReal.ofReal_lt_ofReal_iff hT).mp hbelow |>.le
    refine ⟨B, hB, ?_⟩
    intro A hA eta jh
    exact (aAA A hA eta jh).mono fun _ hk =>
      hk.map fun e => pQv e htT
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff RealInnerProductSpace EuclideanSpace
namespace PoincareMT.nD
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
noncomputable def bwb : E3 →L[ℝ] E2 :=
  (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 0 1) +
    (EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 1 1)
theorem gFx (x : E3) :
    bwb x = WithLp.toLp 2 ![x 0, x 1] := by
  ext i
  fin_cases i <;> simp [bwb]
theorem ps5 (x : E3) :
    ‖bwb x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [gFx]
theorem wVR (u v : E3) :
    inner ℝ (bwb u) (bwb v) = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, gFx]
  ring
noncomputable def b6N (q : aZ) (x : E3) : amy :=
  ((chartAt E2 q).symm (bwb x), x 2)
theorem irw (q : aZ) :
    Qx (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (b6N q) := by
  exact ((gFp (n := 2) q).comp
    bwb.contDiff.contMDiff).prodMk
    (EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ).contDiff.contMDiff
theorem gFs (q : aZ) (x u : E3) :
    mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (b6N q) x u =
      (mfderiv (𝓡 2) (𝓡 2) (chartAt E2 q).symm
        (bwb x) (bwb u), u 2) := by
  have hh0 : Qx (𝓡 3) (𝓡 2) ∞ bwb :=
    bwb.contDiff.contMDiff
  have hh := hh0.mdifferentiable (by simp)
  have hs := (gFp (n := 2) (m := ∞) q).mdifferentiable (by simp)
  have ha0 : Qx (𝓡 3) 𝓘(ℝ, ℝ) ∞ (EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ) :=
    (EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ).contDiff.contMDiff
  have ha := ha0.mdifferentiable (by simp)
  have hc := mfderiv_comp x (hs (bwb x)) (hh x)
  rw [mfderiv_eq_fderiv, bwb.fderiv] at hc
  change mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ))
    (fun y => (((chartAt E2 q).symm ∘ bwb) y, EuclideanSpace.proj 2 y)) x u = _
  rw [mfderiv_prodMk ((hs _).comp x (hh x)) (ha x)]
  change (mfderiv (𝓡 3) (𝓡 2) ((chartAt E2 q).symm ∘ bwb) x u,
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ) x u) = _
  rw [hc, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
  rfl
theorem psJ (q : aZ) (t : ℝ)
    (x u v : E3) :
    cST t (b6N q x)
      (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (b6N q) x u)
      (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (b6N q) x v) =
        btP (2 * (1 - t)) x u v := by
  rw [gFs, gFs]
  change 2 * (1 - t) *
    @inner ℝ E3 _
      (mfderiv (𝓡 2) (𝓡 3) (fun z : aZ => z.1)
        ((chartAt E2 q).symm (bwb x))
        (mfderiv (𝓡 2) (𝓡 2) (chartAt E2 q).symm
          (bwb x) (bwb u)))
      (mfderiv (𝓡 2) (𝓡 3) (fun z : aZ => z.1)
        ((chartAt E2 q).symm (bwb x))
        (mfderiv (𝓡 2) (𝓡 2) (chartAt E2 q).symm
          (bwb x) (bwb v))) + u 2 * v 2 = _
  rw [jPZ, wVR,
    ewc]
  have hd : ‖bwb x‖ ^ 2 + 4 = bTR x := by
    rw [ps5]
    dsimp only [bTR]
    ring
  rw [hd]
  simp only [cno, mul_assoc]
variable {g : RiemannianMetric 3 cZ}
noncomputable def bJu (e : ahQ g)
    (q : aZ) (x : E3) : cZ :=
  e.coordinate (b6N q x)
theorem lO6 (e : ahQ g)
    (q : aZ) {x : E3} (hx : 0 < x 2) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (bJu e q) x :=
  (dp6 e hx).comp x (irw q x)
theorem wVS (e : ahQ g)
    (q : aZ) {x : E3} (hx : 0 < x 2) (u : E3) :
    mfderiv (𝓡 3) (𝓡 3) (bJu e q) x u =
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e.coordinate (b6N q x)
        (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (b6N q) x u) := by
  have hc := mfderiv_comp x
    ((dp6 e hx).mdifferentiableAt (by simp))
    ((irw q x).mdifferentiableAt (by simp))
  exact congrArg (fun L => L u) hc
theorem pvm (e : ahQ g)
    (q : aZ) {x : E3} (hx : 2 < x 2) (u : E3) :
    fderiv ℝ (ax0 e) (bJu e q x)
      (mfderiv (𝓡 3) (𝓡 3) (bJu e q) x u) = u 2 := by
  rw [wVS e q (by linarith)]
  change fderiv ℝ (ax0 e) (e.coordinate (b6N q x))
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e.coordinate (b6N q x)
      (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (b6N q) x u)) = _
  rw [lPe e hx, gFs]
theorem jP3 (e : ahQ g)
    (q : aZ) (t : ℝ) {x : E3} (hx : 2 < x 2) (u v : E3) :
    (cJF e t).inner (bJu e q x)
      (mfderiv (𝓡 3) (𝓡 3) (bJu e q) x u)
      (mfderiv (𝓡 3) (𝓡 3) (bJu e q) x v) =
        btP (2 * (1 - bTV t)) x u v := by
  have hc := mfderiv_comp x
    ((dp6 e (by change 0 < x 2; linarith)).mdifferentiableAt
      (by simp))
    ((irw q x).mdifferentiableAt (by simp))
  change mfderiv (𝓡 3) (𝓡 3) (bJu e q) x = _ at hc
  rw [hc]
  change (cJF e t).inner (e.coordinate (b6N q x))
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e.coordinate (b6N q x)
      (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (b6N q) x u))
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e.coordinate (b6N q x)
      (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (b6N q) x v)) = _
  rw [lPf e t hx]
  exact psJ q (bTV t) x u v
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
namespace PoincareMT.nD
local notation "E3" => EuclideanSpace ℝ (Fin 3)
noncomputable def dc3 (x u v : E3) : E3 :=
  WithLp.toLp 2
    ![cBX 0 x * (u 0 * v 0 - u 1 * v 1) +
        cBX 1 x * (u 1 * v 0 + u 0 * v 1),
      cBX 1 x * (u 1 * v 1 - u 0 * v 0) +
        cBX 0 x * (u 0 * v 1 + u 1 * v 0), 0]
theorem wU8 (b : ℝ) (x u v w : E3) :
    2 * btP b x (dc3 x u v) w =
      fderiv ℝ (fun y => btP b y v w) x u +
      fderiv ℝ (fun y => btP b y w u) x v -
      fderiv ℝ (fun y => btP b y u v) x w := by
  rw [lO7, lO7,
    lO7, ewc]
  simp [dc3]
  ring
theorem wU9 (x u v w : E3) :
    dc3 x u (dc3 x v w) =
      dc3 x v (dc3 x u w) := by
  ext i
  fin_cases i <;> simp [dc3] <;> ring
theorem wVa {b : ℝ} (hb : 0 < b)
    (D : aO (dEl b hb)) (x u v : E3) :
    D.connection (fun _ => v) x u = dc3 x u v := by
  apply ((dEl b hb).akx x).injective
  ext w
  have hk := D.bZK x u v w
  change 2 * btP b x (D.connection (fun _ => v) x u) w =
    fderiv ℝ (fun y => btP b y v w) x u +
      fderiv ℝ (fun y => btP b y w u) x v -
      fderiv ℝ (fun y => btP b y u v) x w at hk
  have he := wU8 b x u v w
  change btP b x (D.connection (fun _ => v) x u) w =
    btP b x (dc3 x u v) w
  linarith only [hk, he]
theorem wVb {b : ℝ} (hb : 0 < b)
    (D : aO (dEl b hb)) (u v : E3) :
    D.aeZ u v = fun x => dc3 x u v :=
  funext (fun x => wVa hb D x u v)
end PoincareMT.nD
end
section
open Set Topology Filter Poincare.Gluing
open scoped Manifold ContDiff
namespace PoincareMT.nD
variable {g : RiemannianMetric 3 cZ}
noncomputable def eUh (e : ahQ g)
    {L : ℝ} (hL : 1 < L) :
    let := bTW e hL
    let := dEE e hL
    RiemannianMetric 3 (bAY e L) := by
  let := bTW e hL
  let := dEE e hL
  exact g.atF Subtype.val
    (lQt e hL)
theorem lQJ (e : ahQ g)
    {L : ℝ} (hL : 1 < L) :
    let := bTW e hL
    let := dEE e hL
    ∀ (x : bAY e L) (u v : Qb (𝓡 3) x),
      (eUh e hL).inner x u v = g.inner (x : cZ)
        (mfderiv (𝓡 3) (𝓡 3) Subtype.val x u)
        (mfderiv (𝓡 3) (𝓡 3) Subtype.val x v) := by
  dsimp only
  intro x u v
  rfl
set_option backward.isDefEq.respectTransparency false in
theorem pxa (e : ahQ g)
    {L : ℝ} (hL : 1 < L) :
    let := bTW e hL
    ∀ (x : bAY e L) (_hx : x ∈ (bTX e hL).source)
      (u : Qb (𝓡 3) x),
      mfderiv (𝓡 3) (𝓡 3) Subtype.val (bTX e hL x)
        (mfderiv (𝓡 3) (𝓡 3) (bTX e hL) x u) =
      mfderiv (𝓡 3) (𝓡 3) (cB3 e (2 * L)) (x : cZ)
        (mfderiv (𝓡 3) (𝓡 3) Subtype.val x u) := by
  let := bTW e hL
  dsimp only
  intro x hx u
  have hxval : (x : cZ) ∈ cbX e L := by
    simpa only [gGc, mem_preimage] using hx
  have heq : ((Subtype.val : bAY e L → cZ) ∘
      bTX e hL) =ᶠ[𝓝 x]
      cB3 e (2 * L) ∘ Subtype.val := by
    filter_upwards [(bTX e hL).open_source.mem_nhds hx] with y hy
    exact gGd e hL
      (by simpa only [gGc, mem_preimage] using hy)
  have hi := (lQt e hL).mdifferentiable (by simp)
  have hr := ((pwV e hL).contMDiffAt
    ((bTX e hL).open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have ha := ((jQz e hL).contMDiffAt
    ((lQy e hL).mem_nhds hxval)).mdifferentiableAt (by simp)
  have hd := heq.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3)
  rw [mfderiv_comp x (hi _) hr, mfderiv_comp x ha (hi x)] at hd
  exact congrArg (fun A : cZ →L[ℝ] cZ => A u) hd
set_option backward.isDefEq.respectTransparency false in
theorem pw8 (e : ahQ g)
    {L : ℝ} (hL : 1 < L) :
    let := bTW e hL
    let := dEE e hL
    ∀ (x : bAY e L) (_hx : x ∈ (bTX e hL).source)
      (u v : Qb (𝓡 3) x),
      (eUh e hL).inner x u v =
      (eUh e hL).inner (bTX e hL x)
        (mfderiv (𝓡 3) (𝓡 3) (bTX e hL) x u)
        (mfderiv (𝓡 3) (𝓡 3) (bTX e hL) x v) := by
  let := bTW e hL
  let := dEE e hL
  dsimp only
  intro x hx u v
  have hxval : (x : cZ) ∈ cbX e L := by
    simpa only [gGc, mem_preimage] using hx
  rw [lQJ, lQJ,
    pxa e hL x hx,
    pxa e hL x hx,
    gGd e hL hxval]
  obtain ⟨z, hz, hxz⟩ := hxval
  have nW : L - 1 < z.2 := hz.2.1
  have apz : z.2 < L + 1 := hz.2.2
  rw [← hxz]
  exact w0G e (2 * L) (by linarith) (by linarith) _ _
theorem pxb (e : ahQ g)
    {L : ℝ} (hL : 1 < L) :
    let := bP4 e hL
    bK7 (fun _ : Bool => bjs e (L + 1))
      (fun _ => bMA e (show 0 ≤ L + 1 by linarith))
      (bGg e hL) (fun _ => eUh e hL) := by
  let := bP4 e hL
  let := bTW e hL
  let := dEE e hL
  dsimp only [bK7]
  intro i j x hx u v
  by_cases hij : i = j
  · subst j
    rw [(bGg e hL).self]
    change (eUh e hL).inner x u v =
      (eUh e hL).inner x
        (mfderiv (𝓡 3) (𝓡 3) id x u) (mfderiv (𝓡 3) (𝓡 3) id x v)
    rw [mfderiv_id]
    rfl
  · have ht : (bGg e hL).transition i j = bTX e hL :=
      ir1 _ _ hij
    rw [ht] at hx ⊢
    exact pw8 e hL x hx u v
noncomputable def dEC (e : ahQ g)
    {L : ℝ} (hL : 1 < L) : RiemannianMetric 3 (bJv e hL) := by
  let := bP4 e hL
  exact bof (fun _ : Bool => bjs e (L + 1))
    (fun _ => bMA e (show 0 ≤ L + 1 by linarith))
    (bGg e hL) (gF9 e hL)
    (fun _ => eUh e hL) (pxb e hL)
theorem w02 (e : ahQ g)
    {L : ℝ} (hL : 1 < L) (i : Bool) :
    let := bTW e hL
    ∀ (x : bAY e L) (u v : Qb (𝓡 3) x),
      g.inner (x : cZ)
        (mfderiv (𝓡 3) (𝓡 3) Subtype.val x u)
        (mfderiv (𝓡 3) (𝓡 3) Subtype.val x v) =
      (dEC e hL).inner ((bGg e hL).include i x)
        (mfderiv (𝓡 3) (𝓡 3) ((bGg e hL).include i) x u)
        (mfderiv (𝓡 3) (𝓡 3) ((bGg e hL).include i) x v) := by
  let := bTW e hL
  let := bP4 e hL
  dsimp only
  intro x u v
  exact faR (fun _ : Bool => bjs e (L + 1))
    (fun _ => bMA e (show 0 ≤ L + 1 by linarith))
    (bGg e hL) (gF9 e hL)
    (fun _ => eUh e hL) (pxb e hL) i x u v
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.d9
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} (N : d9 g)
theorem jPK
    {A : ℝ} (hA : 0 ≤ A)
    (oM : ∀ x ∈ N.carrier, ∀ v : Qb (𝓡 3) x,
      |(mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) N.dD x v).2| ≤
        A * g.cV x v)
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : Qd 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc a b))
    (hmem : MapsTo γ (Icc a b) N.carrier) :
    ENNReal.ofReal |(N.dD (γ b)).2 - (N.dD (γ a)).2| ≤
      ENNReal.ofReal A * g.pathELength γ a b := by
  have hi : Qd 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) 1
      (N.dD ∘ γ) (Icc a b) :=
    (N.afX.of_le (by simp)).comp hγ hmem
  have hη : Qd 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1
      (Prod.snd ∘ (N.dD ∘ γ)) (Icc a b) :=
    contMDiff_snd.comp_contMDiffOn hi
  apply g.puu hab hA hη
  intro t ht
  have ht' : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
  have hγd := ((hγ t ht').contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt
    (by simp)
  have hid := ((N.afX (γ t) (hmem ht')).contMDiffAt
    (N.rO.mem_nhds (hmem ht'))).mdifferentiableAt (by simp)
  rw [mfderiv_comp_apply t mdifferentiableAt_snd (hid.comp t hγd), mfderiv_snd]
  change |(mfderiv 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ))
    (N.dD ∘ γ) t 1).2| ≤ _
  rw [mfderiv_comp_apply t hid hγd]
  exact oM (γ t) (hmem ht') _
theorem lOy {z t : ℝ}
    (hz : z ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (ht : t ∈ Icc (0 : ℝ) 1) :
    t * z ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
  have hzero : (0 : ℝ) ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    exact ⟨neg_neg_of_pos (inv_pos.mpr N.epsilon_pos), inv_pos.mpr N.epsilon_pos⟩
  have h := convex_Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ hzero hz
    (sub_nonneg.mpr ht.2) ht.1 (by ring : 1 - t + t = 1)
  simpa only [smul_eq_mul, mul_zero, zero_add] using h
theorem wTf (q : aZ) {z : ℝ}
    (hz : z ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    Qd 𝓘(ℝ, ℝ) (𝓡 3) ∞
      (fun t : ℝ => N.cO (q, t * z)) (Icc (0 : ℝ) 1) := by
  have hs : Qy ℝ ∞ (fun t : ℝ => t * z) := contDiff_id.mul contDiff_const
  apply N.acz.comp
    ((contMDiff_const.prodMk hs.contMDiff).contMDiffOn)
  intro t ht
  exact ⟨mem_univ _, N.lOy hz ht⟩
theorem wTg (he : N.epsilon ≤ 1 / 8)
    (q : aZ) {z : ℝ} (hz : z ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    g.pathELength (fun t : ℝ => N.cO (q, t * z)) 0 1 ≤
      ENNReal.ofReal ((5 / 4 : ℝ) * N.scale * |z|) := by
  let η : ℝ → e8 := fun t => (q, t * z)
  have hs : Qy ℝ ∞ (fun t : ℝ => t * z) := contDiff_id.mul contDiff_const
  have hη : Qx 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ η :=
    contMDiff_const.prodMk hs.contMDiff
  have oM (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      g.cV (N.cO (η t))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (N.cO ∘ η) t 1) ≤
      (5 / 4 : ℝ) * N.scale * |z| := by
    have htN := N.lOy hz ht
    have hm := ((N.acz (η t) ⟨mem_univ _, htN⟩).contMDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, htN⟩)).mdifferentiableAt
        (by simp)
    have hdt : mfderiv 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) η t 1 = (0, z) := by
      have hd : Ql (fun u : ℝ => u * z) z t := by
        convert! (hasDerivAt_id t).mul_const z using 1
        simp
      have hc : Qz 𝓘(ℝ, ℝ) (𝓡 2) (fun _ : ℝ => q) t :=
        mdifferentiableAt_const
      change mfderiv 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ))
        (fun t : ℝ => (q, t * z)) t 1 = _
      rw [mfderiv_prodMk hc hd.differentiableAt.mdifferentiableAt, mfderiv_const,
        mfderiv_eq_fderiv]
      change (0, fderiv ℝ (fun u : ℝ => u * z) t 1) = (0, z)
      rw [hd.hasFDerivAt.fderiv]
      simp
    rw [mfderiv_comp_apply t hm (hη.mdifferentiableAt (by simp)), hdt]
    exact N.wTh he htN z
  rw [g.aUb]
  calc
    _ ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal ((5 / 4 : ℝ) * N.scale * |z|) := by
      apply setLIntegral_mono' measurableSet_Icc
      intro t ht
      exact ENNReal.ofReal_le_ofReal (oM t ht)
    _ = _ := by simp
end PoincareMT.d9
end
section
open Set
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.d9
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} (N : d9 g)
theorem jPI {epsilon c : ℝ}
    (hdom : Ioo (-epsilon⁻¹ + c) (epsilon⁻¹ + c) ⊆
      Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    {z : e8} (hz : z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹) :
    N.cO (z.1, z.2 + c) ∈ N.region (-epsilon⁻¹ + c) (epsilon⁻¹ + c) := by
  have hs : z.2 + c ∈ Ioo (-epsilon⁻¹ + c) (epsilon⁻¹ + c) :=
    ⟨by linarith [hz.1], by linarith [hz.2]⟩
  refine ⟨N.a4z (hdom hs), ?_⟩
  rw [N.cnq (hdom hs)]
  exact hs
theorem wS7 {epsilon c : ℝ}
    (hdom : Ioo (-epsilon⁻¹ + c) (epsilon⁻¹ + c) ⊆
      Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    Qd ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      (fun z : e8 => N.cO (z.1, z.2 + c))
      (univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹) := by
  apply N.acz.comp
    (contMDiff_fst.prodMk (contMDiff_snd.add contMDiff_const)).contMDiffOn
  intro z hz
  change (z.1, z.2 + c) ∈ univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹
  exact ⟨mem_univ _, hdom ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
noncomputable def wS5 {epsilon c : ℝ}
    (hdom : Ioo (-epsilon⁻¹ + c) (epsilon⁻¹ + c) ⊆
      Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    axX epsilon ≃ₜ N.region (-epsilon⁻¹ + c) (epsilon⁻¹ + c) := by
  have hinv (x : N.region (-epsilon⁻¹ + c) (epsilon⁻¹ + c)) :
      (N.dD x).2 - c ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ := by
    constructor <;> linarith [x.property.2.1, x.property.2.2]
  have hmap : Qs (fun z : axX epsilon =>
      N.cO (z.1, (z.2 : ℝ) + c)) :=
    (N.acz.continuousOn).comp_continuous
      (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).add continuous_const))
      (fun z => ⟨mem_univ _, hdom
        ⟨by linarith [z.2.property.1], by linarith [z.2.property.2]⟩⟩)
  have dcX : Qs (fun x : N.region (-epsilon⁻¹ + c) (epsilon⁻¹ + c) =>
      N.dD (x : M)) :=
    N.afX.continuousOn.comp_continuous continuous_subtype_val
      (fun x => x.property.1)
  refine {
    toFun := fun z => ⟨N.cO (z.1, (z.2 : ℝ) + c),
      N.jPI hdom (z := (z.1, (z.2 : ℝ))) z.2.property⟩
    invFun := fun x => ((N.dD x).1,
      ⟨(N.dD x).2 - c, hinv x⟩)
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := hmap.subtype_mk _
    continuous_invFun := dcX.fst.prodMk ((dcX.snd.sub continuous_const).subtype_mk _)
  }
  · intro z
    have hz := N.cnq
      (z := (z.1, (z.2 : ℝ) + c))
      (hdom ⟨by linarith [z.2.property.1], by linarith [z.2.property.2]⟩)
    apply _root_.Prod.ext
    · exact congrArg (fun y : e8 => y.1) hz
    · apply Subtype.ext
      exact (congrArg (fun y : e8 => y.2 - c) hz).trans (add_sub_cancel_right _ _)
  · intro x
    apply Subtype.ext
    dsimp only
    rw [sub_add_cancel]
    exact N.aif x.property.1
variable {X : Type v} [Qc X]
noncomputable def wS6 (e : Qn M X)
    {epsilon c : ℝ}
    (hsource : N.region (-epsilon⁻¹ + c) (epsilon⁻¹ + c) ⊆ e.source) :
    N.region (-epsilon⁻¹ + c) (epsilon⁻¹ + c) ≃ₜ
      e '' N.region (-epsilon⁻¹ + c) (epsilon⁻¹ + c) := by
  have hinv (y : e '' N.region (-epsilon⁻¹ + c) (epsilon⁻¹ + c)) :
      e.symm y ∈ N.region (-epsilon⁻¹ + c) (epsilon⁻¹ + c) := by
    obtain ⟨x, hx, heq⟩ := y.property
    rw [← heq, e.left_inv (hsource hx)]
    exact hx
  have htarget : e '' N.region (-epsilon⁻¹ + c) (epsilon⁻¹ + c) ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hsource hx)
  refine {
    toFun := fun x => ⟨e x, mem_image_of_mem e x.property⟩
    invFun := fun y => ⟨e.symm y, hinv y⟩
    left_inv := fun x => Subtype.ext (e.left_inv (hsource x.property))
    right_inv := fun y => Subtype.ext (e.right_inv (htarget y.property))
    continuous_toFun := (e.continuousOn.comp_continuous continuous_subtype_val
      (fun x => hsource x.property)).subtype_mk _
    continuous_invFun := (e.symm.continuousOn.comp_continuous continuous_subtype_val
      (fun y => htarget y.property)).subtype_mk _
  }
end PoincareMT.d9
end
section
open Set Filter
open scoped Manifold ContDiff Topology
open Poincare.Analysis.Calculus
namespace PoincareMT.nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
theorem wOV (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (delta : ℝ), 0 < delta →
      ∀ (B : abl), acF delta 0 B →
      m ≤ Nat.floor delta⁻¹ → ∀ (q : aZ) (s : ℝ),
      s ∈ Ioo (-delta⁻¹) delta⁻¹ → ∀ j ≤ m, ∀ a b : Fin 3,
      ‖iteratedFDeriv ℝ j (fun y =>
        vh B (chartAt E₂ q) y a b -
          ab6 0 (chartAt E₂ q) y a b) (0, s)‖ ≤ K * delta := by
  obtain ⟨C, hC, hbound⟩ := irF m
  refine ⟨C * (Real.sqrt ((1 / 2 : ℝ) ^ (2 + m)))⁻¹, by positivity, ?_⟩
  intro delta hdelta B hB hm q s hs j hj a b
  have heq : Real.sqrt (delta ^ 2 / (1 / 2 : ℝ) ^ (2 + m)) =
      delta * (Real.sqrt ((1 / 2 : ℝ) ^ (2 + m)))⁻¹ := by
    rw [Real.sqrt_div (sq_nonneg delta), Real.sqrt_sq hdelta.le, div_eq_mul_inv]
  have h := hbound delta B hB hm q s hs j hj a b
  rw [aVm, heq] at h
  exact h.trans_eq (by ring)
theorem wSC
    (B : abl) (q : aZ) (s c beta : ℝ)
    (j : ℕ) (a b : Fin 3) {A G : ℝ}
    (hB : Qj ℝ ∞ (fun y =>
      vh B (chartAt E₂ q) y a b) (0, s + c))
    (yJ : ‖iteratedFDeriv ℝ j (fun y =>
      vh B (chartAt E₂ q) y a b -
        ab6 0 (chartAt E₂ q) y a b) (0, s + c)‖ ≤ A)
    (oq : ‖iteratedFDeriv ℝ j (fun y =>
      ab6 0 (chartAt E₂ q) y a b) (0, s)‖ ≤ G) :
    ‖iteratedFDeriv ℝ j (fun y => vh
        (fun z v w => beta * cS8 c B z v w) (chartAt E₂ q) y a b -
          ab6 0 (chartAt E₂ q) y a b) (0, s)‖ ≤
      |beta| * A + |beta - 1| * G := by
  let E : n6 → ℝ := fun y =>
    vh B (chartAt E₂ q) (y + (0, c)) a b -
      ab6 0 (chartAt E₂ q) (y + (0, c)) a b
  let H : n6 → ℝ := fun y =>
    ab6 0 (chartAt E₂ q) y a b
  have hE : Qj ℝ ∞ E (0, s) := by
    have hf : Qj ℝ ∞ (fun y =>
        vh B (chartAt E₂ q) y a b -
          ab6 0 (chartAt E₂ q) y a b)
        ((0, s) + (0, c) : n6) := by
      simpa only [Prod.mk_add_mk, add_zero] using
        hB.sub (dT4 0 q a b).contDiffAt
    exact hf.comp (0, s) (contDiffAt_id.add contDiffAt_const)
  have hH : Qj ℝ ∞ H (0, s) :=
    (dT4 0 q a b).contDiffAt
  have hEj : ‖iteratedFDeriv ℝ j E (0, s)‖ ≤ A := by
    have he := iteratedFDeriv_comp_add_right (𝕜 := ℝ) j
      (f := fun y =>
      vh B (chartAt E₂ q) y a b -
        ab6 0 (chartAt E₂ q) y a b)
      (x := (0, s)) (0, c)
    have hh := congrArg norm he
    simp only [Prod.mk_add_mk, add_zero] at hh
    exact hh.le.trans yJ
  have abK (alpha : ℝ) (f : n6 → ℝ)
      (hf : Qj ℝ ∞ f (0, s)) {D : ℝ}
      (aDS : ‖iteratedFDeriv ℝ j f (0, s)‖ ≤ D) :
      ‖iteratedFDeriv ℝ j (fun y => alpha * f y) (0, s)‖ ≤ |alpha| * D := by
    let L : ℝ →L[ℝ] ℝ := alpha • ContinuousLinearMap.id ℝ ℝ
    have h := L.norm_iteratedFDeriv_comp_left hf (by exact_mod_cast le_top : (j : ℕ∞ω) ≤ ∞)
    have hn : ‖L‖ = |alpha| := by simp [L, norm_smul, Real.norm_eq_abs]
    have heq : L ∘ f = fun y => alpha * f y := by rfl
    rw [heq, hn] at h
    exact h.trans (mul_le_mul_of_nonneg_left aDS (abs_nonneg _))
  have heq : (fun y => vh
      (fun z v w => beta * cS8 c B z v w) (chartAt E₂ q) y a b -
        ab6 0 (chartAt E₂ q) y a b) =
      fun y => beta * E y - (1 - beta) * H y := by
    funext y
    change beta * vh (cS8 c B)
      (chartAt E₂ q) y a b - H y = _
    rw [lOx]
    dsimp only [E, H]
    rw [eSD]
    ring
  rw [heq]
  apply (jPY j
    (contDiffAt_const.mul hE |>.of_le (by exact_mod_cast le_top))
    (contDiffAt_const.mul hH |>.of_le (by exact_mod_cast le_top))).trans
  have kJ := abK (1 - beta) H hH oq
  rw [abs_sub_comm 1 beta] at kJ
  exact add_le_add (abK beta E hE hEj) kJ
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
namespace d5
theorem ptU
    {n : ℕ} (C : d5 n) (gM : C.metric)
    (q : C.carrier) (t : ℝ) (p : Qa ℝ (Fin n))
    (hp :
      letI : Qc C.carrier := C.topologicalSpace
      letI : Qe (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
      p ∈ (extChartAt (𝓡 n) q).target)
    (gE : RiemannianMetric n (Qa ℝ (Fin n)))
    (h : ∀ᶠ x in 𝓝 p, ∀ a b : Fin n,
      gE.jd x (EuclideanSpace.basisFun (Fin n) ℝ a)
        (EuclideanSpace.basisFun (Fin n) ℝ b) =
      C.ahT q (fun _ y v w => C.aGK gM y v w) a b (t, x)) :
    letI : Qc C.carrier := C.topologicalSpace
    letI : Qe (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
    letI : Qf (𝓡 n) ∞ C.carrier := C.isManifold
    ∃ V : Set (Qa ℝ (Fin n)), IsOpen V ∧ p ∈ V ∧
      Qd (𝓡 n) (𝓡 n) ∞ (extChartAt (𝓡 n) q).symm V ∧
      ∀ x ∈ V, ∀ v w : Qb (𝓡 n) x,
        gE.inner x v w = gM.inner ((extChartAt (𝓡 n) q).symm x)
          (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) q).symm x v)
          (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) q).symm x w) := by
  let : Qc C.carrier := C.topologicalSpace
  let : Qe (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
  let : Qf (𝓡 n) ∞ C.carrier := C.isManifold
  let c := extChartAt (𝓡 n) q
  obtain ⟨V, hV, hVo, hpV⟩ := mem_nhds_iff.mp
    (inter_mem (extChartAt_target_mem_nhds' hp) h)
  refine ⟨V, hVo, hpV, ?_, ?_⟩
  · exact fun x hx => (contMDiffWithinAt_extChartAt_symm_target (n := ∞) q
      (hV hx).1).contMDiffAt (extChartAt_target_mem_nhds' (hV hx).1)
        |>.contMDiffWithinAt
  · intro x hx v w
    have hB : gE.jd x = gM.c7 c.symm x := by
      apply ContinuousLinearMap.coe_injective
      apply (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext
      intro a
      apply ContinuousLinearMap.coe_injective
      apply (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext
      exact (hV hx).2 a
    exact congrArg (fun B => B v w) hB
end d5
namespace abI
theorem ptV
    {J : Set ℝ} {L : akC.{u} J} {F : uO.{u}}
    {origin scale : ℝ} {K : Set ℝ} {U : Set L.rS.carrier}
    (e : abI F L.rS origin scale K U)
    (hU : IsOpen U) (q : L.rS.carrier)
    {s : ℝ} (hs : s ∈ K) (p : Qa ℝ (Fin 3))
    (hp : p ∈ (extChartAt (𝓡 3) q).target ∧ (extChartAt (𝓡 3) q).symm p ∈ U)
    (gE : RiemannianMetric 3 (Qa ℝ (Fin 3)))
    (h : ∀ᶠ x in 𝓝 p, ∀ a b : Fin 3,
      gE.jd x (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b) = azQ e q a b (s, x)) :
    ∃ V : Set (Qa ℝ (Fin 3)), IsOpen V ∧ p ∈ V ∧
      Qd (𝓡 3) (𝓡 3) ∞
        (e.forward s hs ∘ (extChartAt (𝓡 3) q).symm) V ∧
      ∀ x ∈ V, ∀ v w : Qb (𝓡 3) x,
        gE.inner x v w = scale *
          (F.metric (origin + s / scale)).inner
            ((e.forward s hs ∘ (extChartAt (𝓡 3) q).symm) x)
            (mfderiv (𝓡 3) (𝓡 3)
              (e.forward s hs ∘ (extChartAt (𝓡 3) q).symm) x v)
            (mfderiv (𝓡 3) (𝓡 3)
              (e.forward s hs ∘ (extChartAt (𝓡 3) q).symm) x w) := by
  let c := extChartAt (𝓡 3) q
  let f := e.forward s hs
  let W := c.target ∩ c.symm ⁻¹' U
  have hW : IsOpen W := (continuousOn_extChartAt_symm q).isOpen_inter_preimage
    (isOpen_extChartAt_target q) hU
  have hc (x : Qa ℝ (Fin 3)) (hx : x ∈ W) :
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ c.symm x :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) q hx.1).contMDiffAt
      (extChartAt_target_mem_nhds' hx.1)
  have hf (x : Qa ℝ (Fin 3)) (hx : x ∈ W) :
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ f (c.symm x) :=
    (e.aa6 s hs _ hx.2).contMDiffAt (hU.mem_nhds hx.2)
  have hd (x : Qa ℝ (Fin 3)) (hx : x ∈ W) :
      mfderiv (𝓡 3) (𝓡 3) (f ∘ c.symm) x =
        (mfderiv (𝓡 3) (𝓡 3) f (c.symm x)).comp
          (mfderiv (𝓡 3) (𝓡 3) c.symm x) :=
    mfderiv_comp x ((hf x hx).mdifferentiableAt (by simp))
      ((hc x hx).mdifferentiableAt (by simp))
  obtain ⟨V, hV, hVo, hpV⟩ := mem_nhds_iff.mp (inter_mem (hW.mem_nhds hp) h)
  refine ⟨V, hVo, hpV, ?_, ?_⟩
  · exact fun x hx => ((hf x (hV hx).1).comp x (hc x (hV hx).1)).contMDiffWithinAt
  · intro x hx v w
    have hB : gE.jd x =
        scale • (F.metric (origin + s / scale)).c7 (f ∘ c.symm) x := by
      apply ContinuousLinearMap.coe_injective
      apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
      intro a
      apply ContinuousLinearMap.coe_injective
      apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
      intro b
      change gE.jd x (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b) = _
      rw [(hV hx).2 a b]
      simp only [azQ, dif_pos hs]
      change _ = scale * (F.metric (origin + s / scale)).inner (f (c.symm x))
        (mfderiv (𝓡 3) (𝓡 3) (f ∘ c.symm) x (EuclideanSpace.basisFun (Fin 3) ℝ a))
        (mfderiv (𝓡 3) (𝓡 3) (f ∘ c.symm) x (EuclideanSpace.basisFun (Fin 3) ℝ b))
      rw [hd x (hV hx).1]
      rfl
    exact congrArg (fun B => B v w) hB
end abI
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
open scoped Manifold ContDiff
namespace PoincareMT.nD
universe u
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
noncomputable def bcE (D : aO g) (x : M) :
    Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x →L[ℝ]
      Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x :=
  Classical.choose (Proofs.M03.jHB D x)
theorem cuT (D : aO g) (x : M)
    (u v w : Qb (𝓡 n) x) :
    bcE D x u v w = D.curvature x u v w :=
  Classical.choose_spec (Proofs.M03.jHB D x) u v w
end PoincareMT.nD
end
section
set_option autoImplicit true
namespace PoincareMT.Proofs.M03.ap6
export PoincareMT.bY.Local.ap6 (evaluate)
end PoincareMT.Proofs.M03.ap6
namespace PoincareMT.Proofs.M03.ap6
export PoincareMT.bY.Local.ap6 (orders)
end PoincareMT.Proofs.M03.ap6
end
section
set_option autoImplicit true
namespace PoincareMT.M10
export PoincareMT.abG (cBa)
end PoincareMT.M10
end
section
set_option autoImplicit true
namespace PoincareMT.M13
export PoincareMT.Homothety (b4W)
end PoincareMT.M13
namespace PoincareMT.M13
export PoincareMT.Homothety (cGE)
end PoincareMT.M13
namespace PoincareMT.M13
export PoincareMT.Homothety (bgV)
end PoincareMT.M13
end
section
open scoped Manifold ContDiff
namespace PoincareMT.nD
noncomputable def cTd (g₀ : k5) (r : ℝ) : ℝ :=
  g₀.metric.inner (EuclideanSpace.single (0 : Fin 3) r)
    (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
noncomputable def bTY (g₀ : k5) (r : ℝ) : ℝ :=
  g₀.metric.inner (EuclideanSpace.single (0 : Fin 3) r)
    (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
theorem pxr (g₀ : k5) (i : Fin 3) :
    Qy ℝ ∞ (fun r : ℝ => g₀.metric.inner (EuclideanSpace.single (0 : Fin 3) r)
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))) := by
  have d7 := contDiff_iff_contDiffAt.mpr g₀.metric.afL
  have mJ : Qy ℝ ∞ (fun r : ℝ => EuclideanSpace.single (0 : Fin 3) r) := by
    have h : Qy ℝ ∞ (fun r : ℝ => r • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) :=
      contDiff_id.smul contDiff_const
    convert! h using 1
    funext r
    ext j
    simp
  exact ((d7.comp mJ).clm_apply contDiff_const).clm_apply contDiff_const
theorem lQ1 (g₀ : k5) :
    Qy ℝ ∞ (cTd g₀) := pxr g₀ 0
theorem jQL (g₀ : k5) :
    Qy ℝ ∞ (bTY g₀) := pxr g₀ 1
theorem dc9 (g₀ : k5) (r : ℝ) :
    0 < cTd g₀ r ∧ 0 < bTY g₀ r := by
  constructor
  · exact g₀.metric.pos _ _ (show EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ≠
      (0 : cZ) by simp)
  · exact g₀.metric.pos _ _ (show EuclideanSpace.single (1 : Fin 3) (1 : ℝ) ≠
      (0 : cZ) by simp)
set_option backward.isDefEq.respectTransparency false in
theorem lQ2 (g₀ : k5)
    {x : cZ} (hx : x ≠ 0) (u v : cZ) :
    g₀.metric.inner x u v = bTY g₀ ‖x‖ * inner ℝ u v +
      ((cTd g₀ ‖x‖ - bTY g₀ ‖x‖) / ‖x‖ ^ 2) *
        inner ℝ x u * inner ℝ x v := by
  obtain ⟨A, hAx⟩ := lOj x
  have hsurj : Function.Surjective (eT7 A) :=
    LinearMap.injective_iff_surjective.mp (eT7 A).injective
  obtain ⟨U, hU⟩ := hsurj u
  obtain ⟨V, hV⟩ := hsurj v
  change aav A U = u at hU
  change aav A V = v at hV
  have d7 := itq g₀ A (EuclideanSpace.single 0 ‖x‖) U V
  erw [hAx, hU, hV, w2d] at d7
  change g₀.metric.inner x u v = cTd g₀ ‖x‖ * U 0 * V 0 +
    bTY g₀ ‖x‖ * (U 1 * V 1 + U 2 * V 2) at d7
  have hxu := fl4 A (EuclideanSpace.single 0 ‖x‖) U
  have hxv := fl4 A (EuclideanSpace.single 0 ‖x‖) V
  rw [hAx, hU, EuclideanSpace.inner_single_left] at hxu
  rw [hAx, hV, EuclideanSpace.inner_single_left] at hxv
  have huv := fl4 A U V
  rw [hU, hV] at huv
  have huv' : inner ℝ u v = U 0 * V 0 + U 1 * V 1 + U 2 * V 2 := by
    rw [huv]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_three]
    ring
  rw [d7, huv', hxu, hxv]
  simp only [starRingEnd_apply, star_trivial]
  field_simp [norm_ne_zero_iff.mpr hx]
  ring
end PoincareMT.nD
end
section
open Filter
open scoped Topology ContDiff
namespace PoincareMT.nD
theorem lPu (a : ℝ) {r : ℝ} (hr : r ≠ 0) :
    Ql (blc a)
      (2 * aSj a r * (r * a5Q a r - aSj a r) / r ^ 3) r := by
  have he : blc a =ᶠ[𝓝 r] (fun s => (aSj a s / s) ^ 2) := by
    filter_upwards [eventually_ne_nhds hr] with s hs
    exact if_neg hs
  have h := ((isC a r).div (hasDerivAt_id r) hr).pow 2
  convert! h.congr_of_eventuallyEq he using 1
  simp only [Pi.div_apply, id_eq, Nat.reduceSub, pow_one]
  field_simp
  ring
theorem wWP (a : ℝ) {r : ℝ} (hr : r ≠ 0) :
    Ql (bP2 a)
      ((-2 * r ^ 2 - 2 * r * aSj a r * a5Q a r +
        4 * aSj a r ^ 2) / r ^ 5) r := by
  have he : bP2 a =ᶠ[𝓝 r]
      (fun s => (1 - blc a s) / s ^ 2) := by
    filter_upwards [eventually_ne_nhds hr] with s hs
    exact if_neg hs
  convert! (((lPu a hr).const_sub 1).div
    ((hasDerivAt_id r).pow 2) (pow_ne_zero 2 hr)).congr_of_eventuallyEq he using 1
  rw [blc, if_neg hr]
  simp only [Pi.pow_apply, id_eq]
  field_simp
  ring
theorem isD (a : ℝ) {r : ℝ} (hr : r ≠ 0)
    (hf : aSj a r ≠ 0) :
    cJH a r = a5Q a r / (r * aSj a r) - 1 / r ^ 2 := by
  rw [cJH, (lPu a hr).deriv,
    blc, if_neg hr]
  field_simp
theorem isE (a : ℝ) {r : ℝ} (hr : r ≠ 0) :
    c2E a r = 1 / r ^ 2 - aSj a r * a5Q a r / r ^ 3 := by
  rw [c2E, (lPu a hr).deriv,
    bP2, if_neg hr, blc, if_neg hr]
  field_simp
  ring
theorem lPv (a : ℝ) {r : ℝ} (hr : r ≠ 0)
    (hf : aSj a r ≠ 0) :
    dEw a r = -(2 * cJH a r + c2E a r) / r ^ 2 := by
  rw [dEw, (wWP a hr).deriv,
    isD a hr hf, isE a hr,
    bP2, if_neg hr, blc, if_neg hr]
  field_simp
  ring
end PoincareMT.nD
end
section
open Filter Manifold
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.nD
theorem wXz {a : ℝ} (ha : 0 < a)
    (hapi : a ≤ Real.pi / 2) : mC (bDk a ha hapi) := by
  have hc (R : ℝ) : Qh {x : cZ | ‖x‖ ≤ R} := by
    simpa only [Metric.closedBall, dist_zero_right] using
      isCompact_closedBall (0 : cZ) R
  let g := bDk a ha hapi
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : cZ → Type) :=
    ⟨g.toRiemannianMetric⟩
  let : Jc cZ
      (Qb (𝓡 3) : cZ → Type) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace cZ := EMetricSpace.ofRiemannianMetric (𝓡 3) cZ
  let : PseudoEMetricSpace cZ :=
    (EMetricSpace.ofRiemannianMetric (𝓡 3) cZ).toPseudoEMetricSpace
  let : UniformSpace cZ :=
    (EMetricSpace.ofRiemannianMetric (𝓡 3) cZ).toUniformSpace
  change CompleteSpace cZ
  apply EMetric.complete_of_cauchySeq_tendsto
  intro u hu
  obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff'.mp hu 1 zero_lt_one
  have hbound : ∀ n ≥ N, ‖u n‖ ≤ ‖u N‖ + 1 := by
    intro n hn
    have hd : g.edist (u N) (u n) ≤ 1 := by
      have h := (hN n hn).le
      change g.edist (u n) (u N) ≤ 1 at h
      exact (show g.edist (u N) (u n) = g.edist (u n) (u N) from
        riemannianEDist_comm).le.trans h
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ ‖u N‖ + 1)).mp
    calc
      ENNReal.ofReal ‖u n‖ = g.edist 0 (u n) :=
        (jQh ha hapi (u n)).symm
      _ ≤ g.edist 0 (u N) + g.edist (u N) (u n) := riemannianEDist_triangle
      _ ≤ ENNReal.ofReal ‖u N‖ + 1 := by
        rw [show g.edist 0 (u N) = ENNReal.ofReal ‖u N‖ from
          jQh ha hapi (u N)]
        exact add_le_add le_rfl hd
      _ = ENNReal.ofReal (‖u N‖ + 1) := by
        rw [ENNReal.ofReal_add (norm_nonneg _) zero_le_one, ENNReal.ofReal_one]
  obtain ⟨p, _, φ, hφ, hp⟩ := (hc (‖u N‖ + 1)).tendsto_subseq'
    (Filter.Eventually.frequently (Filter.eventually_atTop.mpr ⟨N, hbound⟩))
  exact ⟨p, tendsto_nhds_of_cauchySeq_of_subseq hu hφ.tendsto_atTop hp⟩
end PoincareMT.nD
end
section
open Set Metric
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.nD
section Cover
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Qi M] [Qr M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qt M]
theorem wOk
    {K : oz 3 M} (P : bvY K)
    {U : Set M} (hU : IsOpen U)
    (hcover : P.cover '' (univ ×ˢ Icc (-1 : ℝ) 1) ⊆ U)
    (f : M → Qa ℝ (Fin 3)) (hf : Qd (𝓡 3) (𝓡 3) ∞ f U)
    (hinj : ∀ x ∈ U, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f x)) : False := by
  have hmaps : MapsTo P.cover (univ ×ˢ Ioo (-1 : ℝ) 1) U := by
    intro p hp
    exact hcover ⟨p, ⟨hp.1, hp.2.1.le, hp.2.2.le⟩, rfl⟩
  have hc := P.aY4.contMDiff
  have hH : Qd ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (f ∘ P.cover)
      (univ ×ˢ Ioo (-1 : ℝ) 1) :=
    hf.comp hc.contMDiffOn hmaps
  have hHi (p : aZ × ℝ) (hp : p ∈ univ ×ˢ Ioo (-1 : ℝ) 1) :
      Function.Injective
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (f ∘ P.cover) p) := by
    have hdf := ((hf (P.cover p) (hmaps hp)).contMDiffAt
      (hU.mem_nhds (hmaps hp))).mdifferentiableAt (by simp)
    rw [mfderiv_comp p hdf (hc.mdifferentiable (by simp) p)]
    exact (hinj (P.cover p) (hmaps hp)).comp
      ((P.aY4.mfderivToContinuousLinearEquiv (by simp) p).injective)
  have heven (p : aZ × ℝ) (_hp : p ∈ univ ×ˢ Ioo (-1 : ℝ) 1) :
      (f ∘ P.cover) (-p.1, p.2) = (f ∘ P.cover) p := by
    exact congrArg f ((P.bTA p (-p.1, p.2)).mpr (Or.inr rfl)).symm
  have hrank : 1 < Module.rank ℝ (Qa ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have hdim : Odd (Module.finrank ℝ (Qa ℝ (Fin 3))) := by
    rw [finrank_euclideanSpace_fin]
    decide
  let : Fact (Module.finrank ℝ (Qa ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact wOl (n := 2) (f ∘ P.cover) (hH.of_le (by simp)) hHi heven
    (isPreconnected_sphere hrank 0 1) hdim
    ((EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 0)
end Cover
section Convergence
variable {S : aew.{u}}
  (C : ab9 S (acV ⊤))
local instance : Qc C.limit.carrier.carrier := C.limit.carrier.topologicalSpace
local instance : Qi C.limit.carrier.carrier := C.limit.carrier.measurableSpace
local instance : Qr C.limit.carrier.carrier := C.limit.carrier.borelSpace
local instance : Qe (Qa ℝ (Fin 3)) C.limit.carrier.carrier :=
  C.limit.carrier.chartedSpace
local instance : Qf (𝓡 3) ∞ C.limit.carrier.carrier := C.limit.carrier.isManifold
local instance : T2Space C.limit.carrier.carrier := C.limit.carrier.t2Space
local instance : T3Space C.limit.carrier.carrier := C.limit.carrier.t3Space
local instance : SecondCountableTopology C.limit.carrier.carrier :=
  C.limit.carrier.abd
local instance : Qt C.limit.carrier.carrier := C.limit.connectedSpace
theorem wOm
    {kappa : ℝ} (A : bPZ C.limit kappa)
    (hsource : ∀ k t, t ∈ (S.flow k).interval →
      Nonempty (Qv (𝓡 3) (𝓡 3)
        ((S.flow k).slice t).carrier (Qa ℝ (Fin 3)) ∞)) :
    ¬ Nonempty (bvY A.solution) := by
  rintro ⟨P⟩
  have hcompact : Qh (P.cover '' (univ ×ˢ Icc (-1 : ℝ) 1)) :=
    (isCompact_univ.prod isCompact_Icc).image P.aY4.contMDiff.continuous
  obtain ⟨k, hk⟩ := hcompact.elim_directed_cover C.exhaustion.space
    C.exhaustion.ak0
    (fun x _ => C.exhaustion.bDj.symm ▸ mem_univ x)
    C.exhaustion.avu.directed_le
  have hzero : 0 ∈ Icc (-C.exhaustion.time k) 0 :=
    ⟨neg_nonpos.mpr (C.exhaustion.af7 k).le, le_rfl⟩
  let e := C.embedding k
  have ht : (S.base (C.subsequence k)).1 + 0 / S.scale (C.subsequence k) ∈
      (S.flow (C.subsequence k)).interval :=
    ((S.flow (C.subsequence k)).aXf _).mp
      ⟨e.forward 0 hzero C.limit.base⟩
  obtain ⟨psi⟩ := hsource (C.subsequence k) _ ht
  let f := psi ∘ e.forward 0 hzero
  have hf : Qd (𝓡 3) (𝓡 3) ∞ f (C.exhaustion.space k) :=
    psi.contMDiff.comp_contMDiffOn (e.aa6 0 hzero)
  have hinj (x : C.limit.rS.carrier) (hx : x ∈ C.exhaustion.space k) :
      Function.Injective (mfderiv (𝓡 3) (𝓡 3) f x) := by
    have he := ((e.aa6 0 hzero x hx).contMDiffAt
      ((C.exhaustion.ak0 k).mem_nhds hx)).mdifferentiableAt (by simp)
    change Function.Injective (mfderiv (𝓡 3) (𝓡 3) (psi ∘ e.forward 0 hzero) x)
    rw [mfderiv_comp x (psi.mdifferentiable (by simp) _) he]
    exact (psi.mfderivToContinuousLinearEquiv (by simp) _).injective.comp
      (e.flH (C.exhaustion.ak0 k) hzero hx)
  exact wOk P (C.exhaustion.ak0 k) hk f hf hinj
end Convergence
end PoincareMT.nD
end
section
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.nJ
variable {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Qi M] [Qr M] [T3Space M]
  {g : RiemannianMetric 3 M} (N : nJ g)
theorem wO0 {S : Set M}
    (hS : IsPreconnected S) (hSV : S ⊆ N.carrier)
    (fq : Disjoint S N.aa4) :
    S ⊆ N.core ∨ S ⊆ N.j9.carrier := by
  have lP : IsOpen N.core := by rw [N.ar6]; exact isOpen_interior
  apply hS.subset_or_subset lP N.j9.rO N.irn
  intro x hx
  by_cases hxy : x ∈ N.vQ
  · apply Or.inl
    rw [N.ar6]
    by_contra hnot
    have cW : x ∈ frontier N.vQ := ⟨subset_closure hxy, hnot⟩
    exact Set.disjoint_left.mp fq hx (N.aFw ▸ cW)
  · apply Or.inr
    by_contra hnot
    apply hxy
    rw [N.al8]
    exact ⟨hSV hx, hnot⟩
theorem pso {a b : ℝ}
    (ha : -N.tZ.epsilon⁻¹ ≤ a) (hb : b ≤ N.tZ.epsilon⁻¹)
    (hsign : b ≤ 0 ∨ 0 ≤ a) :
    N.tZ.region a b ⊆ N.core ∨
      N.tZ.region a b ⊆ N.j9.carrier := by
  apply N.wO0
    (N.tZ.fU8 ha hb)
    (fun _ hx => N.aEz hx.1)
  apply Set.disjoint_left.mpr
  intro x hx hxB
  have hx0 := (N.tZ.ewd hx.1).mp
    (N.ar5 ▸ hxB)
  rcases hsign with hs | hs
  · have ht := hx.2.2
    rw [hx0] at ht
    exact (not_lt_of_ge hs) ht
  · have ht := hx.2.1
    rw [hx0] at ht
    exact (not_lt_of_ge hs) ht
theorem wOx {r : ℝ} (hr : 0 < r)
    (hrN : r ≤ N.tZ.epsilon⁻¹) :
    (N.tZ.region (-r) 0 ⊆ N.core ∧
      N.tZ.region 0 r ⊆ N.j9.carrier) ∨
    (N.tZ.region 0 r ⊆ N.core ∧
      N.tZ.region (-r) 0 ⊆ N.j9.carrier) := by
  have he : 0 < N.tZ.epsilon⁻¹ := inv_pos.mpr N.tZ.epsilon_pos
  have hA := N.pso (neg_le_neg hrN) he.le
    (Or.inl le_rfl)
  have hB := N.pso (neg_nonpos.mpr he.le) hrN
    (Or.inr le_rfl)
  have hcB : N.tZ.center ∈ N.aa4 :=
    N.ar5.symm ▸ N.tZ.aay
  have hcN := N.tZ.abQ N.tZ.aay
  have hc0 := (N.tZ.ewd hcN).mp
    N.tZ.aay
  have hc : N.tZ.center ∈ N.tZ.region (-r) r := by
    exact ⟨hcN, by rw [hc0]; exact neg_neg_of_pos hr, by rw [hc0]; exact hr⟩
  have chy {x : M} (hx : x ∈ N.tZ.region (-r) r)
      (hxB : x ∉ N.aa4) :
      x ∈ N.tZ.region (-r) 0 ∪ N.tZ.region 0 r := by
    have hn : (N.tZ.dD x).2 ≠ 0 := by
      intro hzero
      apply hxB
      rw [N.ar5]
      exact (N.tZ.ewd hx.1).mpr hzero
    rcases lt_or_gt_of_ne hn with hneg | hpos
    · exact Or.inl ⟨hx.1, hx.2.1, hneg⟩
    · exact Or.inr ⟨hx.1, hpos, hx.2.2⟩
  have lP : ∃ x ∈ N.tZ.region (-r) 0 ∪ N.tZ.region 0 r,
      x ∈ N.core := by
    obtain ⟨x, hx, hxc⟩ := mem_closure_iff.mp ((PoincareMT.nJ.brh.irv N) hcB)
      _ (N.tZ.cuS (-r) r) hc
    refine ⟨x, chy hx ?_, hxc⟩
    intro hxB
    have ag8 : x ∈ frontier N.vQ := N.aFw.symm ▸ hxB
    exact ag8.2 (N.ar6 ▸ hxc)
  have j6 : ∃ x ∈ N.tZ.region (-r) 0 ∪ N.tZ.region 0 r,
      x ∈ N.j9.carrier := by
    have bJs : N.tZ.center ∈ frontier N.j9.carrier :=
      (N.a87 ▸ hcB).2
    obtain ⟨x, hx, hxe⟩ := mem_closure_iff.mp (frontier_subset_closure bJs)
      _ (N.tZ.cuS (-r) r) hc
    refine ⟨x, chy hx ?_, hxe⟩
    intro hxB
    have hy := (PoincareMT.nJ.brh.boX N) hxB
    rw [N.al8] at hy
    exact hy.2 hxe
  rcases hA with hAc | hAe
  · rcases hB with hBc | hBe
    · obtain ⟨x, hx, hxe⟩ := j6
      exact False.elim (Set.disjoint_left.mp N.irn
        (hx.elim (fun h => hAc h) (fun h => hBc h)) hxe)
    · exact Or.inl ⟨hAc, hBe⟩
  · rcases hB with hBc | hBe
    · exact Or.inr ⟨hBc, hAe⟩
    · obtain ⟨x, hx, hxc⟩ := lP
      exact False.elim (Set.disjoint_left.mp N.irn hxc
        (hx.elim (fun h => hAe h) (fun h => hBe h)))
end PoincareMT.nJ
end
section
open Set Filter
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
theorem psB (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : abl) (q : aZ) (s : ℝ),
      (∀ a b : Fin 3, Qj ℝ ∞ (fun y =>
        vh B (chartAt E₂ q) y a b) (0, s)) →
      ∀ A : ℝ, 0 ≤ A →
      (∀ j ≤ N, ∀ a b : Fin 3, ‖iteratedFDeriv ℝ j (fun y =>
        vh B (chartAt E₂ q) y a b -
          ab6 0 (chartAt E₂ q) y a b) (0, s)‖ ≤ A) →
      ah1 0 B N (q, s) ≤ C * A ^ 2 := by
  obtain ⟨D, hD, hDb⟩ := psC
    (by norm_num : (0 : ℝ) < 1) N
  let L : ℝ := max 1 ((∑ i : Fin 3,
    ‖ContinuousLinearMap.apply ℝ ℝ (oK i)‖) +
      (2 + N : ℕ) * 3 * (2 : ℝ) ^ N * D)
  have hL : 1 ≤ L := le_max_left _ _
  let W : ℝ := ∑ k ∈ Finset.range (N + 1), ((3 : ℝ) ^ (2 + k)) ^ 2
  have hW : 0 ≤ W := Finset.sum_nonneg fun k _ => sq_nonneg _
  refine ⟨W * (L ^ N) ^ 2, mul_nonneg hW (sq_nonneg _), ?_⟩
  intro B q s hBs A hA hb
  let x : n6 := (0, s)
  let T := abt 0 (chartAt E₂ q) B
  have hTs (k : ℕ) (_hk : k ≤ N) (a : Fin (2 + k) → Fin 3) :
      Qj ℝ ∞ (fun y => T k y a) x :=
    psD (by norm_num) q hBs k a
  have hΓ (j : ℕ) (hj : j ≤ N) (a b d : Fin 3) :
      ‖iteratedFDeriv ℝ j (fun y =>
        akc 0 (chartAt E₂ q) y a b d) x‖ ≤ D := by
    simpa only [aVm] using hDb q s j hj a b d
  have xO (k : ℕ) (hk : k ≤ N) (a : Fin (2 + k) → Fin 3) :
      |T k x a| ≤ L ^ N * A := by
    have hh := pse oK
      2 N x (akc 0 (chartAt E₂ q)) T
      (fun i j d => (jPb
        (by norm_num : (0 : ℝ) < 1) q i j d).contDiffAt) hTs
      (fun _ _ _ => Filter.Eventually.of_forall fun _ => rfl) hD hL hA
      (by simpa only [Fintype.card_fin, Nat.cast_ofNat] using (le_max_right 1 _ : _ ≤ L))
      hΓ (fun j hj a => hb j hj (a 0) (a 1)) k 0 (by simpa using hk) a
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
      hh.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL hk) hA)
  have hinv (i j : Fin 3) :
      |(ab6 0 (chartAt E₂ q) (chartAt E₂ q q, s))⁻¹ i j| ≤ 1 := by
    have hh := psE (by norm_num : (0 : ℝ) < 1)
      (show (0 : ℝ) ∈ Icc (0 : ℝ) 0 from ⟨le_rfl, le_rfl⟩) q s i j
    have hm : max (1 : ℝ) ((2 * (1 - (0 : ℝ)))⁻¹) = 1 := by norm_num
    rwa [hm] at hh
  have he := psF (B := B) (order := N) (z := (q, s))
    zero_le_one hinv (fun k hk a => by
      simpa only [aVm] using xO k hk a)
  simp only [one_pow, mul_one] at he
  calc
    _ ≤ ∑ k ∈ Finset.range (N + 1), ((3 : ℝ) ^ (2 + k)) ^ 2 * (L ^ N * A) ^ 2 := he
    _ = W * (L ^ N * A) ^ 2 := (Finset.sum_mul ..).symm
    _ = _ := by ring
end PoincareMT.nD
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD
variable {g : RiemannianMetric 3 cZ}
noncomputable def fVU (e : ahQ g) (j : ℕ) :
    cZ → ℝ := dUf ∘ fun x => ax0 e x - (j : ℝ)
theorem wY0 (e : ahQ g) (j : ℕ)
    {x : cZ} (hx : ax0 e x - (j : ℝ) ∈ Icc (22 / 5 : ℝ) (28 / 5)) :
    fVU e j x = 1 := by
  apply dUf.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq]
  change |ax0 e x - (j : ℝ) - 5| ≤ 3 / 5
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2]
theorem wY1 (e : ahQ g) (j : ℕ) :
    tsupport (fVU e j) ⊆
      {x | ax0 e x ∈ Icc ((j : ℝ) + 41 / 10) ((j : ℝ) + 59 / 10)} := by
  intro x hx
  have hh := tsupport_comp_subset_preimage (dUf : ℝ → ℝ)
    ((dpU e).continuous.sub continuous_const) hx
  change ax0 e x - (j : ℝ) ∈ tsupport (dUf : ℝ → ℝ) at hh
  rw [dUf.tsupport_eq, Metric.mem_closedBall, Real.dist_eq] at hh
  change |ax0 e x - (j : ℝ) - 5| ≤ 9 / 10 at hh
  obtain ⟨hl, hu⟩ := abs_le.mp hh
  constructor <;> linarith
theorem wY2 (e : ahQ g) (j : ℕ)
    {x : cZ} (hx : x ∈ aoG e) :
    fVU e j (amH e (j : ℝ) x) = aSU e x := by
  have hh := lO2 e (s := (j : ℝ) + 4)
    (by have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j; linarith) hx
  have hj : (j : ℝ) + 4 - 4 = j := by ring
  rw [hj] at hh
  exact congrArg dUf hh
theorem wY3 (e : ahQ g) (j : ℕ)
    {x : cZ} (hx : x ∈ tsupport (fVU e j)) :
    ∃ y ∈ aoG e, amH e (j : ℝ) y = x ∧
      aSU e y = fVU e j x := by
  have hh := wY1 e j hx
  have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
  obtain ⟨z, _, hz, jD⟩ := fU4 e (by linarith [hh.1])
  let w : amy := (z.1, z.2 - (j : ℝ))
  have hw : w.2 ∈ Ioo (3 : ℝ) 5 := by
    dsimp only [w]
    constructor <;> linarith [hh.1, hh.2]
  have hy : e.coordinate w ∈ aoG e := ⟨w, ⟨mem_univ _, hw⟩, rfl⟩
  have heq : amH e (j : ℝ) (e.coordinate w) = x := by
    rw [bPY e (j : ℝ) (by linarith [hw.1])]
    simpa only [w, sub_add_cancel, Prod.mk.eta] using hz
  refine ⟨e.coordinate w, hy, heq, ?_⟩
  rw [← heq, wY2 e j hy]
theorem wY4 (e : ahQ g) (x : cZ) :
    c2G e x = 1 ∨ ∃ j : ℕ, fVU e j x = 1 := by
  by_cases hx : ax0 e x ≤ 5
  · exact Or.inl (pwp e hx)
  · right
    let j := Nat.floor (ax0 e x - 9 / 2)
    have hlo : (j : ℝ) ≤ ax0 e x - 9 / 2 := Nat.floor_le (by linarith)
    have hhi : ax0 e x - 9 / 2 < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    refine ⟨j, wY0 e j ?_⟩
    constructor <;> linarith
end PoincareMT.nD
end
section
open Filter
open scoped Topology
namespace PoincareMT.rH
theorem wLh (P : aEX) {t : ℝ} (ht : 0 ≤ t) :
    P.h t ≤ P.delta t ^ 2 * P.epsilon :=
  (P.h_le t ht).trans (mul_le_mul_of_nonneg_left (P.bd5 t ht) (sq_nonneg _))
theorem wLi {epsilon R : ℝ} (hepsilon : 0 < epsilon) (hR : 0 < R) :
    ∃ aKn : ℝ, 0 < aKn ∧ ∀ (P : aEX),
      P.epsilon = epsilon → ∀ t : ℝ, 0 ≤ t → P.delta t ≤ aKn → P.h t ≤ R := by
  refine ⟨min 1 (R / (epsilon + 1)),
    lt_min zero_lt_one (div_pos hR (by linarith)), ?_⟩
  intro P heq t ht hdelta
  have akF := P.avI t ht
  have hd1 := hdelta.trans (min_le_left _ _)
  have hdR : P.delta t * (epsilon + 1) ≤ R :=
    (le_div_iff₀ (by linarith : 0 < epsilon + 1)).mp
      (hdelta.trans (min_le_right _ _))
  have hsq : P.delta t ^ 2 ≤ P.delta t := by nlinarith
  have hh := wLh P ht
  rw [heq] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_right hsq hepsilon.le).trans (by linarith))
theorem lK5 {epsilon r : ℝ}
    (hepsilon : 0 < epsilon) (hr : 0 < r) :
    ∃ aKn : ℝ, 0 < aKn ∧ ∀ (P : aEX),
      P.epsilon = epsilon → ∀ t : ℝ, 0 ≤ t → P.delta t ≤ aKn →
        P.h t ^ 2 ≤ 1 ∧ (P.h t / r) ^ 2 ≤ 1 := by
  obtain ⟨aKn, hd, hbound⟩ := wLi hepsilon (lt_min zero_lt_one hr)
  refine ⟨aKn, hd, ?_⟩
  intro P heq t ht hdelta
  have hh := hbound P heq t ht hdelta
  have hh0 := P.h_pos t ht
  have hh1 := hh.trans (min_le_left _ _)
  have hhr := hh.trans (min_le_right _ _)
  have hratio : P.h t / r ≤ 1 := (div_le_one hr).mpr hhr
  have oeu : 0 ≤ P.h t / r := (div_pos hh0 hr).le
  constructor <;> nlinarith
end PoincareMT.rH
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
local notation "E" => EuclideanSpace ℝ (Fin 3)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {F : kW.{u}} {C : l5.{u}}
  {origin scale : ℝ} {I : Set ℝ} {U : Set C.carrier}
noncomputable def dcS
    (e : rJ F C origin scale I U) (f : E → C.carrier)
    (s : ℝ) (hs : s ∈ I) : E → E →L[ℝ] E →L[ℝ] ℝ :=
  (F.metric (origin + s / scale)).c7 (e.forward s hs ∘ f)
theorem lMr
    (e : rJ F C origin scale I U)
    {f : E → C.carrier} {V : Set E} (hV : IsOpen V)
    (hf : Qd (𝓡 3) (𝓡 3) ∞ f V) (hmap : MapsTo f V U)
    (s : ℝ) (hs : s ∈ I) :
    Qw ℝ ∞ (dcS e f s hs) V := by
  have hcomp := (e.aa6 s hs).comp hf hmap
  intro x hx
  exact ((F.metric (origin + s / scale)).aii
    (hcomp.contMDiffAt (hV.mem_nhds hx))).contDiffWithinAt
theorem lMs
    (e : rJ F C origin scale I U) (hU : IsOpen U)
    (f : PartialDiffeomorph (𝓡 3) (𝓡 3) E C.carrier ∞)
    (hmap : f.target ⊆ U) (s : ℝ) (hs : s ∈ I) {x : E} (hx : x ∈ f.source) :
    (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs ∘ f) x).IsInvertible := by
  let d := f.trans (aWD e hU s hs)
  have hxd : x ∈ d.source := ⟨hx, hmap (f.map_source hx)⟩
  have hi := d.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ hxd
  exact ⟨hi.mfderivToContinuousLinearEquiv (by simp), rfl⟩
theorem wK3
    (e : rJ F C origin scale I U) (hU : IsOpen U)
    (f : PartialDiffeomorph (𝓡 3) (𝓡 3) E C.carrier ∞)
    (hmap : f.target ⊆ U) (s : ℝ) (hs : s ∈ I) {x : E} (hx : x ∈ f.source)
    (v : E) (hv : v ≠ 0) : 0 < dcS e f s hs x v v := by
  have hi := lMs e hU f hmap s hs hx
  apply (F.metric (origin + s / scale)).pos
  intro hz
  apply hv
  apply hi.injective
  rw [map_zero]
  exact hz
theorem wK4
    (e : rJ F C origin scale I U) (f : E → C.carrier)
    (s : ℝ) (hs : s ∈ I) (x v w : E) :
    dcS e f s hs x v w =
      dcS e f s hs x w v :=
  (F.metric (origin + s / scale)).symm _ _ _
theorem gFd
    (e : rJ F C origin scale I U) (hU : IsOpen U)
    {f : E → C.carrier} {V : Set E} (hV : IsOpen V)
    (hf : Qd (𝓡 3) (𝓡 3) ∞ f V) (hmap : MapsTo f V U)
    (s : ℝ) (hs : s ∈ I) {x : E} (hx : x ∈ V) (v w : E) :
    scale * dcS e f s hs x v w =
      e.abL s hs (f x) (mfderiv (𝓡 3) (𝓡 3) f x v)
        (mfderiv (𝓡 3) (𝓡 3) f x w) := by
  have hdf := (hf.contMDiffAt (hV.mem_nhds hx)).mdifferentiableAt (by simp)
  have hde := ((e.aa6 s hs).contMDiffAt
    (hU.mem_nhds (hmap hx))).mdifferentiableAt (by simp)
  change scale * (F.metric (origin + s / scale)).inner ((e.forward s hs ∘ f) x)
    (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs ∘ f) x v)
    (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs ∘ f) x w) = _
  rw [mfderiv_comp x hde hdf]
  rfl
end PoincareMT.rH
end
section
set_option autoImplicit true
namespace PoincareMT.M13
export PoincareMT.Homothety
  (crx dNE cyQ b4W cGE bgV dkO dND a9V cGF cPb fFH dkP)
end PoincareMT.M13
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure asT (F : kW.{u})
    (t : ℝ) (hT : t ∈ F.lG) [Nonempty (F.slice t).carrier]
    (i : Fin (F.event t hT).w6) (A : ℝ) where
  A_pos : 0 < A
  chart : cZ → (F.slice t).carrier
  inverse : (F.slice t).carrier → cZ
  a4n : Qd (𝓡 3) (𝓡 3) ∞ chart
    (F.n5.metric.ball 0 A)
  yF : Qd (𝓡 3) (𝓡 3) ∞ inverse (Set.range chart)
  tA : Set.LeftInvOn inverse chart (F.n5.metric.ball 0 A)
  z7 : Set.LeftInvOn chart inverse (Set.range chart)
  dEb : chart 0 = ((F.event t hT).caps i).tip
  fk7 : ∃ eta : ℝ, 0 < eta ∧
    ∃ Q : azy F.n5
      ((F.event t hT).ah7 i).output
      ((F.event t hT).ah7 i).metric
      ((F.event t hT).ah7 i).tip
      (((F.event t hT).vP i).b9.scale) eta,
      ((F.event t hT).vP i).b9.epsilon ≤
        F.aj5.cBN eta ∧
      F.n5.metric.ball 0 A ⊆
        F.n5.metric.ball 0 (eta⁻¹ + 1) ∧
      ∀ x ∈ F.n5.metric.ball 0 A,
        chart x = (F.event t hT).atJ i (Q.map x)
def atT (F : kW.{u})
    (S : anL F.n5) (A eta : ℝ)
    {t : ℝ} {I : Set ℝ} {U : Set (F.slice t).carrier}
    (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) I U)
    (chart : cZ → (F.slice t).carrier) : Prop :=
  ∃ bound : ℝ, bound < eta ^ 2 ∧
    S.base.lifetime = 1 ∧
    (∀ (s : ℝ) (_hs : s ∈ I), s ∈ Set.Ico 0 S.base.lifetime) ∧
    chart '' F.n5.metric.ball 0 A = U ∧
    ∀ (s : ℝ) (hs : s ∈ I) (x : cZ),
      x ∈ F.n5.metric.ball 0 A →
      aYV (S.metric s) (S.connection s)
        (fun y v => e.abL s hs (chart y)
          (mfderiv (𝓡 3) (𝓡 3) chart y (v 0))
          (mfderiv (𝓡 3) (𝓡 3) chart y (v 1)))
        ⌊eta⁻¹⌋₊ x ≤ bound
noncomputable def fk8 (t H h theta : ℝ) : ℝ := min H (t + theta * h ^ 2)
noncomputable def bXI (t H h theta : ℝ) : ℝ :=
  (fk8 t H h theta - t) / h ^ 2
def dcM (F : kW.{u})
    {origin scale : ℝ} {I : Set ℝ} {U : Set (F.slice origin).carrier}
    (e : rJ F (F.slice origin) origin scale I U)
    (aKV : ℝ) : Prop :=
  IsEmpty (F.slice aKV).carrier ∨
    ∃ (bMx : aKV ∈ F.lG) (_hn : Nonempty (F.slice aKV).carrier),
      (∀ h x, x ∈ U → HEq (e.forward 0 h x) x) ∧
      ∃ s0 : ℝ, s0 ∈ I ∧
        ∀ (s : ℝ) (hs : s ∈ I), s0 ≤ s →
          ∀ (x : (F.slice origin).carrier) (_hx : x ∈ U)
            (ht : origin + s / scale ∈ Set.Ico (F.event aKV bMx).kQ aKV),
            ((F.event aKV bMx).abr
              ⟨origin + s / scale, ht⟩).symm
              (e.forward s hs x) ∉
                interior (F.event aKV bMx).acu
def bJn (F : kW.{u})
    (O : adG F) (t : ℝ) (hT : t ∈ F.lG)
    [Nonempty (F.slice t).carrier] (i : Fin (F.event t hT).w6)
    (A eta theta : ℝ) : Prop :=
  (∃ e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2)
      (Set.Ico 0 (bXI t O.H (F.parameters.h t) theta))
      ((F.metric t).ball ((F.event t hT).caps i).tip
        (A * F.parameters.h t)),
    ∃ initial : asT F t hT i A,
      atT F O.anT A eta e initial.chart ∧
      ∀ h x, x ∈ (F.metric t).ball ((F.event t hT).caps i).tip
        (A * F.parameters.h t) → HEq (e.forward 0 h x) x) ∨
  ∃ aKV : ℝ, t < aKV ∧
    aKV ∈ F.lG ∧
    aKV < fk8 t O.H (F.parameters.h t) theta ∧
    ∃ e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2)
      (Set.Ico 0 ((aKV - t) / (F.parameters.h t) ^ 2))
      ((F.metric t).ball ((F.event t hT).caps i).tip
        (A * F.parameters.h t)),
      ∃ initial : asT F t hT i A,
        atT F O.anT A eta e initial.chart ∧
        (∀ h x, x ∈ (F.metric t).ball ((F.event t hT).caps i).tip
          (A * F.parameters.h t) → HEq (e.forward 0 h x) x) ∧
      dcM F e aKV
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
def ip4 (F : kW.{u}) : Prop :=
  ∀ (T : ℝ) (hT : T ∈ F.lG),
    ∀ [Nonempty (F.slice T).carrier],
      Set.Ico (F.event T hT).kQ T ⊆ F.vO
def ip5 (F : kW.{u}) : Prop :=
  ∀ (T : ℝ) (hT : T ∈ F.lG),
    ∀ [IsEmpty (F.slice T).carrier],
      Set.Ico (F.aPe T hT).kQ T ⊆ F.vO
def jM3 (F : kW.{u}) : Prop :=
  ∀ (T : ℝ) (hT : T ∈ F.lG),
    ∀ [Nonempty (F.slice T).carrier],
      (F.event T hT).w6 = 0 →
        ∃ x : (F.slice (F.event T hT).kQ).carrier,
          connectedComponent x ⊆ (F.event T hT).acuᶜ ∧
          0 < m7
            ((F.event T hT).aiO.metric (F.event T hT).kQ)
            (connectedComponent x)
structure cBK
    (F : kW.{u}) : Prop where
  admissible : ayj F
  amQ : ai7 F
  jNx : ip4 F
  lKq : ip5 F
  gEx : jM3 F
structure ea4
    (F : kW.{u}) (O : adG F) : Prop where
  amQ : ∀ t ∈ abg O,
    aUJ (F.connection t) t
  eTe : ∀ (T : ℝ) (hT : T ∈ F.lG),
    T ∈ abg O →
    ∀ [Nonempty (F.slice T).carrier] (i : Fin (F.event T hT).w6),
      Nonempty (bPS F T hT i)
  eTf : ∀ (T : ℝ) (hT : T ∈ F.lG),
    T ∈ abg O →
    ∀ [Nonempty (F.slice T).carrier],
      ∀ t : Set.Ico (F.event T hT).kQ T,
        (F.event T hT).aRp ≤ t.1 →
        ∀ x : (F.slice (F.event T hT).kQ).carrier,
          x ∉ interior (F.event T hT).acu →
          ajR F t.1 ((F.event T hT).abr t x)
            F.parameters.epsilon F.parameters.C
  fT3 : ∀ (T : ℝ) (hT : T ∈ F.lG),
    T ∈ abg O →
    ∀ [IsEmpty (F.slice T).carrier],
      ∀ t : Set.Ico (F.aPe T hT).kQ T,
        (F.aPe T hT).aRp ≤ t.1 →
        ∀ x : (F.slice (F.aPe T hT).kQ).carrier,
          ajR F t.1 ((F.aPe T hT).abr t x)
            F.parameters.epsilon F.parameters.C
  jNx : ip4 F
  lKq : ip5 F
  gEx : jM3 F
structure iAY
    (F : kW.{u})
    (T : ℝ) (hT : T ∈ F.lG)
    [Nonempty (F.slice T).carrier] where
  loss : ℝ≥0∞
  bJi : ℝ≥0∞
  yhL : bJi ≠ ⊤
  dcG :
    Filter.Tendsto (fun t => m7 (F.metric t) Set.univ)
      (nhdsWithin T (F.vO ∩ Set.Iio T)) (𝓝 bJi)
  aBF_volume_le_left_limit :
    m7 (F.event T hT).ani Set.univ ≤
      bJi
  yhM :
    m7 (F.metric T)
        (F.event T hT).at5 =
      m7
        (F.event T hT).ani
          ((F.event T hT).aaA.map ''
            (F.event T hT).acu)
  iAZ :
    m7 (F.metric T) Set.univ + loss ≤
      m7 (F.event T hT).ani Set.univ
  pYm :
    (∃ i : Fin (F.event T hT).w6,
      0 < loss ∧
      m7 (F.metric T)
          ((F.event T hT).caps i).carrier + loss ≤
        m7 (F.event T hT).ani
          (((F.event T hT).vP i).b9.region 0
            ((F.event T hT).vP i).b9.epsilon⁻¹)) ∨
    ((F.event T hT).w6 = 0 ∧ loss = 0 ∧
      ∃ x : (F.slice (F.event T hT).kQ).carrier,
      connectedComponent x ⊆ (F.event T hT).acuᶜ ∧
      0 < m7
        ((F.event T hT).aiO.metric (F.event T hT).kQ)
        (connectedComponent x))
structure pYn
    (F : kW.{u})
    (T : ℝ) (hT : T ∈ F.lG)
    [IsEmpty (F.slice T).carrier] where
  yhN : m7 (F.metric T) Set.univ = 0
  yhO : m7 (F.metric T) Set.univ ≤
    (F.aPe T hT).bJi
structure cbQ
    (F : kW.{u})
    (C : cBK F) where
  l81 : m7 (F.metric 0) Set.univ ≠ ⊤
  fZ8 : ∀ (T : ℝ) (hT : T ∈ F.lG),
    ∀ [Nonempty (F.slice T).carrier],
      iAY F T hT
  yhP : ∀ (T : ℝ) (hT : T ∈ F.lG),
    ∀ [IsEmpty (F.slice T).carrier],
      pYn F T hT
  jYm : ∀ a b : ℝ,
    a ∈ F.vO → b ∈ F.vO → a ≤ b →
      m7 (F.metric b) Set.univ ≤
        ENNReal.ofReal (Real.exp (6 * (b - a))) *
          m7 (F.metric a) Set.univ
  l82 : ℝ
  yhQ : 0 < l82
  l83 : ∀ H : ℝ, 0 ≤ H →
    ∃ sigma : ℝ, 0 < sigma ∧
      ∀ (T : ℝ) (hT : T ∈ F.lG), T ∈ Set.Icc 0 H →
        ∀ [Nonempty (F.slice T).carrier],
          0 < (F.event T hT).w6 →
            ENNReal.ofReal sigma ≤ (fZ8 T hT).loss ∧
              ENNReal.ofReal
                  (l82 *
                    (F.parameters.h T ^ 3 / F.parameters.delta T)) ≤
                (fZ8 T hT).loss
  l84 : ∀ H : ℝ, 0 ≤ H →
    ∃ n : ℕ, ∀ S : Finset ℝ,
      (↑S : Set ℝ) ⊆ {T ∈ F.lG ∩ Set.Icc 0 H |
        ∃ hT : T ∈ F.lG,
          IsEmpty (F.slice T).carrier ∨
            ∃ hN : Nonempty (F.slice T).carrier,
              letI := hN
              (F.event T hT).w6 = 0} →
      S.card ≤ n
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private noncomputable def drJ (D : aO g)
    (T : r6 n M 3) (r : Fin 3) : r6 n M 3 :=
  fun y z => ∑ i, D.e4 y (z r) (g.orthonormalBasis y i) *
    T y (Function.update z r (g.orthonormalBasis y i))
private lemma qkQ (D : aO g)
    (T : r6 n M 3) :
    let σ : Equiv.Perm (Fin 5) := Equiv.ofBijective ![2, 0, 1, 3, 4] (by decide)
    g.ak7 (fun y z => tensorProduct D.v9 T y (z ∘ σ)) =
      drJ D T 0 := by
  funext y z
  apply Finset.sum_congr rfl
  intro i _
  change D.e4 y (z 0) (g.orthonormalBasis y i) * _ = _
  congr 1
  congr 1
  ext j; fin_cases j <;> simp <;> rfl
private lemma zpa (D : aO g) (hD : D.adt)
    {T : r6 n M 3} (hT : vX T) :
    vX (drJ D T 0) := by
  rw [← qkQ]
  exact ((bHX hD.2.1 hT).perm _).ak7
private lemma zpb (D : aO g) (hD : D.adt)
    {T : r6 n M 3} (hT : vX T)
    (x : M) (a : Qb (𝓡 n) x) (v : Fin 3 → Qb (𝓡 n) x) :
    D.j7 (drJ D T 0) x (Fin.cons a v) =
      ∑ i, (D.j7 D.v9 x ![a, v 0, g.orthonormalBasis x i] *
          T x (Function.update v 0 (g.orthonormalBasis x i)) +
        D.e4 x (v 0) (g.orthonormalBasis x i) *
          D.j7 T x (Fin.cons a (Function.update v 0 (g.orthonormalBasis x i)))) := by
  let σ : Equiv.Perm (Fin 5) := Equiv.ofBijective ![2, 0, 1, 3, 4] (by decide)
  have hP := bHX hD.2.1 hT
  rw [← qkQ]
  rw [D.cq1 (hP.perm σ)]
  apply Finset.sum_congr rfl
  intro i _
  rw [D.bpY]
  have heq : Fin.cons a (fun j : Fin 5 =>
      (Fin.cons (g.orthonormalBasis x i) (Fin.cons (g.orthonormalBasis x i) v) :
        Fin 5 → Qb (𝓡 n) x) (σ j)) =
      (Fin.cons a ![v 0, g.orthonormalBasis x i, g.orthonormalBasis x i, v 1, v 2] :
        Fin 6 → Qb (𝓡 n) x) := by
    ext j; fin_cases j <;> rfl
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [heq, D.cO7 hD.2.1 hT]
  have hu : (fun j : Fin 3 =>
      ![v 0, g.orthonormalBasis x i, g.orthonormalBasis x i, v 1, v 2] (Fin.natAdd 2 j)) =
      Function.update v 0 (g.orthonormalBasis x i) := by
    ext j; fin_cases j <;> simp
  have hv : (fun j : Fin 2 =>
      ![v 0, g.orthonormalBasis x i, g.orthonormalBasis x i, v 1, v 2] (Fin.castAdd 3 j)) =
      ![v 0, g.orthonormalBasis x i] := by
    ext j; fin_cases j <;> rfl
  simp only [hu, hv, Matrix.Fin.cons_vecCons]
  rfl
private lemma qkR (D : aO g)
    (T : r6 n M 3) (r : Fin 3) :
    drJ D T r = fun y z =>
      drJ D (fun y w => T y (w ∘ Equiv.swap 0 r)) 0 y (z ∘ Equiv.swap 0 r) := by
  funext y z
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply, Equiv.swap_apply_left]
  congr 1
  congr 1
  ext j
  fin_cases r <;> fin_cases j <;> simp [Equiv.swap_apply_def]
private lemma fqm (D : aO g) (hD : D.adt)
    {T : r6 n M 3} (hT : vX T) (r : Fin 3) :
    vX (drJ D T r) := by
  rw [qkR]
  exact (zpa D hD (hT.perm (Equiv.swap 0 r))).perm (Equiv.swap 0 r)
private lemma zpc (D : aO g) (hD : D.adt)
    {T : r6 n M 3} (hT : vX T)
    (x : M) (a : Qb (𝓡 n) x) (v : Fin 3 → Qb (𝓡 n) x) (r : Fin 3) :
    D.j7 (drJ D T r) x (Fin.cons a v) =
      ∑ i, (D.j7 D.v9 x ![a, v r, g.orthonormalBasis x i] *
          T x (Function.update v r (g.orthonormalBasis x i)) +
        D.e4 x (v r) (g.orthonormalBasis x i) *
          D.j7 T x (Fin.cons a (Function.update v r (g.orthonormalBasis x i)))) := by
  rw [qkR, D.bpY]
  change D.j7 (drJ D
    (fun y w => T y (w ∘ Equiv.swap 0 r)) 0) x (Fin.cons a (v ∘ Equiv.swap 0 r)) = _
  rw [zpb D hD (hT.perm (Equiv.swap 0 r))]
  apply Finset.sum_congr rfl
  intro i _
  rw [D.bpY]
  have hu (w : Qb (𝓡 n) x) :
      Function.update (v ∘ Equiv.swap 0 r) 0 w ∘ Equiv.swap 0 r = Function.update v r w := by
    ext j
    fin_cases r <;> fin_cases j <;> simp [Equiv.swap_apply_def]
  simp only [Function.comp_apply, Equiv.swap_apply_left, Fin.cons_zero, Fin.cons_succ]
  change _ * T x (Function.update (v ∘ Equiv.swap 0 r) 0 (g.orthonormalBasis x i) ∘ Equiv.swap 0 r) +
    _ * D.j7 T x (Fin.cons a
      (Function.update (v ∘ Equiv.swap 0 r) 0 (g.orthonormalBasis x i) ∘ Equiv.swap 0 r)) = _
  rw [hu]
lemma zpd
    (D : aO g) (hD : D.adt)
    {T : r6 n M 3} (hT : vX T) :
    vX (D.aWq T) := by
  have heq : D.aWq T = fun y z =>
      drJ D T 0 y z + drJ D T 1 y z + drJ D T 2 y z := by
    funext y z
    exact Fin.sum_univ_three _
  rw [heq]
  exact ((fqm D hD hT 0).add (fqm D hD hT 1)).add
    (fqm D hD hT 2)
lemma zpe
    (D : aO g) (hD : D.adt)
    {T : r6 n M 3} (hT : vX T)
    (x : M) (a : Qb (𝓡 n) x) (v : Fin 3 → Qb (𝓡 n) x) :
    D.j7 (D.aWq T) x (Fin.cons a v) =
      ∑ r : Fin 3, ∑ i, (D.j7 D.v9 x ![a, v r, g.orthonormalBasis x i] *
          T x (Function.update v r (g.orthonormalBasis x i)) +
        D.e4 x (v r) (g.orthonormalBasis x i) *
          D.j7 T x (Fin.cons a (Function.update v r (g.orthonormalBasis x i)))) := by
  have heq : D.aWq T = fun y z =>
      drJ D T 0 y z + drJ D T 1 y z + drJ D T 2 y z := by
    funext y z
    exact Fin.sum_univ_three _
  rw [heq, D.crw
    ((fqm D hD hT 0).add (fqm D hD hT 1)) (fqm D hD hT 2),
    D.crw (fqm D hD hT 0) (fqm D hD hT 1)]
  simp only [zpc D hD hT, Fin.sum_univ_three]
end PoincareMT.aO
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.ahq
variable {g₀ : k5} {S : l5.{u}}
  {g : RiemannianMetric 3 S.carrier} {tip : S.carrier} {h eta : ℝ}
noncomputable def yKp (C : azy g₀ S g tip h eta) (jh : eta < 1) :
    Qn cZ S.carrier :=
  meA C.map C.inverse (g₀.metric.ball 0 eta⁻¹)
    (jLP g₀.metric 0 eta⁻¹) C.agA C.yF C.tA
    (fun p hp => by
      let : FiniteDimensional ℝ (Qb (𝓡 3) p) :=
        inferInstanceAs (FiniteDimensional ℝ (Qa ℝ (Fin 3)))
      let : FiniteDimensional ℝ (Qb (𝓡 3) (C.map p)) :=
        inferInstanceAs (FiniteDimensional ℝ (Qa ℝ (Fin 3)))
      have hi := yKq C jh hp
      exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (mfderiv (𝓡 3) (𝓡 3) C.map p).toLinearMap) rfl).mp hi⟩)
set_option backward.isDefEq.respectTransparency false in
theorem yKr (C : azy g₀ S g tip h eta)
    (jh : eta < 1)
    (f0G : ∀ A : Matrix (Fin 3) (Fin 3) ℝ,
      (∀ i j, |A i j - if i = j then 1 else 0| ≤ eta) →
        (1 / 2 : ℝ) ≤ Real.sqrt A.det ∧ Real.sqrt A.det ≤ 2)
    {A : Set cZ} (hA : Qo A)
    (hAs : A ⊆ g₀.metric.ball 0 eta⁻¹) :
    m7 g (C.map '' A) ≤
      ENNReal.ofReal (2 * h ^ 3) * m7 g₀.metric A := by
  have hh := C.iO
  let e := yKp C jh
  let e₀ := OpenPartialHomeomorph.refl cZ
  have he : Qd (𝓡 3) (𝓡 3) 1 e e.source :=
    C.agA.of_le (by simp)
  have hei : Qd (𝓡 3) (𝓡 3) 1 e.symm e.target :=
    C.yF.of_le (by simp)
  have he₀ : Qd (𝓡 3) (𝓡 3) 1 e₀ e₀.source := contMDiffOn_id
  have drr : Qd (𝓡 3) (𝓡 3) 1 e₀.symm e₀.target := contMDiffOn_id
  have htarget := ahq.Measure.cBa g e he hei hA hAs
  have oq := ahq.Measure.cBa
    g₀.metric e₀ he₀ drr hA (subset_univ A)
  change m7 g (C.map '' A) =
    ∫⁻ p in A, ENNReal.ofReal (ahq.Measure.asc g C.map p) at htarget
  change m7 g₀.metric (id '' A) =
    ∫⁻ p in A, ENNReal.ofReal (ahq.Measure.asc g₀.metric id p) at oq
  rw [image_id] at oq
  rw [htarget, oq]
  calc
    _ ≤ ∫⁻ p in A, ENNReal.ofReal (2 * h ^ 3) *
        ENNReal.ofReal (ahq.Measure.asc g₀.metric id p) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hA] with p hp
      have hD :
          (mfderiv (𝓡 3) (𝓡 3) (id : cZ → cZ) p).IsInvertible := by
        rw [mfderiv_id]
        exact ⟨ContinuousLinearEquiv.refl ℝ cZ, rfl⟩
      have yJ : ∀ v w : cZ,
          |h⁻¹ ^ 2 * ahq.Measure.axQ g C.map p v w -
            ahq.Measure.axQ g₀.metric id p v w| ≤
          eta * g₀.metric.cV p (mfderiv (𝓡 3) (𝓡 3) id p v) *
            g₀.metric.cV p (mfderiv (𝓡 3) (𝓡 3) id p w) := by
        intro v w
        simpa only [ahq.Measure.axQ, mfderiv_id, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.bilinearComp_apply, id_eq] using!
          p7i C (hAs hp) v w
      have hJ := (yKs g₀.metric g
        id C.map p C.iO f0G hD yJ).2
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * h ^ 3)]
      exact ENNReal.ofReal_le_ofReal hJ
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
end PoincareMT.ahq
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.ahq
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ} (F : bY n M J)
theorem yJU
    (f : Qa ℝ (Fin n) → M) (x : Qa ℝ (Fin n))
    (hD : Function.Bijective (mfderiv (𝓡 n) (𝓡 n) f x))
    {a b k : ℝ} (hab : a ≤ b) (hJ : Icc a b ⊆ J)
    (hscalar : ∀ t ∈ Icc a b, -k ≤ (F.connection t).aF (f x)) :
    ahq.Measure.asc (F.metric b) f x ≤
      Real.exp (k * (b - a)) * ahq.Measure.asc (F.metric a) f x := by
  apply Real.yJV hab
    ((yJN F f x).mono hJ)
    (f' := fun t => -(F.connection t).aF (f x) *
      ahq.Measure.asc (F.metric t) f x)
  · intro t ht
    exact yJO F f x hD
      (mem_of_superset (isOpen_Ioo.mem_nhds ht) (Ioo_subset_Icc_self.trans hJ))
  · intro t ht
    apply mul_le_mul_of_nonneg_right _ (ahq.Measure.d9h _ _ _)
    linarith [hscalar t ⟨ht.1.le, ht.2.le⟩]
variable [T3Space M] [Qi M] [Qr M]
theorem yJW
    (e : Qn (Qa ℝ (Fin n)) M)
    (he : Qd (𝓡 n) (𝓡 n) 1 e e.source)
    (hei : Qd (𝓡 n) (𝓡 n) 1 e.symm e.target)
    {a b k : ℝ} (hab : a ≤ b) (hJ : Icc a b ⊆ J)
    (hscalar : ∀ t ∈ Icc a b, ∀ x : M, -k ≤ (F.connection t).aF x)
    {A : Set (Qa ℝ (Fin n))} (hA : Qo A) (hAs : A ⊆ e.source) :
    m7 (F.metric b) (e '' A) ≤
      ENNReal.ofReal (Real.exp (k * (b - a))) *
        m7 (F.metric a) (e '' A) := by
  have heD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn one_ne_zero, hei.mdifferentiableOn one_ne_zero⟩
  rw [ahq.Measure.cBa (F.metric b) e he hei hA hAs,
    ahq.Measure.cBa (F.metric a) e he hei hA hAs]
  calc
    _ ≤ ∫⁻ x in A, ENNReal.ofReal (Real.exp (k * (b - a))) *
        ENNReal.ofReal (ahq.Measure.asc (F.metric a) e x) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hA] with x hx
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact ENNReal.ofReal_le_ofReal (yJU F e x
        (heD.mfderiv_bijective (hAs hx)) hab hJ (fun t ht => hscalar t ht (e x)))
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
variable [SecondCountableTopology M]
theorem p63
    {a b k : ℝ} (hab : a ≤ b) (hJ : Icc a b ⊆ J)
    (hscalar : ∀ t ∈ Icc a b, ∀ x : M, -k ≤ (F.connection t).aF x)
    {A : Set M} (hA : Qo A) :
    m7 (F.metric b) A ≤
      ENNReal.ofReal (Real.exp (k * (b - a))) * m7 (F.metric a) A := by
  apply ahq.Measure.ebz (U := univ) _ hA (subset_univ A)
  intro p _
  let e := (chartAt (Qa ℝ (Fin n)) p).symm
  refine ⟨e.target, e.open_target, mem_chart_source _ _, ?_⟩
  intro B hB hBe
  have hpre : Qo ((Subtype.val : e.source → Qa ℝ (Fin n)) ⁻¹'
      (e ⁻¹' B)) := hB.preimage e.continuousOn.domRestrict.measurable
  have hC : Qo (e ⁻¹' B ∩ e.source) := by
    simpa only [Subtype.range_coe] using
      (MeasurableEmbedding.subtype_coe e.open_source.measurableSet).measurableSet_preimage.mp
        hpre
  have h := yJW F e contMDiffOn_chart_symm
    contMDiffOn_chart hab hJ hscalar hC inter_subset_right
  rw [image_preimage_inter, e.image_source_eq_target, inter_eq_left.mpr hBe] at h
  exact h
end PoincareMT.ahq
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u v w
namespace PoincareMT.ahq
variable {n : ℕ} {M : Type u} {N : Type v} {ι : Type w}
  [Qc M] [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M] [T3Space M] [Qi M] [Qr M]
  [Qc N] [Qe (Qa ℝ (Fin n)) N]
  [Qf (𝓡 n) ∞ N] [T3Space N] [Qi N] [Qr N]
  {l : Filter ι} [IsCountablyGenerated l] [NeBot l]
theorem yKR
    (g : ι → RiemannianMetric n M) (gT : RiemannianMetric n N)
    (e0 : Qn (Qa ℝ (Fin n)) M)
    (e1 : Qn (Qa ℝ (Fin n)) N)
    (h0 : Qd (𝓡 n) (𝓡 n) 1 e0 e0.source)
    (h0i : Qd (𝓡 n) (𝓡 n) 1 e0.symm e0.target)
    (h1 : Qd (𝓡 n) (𝓡 n) 1 e1 e1.source)
    (h1i : Qd (𝓡 n) (𝓡 n) 1 e1.symm e1.target)
    {C : Set (Qa ℝ (Fin n))} (hC : Qo C)
    (hC0 : C ⊆ e0.source) (hC1 : C ⊆ e1.source)
    (hlim : ∀ x ∈ C, Tendsto (fun t => ahq.Measure.asc (g t) e0 x) l
      (𝓝 (ahq.Measure.asc gT e1 x))) :
    m7 gT (e1 '' C) ≤
      liminf (fun t => m7 (g t) (e0 '' C)) l := by
  have hm (t : ι) : AEMeasurable
      (fun x => ENNReal.ofReal (ahq.Measure.asc (g t) e0 x)) (volume.restrict C) := by
    apply ContinuousOn.aemeasurable _ hC
    intro x hx
    exact (ENNReal.continuous_ofReal.continuousAt.comp
      (ahq.Measure.dbU (g t)
        (h0.contMDiffAt (e0.open_source.mem_nhds (hC0 hx))))).continuousWithinAt
  rw [ahq.Measure.cBa gT e1 h1 h1i hC hC1]
  calc
    _ = ∫⁻ x in C, liminf (fun t => ENNReal.ofReal (ahq.Measure.asc (g t) e0 x)) l := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hC] with x hx
      exact (ENNReal.tendsto_ofReal (hlim x hx)).liminf_eq.symm
    _ ≤ liminf (fun t => ∫⁻ x in C,
        ENNReal.ofReal (ahq.Measure.asc (g t) e0 x)) l := lintegral_liminf_le' hm
    _ = _ := by
      congr 1
      funext t
      exact (ahq.Measure.cBa (g t) e0 h0 h0i hC hC0).symm
theorem yKo
    (g : ι → RiemannianMetric n M) (gT : RiemannianMetric n N)
    (e0 : ℕ → Qn (Qa ℝ (Fin n)) M)
    (e1 : ℕ → Qn (Qa ℝ (Fin n)) N)
    (h0 : ∀ k, Qd (𝓡 n) (𝓡 n) 1 (e0 k) (e0 k).source)
    (h0i : ∀ k, Qd (𝓡 n) (𝓡 n) 1 (e0 k).symm (e0 k).target)
    (h1 : ∀ k, Qd (𝓡 n) (𝓡 n) 1 (e1 k) (e1 k).source)
    (h1i : ∀ k, Qd (𝓡 n) (𝓡 n) 1 (e1 k).symm (e1 k).target)
    (C : ℕ → Set (Qa ℝ (Fin n))) (hC : ∀ k, Qo (C k))
    (hC0 : ∀ k, C k ⊆ (e0 k).source) (hC1 : ∀ k, C k ⊆ (e1 k).source)
    (iCW : Pairwise (fun i j => Disjoint (e0 i '' C i) (e0 j '' C j)))
    (eWS : Pairwise (fun i j => Disjoint (e1 i '' C i) (e1 j '' C j)))
    (hcover : ⋃ k, e1 k '' C k = univ)
    (hlim : ∀ k, ∀ x ∈ C k, Tendsto (fun t => ahq.Measure.asc (g t) (e0 k) x) l
      (𝓝 (ahq.Measure.asc gT (e1 k) x))) :
    m7 gT univ ≤ liminf (fun t => m7 (g t) univ) l := by
  have hm0 (k : ℕ) := (e0 k).mez (hC k) (hC0 k)
  have hm1 (k : ℕ) := (e1 k).mez (hC k) (hC1 k)
  calc
    _ = ∑' k, m7 gT (e1 k '' C k) := by
      rw [← hcover, measure_iUnion eWS hm1]
    _ ≤ ∑' k, liminf (fun t => m7 (g t) (e0 k '' C k)) l :=
      ENNReal.tsum_le_tsum fun k => yKR g gT (e0 k) (e1 k)
        (h0 k) (h0i k) (h1 k) (h1i k) (hC k) (hC0 k) (hC1 k) (hlim k)
    _ ≤ liminf (fun t => ∑' k, m7 (g t) (e0 k '' C k)) l :=
      ENNReal.yJ4 _
    _ ≤ _ := by
      exact Filter.liminf_le_liminf (Eventually.of_forall fun t => tsum_measure_le_measure_univ
        (fun k => (hm0 k).nullMeasurableSet) (fun _ _ h => (iCW h).aedisjoint))
end PoincareMT.ahq
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.ahq
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [T3Space M] [Qi M] [Qr M]
theorem yKS (g : RiemannianMetric n M) :
    IsLocallyFiniteMeasure (m7 g) := by
  constructor
  intro p
  let e := (chartAt (Qa ℝ (Fin n)) p).symm
  let x := chartAt (Qa ℝ (Fin n)) p p
  have hx : x ∈ e.source := (chartAt (Qa ℝ (Fin n)) p).map_source
    (mem_chart_source _ _)
  have he : Qd (𝓡 n) (𝓡 n) 1 e e.source := contMDiffOn_chart_symm
  have hei : Qd (𝓡 n) (𝓡 n) 1 e.symm e.target := contMDiffOn_chart
  have hJ := ahq.Measure.dbU g
    (he.contMDiffAt (e.open_source.mem_nhds hx))
  have hbound : ∀ᶠ y in 𝓝 x,
      ahq.Measure.asc g e y < ahq.Measure.asc g e x + 1 :=
    hJ.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (e.open_source.mem_nhds hx) hbound)
  have hsource : Metric.ball x r ⊆ e.source := fun y hy => (hball hy).1
  have hopen : IsOpen (e '' Metric.ball x r) :=
    e.isOpen_image_of_subset_source Metric.isOpen_ball hsource
  have hp : p ∈ e '' Metric.ball x r := by
    refine ⟨x, Metric.mem_ball_self hr, ?_⟩
    exact (chartAt (Qa ℝ (Fin n)) p).left_inv (mem_chart_source _ _)
  refine ⟨e '' Metric.ball x r, hopen.mem_nhds hp, ?_⟩
  rw [ahq.Measure.cBa g e he hei
    measurableSet_ball hsource]
  calc
    _ ≤ ∫⁻ _y in Metric.ball x r,
        ENNReal.ofReal (ahq.Measure.asc g e x + 1) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      exact ENNReal.ofReal_le_ofReal (hball hy).2.le
    _ < (⊤ : ℝ≥0∞) := by
      simp only [lintegral_const, Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
theorem idi (g : RiemannianMetric n M)
    {K : Set M} (hK : Qh K) : m7 g K < ⊤ := by
  let := yKS g
  exact hK.measure_lt_top
end PoincareMT.ahq
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
universe u v
namespace PoincareMT.ahq
variable {n : ℕ} {M : Type u} {N : Type v}
  [Qc M] [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M] [T3Space M] [Qi M] [Qr M]
  [SecondCountableTopology M]
  [Qc N] [Qe (Qa ℝ (Fin n)) N]
  [Qf (𝓡 n) ∞ N] [T3Space N] [Qi N] [Qr N]
set_option backward.isDefEq.respectTransparency false in
theorem p7h
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (e : Qn M N)
    (he : Qd (𝓡 n) (𝓡 n) 1 e e.source)
    (hei : Qd (𝓡 n) (𝓡 n) 1 e.symm e.target)
    (d7 : ∀ x ∈ e.source, ∀ a b : Qb (𝓡 n) x,
      h.inner (e x) (mfderiv (𝓡 n) (𝓡 n) e x a)
        (mfderiv (𝓡 n) (𝓡 n) e x b) = g.inner x a b)
    {A : Set M} (hA : Qo A) (hAs : A ⊆ e.source) :
    m7 h (e '' A) = m7 g A := by
  let μ := ((m7 h).restrict e.target).map e.symm
  have hlocal : ∀ x ∈ e.source, ∃ V : Set M, IsOpen V ∧ x ∈ V ∧
      ∀ B : Set M, Qo B → B ⊆ V → μ B = m7 g B := by
    intro x hx
    let c := chartAt (Qa ℝ (Fin n)) x
    have hc : Qd (𝓡 n) (𝓡 n) 1 c c.source := contMDiffOn_chart
    have hci : Qd (𝓡 n) (𝓡 n) 1 c.symm c.target := contMDiffOn_chart_symm
    refine ⟨c.source ∩ e.source, c.open_source.inter e.open_source,
      ⟨mem_chart_source _ _, hx⟩, ?_⟩
    intro B hB hBV
    let C := c '' B
    have hBc : B ⊆ c.source := hBV.trans inter_subset_left
    have hBe : B ⊆ e.source := hBV.trans inter_subset_right
    have hC : Qo C := c.mez hB hBc
    have hC0 : C ⊆ c.symm.source := by
      rintro _ ⟨z, hz, rfl⟩
      exact c.map_source (hBc hz)
    let d := c.symm.trans e
    have hC1 : C ⊆ d.source := by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨c.map_source (hBc hz), ?_⟩
      change c.symm (c z) ∈ e.source
      rw [c.left_inv (hBc hz)]
      exact hBe hz
    have hd : Qd (𝓡 n) (𝓡 n) 1 d d.source := by
      intro y hy
      exact ((he.contMDiffAt (e.open_source.mem_nhds hy.2)).comp y
        (hci.contMDiffAt (c.open_target.mem_nhds hy.1))).contMDiffWithinAt
    have hdi : Qd (𝓡 n) (𝓡 n) 1 d.symm d.target := by
      intro y hy
      exact ((hc.contMDiffAt (c.open_source.mem_nhds hy.2)).comp y
        (hei.contMDiffAt (e.open_target.mem_nhds hy.1))).contMDiffWithinAt
    have b0T : c.symm '' C = B := c.symm_image_image_of_subset_source hBc
    have dm4 : d '' C = e '' B := by
      change (e ∘ c.symm) '' C = e '' B
      rw [image_comp, b0T]
    have hJ : ∀ y ∈ C, ahq.Measure.asc h d y =
        ahq.Measure.asc g c.symm y := by
      intro y hy
      have hy0 := hC0 hy
      have hy1 := (hC1 hy).2
      have hD : mfderiv (𝓡 n) (𝓡 n) d y =
          (mfderiv (𝓡 n) (𝓡 n) e (c.symm y)).comp
            (mfderiv (𝓡 n) (𝓡 n) c.symm y) :=
        mfderiv_comp y
          ((he.contMDiffAt (e.open_source.mem_nhds hy1)).mdifferentiableAt one_ne_zero)
          ((hci.contMDiffAt (c.open_target.mem_nhds hy0)).mdifferentiableAt one_ne_zero)
      have zF (a b : Qa ℝ (Fin n)) :
          ahq.Measure.axQ h d y a b = ahq.Measure.axQ g c.symm y a b := by
        simpa only [ahq.Measure.axQ, ContinuousLinearMap.bilinearComp_apply,
          hD, ContinuousLinearMap.comp_apply] using!
          d7 (c.symm y) hy1 (mfderiv (𝓡 n) (𝓡 n) c.symm y a)
            (mfderiv (𝓡 n) (𝓡 n) c.symm y b)
      unfold ahq.Measure.asc
      congr 2
      funext i j
      exact zF _ _
    rw [ahq.Measure.dbT e (m7 h) hB hBe,
      ← dm4, ← b0T,
      ahq.Measure.cBa h d hd hdi hC hC1,
      ahq.Measure.cBa g c.symm hci hc hC hC0]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hC] with y hy
    rw [hJ y hy]
  have yI : μ A ≤ m7 g A := by
    simpa only [one_mul] using ahq.Measure.ebz
      (c := 1) (U := e.source) (fun x hx => by
        obtain ⟨V, hVo, hxV, hV⟩ := hlocal x hx
        exact ⟨V, hVo, hxV, fun B hB hBV => by
          simpa only [one_mul] using (hV B hB hBV).le⟩) hA hAs
  have ano : m7 g A ≤ μ A := by
    simpa only [one_mul] using ahq.Measure.ebz
      (c := 1) (U := e.source) (fun x hx => by
        obtain ⟨V, hVo, hxV, hV⟩ := hlocal x hx
        exact ⟨V, hVo, hxV, fun B hB hBV => by
          simpa only [one_mul] using (hV B hB hBV).ge⟩) hA hAs
  rw [← ahq.Measure.dbT e (m7 h) hA hAs]
  exact le_antisymm yI ano
theorem l67
    (g : RiemannianMetric n M) (h : RiemannianMetric n N) {f : M → N}
    (hf : Qx (𝓡 n) (𝓡 n) ∞ f) (hinj : Function.Injective f)
    (d7 : ∀ x (a b : Qb (𝓡 n) x),
      h.inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x a)
        (mfderiv (𝓡 n) (𝓡 n) f x b) = g.inner x a b)
    {A : Set M} (hA : Qo A) :
    m7 h (f '' A) = m7 g A := by
  cases isEmpty_or_nonempty M with
  | inl hM =>
      have hAe : A = ∅ := Set.eq_empty_of_isEmpty A
      simp only [hAe, image_empty, measure_empty]
  | inr hM =>
      have hfi : Qd (𝓡 n) (𝓡 n) 1 (Function.invFun f) (range f) :=
        (g.fE3 h hf hinj d7).of_le (by simp)
      let e := meA f (Function.invFun f) univ isOpen_univ
        hf.contMDiffOn
        (by simpa only [image_univ] using
          g.fE3 h hf hinj d7)
        (fun _ _ => Function.leftInverse_invFun hinj _)
        (fun x _ => g.aXJ h x (d7 x))
      exact p7h g h e
        (hf.contMDiffOn.of_le (by simp))
        (by
          change Qd (𝓡 n) (𝓡 n) 1 (Function.invFun f) (f '' univ)
          simpa only [image_univ] using hfi)
        (fun x _ => d7 x) hA (subset_univ A)
end PoincareMT.ahq
end
section
open Set MeasureTheory
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.ahq
theorem yKj :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧
      ∀ (M : Type u) [Qc M]
        [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
        [T3Space M] [Qi M] [Qr M]
        (g : RiemannianMetric 3 M) (N : d9 g), N.epsilon ≤ d →
        ENNReal.ofReal (c * N.scale ^ 3 / N.epsilon) ≤
          m7 g (N.region 0 N.epsilon⁻¹) := by
  let q : aZ := ⟨EuclideanSpace.basisFun (Fin 3) ℝ 0,
    by simp⟩
  obtain ⟨r, d, a, hr, hd, ha, amm⟩ := yKC q
  refine ⟨a * r ^ 2, d, mul_pos ha (pow_pos hr _), hd, ?_⟩
  intro M _ _ _ _ _ _ g N cQ
  let c := chartAt (Qa ℝ (Fin 2)) q
  let e := c3x N q
  let A := gLp (c q) r N.epsilon⁻¹
  have hA : Qo A := (yKI _ _ _).measurableSet
  have w8 : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have agg (x : Qa ℝ (Fin 3)) (hx : x ∈ A) :
      (wP x).1 ∈ Metric.ball (c q) r ∧
        (wP x).2 ∈ Ioo 0 N.epsilon⁻¹ :=
    yKK (c q) hr N.epsilon⁻¹ hx
  have hsource : A ⊆ e.source := by
    intro x hx
    rw [j0w]
    exact ⟨(amm _ (agg x hx).1).1,
      (neg_neg_of_pos w8).trans (agg x hx).2.1, (agg x hx).2.2⟩
  have hJ (x : Qa ℝ (Fin 3)) (hx : x ∈ A) :
      N.scale ^ 3 * a ≤ ahq.Measure.asc g e x := by
    let p := wP x
    let Q : Matrix (Fin 3) (Fin 3) ℝ := fun i j => N.scale⁻¹ ^ 2 *
      vh (oP g N.cO) c p i j
    have hp : p.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
      ⟨(neg_neg_of_pos w8).trans (agg x hx).2.1, (agg x hx).2.2⟩
    have hdensity : a ≤ Real.sqrt Q.det := (amm p (agg x hx).1).2 Q (by
      intro i j
      exact (yKM N c p hp i j).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right cQ (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)))
    rw [yKO N q x (hsource hx)]
    exact mul_le_mul_of_nonneg_left hdensity (pow_nonneg N.iO.le _)
  have z9 := ahq.Measure.cBa g e
    ((p7j N q).of_le (by simp))
    ((yKQ N q).of_le (by simp)) hA hsource
  have himage : e '' A ⊆ N.region 0 N.epsilon⁻¹ := by
    rw [← meH N 0 N.epsilon⁻¹
      (neg_nonpos.mpr w8.le) le_rfl]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨(c.symm (wP x).1, (wP x).2),
      ⟨mem_univ _, (agg x hx).2⟩, rfl⟩
  calc
    ENNReal.ofReal (a * r ^ 2 * N.scale ^ 3 / N.epsilon) =
        ENNReal.ofReal (N.scale ^ 3 * a) * volume A := by
      rw [yKJ _ hr.le,
        ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg N.iO.le _) ha.le)]
      congr 1
      simp only [div_eq_mul_inv]
      ring
    _ = ∫⁻ _ in A, ENNReal.ofReal (N.scale ^ 3 * a) := by simp
    _ ≤ m7 g (e '' A) := by
      rw [z9]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hA] with x hx
      exact ENNReal.ofReal_le_ofReal (hJ x hx)
    _ ≤ m7 g (N.region 0 N.epsilon⁻¹) := measure_mono himage
end PoincareMT.ahq
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff ENNReal Bundle
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem obP
    (g : RiemannianMetric n M) {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hcont : Qq (fun t =>
      g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)) (Icc a b)) :
    g.pathELength γ a b = ENNReal.ofReal (∫ t in a..b,
      g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)) := by
  rw [aUb, intervalIntegral.integral_of_le hab,
    ← integral_Icc_eq_integral_Ioc]
  symm
  apply ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc
  exact Filter.Eventually.of_forall fun _ => Real.sqrt_nonneg _
theorem eIb
    (g : RiemannianMetric n M) {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : Qd 𝓘(ℝ, ℝ) (𝓡 n) 1 γ (Icc a b))
    (hcont : Qq (fun t =>
      g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)) (Icc a b)) :
    g.edist (γ a) (γ b) ≤ ENNReal.ofReal (∫ t in a..b,
      g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  rw [← g.obP hab hcont]
  exact Manifold.riemannianEDist_le_pathELength hγ rfl rfl hab
theorem kU2
    (g : RiemannianMetric n M) {γ : ℝ → M} {a b C : ℝ}
    (hab : a ≤ b) (hC : 0 < C)
    (hγ : Qd 𝓘(ℝ, ℝ) (𝓡 n) 1 γ (Icc a b))
    (hcont : Qq (fun t =>
      g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)) (Icc a b)) :
    g.edist (γ a) (γ b) ≤ ENNReal.ofReal
      (((∫ t in a..b,
        (g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)) ^ 2) +
          (b - a) * C ^ 2) / (2 * C)) := by
  let s : ℝ → ℝ := fun t => g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)
  have hs : Ja s volume a b := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hab] using hcont
  have hs2 : Ja (fun t => s t ^ 2) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact hcont.pow 2
  refine (g.eIb hab hγ hcont).trans
    (ENNReal.ofReal_le_ofReal ?_)
  change (∫ t in a..b, s t) ≤ ((∫ t in a..b, s t ^ 2) + (b - a) * C ^ 2) / (2 * C)
  apply (le_div_iff₀ (by positivity : 0 < 2 * C)).mpr
  have h := intervalIntegral.integral_mono_on hab (hs.const_mul (2 * C))
    (hs2.add intervalIntegrable_const)
    (fun t _ => show 2 * C * s t ≤ s t ^ 2 + C ^ 2 by nlinarith [sq_nonneg (s t - C)])
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hs2 intervalIntegrable_const,
    intervalIntegral.integral_const] at h
  simpa only [smul_eq_mul, mul_comm] using h
end PoincareMT.RiemannianMetric
namespace Poincare.aCt.Conjugate
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem obQ
    (g : PoincareMT.RiemannianMetric n M) (p : ℕ → M) (l : ℕ → ℝ)
    (N : ℕ) (hl : ∀ i < N, 0 ≤ l i)
    (hd : ∀ i < N, g.edist (p i) (p (i + 1)) ≤ ENNReal.ofReal (l i)) :
    g.edist (p 0) (p N) ≤ ENNReal.ofReal (∑ i ∈ Finset.range N, l i) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  induction N with
  | zero => simp [PoincareMT.RiemannianMetric.edist, Manifold.riemannianEDist_self]
  | succ N ih =>
    have h := Manifold.riemannianEDist_triangle (I := 𝓡 n)
      (x := p 0) (y := p N) (z := p (N + 1))
    change g.edist (p 0) (p (N + 1)) ≤ g.edist (p 0) (p N) +
      g.edist (p N) (p (N + 1)) at h
    refine (h.trans (add_le_add (ih (fun i hi => hl i (Nat.lt_succ_of_lt hi))
      (fun i hi => hd i (Nat.lt_succ_of_lt hi))) (hd N (Nat.lt_succ_self N)))).trans_eq ?_
    rw [Finset.sum_range_succ, ENNReal.ofReal_add
      (Finset.sum_nonneg fun i hi => hl i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))
      (hl N (Nat.lt_succ_self N))]
theorem twf
    (g : PoincareMT.RiemannianMetric n M) {N : ℕ} (τ : ℕ → ℝ)
    (γ : ℕ → ℝ → M) (p : ℕ → M) {C : ℝ} (hC : 0 < C)
    (hτ : ∀ i < N, τ i ≤ τ (i + 1))
    (hγ : ∀ i < N, Qd 𝓘(ℝ, ℝ) (𝓡 n) 1 (γ i) (Icc (τ i) (τ (i + 1))))
    (hcont : ∀ i < N, Qq (fun t =>
      g.cV (γ i t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (γ i) t 1))
        (Icc (τ i) (τ (i + 1))))
    (hleft : ∀ i < N, γ i (τ i) = p i)
    (hright : ∀ i < N, γ i (τ (i + 1)) = p (i + 1))
    (hmin : ENNReal.ofReal ((τ N - τ 0) * C) ≤ g.edist (p 0) (p N)) :
    (τ N - τ 0) * C ^ 2 ≤ ∑ i ∈ Finset.range N, ∫ t in (τ i)..(τ (i + 1)),
      (g.cV (γ i t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (γ i) t 1)) ^ 2 := by
  let E : ℕ → ℝ := fun i => ∫ t in (τ i)..(τ (i + 1)),
    (g.cV (γ i t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (γ i) t 1)) ^ 2
  let l : ℕ → ℝ := fun i => (E i + (τ (i + 1) - τ i) * C ^ 2) / (2 * C)
  have hl : ∀ i < N, 0 ≤ l i := by
    intro i hi
    have hE : 0 ≤ E i := intervalIntegral.integral_nonneg (hτ i hi)
      (fun _ _ => sq_nonneg _)
    exact div_nonneg (add_nonneg hE (mul_nonneg (sub_nonneg.mpr (hτ i hi))
      (sq_nonneg C))) (by positivity)
  have hd : ∀ i < N, g.edist (p i) (p (i + 1)) ≤ ENNReal.ofReal (l i) := by
    intro i hi
    rw [← hleft i hi, ← hright i hi]
    exact g.kU2 (hτ i hi) hC (hγ i hi) (hcont i hi)
  have h := hmin.trans (obQ g p l N hl hd)
  rw [ENNReal.ofReal_le_ofReal_iff
    (Finset.sum_nonneg fun i hi => hl i (Finset.mem_range.mp hi))] at h
  have hsum : ∑ i ∈ Finset.range N, (τ (i + 1) - τ i) = τ N - τ 0 := by
    clear h hl hd hmin hright hleft hcont hγ hτ
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have heq : (∑ i ∈ Finset.range N, l i) =
      ((∑ i ∈ Finset.range N, E i) + (τ N - τ 0) * C ^ 2) / (2 * C) := by
    simp only [l, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul, hsum]
  rw [heq] at h
  have hh := (le_div_iff₀ (by positivity : 0 < 2 * C)).mp h
  change (τ N - τ 0) * C ^ 2 ≤ ∑ i ∈ Finset.range N, E i
  nlinarith
end Poincare.aCt.Conjugate
end
end
section
namespace PreAbstractSimplicialComplex.aAa
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : AbstractSimplicialComplex ι}
def dZL (c : A.toPreAbstractSimplicialComplex.aAa) :
    {u v : ι} → A.pZ.Walk u v → ZMod 2
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ p => c.value u v + dZL c p
end PreAbstractSimplicialComplex.aAa
end
