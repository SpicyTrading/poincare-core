/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part461
local notation:max "Qa" => ContDiff
local notation:max "Qb" => LinearIndependent
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option warningAsError true
open Set Filter
open scoped Topology ContDiff Manifold
namespace PoincareMT.M64
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference auxiliary : ℝ}
theorem uc6
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary) (hn : 1 ≤ n)
    {c0 c1 : ℝ → ℝ → P.charts.Point}
    (hc0 : akG P.flow c0 (Icc a b))
    (hc1 : akG P.flow c1 (Icc a b))
    (a5p : ∀ t ∈ Ioo a b, aKM P (fun x ↦ c0 x t) t)
    (bku : ∀ t ∈ Ioo a b, aKM P (fun x ↦ c1 x t) t)
    (A0 : agw (P.flow.metric a) (fun x ↦ c0 x a) (fun x ↦ c1 x a))
    {K0 K1 K2 : ℝ} (hK0 : 0 ≤ K0) (af6 : awg F K0 K1 K2) :
    (∀ t ∈ Ico a b,
      czQ (bLC P c0 c1)
        ((2 * (n : ℝ) - 1) * dPH F t * bLC P c0 c1 t) t) ∧
    (∀ s t : ℝ, s ∈ Icc a b → t ∈ Icc a b → s ≤ t →
      bLC P c0 c1 t ≤
        Real.exp ((2 * (n : ℝ) - 1) * K0 * (t - s)) * bLC P c0 c1 s) := by
  let : Fact (0 < circumference) := ⟨P.circle.positive⟩
  let : Fact (0 < auxiliary) := ⟨Q.circle.positive⟩
  let d0 := fun x s ↦ anB Q (Q.circle.quotient 0) (c0 x s)
  let d1 := fun delta x s ↦ anB Q (Q.circle.quotient delta) (c1 x s)
  let mu := fun delta ↦ bLC Q d0 (d1 delta)
  let k := fun t ↦ (2 * (n : ℝ) - 1) * dPH F t
  let rate := (2 * (n : ℝ) - 1) * K0
  have hnonempty := k6N isCompact_univ
    P.circle.positive P hc0 hc1 A0
  have afe := k6O isCompact_univ
    P.circle.positive P hc0 hc1 A0
  have abE (t : ℝ) (ht : t ∈ Icc a b) :
      Tendsto (fun delta ↦ mu delta t) (𝓝[>] 0) (𝓝 (bLC P c0 c1 t)) := by
    obtain ⟨A⟩ := hnonempty t ht
    exact (ugc Q t A).mono_left nhdsWithin_le_nhds
  have hd0 : akG Q.flow d0 (Icc a b) :=
    juD Q (Q.circle.quotient 0) hc0
  have hd1 (delta : ℝ) : akG Q.flow (d1 delta) (Icc a b) :=
    juD Q (Q.circle.quotient delta) hc1
  have z4 : ∀ᶠ delta : ℝ in 𝓝[>] 0,
      ContinuousOn (mu delta) (Icc a b) ∧
      (∀ t ∈ Icc a b, 0 ≤ mu delta t) ∧
      ∀ t ∈ Ioo a b,
        czQ (mu delta) (k t * mu delta t) t ∧
        czQ (mu delta) (rate * mu delta t) t := by
    filter_upwards [Ioo_mem_nhdsGT Q.circle.positive] with delta hdelta
    obtain ⟨B0, -⟩ := juI Q a A0 delta
    refine ⟨k6O isCompact_univ Q.circle.positive Q
      hd0 (hd1 delta) B0,
      otR isCompact_univ Q.circle.positive Q
        hd0 (hd1 delta) B0, ?_⟩
    intro t ht
    obtain ⟨A⟩ := hnonempty t (Ioo_subset_Icc_self ht)
    have yI := ugd P Q hn hc0 hc1 ht
      (a5p t ht) (bku t ht) A hdelta.1 hdelta.2
    have hbounded := jur
      (F := F) isCompact_univ (Ioo_subset_Icc_self ht)
    exact ⟨yI.1 (dPH F t) (otQ hbounded)
      (otS hbounded), yI.2 K0 K1 K2 hK0 af6⟩
  constructor
  · exact cHC.uge afe
      (continuousOn_const.mul (k6L isCompact_univ))
      (z4.mono (fun _ hd ↦ ⟨hd.1, hd.2.1, fun t ht ↦ (hd.2.2 t ht).1⟩)) abE
  · intro s t hs ht hst
    exact cHC.ovk
      (k := fun _ ↦ rate)
      (z4.mono (fun _ hd ↦ ⟨hd.1, hd.2.1, fun x hx ↦ (hd.2.2 x hx).2⟩))
      abE hs ht hst (fun _ _ ↦ le_rfl)
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold Matrix
open PoincareMT.Topology.Surface
namespace PoincareMT
theorem oEr
    {U V : Set d6} (R : bLO (closure U))
    (g : RiemannianMetric 2 d6)
    {alpha beta : ℝ → d6} (ha : Qa ℝ ∞ alpha)
    (hb : Qa ℝ ∞ beta) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hai : InjOn alpha (Icc 0 A)) (hbi : InjOn beta (Icc 0 B))
    (hbase : beta 0 = alpha 0)
    (hind : Qb ℝ
      (![deriv alpha 0, deriv beta 0] : Fin 2 → d6))
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (cW : frontier U = alpha '' Icc 0 A ∪ beta '' Icc 0 B)
    (hfV : frontier V = frontier U)
    (v0 : Euler.ali R.coordinates R.basis) (hv0 : v0.1 = alpha 0)
    (hangle : avo g R.coordinates R.basis v0.1 < Real.pi) :
    ∃ (phi : d6 → ℝ × ℝ)
      (L : d6 ≃L[ℝ] (ℝ × ℝ)),
      HasFDerivAt phi L.toContinuousLinearMap (alpha 0) ∧ phi (alpha 0) = 0 ∧
      L.symm (1, 0) = deriv alpha 0 ∧ L.symm (0, 1) = deriv beta 0 ∧
      (∀ᶠ z in 𝓝 (alpha 0), z ∈ closure U ↔ 0 ≤ (phi z).1 ∧ 0 ≤ (phi z).2) ∧
      avo g R.coordinates R.basis v0.1 =
        g.agT (alpha 0) (deriv alpha 0) (deriv beta 0) := by
  obtain ⟨phi, L, hd, hz, haL, hbL, wD⟩ :=
    oEw R g ha hb hA hB hai hbi
      hbase hind isCompact_empty (notMem_empty (alpha 0)) hU hV hUV
      (by simpa only [union_empty] using cW) hfV v0 hv0 hangle
  have ayv := lc2 R.face R.coordinates R.basis
    R.smooth R.yF R.source R.carrier R.boundary R.bH3
    R.intersections R.bmb g v0 L (hv0.symm ▸ hd) (hv0.symm ▸ hz)
    true (by simpa only [hv0, R.cover, if_true] using wD)
  refine ⟨phi, L, hd, hz, haL, hbL, wD, ?_⟩
  have lc3 : avo g R.coordinates R.basis v0.1 =
      g.agT v0.1 (deriv alpha 0 : d6)
        (deriv beta 0 : d6) := by
    simpa only [if_true, haL, hbL] using ayv
  exact lc3.trans (congrArg (fun p : d6 =>
    g.agT p (deriv alpha 0 : d6)
      (deriv beta 0 : d6)) hv0)
theorem uEW
    {U V : Set d6} (R : bLO (closure U))
    (g : RiemannianMetric 2 d6)
    {alpha beta : ℝ → d6} (ha : Qa ℝ ∞ alpha)
    (hb : Qa ℝ ∞ beta) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hai : InjOn alpha (Icc 0 A)) (hbi : InjOn beta (Icc 0 B))
    (j6 : beta B = alpha A)
    (hind : Qb ℝ
      (![-deriv alpha A, -deriv beta B] : Fin 2 → d6))
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (cW : frontier U = alpha '' Icc 0 A ∪ beta '' Icc 0 B)
    (hfV : frontier V = frontier U)
    (v1 : Euler.ali R.coordinates R.basis) (hv1 : v1.1 = alpha A)
    (hangle : avo g R.coordinates R.basis v1.1 < Real.pi) :
    ∃ (phi : d6 → ℝ × ℝ)
      (L : d6 ≃L[ℝ] (ℝ × ℝ)),
      HasFDerivAt phi L.toContinuousLinearMap (alpha A) ∧ phi (alpha A) = 0 ∧
      L.symm (1, 0) = -deriv alpha A ∧ L.symm (0, 1) = -deriv beta B ∧
      (∀ᶠ z in 𝓝 (alpha A), z ∈ closure U ↔ 0 ≤ (phi z).1 ∧ 0 ≤ (phi z).2) ∧
      avo g R.coordinates R.basis v1.1 =
        g.agT (alpha A) (-deriv alpha A) (-deriv beta B) := by
  have reverse_inj {eta : ℝ → d6} {T : ℝ} (hi : InjOn eta (Icc 0 T)) :
      InjOn (fun t => eta (T - t)) (Icc 0 T) := by
    intro s hs t ht hst
    have h := hi ⟨by linarith [hs.2], by linarith [hs.1]⟩
      ⟨by linarith [ht.2], by linarith [ht.1]⟩ hst
    linarith
  have dAJ (eta : ℝ → d6) (T : ℝ) :
      (fun t => eta (T - t)) '' Icc 0 T = eta '' Icc 0 T := by
    change (eta ∘ fun t => T - t) '' Icc 0 T = _
    rw [image_comp, image_const_sub_Icc]
    simp only [sub_self, sub_zero]
  have har : Qa ℝ ∞ (fun t => alpha (A - t)) :=
    ha.comp (contDiff_const.sub contDiff_id)
  have hbr : Qa ℝ ∞ (fun t => beta (B - t)) :=
    hb.comp (contDiff_const.sub contDiff_id)
  obtain ⟨phi, L, hd, hz, haL, hbL, wD, ayv⟩ :=
    oEr R g har hbr
      hA hB (reverse_inj hai) (reverse_inj hbi)
      (by simpa only [sub_zero] using j6)
      (by simpa only [deriv_comp_const_sub, sub_zero] using hind) hU hV hUV
      (by rw [dAJ, dAJ]; exact cW) hfV v1
      (by simpa only [sub_zero] using hv1) hangle
  refine ⟨phi, L, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [sub_zero] using hd
  · simpa only [sub_zero] using hz
  · simpa only [deriv_comp_const_sub, sub_zero] using haL
  · simpa only [deriv_comp_const_sub, sub_zero] using hbL
  · simpa only [sub_zero] using wD
  · change avo g R.coordinates R.basis v1.1 =
      g.agT (alpha (A - 0))
        (deriv (fun t => alpha (A - t)) 0 : d6)
        (deriv (fun t => beta (B - t)) 0 : d6) at ayv
    have lc3 : avo g R.coordinates R.basis v1.1 =
        g.agT (alpha (A - 0)) (-deriv alpha A : d6)
          (-deriv beta B : d6) := by
      simpa only [deriv_comp_const_sub, sub_zero] using ayv
    exact lc3.trans (congrArg (fun p : d6 =>
      g.agT p (-deriv alpha A : d6)
        (-deriv beta B : d6)) (congrArg alpha (sub_zero A)))
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold
open PoincareMT.Topology.Surface
namespace PoincareMT
theorem oEq
    {I : Type*} [Fintype I] (g : RiemannianMetric 2 d6)
    (F : I → OpenPartialHomeomorph d6 d6)
    (b : I → AffineBasis (Fin 3) ℝ d6) (q : d6) :
    0 ≤ avo g F b q := by
  unfold avo
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro k _
  split_ifs
  · exact Real.arccos_nonneg _
  · exact le_rfl
open Classical in
theorem uE1
    {U V : Set d6} (R : bLO (closure U))
    (g : RiemannianMetric 2 d6)
    {alpha beta : ℝ → d6} (ha : ContDiff ℝ ∞ alpha)
    (hb : ContDiff ℝ ∞ beta) {A B : ℝ} (hA : 0 < A)
    (hai : InjOn alpha (Icc 0 A)) (hbi : InjOn beta (Icc 0 B))
    (bfC : ∀ t ∈ Ioo 0 A, deriv alpha t ≠ 0)
    (bi5 : ∀ t ∈ Ioo 0 B, deriv beta t ≠ 0)
    (hbase : beta 0 = alpha 0) (j6 : beta B = alpha A)
    (nZ : ∀ s ∈ Icc 0 A, ∀ t ∈ Icc 0 B,
      alpha s = beta t → (s = 0 ∧ t = 0) ∨ (s = A ∧ t = B))
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (cW : frontier U = alpha '' Icc 0 A ∪ beta '' Icc 0 B)
    (hfV : frontier V = frontier U)
    (v0 v1 : Euler.ali R.coordinates R.basis)
    (hv0 : v0.1 = alpha 0) (hv1 : v1.1 = alpha A) :
    let _ := Fintype.ofFinite (Euler.ali R.coordinates R.basis)
    (∑ v : Euler.ali R.coordinates R.basis,
      ((if v.1 ∈ frontier U then Real.pi else 2 * Real.pi) -
        avo g R.coordinates R.basis v.1)) =
      2 * Real.pi - avo g R.coordinates R.basis v0.1 -
        avo g R.coordinates R.basis v1.1 := by
  classical
  let _ := Fintype.ofFinite (Euler.ali R.coordinates R.basis)
  let defect (v : Euler.ali R.coordinates R.basis) :=
    (if v.1 ∈ frontier U then Real.pi else 2 * Real.pi) -
      avo g R.coordinates R.basis v.1
  change (∑ v, defect v) = _
  have hzero (v : Euler.ali R.coordinates R.basis)
      (h0 : v.1 ≠ alpha 0) (h1 : v.1 ≠ alpha A) : defect v = 0 := by
    have hf := uE2 R g ha hb hai hbi bfC bi5
      hbase j6 nZ hU hV hUV cW hfV v h0 h1
    simp only [defect, hf, sub_self]
  have dQj : v0.1 ∈ frontier U := by
    rw [cW]
    exact Or.inl ⟨0, ⟨le_rfl, hA.le⟩, hv0.symm⟩
  have hmem1 : v1.1 ∈ frontier U := by
    rw [cW]
    exact Or.inl ⟨A, ⟨hA.le, le_rfl⟩, hv1.symm⟩
  have hne : v0 ≠ v1 := by
    intro h
    exact hA.ne (hai ⟨le_rfl, hA.le⟩ ⟨hA.le, le_rfl⟩
      (hv0.symm.trans ((congrArg Subtype.val h).trans hv1)))
  have hsum : (∑ v, defect v) = ∑ v ∈ ({v0, v1} : Finset _), defect v := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro v _ hv
    apply hzero
    · intro h
      exact hv (Finset.mem_insert.mpr (Or.inl (Subtype.ext (h.trans hv0.symm))))
    · intro h
      exact hv (Finset.mem_insert.mpr (Or.inr
        (Finset.mem_singleton.mpr (Subtype.ext (h.trans hv1.symm)))))
  rw [hsum, Finset.sum_pair hne]
  simp only [defect, if_pos dQj, if_pos hmem1]
  ring
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold
open PoincareMT.Topology.Surface
namespace PoincareMT
private theorem iap {K : Set d6}
    (R : bLO K) (i : Fin R.count) (k : Fin 3) :
    (fun t : ℝ => R.coordinates i
      (AffineMap.lineMap (R.basis i (k + 1)) (R.basis i ((k + 1) + 1)) t)) '' Icc (0 : ℝ) 1 =
      ((R.face i).boundary k).map '' Icc (0 : ℝ) 1 := by
  rw [go5, R.boundary, image_comp]
  congr 1
  unfold affineSegment
  apply image_congr
  intro t _
  simp only [adz, AffineMap.lineMap_apply_module]
  module
open Classical in
theorem oGN
    (N : ajz) {K : Set d6}
    (R : bLO K)
    (Q : ∀ i, RiemannianMetric.a5j N.metric
      (awf (R.coordinates i) (R.basis i)))
    {a b : ℝ} (hab : a ≤ b)
    (bte : InjOn (r9 1) (Icc a b))
    (eta : Bool → ℝ → d6) (L : Bool → ℝ)
    (he : ∀ e, Qa ℝ ∞ (eta e))
    (ow : ∀ e, N.metric.og (eta e) (Icc 0 (L e)))
    (hei : ∀ e, InjOn (eta e) (Icc 0 (L e)))
    (hunit : ∀ e, ∀ t ∈ Icc 0 (L e),
      N.metric.inner (eta e t) (deriv (eta e) t) (deriv (eta e) t) = 1)
    (alR : ∀ p : Fin R.count × Fin 3,
      (∀ q : Fin R.count × Fin 3,
        au9 R.face q.1 q.2 = au9 R.face p.1 p.2 → q = p) →
      ((R.face p.1).boundary p.2).map '' Icc (0 : ℝ) 1 ⊆
        r9 1 '' Icc a b ∨
      ∃ e, ((R.face p.1).boundary p.2).map '' Icc (0 : ℝ) 1 ⊆ eta e '' Icc 0 (L e)) :
    (∑ p : Fin R.count × Fin 3, if ∀ q : Fin R.count × Fin 3,
        au9 R.face q.1 q.2 = au9 R.face p.1 p.2 → q = p then
      a31 N.connection (R.coordinates p.1) (R.basis p.1)
        (Q p.1) (p.2 + 1) ((p.2 + 1) + 1) else 0) ≤
      aMs N.metric N.connection 1 a b := by
  classical
  let turn (p : Fin R.count × Fin 3) := a31 N.connection
    (R.coordinates p.1) (R.basis p.1) (Q p.1) (p.2 + 1) ((p.2 + 1) + 1)
  let unpaired (p : Fin R.count × Fin 3) := ∀ q : Fin R.count × Fin 3,
    au9 R.face q.1 q.2 = au9 R.face p.1 p.2 → q = p
  let onCircle (p : Fin R.count × Fin 3) :=
    ((R.face p.1).boundary p.2).map '' Icc (0 : ℝ) 1 ⊆ r9 1 '' Icc a b
  let E := Finset.univ.filter (fun p => unpaired p ∧ onCircle p)
  have hbound : (∑ p ∈ E, |turn p|) ≤
      aMs N.metric N.connection 1 a b :=
    oGo N R.face R.coordinates R.basis
      R.smooth R.yF R.source R.boundary R.bH3 R.intersections
      Q hab bte E (fun p hp => (Finset.mem_filter.mp hp).2.1)
      (fun p hp => (Finset.mem_filter.mp hp).2.2)
  change (∑ p : Fin R.count × Fin 3, if unpaired p then turn p else 0) ≤ _
  have acM (p : Fin R.count × Fin 3) : (if unpaired p then turn p else 0) ≤
      if p ∈ E then |turn p| else 0 := by
    by_cases hu : unpaired p
    · by_cases hc : onCircle p
      · have hp : p ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hu, hc⟩
        simpa only [if_pos hu, if_pos hp] using le_abs_self (turn p)
      · have hp : p ∉ E := fun hh => hc (Finset.mem_filter.mp hh).2.2
        obtain ⟨e, himage⟩ := (alR p hu).resolve_left hc
        have hzero : turn p = 0 := by
          apply jxc N.connection
            (R.coordinates p.1) (R.basis p.1) (R.smooth p.1) (R.yF p.1)
            (R.source p.1) (Q p.1)
            (by have h (k : Fin 3) : k + 1 ≠ (k + 1) + 1 := by fin_cases k <;> decide
                exact h p.2) (he e) (ow e) (hei e) (hunit e)
          rw [iap R]
          exact himage
        simp only [if_pos hu, if_neg hp, hzero, le_refl]
    · have hp : p ∉ E := fun hh => hu (Finset.mem_filter.mp hh).2.1
      simp only [if_neg hu, if_neg hp, le_refl]
  calc
    _ ≤ ∑ p : Fin R.count × Fin 3, if p ∈ E then |turn p| else 0 :=
      Finset.sum_le_sum fun p _ => acM p
    _ = ∑ p ∈ E, |turn p| := by simp
    _ ≤ _ := hbound
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set MeasureTheory
open scoped Topology ContDiff Manifold Matrix
open PoincareMT.Topology.Surface
namespace PoincareMT
open Classical in
theorem uLa
    (N : ajz) {U V : Set d6}
    (R : bLO (closure U))
    (Q : ∀ i, RiemannianMetric.a5j N.metric
      (awf (R.coordinates i) (R.basis i)))
    (gamma : Bool → ℝ → d6) (sigma : ℝ → d6)
    (T : Bool → ℝ) {S speed : ℝ} (hg : ∀ e, Qa ℝ ∞ (gamma e))
    (hs : Qa ℝ ∞ sigma) (hT : ∀ e, 0 < T e) (hS : 0 < S) (oM : 0 < speed)
    (hinj : ∀ e, InjOn (gamma e) (Icc 0 (T e))) (hsi : InjOn sigma (Icc 0 S))
    (hstart : sigma 0 = gamma false 0) (j6 : sigma S = gamma true (T true))
    (hjoin : gamma false (T false) = gamma true 0)
    (hreg : deriv (gamma false) (T false) ≠ 0)
    (aks : deriv (gamma true) 0 = speed • deriv (gamma false) (T false))
    (hab : ∀ x ∈ Icc 0 (T false), ∀ y ∈ Icc 0 (T true),
      gamma false x = gamma true y → x = T false ∧ y = 0)
    (has : ∀ x ∈ Icc 0 (T false), ∀ y ∈ Icc 0 S,
      gamma false x = sigma y → x = 0 ∧ y = 0)
    (hbs : ∀ x ∈ Icc 0 (T true), ∀ y ∈ Icc 0 S,
      gamma true x = sigma y → x = T true ∧ y = S)
    (l7 : ∀ e, ∀ t ∈ Ioo (0 : ℝ) (T e), deriv (gamma e) t ≠ 0)
    (bFv : ∀ t ∈ Ioo (0 : ℝ) S, deriv sigma t ≠ 0)
    (cfT : deriv (gamma false) 0 ≠ 0)
    (horth : N.metric.inner (gamma false 0) (deriv (gamma false) 0) (deriv sigma 0) = 0)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (hfU : frontier U = gamma false '' Icc 0 (T false) ∪
      gamma true '' Icc 0 (T true) ∪ sigma '' Icc 0 S)
    (hfV : frontier V = frontier U)
    (hclosure : closure U ∪ closure V = univ) (aNL : IsPreconnected V)
    (hnorm : ‖gamma false 0‖ = 1)
    (as2 : 0 < inner ℝ (gamma false 0) (deriv sigma 0))
    (hsub : closure U ⊆ ap4)
    (v0 v1 : Euler.ali R.coordinates R.basis)
    (hv0 : v0.1 = gamma false 0) (hv1 : v1.1 = gamma true (T true)) :
    Real.pi / 2 ≤
      (∫ x in closure U, N.connection.aF x / 2 ∂N.metric.e6) +
        ∑ p : Fin R.count × Fin 3, if ∀ q : Fin R.count × Fin 3,
            au9 R.face q.1 q.2 = au9 R.face p.1 p.2 → q = p then
          a31 N.connection (R.coordinates p.1) (R.basis p.1)
            (Q p.1) (p.2 + 1) ((p.2 + 1) + 1) else 0 := by
  classical
  let _ := Fintype.ofFinite (Euler.ali R.coordinates R.basis)
  let _ : Nonempty (Fin R.count) := by
    obtain ⟨⟨i, _⟩, _⟩ := v0.2
    exact ⟨i⟩
  obtain ⟨loop, hl, he, hi, himage⟩ := oGF gamma sigma T
    (fun e => (hg e).continuous.continuousOn) hs.continuous.continuousOn hT hS
    hinj hsi hstart j6 hjoin hab has hbs
  have d60 : loop '' Icc (0 : ℝ) 2 = frontier U := himage.trans hfU.symm
  have htrace : frontier (⋃ i, (R.face i).carrier) = loop '' Icc (0 : ℝ) 2 := by
    rw [R.cover, (caC hU hV hUV hfV.symm).2, d60]
  have hgb := h9n R.face R.coordinates R.basis
    R.smooth R.yF R.source R.carrier R.boundary R.intersections
    R.bmb (by norm_num : (0 : ℝ) < 2) hl he hi htrace N.connection Q
  have aB6 (v : Euler.ali R.coordinates R.basis) :
      (if v.1 ∈ loop '' Icc (0 : ℝ) 2 then Real.pi else 2 * Real.pi) =
        (if v.1 ∈ frontier U then Real.pi else 2 * Real.pi) := by
    by_cases hv : v.1 ∈ frontier U
    · have hvl : v.1 ∈ loop '' Icc (0 : ℝ) 2 := by rwa [d60]
      simp only [if_pos hv, if_pos hvl]
    · have hvl : v.1 ∉ loop '' Icc (0 : ℝ) 2 := by rwa [d60]
      simp only [if_neg hv, if_neg hvl]
  simp_rw [aB6] at hgb
  rw [R.cover] at hgb
  have aDz := uKK R N.metric gamma sigma T
    hg hs hT hS oM hinj hsi hstart j6 hjoin hreg aks hab has hbs l7 bFv
    cfT horth hU hV hUV hfU hfV hnorm as2 hsub v0 v1 hv0 hv1
  have atM := h9o
    R.face R.coordinates R.basis R.source R.carrier R.boundary R.bmb
    R.intersections hU hV hUV hfV.symm hclosure R.cover aNL
  have fe3 : (1 : ℝ) ≤ (Nat.card (Euler.ali R.coordinates R.basis) : ℝ) -
      Nat.card (aSA R.face) + Nat.card (Fin R.count) := by exact_mod_cast atM
  have fLi := mul_le_mul_of_nonneg_left fe3
    (show 0 ≤ 4 * Real.pi by positivity)
  dsimp only at hgb aDz
  have ajC := fLi.trans_eq hgb.symm
  let curvature := ∫ x in closure U, N.connection.aF x ∂N.metric.e6
  let turning := ∑ p : Fin R.count × Fin 3, if ∀ q : Fin R.count × Fin 3,
      au9 R.face q.1 q.2 = au9 R.face p.1 p.2 → q = p then
    a31 N.connection (R.coordinates p.1) (R.basis p.1)
      (Q p.1) (p.2 + 1) ((p.2 + 1) + 1) else 0
  let defects := ∑ v : Euler.ali R.coordinates R.basis,
    ((if v.1 ∈ frontier U then Real.pi else 2 * Real.pi) -
      avo N.metric R.coordinates R.basis v.1)
  have eIu : 4 * Real.pi * 1 ≤ curvature + 2 * turning + 2 * defects := by
    convert ajC using 1
    · rfl
    · congr 2
      congr 1
      apply Finset.sum_congr rfl
      intro p _
      split_ifs <;> rfl
  change defects ≤ 3 * Real.pi / 2 at aDz
  rw [integral_div]
  change Real.pi / 2 ≤ curvature / 2 + turning
  linarith only [eIu, aDz]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold Matrix Bundle
open PoincareMT.Topology.Surface Poincare.Topology.Plane.anf
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem oDn
    {g : RiemannianMetric 2 d6} (D : aO g)
    {q : ℝ → d6} (hq : Qa ℝ ∞ q) {L : ℝ} (hL : 0 < L)
    (j6 : q 0 = q L) (hinj : InjOn q (Ico 0 L))
    (ow : g.og q (Icc 0 L))
    (hunit : ∀ x ∈ Icc 0 L, g.inner (q x) (deriv q x) (deriv q x) = 1)
    (hind : Qb ℝ
      (![deriv q 0, -deriv q L] : Fin 2 → d6))
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V) (hfU : frontier U = q '' Icc 0 L)
    (hfV : frontier V = q '' Icc 0 L)
    (hclosure : closure U ∪ closure V = univ) (aNL : IsPreconnected V)
    (hcompact : IsCompact (closure U)) :
    Real.pi ≤ ∫ x in closure U, D.aF x / 2 ∂g.e6 := by
  have l7 (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) L) : deriv q x ≠ 0 := by
    intro hz
    have hu := hunit x (Ioo_subset_Icc_self hx)
    simp only [hz, map_zero] at hu
    norm_num at hu
  obtain ⟨gamma, aAg, kN, gvj, dQe, oDs,
      uCU, uCV⟩ :=
    uCW hq hL j6 hinj l7
      hU hV hdisj hfU hfV
  have feT : g.og gamma (Icc 0 L) := by
    rcases aAg with rfl | rfl
    · exact ow
    · have h : g.og (fun x => q (-1 * x + L)) (Icc 0 L) := by
        intro x hx
        apply ow.bip (-1) L
        exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have heq : (fun x => q (L - x)) = (fun x => q (-1 * x + L)) := by
        funext x
        congr 1
        ring
      rw [heq]
      exact h
  have uCX (x : ℝ) (hx : x ∈ Icc 0 L) :
      g.inner (gamma x) (deriv gamma x) (deriv gamma x) = 1 := by
    rcases aAg with rfl | rfl
    · exact hunit x hx
    · rw [deriv_comp_const_sub]
      simp only [map_neg, neg_apply, neg_neg]
      exact hunit _ ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have uCY : Qb ℝ
      (![deriv gamma 0, -deriv gamma L] : Fin 2 → d6) := by
    rcases aAg with rfl | rfl
    · exact hind
    · simp only [deriv_comp_const_sub, sub_zero, sub_self, neg_neg]
      convert hind.comp (Equiv.swap (0 : Fin 2) 1) (Equiv.swap _ _).injective using 1
      ext i
      fin_cases i <;> simp
  have oDt : frontier U = gamma '' Icc 0 L := hfU.trans oDs.symm
  have oDu : frontier V = gamma '' Icc 0 L := hfV.trans oDs.symm
  obtain ⟨m, face, F, b, hF, hFi, hsource, o7, fq,
      cW, hinter, hcover⟩ :=
    uCZ kN hL gvj dQe
      uCU uCY hU hV hdisj oDt oDu hcompact uCV
  exact uC0
    face F b hF hFi hsource o7 fq hinter cW D kN hL
      gvj dQe feT uCX hU hV hdisj oDt oDu
      hclosure aNL hcover
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold Matrix
open PoincareMT.Topology.Surface
namespace PoincareMT
open Classical in
theorem uNF
    {U V : Set d6} (R : bLO (closure U))
    (g : RiemannianMetric 2 d6)
    {base alpha beta : ℝ → d6} {D A B : ℝ}
    (hc : ContDiff ℝ ∞ base) (ha : ContDiff ℝ ∞ alpha) (hb : ContDiff ℝ ∞ beta)
    (hD : 0 < D) (hA : 0 < A) (hB : 0 < B)
    (hci : InjOn base (Icc 0 D)) (hai : InjOn alpha (Icc 0 A))
    (hbi : InjOn beta (Icc 0 B))
    (cHR : ∀ t ∈ Ioo 0 D, deriv base t ≠ 0)
    (bfC : ∀ t ∈ Ioo 0 A, deriv alpha t ≠ 0)
    (bi5 : ∀ t ∈ Ioo 0 B, deriv beta t ≠ 0)
    (bqE : base 0 = alpha 0) (bqF : base D = beta 0)
    (nZ : alpha A = beta B)
    (aM6 : ∀ s ∈ Icc 0 D, ∀ t ∈ Icc 0 A, base s = alpha t → s = 0 ∧ t = 0)
    (aO8 : ∀ s ∈ Icc 0 D, ∀ t ∈ Icc 0 B, base s = beta t → s = D ∧ t = 0)
    (ao6 : ∀ s ∈ Icc 0 A, ∀ t ∈ Icc 0 B, alpha s = beta t → s = A ∧ t = B)
    (cfT : deriv base 0 ≠ 0) (eMt : deriv base D ≠ 0)
    (bvA : g.inner (base 0) (deriv base 0) (deriv alpha 0) = 0)
    (ffu : g.inner (base D) (deriv base D) (deriv beta 0) = 0)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (cW : frontier U = base '' Icc 0 D ∪ (alpha '' Icc 0 A ∪ beta '' Icc 0 B))
    (hfV : frontier V = frontier U)
    (bz3 : ‖base 0‖ = 1) (eMP : ‖base D‖ = 1)
    (bvB : 0 < inner ℝ (base 0) (deriv alpha 0))
    (fMc : 0 < inner ℝ (base D) (deriv beta 0))
    (hsub : closure U ⊆ ap4)
    (v0 v1 vT : Euler.ali R.coordinates R.basis)
    (hv0 : v0.1 = base 0) (hv1 : v1.1 = base D) (hvT : vT.1 = alpha A) :
    let _ := Fintype.ofFinite (Euler.ali R.coordinates R.basis)
    (∑ v : Euler.ali R.coordinates R.basis,
      ((if v.1 ∈ frontier U then Real.pi else 2 * Real.pi) -
        avo g R.coordinates R.basis v.1)) =
      2 * Real.pi - avo g R.coordinates R.basis vT.1 := by
  classical
  let _ := Fintype.ofFinite (Euler.ali R.coordinates R.basis)
  let defect (v : Euler.ali R.coordinates R.basis) :=
    (if v.1 ∈ frontier U then Real.pi else 2 * Real.pi) -
      avo g R.coordinates R.basis v.1
  change (∑ v, defect v) = _
  have hzero (v : Euler.ali R.coordinates R.basis)
      (h0 : v.1 ≠ base 0) (h1 : v.1 ≠ base D) (hT : v.1 ≠ alpha A) : defect v = 0 := by
    have hf := uNG R g hc ha hb hci hai hbi
      cHR bfC bi5 bqE bqF nZ aM6 aO8 ao6 hU hV hUV cW hfV
      v h0 h1 hT
    simp only [defect, hf, sub_self]
  have hp0 : base 0 ∉ beta '' Icc 0 B := by
    rintro ⟨t, ht, he⟩
    exact hD.ne (aO8 0 ⟨le_rfl, hD.le⟩ t ht he.symm).1
  have iaC := jxM R.face R.coordinates R.basis
    R.smooth R.yF R.source R.carrier R.boundary R.bH3
    R.intersections R.bmb g hc ha hD hA hci hai bqE.symm cfT
    bvA (isCompact_Icc.image hb.continuous) hp0 hU hV hUV
    (cW.trans (by ac_rfl)) hfV bz3 bvB hsub R.cover v0 hv0
  have hri : InjOn (fun s => base (D - s)) (Icc 0 D) := by
    intro s hs t ht he
    have h := hci ⟨by linarith [hs.2], by linarith [hs.1]⟩
      ⟨by linarith [ht.2], by linarith [ht.1]⟩ he
    linarith
  have aNN : (fun s => base (D - s)) '' Icc 0 D = base '' Icc 0 D := by
    change (base ∘ fun s => D - s) '' Icc 0 D = _
    rw [image_comp, image_const_sub_Icc]
    simp only [sub_self, sub_zero]
  have hp1 : base (D - 0) ∉ alpha '' Icc 0 A := by
    rw [sub_zero]
    rintro ⟨t, ht, he⟩
    exact hD.ne' (aM6 D ⟨hD.le, le_rfl⟩ t ht he.symm).1
  have hrd : deriv (fun s => base (D - s)) 0 = -deriv base D := by
    rw [deriv_comp_const_sub, sub_zero]
  have uNH : deriv (fun s => base (D - s)) 0 ≠ 0 := by
    rw [hrd]
    exact neg_ne_zero.mpr eMt
  have uNI : g.inner (base (D - 0))
      (deriv (fun s => base (D - s)) 0 : d6)
      (deriv beta 0 : d6) = 0 := by
    rw [sub_zero, hrd, map_neg, neg_apply, ffu, neg_zero]
  have bx9 : frontier U = (fun s => base (D - s)) '' Icc 0 D ∪
      beta '' Icc 0 B ∪ alpha '' Icc 0 A := by
    rw [aNN]
    exact cW.trans (by ac_rfl)
  have hrc : ContDiff ℝ ∞ (fun s => base (D - s)) :=
    hc.comp (contDiff_const.sub contDiff_id)
  have uNJ := jxM R.face R.coordinates R.basis
    R.smooth R.yF R.source R.carrier R.boundary R.bH3
    R.intersections R.bmb g
    hrc hb hD hB hri hbi
    (by simpa only [sub_zero] using bqF.symm) uNH uNI
    (isCompact_Icc.image ha.continuous) hp1 hU hV hUV bx9 hfV
    (by simpa only [sub_zero] using eMP) (by simpa only [sub_zero] using fMc)
    hsub R.cover v1 (by simpa only [sub_zero] using hv1)
  have dQj : v0.1 ∈ frontier U := by
    rw [cW]
    exact Or.inl ⟨0, ⟨le_rfl, hD.le⟩, hv0.symm⟩
  have hmem1 : v1.1 ∈ frontier U := by
    rw [cW]
    exact Or.inl ⟨D, ⟨hD.le, le_rfl⟩, hv1.symm⟩
  have d2n : vT.1 ∈ frontier U := by
    rw [cW]
    exact Or.inr (Or.inl ⟨A, ⟨hA.le, le_rfl⟩, hvT.symm⟩)
  have hd0 : defect v0 = Real.pi / 2 := by
    dsimp only [defect]
    rw [if_pos dQj, iaC]
    ring
  have hd1 : defect v1 = Real.pi / 2 := by
    dsimp only [defect]
    rw [if_pos hmem1, uNJ]
    ring
  have hdT : defect vT = Real.pi -
      avo g R.coordinates R.basis vT.1 := by
    simp only [defect, if_pos d2n]
  have jx7 : v0 ≠ v1 := by
    intro he
    have h := hci ⟨le_rfl, hD.le⟩ ⟨hD.le, le_rfl⟩
      (hv0.symm.trans ((congrArg Subtype.val he).trans hv1))
    exact hD.ne h
  have uNK : v0 ≠ vT := by
    intro he
    have h := aM6 0 ⟨le_rfl, hD.le⟩ A ⟨hA.le, le_rfl⟩
      (hv0.symm.trans ((congrArg Subtype.val he).trans hvT))
    exact hA.ne' h.2
  have uNL : v1 ≠ vT := by
    intro he
    have h := aM6 D ⟨hD.le, le_rfl⟩ A ⟨hA.le, le_rfl⟩
      (hv1.symm.trans ((congrArg Subtype.val he).trans hvT))
    exact hD.ne' h.1
  have hsum : (∑ v, defect v) = ∑ v ∈ ({v0, v1, vT} : Finset _), defect v := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro v _ hv
    apply hzero
    · intro h
      exact hv (by simp only [Finset.mem_insert, Finset.mem_singleton]
                   exact Or.inl (Subtype.ext (h.trans hv0.symm)))
    · intro h
      exact hv (by simp only [Finset.mem_insert, Finset.mem_singleton]
                   exact Or.inr (Or.inl (Subtype.ext (h.trans hv1.symm))))
    · intro h
      exact hv (by simp only [Finset.mem_insert, Finset.mem_singleton]
                   exact Or.inr (Or.inr (Subtype.ext (h.trans hvT.symm))))
  rw [hsum, Finset.sum_insert (by simp [jx7, uNK]), Finset.sum_pair uNL,
    hd0, hd1, hdT]
  ring
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold Matrix
open PoincareMT.Topology.Surface
namespace PoincareMT
private theorem reverse_inj {gamma : ℝ → d6} {T : ℝ}
    (hi : InjOn gamma (Icc 0 T)) : InjOn (fun s => gamma (T - s)) (Icc 0 T) := by
  intro s hs t ht he
  have h := hi ⟨by linarith [hs.2], by linarith [hs.1]⟩
    ⟨by linarith [ht.2], by linarith [ht.1]⟩ he
  linarith
private theorem dAJ (gamma : ℝ → d6) (T : ℝ) :
    (fun s => gamma (T - s)) '' Icc 0 T = gamma '' Icc 0 T := by
  change (gamma ∘ fun s => T - s) '' Icc 0 T = _
  rw [image_comp, image_const_sub_Icc]
  simp only [sub_self, sub_zero]
theorem uND
    {U V : Set d6} (R : bLO (closure U))
    (g : RiemannianMetric 2 d6)
    {base alpha beta : ℝ → d6} {D A B : ℝ}
    (hc : Qa ℝ ∞ base) (ha : Qa ℝ ∞ alpha) (hb : Qa ℝ ∞ beta)
    (hA : 0 < A) (hB : 0 < B)
    (hai : InjOn alpha (Icc 0 A)) (hbi : InjOn beta (Icc 0 B))
    (nZ : alpha A = beta B)
    (aM6 : ∀ s ∈ Icc 0 D, ∀ t ∈ Icc 0 A, base s = alpha t → s = 0 ∧ t = 0)
    (dQk : Qb ℝ
      (![-deriv alpha A, -deriv beta B] : Fin 2 → d6))
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (cW : frontier U = base '' Icc 0 D ∪ (alpha '' Icc 0 A ∪ beta '' Icc 0 B))
    (hfV : frontier V = frontier U)
    (vT : Euler.ali R.coordinates R.basis) (hvT : vT.1 = alpha A)
    (hangle : avo g R.coordinates R.basis vT.1 < Real.pi) :
    ∃ (phi : d6 → ℝ × ℝ)
      (L : d6 ≃L[ℝ] (ℝ × ℝ)),
      HasFDerivAt phi L.toContinuousLinearMap (alpha A) ∧ phi (alpha A) = 0 ∧
      L.symm (1, 0) = -deriv alpha A ∧ L.symm (0, 1) = -deriv beta B ∧
      (∀ᶠ z in 𝓝 (alpha A), z ∈ closure U ↔ 0 ≤ (phi z).1 ∧ 0 ≤ (phi z).2) := by
  have har : Qa ℝ ∞ (fun s => alpha (A - s)) :=
    ha.comp (contDiff_const.sub contDiff_id)
  have hbr : Qa ℝ ∞ (fun s => beta (B - s)) :=
    hb.comp (contDiff_const.sub contDiff_id)
  have hbase : beta (B - 0) = alpha (A - 0) := by
    simpa only [sub_zero] using nZ.symm
  have hind : Qb ℝ
      (![deriv (fun s => alpha (A - s)) 0, deriv (fun s => beta (B - s)) 0] :
        Fin 2 → d6) := by
    simpa only [deriv_comp_const_sub, sub_zero] using dQk
  have hpW : alpha (A - 0) ∉ base '' Icc 0 D := by
    rw [sub_zero]
    rintro ⟨s, hs, he⟩
    exact hA.ne' (aM6 s hs A ⟨hA.le, le_rfl⟩ he).2
  have bx9 : frontier U = (fun s => alpha (A - s)) '' Icc 0 A ∪
      (fun s => beta (B - s)) '' Icc 0 B ∪ base '' Icc 0 D := by
    rw [dAJ, dAJ]
    exact cW.trans (by ac_rfl)
  obtain ⟨phi, L, hd, hz, hu, hv, hr⟩ := oEw
    R g har hbr hA hB (reverse_inj hai) (reverse_inj hbi) hbase hind
    (isCompact_Icc.image hc.continuous) hpW hU hV hUV bx9 hfV vT
    (by simpa only [sub_zero] using hvT) hangle
  refine ⟨phi, L, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [sub_zero] using hd
  · simpa only [sub_zero] using hz
  · simpa only [deriv_comp_const_sub, sub_zero] using hu
  · simpa only [deriv_comp_const_sub, sub_zero] using hv
  · simpa only [sub_zero] using hr
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold Bundle
open PoincareMT.Topology.Surface
namespace PoincareMT
private theorem lfv
    {I : Type*} [Fintype I] (g : RiemannianMetric 2 d6)
    (F : I → OpenPartialHomeomorph d6 d6)
    (b : I → AffineBasis (Fin 3) ℝ d6) (q : d6) :
    0 ≤ avo g F b q := by
  unfold avo
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro k _
  split_ifs
  · exact Real.arccos_nonneg _
  · exact le_rfl
open Classical in
theorem uLK
    {I : Type*} [Fintype I] (face : I → auq d6)
    (F : I → OpenPartialHomeomorph d6 d6)
    (b : I → AffineBasis (Fin 3) ℝ d6)
    (hF : ∀ i, ContMDiffOn (𝓡 2) (𝓡 2) ∞ (F i) (F i).source)
    (hFi : ∀ i, ContMDiffOn (𝓡 2) (𝓡 2) ∞ (F i).symm (F i).target)
    (hsource : ∀ i, convexHull ℝ (range (b i)) ⊆ (F i).source)
    (o7 : ∀ i, (face i).carrier = F i '' convexHull ℝ (range (b i)))
    (fq : ∀ i k, ((face i).boundary k).map = F i ∘
      adz (b i (k.succAbove 0)) (b i (k.succAbove 1)))
    (hinj : ∀ i k, InjOn ((face i).boundary k).map (Icc (0 : ℝ) 1))
    (hinter : ∀ i j, i ≠ j →
      (∃ k l : Fin 3, (face i).carrier ∩ (face j).carrier =
          ((face i).boundary k).map '' Icc (0 : ℝ) 1 ∧
        ((face i).boundary k).map '' Icc (0 : ℝ) 1 =
          ((face j).boundary l).map '' Icc (0 : ℝ) 1) ∨
      ∃ w : Fin 3, (face i).carrier ∩ (face j).carrier ⊆ {F i (b i w)})
    (cW : ∀ i j, i ≠ j →
      (face i).carrier ∩ (face j).carrier ⊆ frontier (face i).carrier)
    (g : RiemannianMetric 2 d6)
    {alpha beta : ℝ → d6} (ha : ContDiff ℝ ∞ alpha)
    (hb : ContDiff ℝ ∞ beta) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hai : InjOn alpha (Icc 0 A)) (hbi : InjOn beta (Icc 0 B))
    (hbase : beta 0 = alpha 0) (j6 : beta B = alpha A)
    (nZ : ∀ s ∈ Icc 0 A, ∀ t ∈ Icc 0 B,
      alpha s = beta t → (s = 0 ∧ t = 0) ∨ (s = A ∧ t = B))
    (ha0 : deriv alpha 0 ≠ 0)
    (bfC : ∀ p ∈ Ioo (0 : ℝ) A, deriv alpha p ≠ 0)
    (bi5 : ∀ p ∈ Ioo (0 : ℝ) B, deriv beta p ≠ 0)
    (horth : g.inner (alpha 0) (deriv alpha 0) (deriv beta 0) = 0)
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V)
    (hfU : frontier U = alpha '' Icc 0 A ∪ beta '' Icc 0 B)
    (hfV : frontier V = frontier U)
    (hnorm : ‖alpha 0‖ = 1) (as2 : 0 < inner ℝ (alpha 0) (deriv beta 0))
    (hsub : closure U ⊆ ap4)
    (hcover : (⋃ i, (face i).carrier) = closure U)
    (v0 v1 : Euler.ali F b) (hv0 : v0.1 = alpha 0) (hv1 : v1.1 = alpha A) :
    let _ := Fintype.ofFinite (Euler.ali F b)
    (∑ v : Euler.ali F b,
      ((if v.1 ∈ alpha '' Icc 0 A ∪ beta '' Icc 0 B then Real.pi else 2 * Real.pi) -
        avo g F b v.1)) ≤ 3 * Real.pi / 2 := by
  classical
  let _ := Fintype.ofFinite (Euler.ali F b)
  let defect (v : Euler.ali F b) :=
    (if v.1 ∈ alpha '' Icc 0 A ∪ beta '' Icc 0 B then Real.pi else 2 * Real.pi) -
      avo g F b v.1
  change (∑ v, defect v) ≤ _
  have htrace : frontier (⋃ i, (face i).carrier) =
      alpha '' Icc 0 A ∪ beta '' Icc 0 B := by
    rw [hcover, (caC hU hV hdisj hfV.symm).2, hfU]
  have hzero (v : Euler.ali F b)
      (epO : v.1 ≠ alpha 0) (b0S : v.1 ≠ alpha A) : defect v = 0 := by
    by_cases cQZ : v.1 ∈ alpha '' Icc 0 A ∪ beta '' Icc 0 B
    · rcases cQZ with uLL | uLM
      · obtain ⟨p, hp, hpv⟩ := uLL
        have hp0 : 0 < p := lt_of_le_of_ne hp.1 (fun h =>
          epO (hpv.symm.trans (congrArg alpha h.symm)))
        have hpA : p < A := lt_of_le_of_ne hp.2 (fun h =>
          b0S (hpv.symm.trans (congrArg alpha h)))
        have hpK : alpha p ∉ beta '' Icc 0 B := by
          rintro ⟨t, ht, htp⟩
          rcases nZ p hp t ht htp.symm with h | h
          · exact hp0.ne' h.1
          · exact hpA.ne h.1
        have ayv := h9q face F b hF hFi hsource
          o7 fq hinj hinter cW g ha hai ⟨hp0, hpA⟩ (bfC p ⟨hp0, hpA⟩)
          (isCompact_Icc.image hb.continuous) hpK hU hV hdisj hfU hfV hcover v hpv.symm
        have hmem : v.1 ∈ alpha '' Icc 0 A ∪ beta '' Icc 0 B := Or.inl ⟨p, hp, hpv⟩
        simp only [defect, if_pos hmem, ayv, sub_self]
      · obtain ⟨p, hp, hpv⟩ := uLM
        have hp0 : 0 < p := lt_of_le_of_ne hp.1 (fun h =>
          epO (hpv.symm.trans ((congrArg beta h.symm).trans hbase)))
        have hpB : p < B := lt_of_le_of_ne hp.2 (fun h =>
          b0S (hpv.symm.trans ((congrArg beta h).trans j6)))
        have hpK : beta p ∉ alpha '' Icc 0 A := by
          rintro ⟨t, ht, htp⟩
          rcases nZ t ht p hp htp with h | h
          · exact hp0.ne' h.2
          · exact hpB.ne h.2
        have bLD : frontier U = beta '' Icc 0 B ∪ alpha '' Icc 0 A :=
          hfU.trans (union_comm _ _)
        have ayv := h9q face F b hF hFi hsource
          o7 fq hinj hinter cW g hb hbi ⟨hp0, hpB⟩ (bi5 p ⟨hp0, hpB⟩)
          (isCompact_Icc.image ha.continuous) hpK hU hV hdisj bLD hfV hcover v hpv.symm
        have hmem : v.1 ∈ alpha '' Icc 0 A ∪ beta '' Icc 0 B := Or.inr ⟨p, hp, hpv⟩
        simp only [defect, if_pos hmem, ayv, sub_self]
    · have eN0 : v.1 ∈ ⋃ i, (face i).carrier := by
        obtain ⟨⟨i, k⟩, hik⟩ := v.2
        apply mem_iUnion.mpr
        refine ⟨i, ?_⟩
        rw [o7]
        exact ⟨b i k, subset_convexHull ℝ _ (mem_range_self k), hik⟩
      have hvint : v.1 ∈ interior (⋃ i, (face i).carrier) := by
        by_contra h
        exact cQZ (htrace ▸ ⟨subset_closure eN0, h⟩)
      have ayv := h9r face F b hF hFi hsource
        o7 fq hinj hinter cW g v hvint
      simp only [defect, if_neg cQZ, ayv, sub_self]
  have iaC := uLN face F b hF hFi hsource o7
    fq hinj hinter cW g ha hb hA hB hai hbi hbase ha0 horth hU hV hdisj
    hfU hfV hnorm as2 hsub hcover v0 hv0
  have dQj : v0.1 ∈ alpha '' Icc 0 A ∪ beta '' Icc 0 B :=
    Or.inl ⟨0, ⟨le_rfl, hA.le⟩, hv0.symm⟩
  have hmem1 : v1.1 ∈ alpha '' Icc 0 A ∪ beta '' Icc 0 B :=
    Or.inl ⟨A, ⟨hA.le, le_rfl⟩, hv1.symm⟩
  have iaD : defect v0 = Real.pi / 2 := by
    dsimp only [defect]
    rw [if_pos dQj, iaC]
    ring
  have uKL : defect v1 ≤ Real.pi := by
    dsimp only [defect]
    rw [if_pos hmem1]
    exact sub_le_self _ (lfv g F b v1.1)
  have hne : v0 ≠ v1 := by
    intro h
    have heq : alpha 0 = alpha A := hv0.symm.trans ((congrArg Subtype.val h).trans hv1)
    exact hA.ne (hai ⟨le_rfl, hA.le⟩ ⟨hA.le, le_rfl⟩ heq)
  have hsum : (∑ v, defect v) = ∑ v ∈ ({v0, v1} : Finset _), defect v := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro v _ hv
    apply hzero
    · intro h
      exact hv (Finset.mem_insert.mpr (Or.inl (Subtype.ext (h.trans hv0.symm))))
    · intro h
      exact hv (Finset.mem_insert.mpr (Or.inr
        (Finset.mem_singleton.mpr (Subtype.ext (h.trans hv1.symm)))))
  rw [hsum, Finset.sum_pair hne, iaD]
  linarith
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Matrix
open Poincare.Topology.Plane.Curves PoincareMT.Topology.Surface
namespace PoincareMT
theorem uEN
    (gamma : Bool → ℝ → d6) (sigma : ℝ → d6)
    (T : Bool → ℝ) {S speed : ℝ} (hg : ∀ e, Qa ℝ ∞ (gamma e))
    (hs : Qa ℝ ∞ sigma) (hT : ∀ e, 0 < T e) (hS : 0 < S) (oM : 0 < speed)
    (hinj : ∀ e, InjOn (gamma e) (Icc 0 (T e))) (hsi : InjOn sigma (Icc 0 S))
    (hstart : sigma 0 = gamma false 0) (j6 : sigma S = gamma true (T true))
    (hjoin : gamma false (T false) = gamma true 0)
    (hreg : deriv (gamma false) (T false) ≠ 0)
    (aks : deriv (gamma true) 0 = speed • deriv (gamma false) (T false))
    (hab : ∀ x ∈ Icc 0 (T false), ∀ y ∈ Icc 0 (T true),
      gamma false x = gamma true y → x = T false ∧ y = 0)
    (has : ∀ x ∈ Icc 0 (T false), ∀ y ∈ Icc 0 S,
      gamma false x = sigma y → x = 0 ∧ y = 0)
    (hbs : ∀ x ∈ Icc 0 (T true), ∀ y ∈ Icc 0 S,
      gamma true x = sigma y → x = T true ∧ y = S)
    (l7 : ∀ e, ∀ t ∈ Ioo 0 (T e), deriv (gamma e) t ≠ 0)
    (bFv : ∀ t ∈ Ioo 0 S, deriv sigma t ≠ 0)
    (bAl : Qb ℝ
      (![deriv (gamma false) 0, deriv sigma 0] : Fin 2 → d6))
    (bAk : Qb ℝ
      (![-deriv (gamma true) (T true), -deriv sigma S] : Fin 2 → d6))
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (cW : frontier U = gamma false '' Icc 0 (T false) ∪
      gamma true '' Icc 0 (T true) ∪ sigma '' Icc 0 S)
    (hfV : frontier V = frontier U) (hcompact : IsCompact (closure U)) :
    ∃ R : bLO (closure U),
      ∃ v0 vj v1 : Euler.ali R.coordinates R.basis,
        v0.1 = gamma false 0 ∧ vj.1 = gamma false (T false) ∧ v1.1 = gamma true (T true) ∧
        ∀ g : RiemannianMetric 2 d6,
          avo g R.coordinates R.basis vj.1 = Real.pi := by
  have hpK : gamma false (T false) ∉ sigma '' Icc 0 S := by
    rintro ⟨y, hy, he⟩
    exact (hT false).ne' (has (T false) ⟨(hT false).le, le_rfl⟩ y hy he.symm).1
  have ctg (x : ℝ) (hx : x ∈ Ioo 0 (T false)) :
      gamma false x ∉ sigma '' Icc 0 S := by
    rintro ⟨y, hy, he⟩
    exact hx.1.ne' (has x (Ioo_subset_Icc_self hx) y hy he.symm).1
  have c0o (x : ℝ) (hx : x ∈ Ioo 0 (T true)) :
      gamma true x ∉ sigma '' Icc 0 S := by
    rintro ⟨y, hy, he⟩
    exact hx.2.ne (hbs x (Ioo_subset_Icc_self hx) y hy he.symm).1
  obtain ⟨sign, hsign, aUc, oHa⟩ := uHp
    (hg false) (hg true) (hT false) (hT true) oM (hinj false) (hinj true)
    hjoin hreg aks hab (l7 false) (l7 true)
    (isCompact_Icc.image hs.continuous) hpK ctg c0o hU hV hUV cW hfV
  rcases hsign with rfl | rfl
  · apply oGH gamma sigma T
      hg hs hT hS oM hinj hsi hstart j6 hjoin hreg aks hab has hbs l7 bFv
      bAl bAk hU hV hUV cW hfV hcompact
    intro e
    cases e
    · simpa only [one_smul] using aUc
    · simpa only [one_smul] using oHa
  · have acX (e : Bool) : ∀ t ∈ Ioo 0 (T e), ∀ᶠ r in 𝓝[>] (0 : ℝ),
        gamma e t + r • ((-1 : ℝ) • ajJ (deriv (gamma e) t)) ∈ U := by
      cases e
      · exact aUc
      · exact oHa
    let g (e : Bool) (t : ℝ) := gamma (!e) (T (!e) - t)
    let s (t : ℝ) := sigma (S - t)
    let L (e : Bool) := T (!e)
    obtain ⟨hg', hs', hgi, hsi', cAg, bvD, lgd, a2v, uMb, hab', has', oHb,
        h91, uMc, uMd, uMe, arA, h92⟩ :=
      uKT gamma sigma T hg hs oM hinj hsi
        hstart j6 hjoin hreg aks hab has hbs l7 bFv bAl bAk cW acX
    obtain ⟨R, v0, vj, v1, hv0, hvj, hv1, ayv⟩ :=
      oGH g s L hg' hs'
        (fun e => hT (!e)) hS (inv_pos.mpr oM) hgi hsi' cAg bvD lgd a2v
        uMb hab' has' oHb h91 uMc uMd uMe hU hV hUV arA hfV hcompact h92
    refine ⟨R, v1, vj, v0, ?_, ?_, ?_, ayv⟩
    · simpa only [g, L, Bool.not_true, sub_self] using hv1
    · have uMf : vj.1 = gamma true 0 := by
        simpa only [g, L, Bool.not_false, sub_self] using hvj
      exact uMf.trans hjoin.symm
    · simpa only [g, Bool.not_false, sub_zero] using hv0
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option warningAsError true
open Set
open scoped Manifold ContDiff
namespace PoincareMT.M64.aES.cz4
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference auxiliary : ℝ}
  {P : oY.ac5 F circumference}
  {Q : oY.ac5 P.flow auxiliary} {time : ℝ}
  {ad9 agM : ℝ → P.charts.Point}
  {A : agw (P.flow.metric time) ad9 agM} {r epsilon : ℝ}
theorem h8x
    (S : cz4 P Q time ad9 agM A r epsilon) :
    ∀ x, jV (n := (n + 1) + 1)
      (anB Q (Q.circle.quotient 0) ∘ S.approximation.first) x ≠ 0 :=
  oB7 Q _ (S.approximation.bWC.of_le (by simp))
    (u9.c8W P S.approximation.jwg)
theorem jwk
    (S : cz4 P Q time ad9 agM A r epsilon) :
    ∀ x, jV (n := (n + 1) + 1)
      (anB Q (Q.circle.quotient S.separated.offset) ∘
        S.approximation.second) x ≠ 0 :=
  oB7 Q _ (S.approximation.caB.of_le (by simp))
    (u9.c8W P S.approximation.laW)
theorem jwl
    (S : cz4 P Q time ad9 agM A r epsilon) :
    |aik Q.flow (fun y _ => anB Q (Q.circle.quotient 0)
        (S.approximation.first y)) time -
      aik P.flow (fun y _ => ad9 y) time| < epsilon / 2 := by
  rw [la8 Q _ time (S.approximation.bWC.of_le (by simp))]
  exact S.approximation.oBI
theorem jwm
    (S : cz4 P Q time ad9 agM A r epsilon) :
    |aik Q.flow (fun y _ => anB Q
        (Q.circle.quotient S.separated.offset) (S.approximation.second y)) time -
      aik P.flow (fun y _ => agM y) time| < epsilon / 2 := by
  rw [la8 Q _ time (S.approximation.caB.of_le (by simp))]
  exact S.approximation.oBJ
theorem jwi
    (S : cz4 P Q time ad9 agM A r epsilon) :
    r / 2 < aik Q.flow (fun y _ => anB Q (Q.circle.quotient 0)
      (S.approximation.first y)) time := by
  rw [la8 Q _ time (S.approximation.bWC.of_le (by simp))]
  exact S.approximation.oBK
theorem jwh
    (S : cz4 P Q time ad9 agM A r epsilon)
    (alpha beta : ℝ) (hab : alpha ≤ beta) (p8 : beta ≤ alpha + c9)
    (uj : akH Q.flow (fun y _ =>
      anB Q (Q.circle.quotient 0) (S.approximation.first y))
        time alpha beta ≤ r / 2) :
    aNF Q.flow (fun y _ =>
      anB Q (Q.circle.quotient 0) (S.approximation.first y))
        time alpha beta < (3 / 400 : ℝ) := by
  rw [oB8 Q _ time
    (S.approximation.bWC.of_le (by simp))] at uj
  rw [uyj Q _ time
    (S.approximation.bWC.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
    (u9.c8W P S.approximation.jwg)]
  exact S.approximation.oBL alpha beta hab p8 uj
end PoincareMT.M64.aES.cz4
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.a0P
theorem wbF
    (P : aXn.{u}) :
    ∃ atS : ℝ, 0 < atS ∧ atS ≤ 1 / 1000 ∧
      ∀ {M : Type u} [TopologicalSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        [MeasurableSpace M] [BorelSpace M] [T2Space M] [T3Space M]
        [SecondCountableTopology M] [ConnectedSpace M]
        (K : oz 3 M) (H : avV (K.flow.metric 0)),
        H.X = univ →
        H.vP = range (fun N : amh K 0 H.epsilon => N.adU) →
        (∀ A ∈ H.caps, ∀ x ∈ A.carrier, x ∉ A.core →
          ∃ N : amh K 0 H.epsilon, N.center = x) →
        H.epsilon ≤ atS → IsCompact (univ : Set M) →
        (∃ p : M, c16 H.aan *
          (K.flow.connection 0).aF p ^ (-1 / 2 : ℝ) ≤
            au4 (K.flow.metric 0) univ) →
        ∃ A ∈ H.caps, ∃ B ∈ H.caps,
          ∃ S : dcm K 0 H.epsilon H.aan,
            S.as9.cap.core = A.core ∧ S.azi.cap.core = B.core ∧
            (∀ x : M, x ∉ S.as9.cap.core → x ∉ S.azi.cap.core →
              ∃ N : amh K 0 H.epsilon, N.center = x) := by
  obtain ⟨aLZ, h₁, cQ, ao3⟩ :=
    wbG P
  obtain ⟨a9d, h₂, _, lD5⟩ :=
    pcS.{u}
  obtain ⟨btK, h₃, _, hmatch⟩ :=
    pcT.{u}
  refine ⟨min aLZ (min a9d btK), lt_min h₁ (lt_min h₂ h₃),
    (min_le_left _ _).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K H hX aHH ad6 hε hcompact abo
  have hε₁ := hε.trans (min_le_left _ _)
  have hε₂ := (hε.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hε₃ := (hε.trans (min_le_right _ _)).trans (min_le_right _ _)
  obtain ⟨A, hA, B, hB, _, _, hBA, hAB, T, hT, b, hshape, _, b0R⟩ :=
    ao3 K H hX aHH ad6 hε₁ hcompact abo
  have awx (x : M) (hxA : x ∉ A.core) (hxB : x ∉ B.core) :
      ∃ N : amh K 0 H.epsilon, N.center = x := by
    by_contra hn
    obtain ⟨D, hD, _, lD6⟩ := b0R x hxA hxB hn
    exact lD5 T ((H.aPS A hA).trans_le hε₂)
      hT.dpc 0 b hshape D
      ((H.aPS D hD).trans (H.aPS A hA).symm) lD6
  obtain ⟨S, hSA, hSB, aR7⟩ := hmatch K A B hcompact
    (H.aPS A hA) (H.aPS B hB)
    (H.bFU A hA) (H.bFU B hB) hε₃ hAB hBA awx
  exact ⟨A, hA, B, hB, S, hSA, hSB, aR7⟩
end PoincareMT.a0P
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.a0P
theorem wdC
    (P : aJL.{u}) :
    ∃ atS : ℝ, 0 < atS ∧ atS ≤ 1 / 1000 ∧
      ∀ {M : Type u} [TopologicalSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        [MeasurableSpace M] [BorelSpace M] [T2Space M] [T3Space M]
        [SecondCountableTopology M] [ConnectedSpace M]
        (K : oz 3 M) (H : avV (K.flow.metric 0)),
        H.X = univ →
        H.vP = range (fun N : amh K 0 H.epsilon => N.adU) →
        (∀ A ∈ H.caps, ∀ x ∈ A.carrier, x ∉ A.core →
          ∃ N : amh K 0 H.epsilon, N.center = x) →
        H.epsilon ≤ atS → IsCompact (univ : Set M) →
        (∃ p : M, c16 H.aan *
          (K.flow.connection 0).aF p ^ (-1 / 2 : ℝ) ≤
            au4 (K.flow.metric 0) univ) →
        ∃ A ∈ H.caps, ∃ B ∈ H.caps,
          ∃ S : dcm K 0 H.epsilon H.aan,
            S.as9.cap.core = A.core ∧ S.azi.cap.core = B.core ∧
            (∀ x : M, x ∉ S.as9.cap.core → x ∉ S.azi.cap.core →
              ∃ N : amh K 0 H.epsilon, N.center = x) := by
  obtain ⟨aLZ, h₁, cQ, ao3⟩ :=
    wdD P
  obtain ⟨a9d, h₂, _, lD5⟩ :=
    pcS.{u}
  obtain ⟨btK, h₃, _, hmatch⟩ :=
    pcT.{u}
  refine ⟨min aLZ (min a9d btK), lt_min h₁ (lt_min h₂ h₃),
    (min_le_left _ _).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K H hX aHH ad6 hε hcompact abo
  have hε₁ := hε.trans (min_le_left _ _)
  have hε₂ := (hε.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hε₃ := (hε.trans (min_le_right _ _)).trans (min_le_right _ _)
  obtain ⟨A, hA, B, hB, _, _, hBA, hAB, T, hT, b, hshape, _, b0R⟩ :=
    ao3 K H hX aHH ad6 hε₁ hcompact abo
  have awx (x : M) (hxA : x ∉ A.core) (hxB : x ∉ B.core) :
      ∃ N : amh K 0 H.epsilon, N.center = x := by
    by_contra hn
    obtain ⟨D, hD, _, lD6⟩ := b0R x hxA hxB hn
    exact lD5 T ((H.aPS A hA).trans_le hε₂)
      hT.dpc 0 b hshape D
      ((H.aPS D hD).trans (H.aPS A hA).symm) lD6
  obtain ⟨S, hSA, hSB, aR7⟩ := hmatch K A B hcompact
    (H.aPS A hA) (H.aPS B hB)
    (H.bFU A hA) (H.bFU B hB) hε₃ hAB hBA awx
  exact ⟨A, hA, B, hB, S, hSA, hSB, aR7⟩
end PoincareMT.a0P
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter Metric
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF.adv.bL7
variable {epsilon C A : ℝ}
  {E : ∀ n : ℕ, amR.{u} epsilon C A
    ((n : ℝ) + 1) ((n : ℝ) + 1)}
  {H : adv E} {T : ∀ k, aqf (H.segment k)}
  {A1 : ℝ} {hA1 : 0 < A1} {phi : ℕ → ℕ}
  {G : asG
    (fun k => H.apK T A1 (phi k))
    (fun k => H.aAk T A1 hA1 (phi k))}
  {q : G.f9.carrier} {a : ℝ}
  (D : bL7 H T A1 hA1 phi G q a)
def aUA : Set (EuclideanSpace ℝ (Fin 3)) := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  exact ball (extChartAt (𝓡 3) q q) D.radius
theorem bje : IsOpen D.aUA := isOpen_ball
theorem vmp : Convex ℝ D.aUA := convex_ball _ _
instance ae3e : Nonempty D.aUA := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  exact ⟨⟨extChartAt (𝓡 3) q q, mem_ball_self D.radius_pos⟩⟩
theorem lp9 : D.aUA ⊆ D.dRD := ball_subset_closedBall
theorem dRE : D.aUA ⊆ D.domain :=
  D.lp9.trans D.fO2
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 2000000 in
theorem vlY {K : ℝ} (hK : 0 ≤ K)
    (kq : ∀ k t, t ∈ Icc (-(a / 8)) 0 → ∀ x : ak9 (D.b9 k),
      ((D.bhu k).connection t).iQ x ≤ K)
    (hderiv : ∀ m : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ k t, t ∈ Icc (-(a / 8)) 0 →
      ∀ x ∈ D.domain, ((D.bhu k).connection t).aah m
        (D.parametrization k x) ≤ B) :
    letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∃ eta : ℕ → ℕ, StrictMono eta ∧
      ∃ B : ℝ × EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
        ContDiffOn ℝ ∞ B (Icc (-(a / 8)) 0 ×ˢ D.aUA) ∧
        (∀ m L, IsCompact L → L ⊆ Icc (-(a / 8)) 0 ×ˢ D.aUA →
          TendstoUniformlyOn
            (fun k => iteratedFDerivWithin ℝ m
              (fun z => ((D.bhu (eta k)).metric z.1).c7
                (D.parametrization (eta k)) z.2) (Icc (-(a / 8)) 0 ×ˢ D.aUA))
            (iteratedFDerivWithin ℝ m B (Icc (-(a / 8)) 0 ×ˢ D.aUA)) atTop L) ∧
        ∀ x ∈ D.aUA, B (0, x) =
          G.adP.c7 (extChartAt (𝓡 3) q).symm x := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  let J := Icc (-(a / 8)) 0
  let f := fun k (z : ℝ × EuclideanSpace ℝ (Fin 3)) =>
    ((D.bhu k).metric z.1).c7 (D.parametrization k) z.2
  have hJ : UniqueDiffOn ℝ J := uniqueDiffOn_Icc (by linarith [D.iO])
  let : LocallyCompactSpace J := isClosed_Icc.locallyCompactSpace
  let : LocallyCompactSpace D.aUA := D.bje.locallyCompactSpace
  let : ∀ _ : ℕ, LocallyCompactSpace (J ×ˢ D.aUA) := fun _ =>
    (Homeomorph.Set.prod J D.aUA).isOpenEmbedding.locallyCompactSpace
  have hsmooth (k : ℕ) : ContDiffOn ℝ ∞ (f k) (J ×ˢ D.aUA) :=
    (D.bhu k).smooth.c0S
      D.bje ((D.da6 k).mono D.dRE)
  have hbound : ∀ (_ : ℕ) (L : Set (ℝ × EuclideanSpace ℝ (Fin 3))),
      IsCompact L → L ⊆ J ×ˢ D.aUA → ∀ m : ℕ,
      ∃ B : ℝ, ∀ᶠ k in atTop, ∀ z ∈ L,
        ‖iteratedFDerivWithin ℝ m (f k) (J ×ˢ D.aUA) z‖ ≤ B := by
    intro _ L _ hL m
    obtain ⟨B, _, hB⟩ := D.vlA hK kq hderiv m
    refine ⟨B, hB.mono (fun k hk z hz => ?_)⟩
    rw [gxH (f k) m D.bje D.aHN
      (hL hz).2 (D.dRE (hL hz).2)]
    exact hk z ⟨(hL hz).1, D.lp9 (hL hz).2⟩
  obtain ⟨eta, jh, B, hB, qO⟩ :=
    llB
      (fun _ : ℕ => J ×ˢ D.aUA)
      (fun _ => (convex_Icc (-(a / 8)) 0).prod D.vmp)
      (fun _ => hJ.prod D.bje.uniqueDiffOn)
      (fun _ : ℕ => f) (fun _ => hsmooth) hbound
  refine ⟨eta, jh, B 0, hB 0, qO 0, ?_⟩
  intro x hx
  have hzero : (0 : ℝ) ∈ J := ⟨by linarith [D.iO], le_rfl⟩
  have hpoint : ({(0, x)} : Set (ℝ × EuclideanSpace ℝ (Fin 3))) ⊆
      J ×ˢ D.aUA := singleton_subset_iff.mpr ⟨hzero, hx⟩
  have hcoeff := (ContinuousMultilinearMap.uniformContinuous_eval_const
    (0 : Fin 0 → ℝ × EuclideanSpace ℝ (Fin 3))).comp_tendstoUniformlyOn
      (qO 0 0 {(0, x)} isCompact_singleton hpoint)
  have htime : Tendsto (fun k => f (eta k) (0, x)) atTop (𝓝 (B 0 (0, x))) := by
    simpa only [Function.comp_apply, iteratedFDerivWithin_zero_apply] using
      hcoeff.tendsto_at (mem_singleton (0, x))
  have htarget : ({x} : Set (EuclideanSpace ℝ (Fin 3))) ⊆
      (extChartAt (𝓡 3) q).target :=
    singleton_subset_iff.mpr (D.target (ball_subset_closedBall (D.dRE hx)))
  have ag1 := (G.jBr q {x}
    isCompact_singleton htarget).tendsto_at (mem_singleton x)
  have fCf : Tendsto (fun k => f (eta k) (0, x)) atTop
      (𝓝 (G.adP.c7 (extChartAt (𝓡 3) q).symm x)) := by
    apply (ag1.comp ((tendsto_add_atTop_nat D.offset).comp jh.tendsto_atTop)).congr'
    exact Eventually.of_forall (fun k =>
      (D.gyN (eta k) (D.dRE hx)).symm)
  exact tendsto_nhds_unique htime fCf
end PoincareMT.nF.adv.bL7
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF.adv
set_option maxHeartbeats 8000000 in
theorem vla :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ (1 / 200 : ℝ) ∧
      ∀ {epsilon C A : ℝ}
        {E : ∀ n : ℕ, amR.{u} epsilon C A
          ((n : ℝ) + 1) ((n : ℝ) + 1)}
        (H : adv E) (W : baH H),
        epsilon ≤ oB →
        ∀ (G : asG
          (fun k => H.apK W.iG W.radius (W.ac2 k))
          (fun k => H.aAk W.iG W.radius W.radius_pos (W.ac2 k))),
          letI := G.f9.topologicalSpace
          letI := G.f9.chartedSpace
          letI := G.f9.isManifold
          ∀ (_D0 : aO G.adP) (q : G.f9.carrier)
            (sigma : ℕ → ℕ), StrictMono sigma →
            ∀ (J : ∀ k, d9
              ((E (W.ac2 (G.subsequence (sigma k)) + H.shift)).flow.metric
                (E (W.ac2 (G.subsequence (sigma k)) + H.shift)).time)),
              (∀ k, (J k).epsilon = epsilon) →
              (∀ k, (J k).center = (G.embedding (sigma k) q).val.val) →
              ∀ (f : ℕ → aZ → ℝ),
                (∀ k, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (f k)) →
                (∀ k z, |f k z| < epsilon⁻¹ / 32) →
                (∀ᶠ k in atTop,
                  (H.aGj W.iG (W.ac2 (G.subsequence (sigma k)))).val ∈
                    range (fun z =>
                    ((W.iG (W.ac2 (G.subsequence (sigma k)))).list.node 0).2.cO
                        (z, f k z)) ∧
                  (J k).center ∉
                    ((W.iG (W.ac2 (G.subsequence (sigma k)))).list.node 0).2.avK
                      (f k)) →
                ∀ᶠ k in atTop,
                  Disjoint (range (fun z =>
                    ((W.iG (W.ac2 (G.subsequence (sigma k)))).list.node 0).2.cO
                      (z, f k z))) (J k).lK →
                  (∀ y ∈ (J k).lK, y ∉
                    ((W.iG (W.ac2 (G.subsequence (sigma k)))).list.node 0).2.avK
                      (f k)) ∧
                  ∃ height : (W.iG (W.ac2 (G.subsequence (sigma k)))).aeb → ℝ,
                    Continuous height ∧
                    (∀ y, height y = 0 ↔ y.val ∈ (J k).lK) ∧
                    height (H.aGj W.iG
                      (W.ac2 (G.subsequence (sigma k)))) < 0 ∧
                    0 < height (W.cmg (G.subsequence (sigma k))) := by
  classical
  obtain ⟨gyO, dkz, _, ju⟩ := vlE.{u}
  obtain ⟨avU, aAO, cAS, aDB⟩ :=
    oUg.{u}
  obtain ⟨d8t, hKpos, _, hcompact⟩ :=
    vlF.{u}
  obtain ⟨byq, aIi, _, yP⟩ := oT1.{u}
  refine ⟨min gyO (min avU (min d8t byq)),
    lt_min dkz (lt_min aAO (lt_min hKpos aIi)),
    ((min_le_right _ _).trans (min_le_left _ _)).trans cAS, ?_⟩
  intro epsilon C A E H W hepsilon G
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro D0 q sigma oO J oQ hcenter f hf hbound ae0
  have vlG : epsilon ≤ gyO := hepsilon.trans (min_le_left _ _)
  have eP0 : epsilon ≤ avU :=
    hepsilon.trans ((min_le_right _ _).trans (min_le_left _ _))
  have vlH : epsilon ≤ d8t :=
    hepsilon.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have lpW : epsilon ≤ byq :=
    hepsilon.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let nu := fun k => W.ac2 (G.subsequence (sigma k))
  have hnu : StrictMono nu := W.eP1.comp
    (G.ahP.comp oO)
  obtain ⟨j, hjq⟩ : ∃ j, q ∈ G.exhaustion j := by
    have hq : q ∈ ⋃ j, G.exhaustion j := by rw [G.aR6]; exact mem_univ _
    exact mem_iUnion.mp hq
  let K0 := closure (G.exhaustion j)
  have hK0 : IsCompact K0 := G.aWt j
  have a89 : IsPreconnected K0 := (G.bhm j).isPreconnected.closure
  have hmono : Monotone G.exhaustion := monotone_nat_of_le_succ
    (fun j => subset_closure.trans (G.bkG j))
  have hsep := aDB H W eP0 G D0 q sigma oO J oQ hcenter
  have hcomp := hcompact H W G D0 K0 hK0 sigma oO
  obtain ⟨B, _, hB⟩ := H.jDg
    W.iG W.radius W.radius_pos W.ac2 G D0 {q} isCompact_singleton
  have dnT : ∀ᶠ k in atTop,
      (H.bCQ (nu k)).aF (J k).center ≤ B := by
    filter_upwards [oO.tendsto_atTop.eventually hB] with k hk
    rw [hcenter]
    exact (le_abs_self _).trans (hk q (mem_singleton q))
  have hterm := yP H W.iG lpW nu hnu J oQ B dnT
  filter_upwards [hsep, hcomp, hterm, ae0,
    oO.tendsto_atTop.eventually (eventually_ge_atTop (j + 1))]
    with k lpX fO3 ifX jDh ePd
  intro hSC
  let T := W.iG (nu k)
  have fhu : (J k).center ∈ (T.aeb : Set _) := by
    rw [hcenter]
    exact (G.embedding (sigma k) q).val.property
  have hpT : (W.cmg (G.subsequence (sigma k))).val ∈
      (T.aeb : Set _) := (W.cmg (G.subsequence (sigma k))).property
  rw [T.etD] at hpT
  obtain ⟨i, hi, hp⟩ := mem_iUnion₂.mp hpT
  let P := (T.list.node (i : ℤ)).2
  have aaD : (i : ℤ) ∈ T.list.active := by
    have hi' := Finset.mem_range.mp hi
    change 0 ≤ (i : ℤ) ∧ (i : ℤ) ≤ (T.list.nodes.length : ℤ) - 1
    omega
  have fhw : P.epsilon = epsilon := T.list.cgy aaD
  obtain ⟨hP0, hPJ⟩ := lpX P (fhw.trans_le eP0) hp
  have lp5 := fO3 P (fhw.trans_le vlH) hp
  let K : Set T.aeb := (fun x => (G.embedding (sigma k) x).val) '' K0
  have dnV : K0 ⊆ G.exhaustion (sigma k) :=
    (G.bkG j).trans (hmono ePd)
  have hmap : ContinuousOn (G.embedding (sigma k)) K0 := by
    intro x hx
    exact (G.aRj (sigma k) ⟨x, dnV hx⟩).contMDiffAt.continuousAt.continuousWithinAt
  have hK : IsPreconnected K := a89.image _
    (continuous_subtype_val.comp_continuousOn hmap)
  have hbK : H.aGj W.iG (nu k) ∈ K := by
    refine ⟨G.base, subset_closure (G.a1H j), ?_⟩
    change (G.embedding (sigma k) G.base).val = H.aGj W.iG (nu k)
    rw [G.ay7]
    rfl
  have hqK : (⟨(J k).center, fhu⟩ : T.aeb) ∈ K := by
    refine ⟨q, subset_closure hjq, ?_⟩
    exact Subtype.ext (hcenter k).symm
  have hPK : Disjoint P.carrier ((Subtype.val : T.aeb → _) '' K) := by
    apply Set.disjoint_left.mpr
    rintro _ hxP ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hy
    exact Set.disjoint_left.mp lp5 hxP ⟨z, hz, rfl⟩
  exact ju T vlG (f k) (hf k) (hbound k) (J k) (oQ k) fhu
    jDh.2 ifX hSC i (Finset.mem_range.mp hi) hP0 hPJ
    (H.aGj W.iG (nu k)) (W.cmg (G.subsequence (sigma k)))
    jDh.1 hp K hK hbK hqK hPK
end PoincareMT.nF.adv
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF.adv
open iG PoincareMT.Proofs.nF.bFS PoincareMT.Proofs.nF.aUz
variable {epsilon C A : ℝ}
  {E : ∀ n : ℕ, amR.{u} epsilon C A
    ((n : ℝ) + 1) ((n : ℝ) + 1)}
set_option maxHeartbeats 2400000 in
theorem vmf (H : adv E)
    (T : ∀ k, aqf (H.segment k)) (A1 : ℝ) (hA1 : 0 < A1)
    (phi : ℕ → ℕ)
    (G : asG
      (fun k => H.apK T A1 (phi k))
      (fun k => H.aAk T A1 hA1 (phi k))) :
    letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∀ (L : d9 G.adP) (j : ℕ), L.carrier ⊆ G.exhaustion j →
      L.center = G.base → L.scale = (4 * max C 2)⁻¹ →
      ∀ theta : ℝ, L.epsilon < theta → theta < 1 / 2 →
        ∀ᶠ k in atTop, ∃ N : d9
          ((E (phi (G.subsequence k) + H.shift)).flow.metric
            (E (phi (G.subsequence k) + H.shift)).time),
          N.epsilon = theta ∧
          N.center = ((T (phi (G.subsequence k))).list.node 0).2.center ∧
          N.scale = ((T (phi (G.subsequence k))).list.node 0).2.scale ∧
          N.connection = ((T (phi (G.subsequence k))).list.node 0).2.connection ∧
          N.carrier = (H.aD8 T A1 hA1 phi G k) ''
            L.region (-theta⁻¹) theta⁻¹ ∧
          N.lK = (H.aD8 T A1 hA1 phi G k) ''
            L.lK ∧
          ∀ z : e8, N.cO z =
            H.aD8 T A1 hA1 phi G k (L.cO z) := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro L j ctX cIt gyQ theta lX kF
  let m := ⌊theta⁻¹⌋₊
  have vml : 0 < theta := L.epsilon_pos.trans lX
  have a2D : 1 ≤ m := (Nat.one_le_floor_iff _).mpr
    ((one_le_inv₀ vml).mpr (by linarith))
  obtain ⟨n, hnm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hn : n + 1 ≤ ⌊L.epsilon⁻¹⌋₊ := by
    have horder : m ≤ ⌊L.epsilon⁻¹⌋₊ := ifl L.epsilon_pos lX.le
    omega
  obtain ⟨delta, hdelta, cmi⟩ :=
    jCH L.epsilon_pos lX
  obtain ⟨rho, jD, z8⟩ := jCF m hdelta
  let J := avt.symm.toContinuousLinearMap
  let F := L.scale⁻¹ ^ 2 * (max 1 ‖J‖) ^ m
  have hF : 0 < F := mul_pos (pow_pos (inv_pos.mpr L.iO) 2)
    (pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) m)
  obtain ⟨K, hK⟩ := H.vlp T A1 hA1 phi G
    L j ctX n hn (rho / F) (div_pos jD hF)
  filter_upwards [eventually_ge_atTop j, eventually_ge_atTop K] with k hjk hkK
  obtain ⟨V, hcenter, jg, aeS, o7, aaW, hmap⟩ :=
    H.vlq T A1 hA1 phi G L j ctX
      cIt theta lX.le kF k hjk
  let i := phi (G.subsequence k)
  let Q := (E (i + H.shift)).flow.scalar
    ⟨(E (i + H.shift)).time, (E (i + H.shift)).basepoint⟩
  have hQ : 0 < Q := H.aez i
  have lqd : Q * V.scale ^ 2 = L.scale ^ 2 := by
    rw [jg, gyQ]
    exact H.lqe T i
  let S : abl := fun z v w =>
    L.scale⁻¹ ^ 2 * oP G.adP L.cO z v w
  have hsource : acF L.epsilon 0 S := L.aj0.close
  have lZ : acF theta 0 V.tensor := by
    apply cmi 0 (by norm_num) V.tensor S hsource V.fhd
    intro z hz
    apply z8 theta V.tensor S V.fhd
      (hsource.1.fOw L.epsilon_pos lX.le) z hz
    intro r hr a b
    have hsL := cIp L.epsilon_pos lX.le hz
    have h := V.ve7 L Q hQ lqd z.1 hz hsL a b r
    have hlocal : V.cO ∘
        (bfN z.1 ∘ awU z.2) =
          H.aD8 T A1 hA1 phi G k ∘ aqY L z.1 z.2 := by
      funext x
      exact hmap _
    rw [hlocal] at h
    have d7 : ‖iteratedFDeriv ℝ r (fun x =>
        RiemannianMetric.c7
          (M13.ado ((E (i + H.shift)).flow.metric
            (E (i + H.shift)).time) Q hQ)
          (H.aD8 T A1 hA1 phi G k ∘ aqY L z.1 z.2) x -
        G.adP.c7 (aqY L z.1 z.2) x) 0‖ ≤ rho / F :=
      hK k hkK z hsL r (by omega)
    have aoK : ‖J‖ ^ r ≤ (max 1 ‖J‖) ^ m :=
      (pow_le_pow_left₀ (norm_nonneg J) (le_max_right _ _) r).trans
        (pow_le_pow_right₀ (le_max_left _ _) hr)
    have xg : L.scale⁻¹ ^ 2 * ‖J‖ ^ r ≤ F :=
      mul_le_mul_of_nonneg_left aoK (sq_nonneg _)
    exact h.trans ((mul_le_mul_of_nonneg_left d7
      (mul_nonneg (sq_nonneg _) (pow_nonneg (norm_nonneg _) _))).trans
        ((mul_le_mul_of_nonneg_right xg (div_pos jD hF).le).trans_eq
          (mul_div_cancel₀ rho hF.ne')))
  exact ⟨V.tod9 lZ, rfl, hcenter, jg, aeS, o7, aaW, hmap⟩
end PoincareMT.nF.adv
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF.adv
open iG PoincareMT.Proofs.nF.bFS PoincareMT.Proofs.nF.bvM
set_option maxHeartbeats 2400000 in
theorem vmg :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 1000 : ℝ) ∧
      ∀ {epsilon C A : ℝ}
        {E : ∀ n : ℕ, amR.{u} epsilon C A
          ((n : ℝ) + 1) ((n : ℝ) + 1)}
        (H : adv E), epsilon ≤ l8 →
        ∀ (W : baH H)
          (G : asG
            (fun k => H.apK W.iG W.radius (W.ac2 k))
            (fun k => H.aAk W.iG W.radius W.radius_pos (W.ac2 k))),
          letI := G.f9.topologicalSpace
          letI := G.f9.chartedSpace
          letI := G.f9.isManifold
          ∀ n : ℕ, n + 1 ≤ ⌊epsilon⁻¹⌋₊ → ∀ rho : ℝ, 0 < rho →
            ∃ K : ℕ, ∀ k ≥ K, ∀ z : e8,
              z.2 ∈ Ioo (-(3 * epsilon / 2)⁻¹) (3 * epsilon / 2)⁻¹ → ∀ r ≤ n + 1,
                ‖iteratedFDeriv ℝ r (fun x => G.adP.c7
                    (cIo
                      (H.aD8 W.iG W.radius W.radius_pos
                        W.ac2 G k)
                      ((W.iG (W.ac2 (G.subsequence k))).list.node 0).2 z.1 z.2) x -
                  (H.aBk (W.ac2 (G.subsequence k))).c7
                    (aqY
                      ((W.iG (W.ac2 (G.subsequence k))).list.node 0).2 z.1 z.2) x) 0‖ ≤
                  rho := by
  classical
  obtain ⟨l8, hpos, cQ, w7⟩ := oUC.{u}
  refine ⟨l8, hpos, cQ, ?_⟩
  intro epsilon C A E H hepsilon W G
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro n hn
  obtain ⟨j, hj⟩ := w7 H hepsilon W G
  let idx := fun k => W.ac2 (G.subsequence k)
  let N := fun k => ((W.iG (idx k)).list.node 0).2
  let e := H.aD8 W.iG W.radius W.radius_pos W.ac2 G
  let eta := 3 * epsilon / 2
  have b1r (k : ℕ) : (N k).epsilon = epsilon :=
    (W.iG (idx k)).dBY.1
  have aYS : 0 < epsilon := b1r 0 ▸ (N 0).epsilon_pos
  have byr : epsilon ≤ eta := by dsimp only [eta]; linarith
  have dnW : eta < 1 / 2 := by dsimp only [eta]; linarith [hepsilon.trans cQ]
  have fO6 (k : ℕ) : (N k).epsilon ≤ eta := by rw [b1r]; exact byr
  let R := fun k => (N k).dbk eta (fO6 k) dnW
  have hinv : eta⁻¹ ≤ 3 * epsilon⁻¹ / 4 := by
    have heq : eta⁻¹ = (2 / 3 : ℝ) * epsilon⁻¹ := by
      dsimp only [eta]
      field_simp [aYS.ne']
    rw [heq]
    nlinarith [inv_pos.mpr aYS]
  have hmono : Monotone G.exhaustion := monotone_nat_of_le_succ
    (fun k => subset_closure.trans (G.bkG k))
  have hcap : ∀ᶠ k in atTop, (R k).carrier ⊆ (e k).target ∧
      ∀ x ∈ (R k).carrier, (e k).symm x ∈ G.exhaustion j := by
    filter_upwards [hj] with k hk
    have nT : (R k).carrier ⊆
        (fun x => (G.embedding k x).val.val) '' G.exhaustion j := by
      intro x hx
      change x ∈ (N k).carrier ∧
        ((N k).dD x).2 ∈ Ioo (-eta⁻¹) eta⁻¹ at hx
      apply hk.2 x hx.1
      rw [b1r]
      exact (abs_lt.mpr hx.2).le.trans hinv
    constructor
    · rw [H.jDl]
      exact nT.trans (image_mono (hmono hk.1))
    · intro x hx
      obtain ⟨y, hy, hyx⟩ := nT hx
      have hys : y ∈ (e k).source := by
        rw [H.dnU]
        exact hmono hk.1 hy
      have hey : e k y = x := hyx
      have hxy : (e k).symm x = y :=
        (congrArg (e k).symm hey).symm.trans ((e k).left_inv hys)
      exact hxy.symm ▸ hy
  obtain ⟨F, fhv, hF, hcover⟩ := G.llH j
  let S := {q : G.f9.carrier // q ∈ F}
  let q : S → G.f9.carrier := Subtype.val
  let aXg := fun l : S => (extChartAt (𝓡 3) (q l)) '' fhv (q l)
  have hK (l : S) : IsCompact (aXg l) := (hF l.1 l.2).2.2.2.2.1
  have htarget (l : S) : aXg l ⊆ (extChartAt (𝓡 3) (q l)).target :=
    (hF l.1 l.2).2.2.2.2.2
  have agz (l : S) (y : EuclideanSpace ℝ (Fin 3)) (hy : y ∈ aXg l) :
      (extChartAt (𝓡 3) (q l)).symm y ∈ G.exhaustion (j + 1) := by
    obtain ⟨x, hx, rfl⟩ := hy
    have hc := (hF l.1 l.2).2.2.2.1 hx
    rw [(extChartAt (𝓡 3) (q l)).left_inv hc.1]
    exact hc.2
  obtain ⟨a, b, B, ha, _, _, hbounds⟩ :=
    H.oUA W.iG W.radius W.radius_pos
      W.ac2 G q aXg (j + 1) hK htarget agz (n + 1)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hcap.and hbounds)
  let J := {v : ℕ × e8 × S // K₀ ≤ v.1 ∧
    v.2.1.2 ∈ Ioo (-eta⁻¹) eta⁻¹ ∧
    (e v.1).symm ((N v.1).cO v.2.1) ∈ fhv (q v.2.2)}
  let y := fun i : J => bTe (e i.1.1) (R i.1.1)
    i.1.2.1.1 i.1.2.1.2 (q i.1.2.2) 0
  have hy (i : J) : y i ∈ aXg i.1.2.2 := by
    change (extChartAt (𝓡 3) (q i.1.2.2))
      ((e i.1.1).symm (aqY (R i.1.1) i.1.2.1.1 i.1.2.1.2 0)) ∈ _
    rw [dRy]
    exact mem_image_of_mem _ i.2.2.2
  have hp (i : J) : (e i.1.1).symm ((R i.1.1).cO i.1.2.1) ∈
      (extChartAt (𝓡 3) (q i.1.2.2)).source :=
    ((hF i.1.2.2.1 i.1.2.2.2).2.2.2.1 i.2.2.2).1
  have hs (i : J) : i.1.2.1.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ :=
    Proofs.nF.aUz.cIp aYS byr i.2.2.1
  have hAj := H.vmh W.iG
    (fun i : J => idx i.1.1) (fun i => i.1.2.1.1) (fun i => i.1.2.1.2) hs (n + 1) hn
  have hBj : akd (n + 1)
      (fun i : J => (H.aBk (idx i.1.1)).c7
        (e i.1.1 ∘ (extChartAt (𝓡 3) (q i.1.2.2)).symm)) y := by
    intro r hr
    exact ⟨B, fun i => ((hK₀ i.1.1 i.2.1).2 i.1.2.2 (y i) (hy i)).2 r hr⟩
  have hsource : 0 < ((4 * max C 2)⁻¹) ^ 2 * (1 - epsilon) := by
    have hC : 0 < max C 2 := lt_of_lt_of_le (by norm_num) (le_max_right C 2)
    have hε : 0 < 1 - epsilon := by linarith [hepsilon.trans cQ]
    positivity
  have hmap := jCD
    (fun i : J => H.aBk (idx i.1.1)) (fun i => e i.1.1)
    (fun i => R i.1.1) (fun i => (hK₀ i.1.1 i.2.1).1.1)
    (fun i => i.1.2.1.1) (fun i => i.1.2.1.2) (fun i => q i.1.2.2)
    (fun i => i.2.2.1) hp n hAj hBj hsource ha
    (fun i v => H.vmi W.iG (idx i.1.1)
      i.1.2.1.1 (hs i) v)
    (fun i v => ((hK₀ i.1.1 i.2.1).2 i.1.2.2 (y i) (hy i)).1 v |>.1)
  have yJ : ∀ delta : ℝ, 0 < delta → ∃ K : ℕ, ∀ i : J, K ≤ i.1.1 →
      ∀ r ≤ n + 1, ‖iteratedFDeriv ℝ r
          ((H.aBk (idx i.1.1)).c7
            (e i.1.1 ∘ (extChartAt (𝓡 3) (q i.1.2.2)).symm)) (y i) -
        iteratedFDeriv ℝ r
          (G.adP.c7 (extChartAt (𝓡 3) (q i.1.2.2)).symm) (y i)‖ ≤
            delta := by
    intro delta hdelta
    obtain ⟨K, htail⟩ := eventually_atTop.mp
      (H.lp1 W.iG W.radius W.radius_pos
        W.ac2 G q aXg (j + 1) hK htarget agz (n + 1) delta hdelta)
    exact ⟨K, fun i hi r hr => htail i.1.1 hi i.1.2.2 (y i) (hy i) r hr⟩
  have htail := loa G.adP
    (fun i : J => H.aBk (idx i.1.1)) (fun i => e i.1.1)
    (fun i => R i.1.1) (fun i => (hK₀ i.1.1 i.2.1).1.1)
    (fun i => i.1.2.1.1) (fun i => i.1.2.1.2) (fun i => q i.1.2.2)
    (fun i => i.2.2.1) hp (n + 1) (fun i => i.1.1) hmap yJ
  intro rho jD
  obtain ⟨K, ifY⟩ := htail rho jD
  refine ⟨max K₀ K, ?_⟩
  intro k hk z hz r hr
  have hk₀ : K₀ ≤ k := (le_max_left _ _).trans hk
  have hzR : (R k).cO z ∈ (R k).carrier :=
    (R k).btu z hz
  have fO1 := (hK₀ k hk₀).1.2 _ hzR
  obtain ⟨q₀, hq₀⟩ := mem_iUnion.mp (hcover (subset_closure fO1))
  obtain ⟨hqF, hqC⟩ := mem_iUnion.mp hq₀
  let l : S := ⟨q₀, hqF⟩
  let i : J := ⟨(k, z, l), hk₀, hz, interior_subset hqC⟩
  exact ifY i ((le_max_right _ _).trans hk) r hr
end PoincareMT.nF.adv
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
local notation "V" => EuclideanSpace ℝ (Fin 3)
theorem w83
    (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤))
    (q : L.limit.rS.carrier) (j : ℕ)
    (K : Set V) (hK : IsCompact K)
    (hKU : K ⊆ {p | p ∈ (extChartAt (𝓡 3) q).target ∧
      (extChartAt (𝓡 3) q).symm p ∈ L.exhaustion.space j}) :
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : ChartedSpace V L.limit.carrier.carrier := L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    let Q k := (afJ P E t x ht hR).scale (L.subsequence k)
    let hQ k := (afJ P E t x ht hR).aez (L.subsequence k)
    let phi k z := ((L.embedding k).forward 0
      ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ z).val
    ∃ B : ℝ, 0 < B ∧ ∃ N : ℕ, j ≤ N ∧ ∀ k ≥ N, ∀ p ∈ K,
      (M13.aol (E.flow.connection (t (L.subsequence k)))
        (Q k) (hQ k)).aah 1 (phi k ((extChartAt (𝓡 3) q).symm p)) ≤ B := by
  classical
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : ChartedSpace V L.limit.carrier.carrier := L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  let c := extChartAt (𝓡 3) (show L.limit.carrier.carrier from q)
  let Q k := (afJ P E t x ht hR).scale (L.subsequence k)
  let hQ k := (afJ P E t x ht hR).aez (L.subsequence k)
  let phi k z := ((L.embedding k).forward 0
    ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ z).val
  let F (k : ℕ) (p : V) :=
    (M13.aol (E.flow.connection (t (L.subsequence k)))
      (Q k) (hQ k)).aah 1 (phi k (c.symm p))
  change ∃ B : ℝ, 0 < B ∧ ∃ N : ℕ, j ≤ N ∧ ∀ k ≥ N, ∀ p ∈ K, F k p ≤ B
  by_contra hnot
  push Not at hnot
  have hbad : ∀ n : ℕ, ∃ k ≥ n, ∃ p ∈ K, (n : ℝ) + 1 < F k p := by
    intro n
    obtain ⟨k, hk, p, hp, abo⟩ := hnot ((n : ℝ) + 1) (by positivity)
      (max j n) (le_max_left _ _)
    exact ⟨k, (le_max_right j n).trans hk, p, hp, abo⟩
  choose k hk p hp abo using hbad
  obtain ⟨z, hz, sigma, oO, hlim⟩ := hK.tendsto_subseq hp
  have hindex : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  have hnorm := xaG
    P E t x ht hR L q j K hK hKU (k ∘ sigma) (hindex.comp oO.tendsto_atTop)
    (p ∘ sigma) (fun n => hp (sigma n)) z hz hlim
  let B := (L.limit.flow.connection 0).aah 1 (c.symm z)
  have a3U : Tendsto (fun n => F (k (sigma n)) (p (sigma n))) atTop (𝓝 B) := hnorm
  have j4 := a3U.eventually (eventually_lt_nhds (lt_add_one B))
  have hcast : Tendsto (fun n => (sigma n : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp oO.tendsto_atTop
  obtain ⟨n, afdr, afds⟩ :=
    (j4.and (hcast.eventually (eventually_gt_atTop B))).exists
  have h := abo (sigma n)
  linarith
end PoincareMT.lN.aiF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.lN
theorem w9G
    (g : RiemannianMetric 3 cZ) (D : aO g)
    (hpos : ∀ x, 0 < D.aF x)
    (hreg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ D.aF)
    {A H : ℝ} (hA : 0 < A)
    (oR : ∀ x, H ≤ D.aF x →
      ∀ v : TangentSpace (𝓡 3) x, g.inner x v v = 1 →
        |mvfderiv (𝓡 3) D.aF x v| ≤
          A * D.aF x ^ (3 / 2 : ℝ))
    {x y : cZ} (hx : 16 * H ≤ D.aF x)
    (hy : y ∈ g.ball x (D.aF x ^ (-1 / 2 : ℝ) / A)) :
    D.aF x / 16 < D.aF y := by
  by_contra hnot
  have hyK := le_of_not_gt hnot
  let Q := D.aF x
  have hQ : 0 < Q := hpos x
  have hK : 0 < Q / 16 := div_pos hQ (by norm_num)
  have jg : Q ^ (-1 / 2 : ℝ) ≤ (Q / 16) ^ (-1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hK (by dsimp only [Q]; linarith [hpos x]) (by norm_num)
  have hcomm : g.edist y x = g.edist x y :=
    @edist_comm cZ g.toEMetricSpace.toPseudoEMetricSpace y x
  have hxy : x ∈ g.ball y ((Q / 16) ^ (-1 / 2 : ℝ) / A) := by
    change g.edist y x < _
    rw [hcomm]
    exact hy.trans_le (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right jg hA.le))
  have h := pxL g D hpos hreg hA hK
    (by dsimp only [Q]; linarith) oR hyK hxy
  have h16 : (16 : ℝ) ^ (-1 / 2 : ℝ) = 1 / 4 := by
    rw [neg_div, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    norm_num
  have w9H : (Q / 16) ^ (-1 / 2 : ℝ) = 4 * Q ^ (-1 / 2 : ℝ) := by
    rw [Real.div_rpow hQ.le (by norm_num), h16]
    ring
  rw [w9H] at h
  have hpow := Real.rpow_pos_of_pos hQ (-1 / 2 : ℝ)
  change 4 * Q ^ (-1 / 2 : ℝ) / 2 ≤ Q ^ (-1 / 2 : ℝ) at h
  linarith
end PoincareMT.lN
namespace PoincareMT.agj
end PoincareMT.agj
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.agj
theorem pxy (P : aov)
    {g₀ : k5} (E : agj g₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Ico 0 E.flow.base.lifetime, ∀ x : cZ,
      c / (1 - t) ≤ (E.flow.connection t).aF x := by
  obtain ⟨A, H, hA, hH, hbounds⟩ :=
    lN.aiF.pz0 P E
  obtain ⟨B, hB, ahv⟩ := E.w3i P.curvature
  apply E.w3m P.curvature
  · intro T hT
    exact ⟨B, hB, fun t ht x => ahv t ⟨ht.1, ht.2.trans_lt hT.2⟩ x⟩
  · exact E.w29 P.curvature hA
      (fun t ht x hx => (hbounds t ht x hx).1)
  · exact ⟨A, H, hA, hH, fun t ht x hx =>
      (le_abs_self _).trans (hbounds t ht x hx).2⟩
end PoincareMT.agj
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
local notation "V" => cZ
variable (g : RiemannianMetric 3 V) (D : aO g)
  (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    ∀ x u v : V,
      g.inner (aav A x)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
  (hcomplete : mC g) (hsec : D.ahW)
include D hsec
theorem xcL {R m s : ℝ}
    (hR : 0 < R) (hm : m ≤ avv g nY hcomplete R / R)
    (hs : 0 ≤ s) (hsR : s ≤ R) :
    m ≤ cB8 g nY hcomplete s := by
  rcases hs.eq_or_lt with rfl | hs'
  · rw [jRa]
    exact hm.trans ((div_le_one hR).mpr
      (pz2 g D nY hcomplete hsec hR.le))
  · have h := lSZ g nY hcomplete D hsec
      hs' hR hsR
    have heq : cB8 g nY hcomplete s =
        avv g nY hcomplete s / s := by
      apply (eq_div_iff hs'.ne').mpr
      simpa only [mul_comm] using gGo g nY hcomplete s
    rw [heq]
    exact hm.trans h
theorem xcM {R m : ℝ} (hR : 0 < R) (hm0 : 0 ≤ m)
    (hm : m ≤ avv g nY hcomplete R / R)
    {x : V} (hxR : ‖x‖ ≤ R) (v : V) :
    m ^ 2 * inner ℝ v v ≤ (dUk g nY hcomplete).inner x v v := by
  let q := cB8 g nY hcomplete ‖x‖
  have hmq : m ≤ q := xcL
    g D nY hcomplete hsec hR hm (norm_nonneg x) hxR
  have hq0 : 0 ≤ q := (jQ4 g nY hcomplete _).le
  have hq1 : q ≤ 1 := pz3
    g D nY hcomplete hsec (norm_nonneg x)
  have hmsq : m ^ 2 ≤ q ^ 2 := by nlinarith only [hm0, hmq, hq0]
  have xcN : q ^ 2 ≤ 1 := by nlinarith only [hq0, hq1]
  have hself : 0 ≤ inner ℝ v v := real_inner_self_nonneg
  by_cases hx : x = 0
  · subst x
    rw [lRp]
    have hq : q = 1 := by simp only [q, norm_zero, jRa]
    rw [hq, one_pow] at hmsq
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hmsq hself
  · rw [jQ0 g nY hcomplete hx]
    have r8 : 0 ≤ (1 - q ^ 2) * (inner ℝ x v * inner ℝ x v) / ‖x‖ ^ 2 :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr xcN) (mul_self_nonneg _)) (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_right hmsq hself).trans (le_add_of_nonneg_right r8)
theorem w9E {R m : ℝ}
    (hR : 0 < R) (hm0 : 0 ≤ m)
    (hm : m ≤ avv g nY hcomplete R / R)
    {x : V} (hxR : ‖x‖ ≤ R) (v : V) :
    m * ‖v‖ ≤ g.cV (a9i g nY hcomplete x)
      (mfderiv (𝓡 3) (𝓡 3) (a9i g nY hcomplete) x v) := by
  calc
    m * ‖v‖ = Real.sqrt (m ^ 2 * inner ℝ v v) := by
      rw [real_inner_self_eq_norm_sq, Real.sqrt_mul (sq_nonneg m),
        Real.sqrt_sq hm0, Real.sqrt_sq (norm_nonneg v)]
    _ ≤ Real.sqrt ((dUk g nY hcomplete).inner x v v) :=
      Real.sqrt_le_sqrt (xcM
        g D nY hcomplete hsec hR hm0 hm hxR v)
    _ = _ := by
      rw [RiemannianMetric.cV, mfderiv_eq_fderiv]
      convert! congrArg Real.sqrt (gGn
        g nY hcomplete x v v) using 1
end PoincareMT.lN.Uniqueness
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
set_option maxHeartbeats 1600000
open Set Metric Geometry Geometry.dgc
namespace PoincareMT.aY
universe u v
local notation "V3" => (Fin 3 → ℝ)
theorem qNv
    {ι : Type u} {κ : Type v} {α E : Type*} {ν : Type (max u v)}
    [Fintype ι] [Fintype κ] [Fintype ν] [DecidableEq ν]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ (κ → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → OpenPartialHomeomorph (lY ι κ L) V3}
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hindex : Fintype.card ι ≤ 2)
    (he : j3 e (p7 ι κ L))
    (c : aA6 e (p7 ι κ L) ν)
    {f : lY ι κ L → E} (K : SimplicialComplex ℝ E)
    (g : E → lY ι κ L)
    (abw : e5 e g K.space) (hgi : InjOn g K.space)
    (hreal : ∀ x ∈ p7 ι κ L,f x ∈ K.space ∧ g (f x) = x)
    (hno : ank e f c.carrier)
    (hmax : ∀ (μ : Type (max u v)) [Fintype μ]
      (d : aA6 e (p7 ι κ L) μ),
      ank e f d.carrier → Fintype.card μ ≤ Fintype.card ν)
    {U : Set (lY ι κ L)}
    (hU : IsOpen U) (hSU : ∀ i,c.spheres i ⊆ U) :
    ∃ cut : aA6 e (p7 ι κ L) ν,
      cut.spheres = c.spheres ∧ c.carrier ⊆ cut.carrier ∧
      closure (⋃ i,cut.collar i) ⊆ U ∧
      ank e f cut.carrier ∧
      ∃ P : Set (lY ι κ L),IsCompact P ∧
        p7 ι κ L ⊆ interior P ∧ j3 e P ∧
    ∃ (τ : Type (max u v)) (_ : Fintype τ)
      (F : lY ι κ L → (τ → ℝ × V3))
      (W : Set ((τ → ℝ × V3) × ((ν × Bool) → ℝ))),
      let caps : ν × Bool → Set ((τ → ℝ × V3) × ((ν × Bool) → ℝ)) :=
        fun j => cap j (F '' cut.ports j)
      let D := lift '' (F '' cut.carrier) ∪ ⋃ j, caps j
      let bnn := P \ ⋃ i,cut.collar i
      j3 e bnn ∧ frontier bnn = frontier P ∪ ⋃ j,cut.ports j ∧
      IsCompact bnn ∧
      InjOn F bnn ∧
      W = (lift '' (F '' bnn) ∪ ⋃ j,caps j) \ lift '' (F '' frontier P) ∧
      (∀ j,caps j ∩ lift '' (F '' bnn) = lift '' (F '' cut.ports j)) ∧
      (∀ x ∈ bnn,∃ (j : α) (V : Set (lY ι κ L))
          (a : (τ → ℝ × V3) →ᴬ[ℝ] V3),
        IsOpen V ∧ x ∈ V ∧ V ⊆ (e j).source ∧ EqOn (a ∘ F) (e j) V) ∧
      (∃ K : SimplicialComplex ℝ (τ → ℝ × V3),K.faces.Finite ∧ K.space = F '' bnn) ∧
      Disjoint (lift '' (F '' frontier P)) (⋃ j,caps j) ∧
      D ⊆ W ∧ Continuous F ∧
      (∀ j, k7 (F ∘ (e j).symm) (e j).target) ∧
      InjOn F cut.carrier ∧
      (∀ j, c8 V3 (caps j) (lift '' (F '' cut.ports j))) ∧
      (∀ j, caps j ∩ lift '' (F '' cut.carrier) = lift '' (F '' cut.ports j)) ∧
      Pairwise (fun i j => Disjoint (caps i) (caps j)) ∧
      ∃ atlas : W → OpenPartialHomeomorph W V3,
        (∀ p : W, p ∈ (atlas p).source) ∧ j3 atlas univ ∧
        (∀ p : W, ∃ (B : Set ((τ → ℝ × V3) × ((ν × Bool) → ℝ)))
          (a : ((τ → ℝ × V3) × ((ν × Bool) → ℝ)) → V3)
          (a' : V3 → ((τ → ℝ × V3) × ((ν × Bool) → ℝ))),
          fF a B ∧
          fF a' (closedBall (0 : V3) 1) ∧
          (∀ x ∈ (atlas p).source,
            (x : (τ → ℝ × V3) × ((ν × Bool) → ℝ)) ∈ B ∧ atlas p x = a x) ∧
          (atlas p).target ⊆ interior (closedBall (0 : V3) 1) ∧
          ∀ y ∈ (atlas p).target,
            ((atlas p).symm y : (τ → ℝ × V3) × ((ν × Bool) → ℝ)) = a' y) ∧
        let val : W → ((τ → ℝ × V3) × ((ν × Bool) → ℝ)) := Subtype.val
        alo atlas (val ⁻¹' D) ∧ IsCompact (val ⁻¹' D) ∧
        frontier (val ⁻¹' D) = val ⁻¹' (lift '' (F '' frontier (p7 ι κ L))) ∧
        (∀ j, Nonempty (adW atlas
          (val ⁻¹' caps j) (val ⁻¹' lift '' (F '' cut.ports j)))) ∧
        (∀ j, val ⁻¹' caps j ⊆ interior (val ⁻¹' D)) := by
  classical
  have hR : IsCompact (p7 ι κ L) := bDR ι κ L
  obtain ⟨cut,dTS,hmono,hsupport,e0k,P,hP,hRP,heP,τ,hτ,F,W,
    mEn,mEo,iaJ,
    iMN,hW,iMO,r8,mEp,iMP,
    hDW,hFc,hF,hFi,adJ,kS,cU8,atlas,hcenter,bIQ,hrep,
    heD,hD,hDf,iMQ,iMR,af3⟩ :=
    qNH hR he c K g abw hgi hreal hno hmax hU hSU
  let := hτ
  refine ⟨cut,dTS,hmono,hsupport,e0k,P,hP,hRP,heP,τ,hτ,F,W,
    mEn,mEo,iaJ,
    iMN,hW,iMO,r8,mEp,iMP,
    hDW,hFc,hF,hFi,adJ,kS,cU8,
    atlas,hcenter,bIQ,hrep,⟨heD,?_⟩,hD,hDf,iMQ,iMR⟩
  rintro S hS ⟨sS⟩
  by_contra hnot
  obtain ⟨G,V,hV,hVD,hfix,anu,apS,hGS,aSe,T,sT,hT,himage,c4v,
    d,x,hdS,hdO,hdB,hdC,c0t,⟨raw⟩,hx,bQN,aaqO,side,aOl,hcases⟩ :=
    af3 S sS hS hnot
  have hCd := connectedComponentIn_subset d.carrier x
  have hdc : d.carrier ⊆ cut.carrier := hdC.subset.trans sdiff_subset
  have mEq : T ⊆ p7 ι κ L :=
    hT.trans (interior_subset.trans fun _ h => h.1)
  have hsep := raw.qNI L sT he hdim mEq
    isPreconnected_connectedComponentIn (fun z hz => (hdC.subset (hCd hz)).2)
  rcases hcases with ⟨abZ,_⟩ | ⟨atY,_⟩
  · apply hsep
    cases side
    · exact ⟨aOl,abZ⟩
    · exact ⟨abZ,aOl⟩
  obtain ⟨hC,_,_,_,cW⟩ := d.qNx
    L he hdim hindex K g abw hgi hreal hx bQN
  let phi : lY ι κ L → ((τ → ℝ × V3) × ((ν × Bool) → ℝ)) :=
    fun x => lift (F x)
  have aDI j : k7 (phi ∘ (e j).symm) (e j).target :=
    (hF j).prod_mk (adV
      (ContinuousAffineMap.const ℝ V3 (0 : (ν × Bool) → ℝ)) (e j).open_target)
  have bfy : InjOn phi cut.carrier := by
    intro x hx y hy hxy
    exact hFi hx hy (congrArg Prod.fst hxy)
  have cP0 (p : W) : ∃ (B : Set ((τ → ℝ × V3) × ((ν × Bool) → ℝ)))
      (a : ((τ → ℝ × V3) × ((ν × Bool) → ℝ)) → V3),
      fF a B ∧
      ∀ x ∈ (atlas p).source, (x : (τ → ℝ × V3) × ((ν × Bool) → ℝ)) ∈ B ∧
        atlas p x = a x := by
    obtain ⟨B,a,a',ha,ha',ae5,_,_⟩ := hrep p
    exact ⟨B,a,ha,ae5⟩
  apply hnot
  simpa only [phi, image_image] using
    cut.qNJ d (fun j => hdB j.1 j.2)
    hdc hC.isClosed hCd bQN cW side aOl atY raw K
    g abw hgi hreal phi
    (hFc.prodMk continuous_const) aDI bfy (fun j => cap j (F '' cut.ports j))
    (by simpa only [phi, image_image] using adJ)
    (by simpa only [phi, image_image] using kS) cU8
    (by simpa only [phi, image_image] using hDW)
    atlas (fun p => ⟨p,hcenter p⟩) bIQ.compatible cP0 G (S := S)
    (by simpa only [phi, image_image] using hVD.trans interior_subset) hfix apS
    (by simpa only [phi, image_image] using himage)
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology wZ
namespace PoincareMT.aY
open dO.Annuli.ccZ
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Ann" => m9 8 1
local notation "C3" => ((ℝ × ℝ) × ℝ)
noncomputable local instance : DecidableEq P2 := fun _ _ => Classical.propDecidable _
theorem aiV.aaEb
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → OpenPartialHomeomorph (lY ι κ L) V3}
    {D S : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1) :
    let X := lY ι κ L
    let R := p7 ι κ L
    let E := closure (R \ D)
    ∀
    (_s : oG e S)
    (_hSR : S ⊆ interior R)
    (_hn : ¬ ∃ B, B ⊆ R ∧ Nonempty (adW e B S))
    (Q : OpenPartialHomeomorph X V3) (G : SimplicialComplex ℝ V3)
    (_hDQ : D ⊆ Q.source)
    (_hQ : ∀ a, (e a).symm.trans Q ∈ jz V3)
    (_hCQ : S ∩ frontier E ⊆ Q.source)
    (_hG : G.faces.Finite) (_hGs : G.space = Q '' (S ∩ frontier E))
    (_hpres : asa G.space)
    (_hGc : ∀ a ∈ G.faces, a.card ≤ 2)
    (_hdegree : ∀ v : G.vertices,
      (G.lJ.pZ.neighborSet v).ncard = 2)
    (_hcross : ∀ w ∈ G.space, ∀ O : Set V3, IsOpen O → w ∈ O →
      ∃ C : OpenPartialHomeomorph V3 C3,
        w ∈ C.source ∧ C.source ⊆ O ∩ Q.target ∧
        (∀ z ∈ C.source, Q.symm z ∈ interior R) ∧ C w = 0 ∧
        k7 C C.source ∧
        k7 C.symm C.target ∧
        (∀ x ∈ C.source, Q.symm x ∈ S ↔ (C x).2 = 0) ∧
        ∀ x ∈ C.source, Q.symm x ∈ frontier E ↔ (C x).1.1 = 0)
    (_hmin : ∀ d : Set X × OpenPartialHomeomorph X V3 × SimplicialComplex ℝ V3,
      (Nonempty (oG e d.1) ∧ d.1 ⊆ interior R ∧
        (¬ ∃ B, B ⊆ R ∧ Nonempty (adW e B d.1)) ∧
        D ⊆ d.2.1.source ∧
        (∀ a, (e a).symm.trans d.2.1 ∈ jz V3) ∧
        d.1 ∩ frontier E ⊆ d.2.1.source ∧
        d.2.2.faces.Finite ∧ d.2.2.space = d.2.1 '' (d.1 ∩ frontier E) ∧
        asa d.2.2.space ∧
        (∀ a ∈ d.2.2.faces, a.card ≤ 2) ∧
        (∀ v : d.2.2.vertices,
          (d.2.2.lJ.pZ.neighborSet v).ncard = 2) ∧
        ∀ w ∈ d.2.2.space, ∀ O : Set V3, IsOpen O → w ∈ O →
          ∃ C : OpenPartialHomeomorph V3 C3,
            w ∈ C.source ∧ C.source ⊆ O ∩ d.2.1.target ∧
            (∀ z ∈ C.source, d.2.1.symm z ∈ interior R) ∧ C w = 0 ∧
            k7 C C.source ∧
            k7 C.symm C.target ∧
            (∀ x ∈ C.source, d.2.1.symm x ∈ d.1 ↔ (C x).2 = 0) ∧
            ∀ x ∈ C.source, d.2.1.symm x ∈ frontier E ↔ (C x).1.1 = 0) →
      Nat.card (ConnectedComponents G.space) ≤
        Nat.card (ConnectedComponents d.2.2.space))
    (K : SimplicialComplex ℝ P2) (_hK : K.faces.Finite) {B : Set P2}
    (p : P2 → X) (_hp : e5 e p K.space) (_hpi : InjOn p K.space)
    (_hps : p '' K.space=S∩E)
    (_hpp : ∀ z∈K.space,p z∈frontier E ↔ z∈B)
    (aQP : P2 → lY ι κ L)
    (_hpAnn : e5 e aQP Ann) (_hpAi : InjOn aQP Ann)
    {m : ℕ} (n : Fin m → ℕ) (P : ∀ i,Polygon P2 (n i+3))
    (_hfamily : aQP '' (⋃ i,(P i).boundary ℝ) = S ∩ frontier D)
    (_hP : ∀ i,Function.Injective (P i) ∧ (P i).vH)
    (_hdis : Pairwise (fun i j => Disjoint ((P i).boundary ℝ) ((P j).boundary ℝ)))
    (_hdepth : ∀ i z,z ∈ (P i).boundary ℝ → -1 < depth 8 z ∧ depth 8 z < 1)
    (_hfront : aQP '' Ann ⊆ frontier D)
    (_hfull : frontier D ∩ interior (p7 ι κ L) ⊆ aQP '' Ann)
    (_hint : aQP '' {z | -1 < depth 8 z ∧ depth 8 z < 1} ⊆
      interior (p7 ι κ L))
    (_hends : ∀ z : Ann,aQP z ∈ frontier (p7 ι κ L) ↔
      depth 8 (z : P2) = -1 ∨ depth 8 (z : P2) = 1)
    (_hencl : ∀ i,dO.aeD 8 1 ⊆ (P i).inside)
    (J : SimplicialComplex ℝ P2) {f : P2 → X}
    (C : aIt J.space K.space f p B)
    (M : aIt K.space J.space p f (frontier J.space))
    (_hfi : InjOn f J.space)
    (_hfproper : ∀ z∈J.space,f z∈frontier E ↔ z∈frontier J.space)
    (_harcs : ∀ i,c8 ℝ (M.pieces i) (M.pieces i∩frontier J.space))
    (_hno : ¬∃ i,∃ A U : Set P2,
      c8 P2 A (U ∪ C.pieces i) ∧
      c8 ℝ U (U ∩ C.pieces i) ∧ A ⊆ K.space ∧ A ∩ B = U)
    (_hfbc : ∀ y∈S∩frontier E,y∈f '' J.space →
      ∃ T : aes e (S∩E) (f '' J.space) y true,
        (∀ v∈T.coordinates.source,T.chart.symm v∈E ↔ 0≤(T.coordinates v).1.2) ∧
        ∀ v∈T.coordinates.source,T.chart.symm v∈frontier E ↔ (T.coordinates v).1.2=0)
    (k : M.right.lJ.pZ.ConnectedComponent)
    {A U : Set P2} {u0 u1 : P2}
    (_hu : u0 ≠ u1) (_hA : c8 P2 A (U ∪ M.pieces k))
    (_hU : c8 ℝ U {u0,u1})
    (_hC : c8 ℝ (M.pieces k) {u0,u1})
    (_hAJ : A ⊆ J.space) (_hfA : e5 e f A)
    (_hAE : f '' A ⊆ E) (_hAq : A ∩ frontier J.space = U)
    (_hUC : U ∩ M.pieces k = {u0,u1})
    (_hAS : f '' A ∩ S = f '' M.pieces k)
    (_hAF : f '' A ∩ frontier E = f '' U)
    (i : Fin m) {c d : P2}
    (_hc : c∈(P i).boundary ℝ) (_hd : d∈(P i).boundary ℝ) (_hcd : c≠d)
    (_h0 : f u0=aQP c) (_h1 : f u1=aQP d)
    (_hinter : f '' U ∩ aQP '' (P i).boundary ℝ={f u0,f u1}), False := by
  classical
  intro X R E s hSR hn Q G hDQ hQ hCQ hG hGs hpres hGc hdegree mD hmin
    K hK B p hp hpi hps hpp aQP dgw cQV m n P acg hP hdis ahb
    cW kL hint rP beB J f C M hfi aBq awT hno hfbc k
    A U u0 u1 hu hA hU hC hAJ hfA hAE hAq hUC hAS hAF i c d hc hd hcd h0 h1 hinter
  have dX1 : ∀ x ∈ S ∩ frontier E,∃ T : OpenPartialHomeomorph X V3,
      x ∈ T.source ∧ T x = 0 ∧
      (∀ a,(e a).symm.trans T ∈ jz V3) ∧
      (∀ y ∈ T.source,y ∈ S ↔ T y 1 = 0) ∧
      ∀ y ∈ T.source,y ∈ frontier E ↔ T y 0 = 0 := by
    intro x hx
    obtain ⟨T,hxT,_,_,hT0,hT,_,hTS,hTE⟩ :=
      mD (Q x) (hGs.symm.subset (mem_image_of_mem Q hx)) univ isOpen_univ (mem_univ _)
    exact ftB Q hQ T hT (hCQ hx) hxT hT0 hTS hTE
  have ciq : ∀ x ∈ S ∩ frontier E,x ∈ f '' J.space →
      ∃ T : aes e (f '' J.space) (S ∩ E) x true,
        (∀ z ∈ T.coordinates.source,T.chart.symm z ∈ E ↔ 0 ≤ (T.coordinates z).1.2) ∧
        ∀ z ∈ T.coordinates.source,T.chart.symm z ∈ frontier E ↔ (T.coordinates z).1.2 = 0 := by
    intro x hx hxf
    obtain ⟨T,hTE,hTF⟩ := hfbc x hx hxf
    exact T.ftG hTE hTF
  have dIb := hfi.mono hAJ
  obtain ⟨W,H,j0,T,heW,hWS,_,mIN,_,_,_,_,_,_,_,_,hcenter,_⟩ :=
    b.qSe he hdim hi s hSR dX1
      hA hu hUC hfA dIb (image_subset_iff.mp hAE) hAF hAS (image_mono hAJ)
      ciq isOpen_univ (subset_univ _)
  have hPS : aQP '' (P i).boundary ℝ ⊆ S := fun x hx =>
    (acg.subset (image_mono (subset_iUnion _ i) hx)).1
  obtain ⟨V0,V1,hV0,hV1,hVs,csq,Z,ftD,j,hj,hji,hjF,hjr,hjS,hAj,
      g,hg,hgi,ax9,dtx,hgE,hgS,hgF,hjW,kei,hgEW⟩ :=
    b.aaDk he hdim hi aQP dgw cQV
      cW kL hint rP (P i) (hP i).2 (hP i).1 (ahb i) (beB i)
      s hA hU hC hUC hu hfA dIb hAS hAF hPS hc hd hcd h0 h1 hinter
      hSR m n P i rfl acg hP hdis ahb beB heW.closed hWS T hcenter
  have hZ : c8 ℝ Z {c,d} :=
    ftD.elim (fun h => h.symm ▸ hV0) (fun h => h.symm ▸ hV1)
  have hZP : Z ⊆ (P i).boundary ℝ := by
    rcases ftD with rfl | rfl
    · exact subset_union_left.trans hVs.subset
    · exact subset_union_right.trans hVs.subset
  have gR4 : Z ⊆ Ann := fun z hz => arO.mpr
    ⟨(ahb i z (hZP hz)).1.le,(ahb i z (hZP hz)).2.le⟩
  have hpZ : e5 e aQP Z := by
    have mIY := hZ
    obtain ⟨_,_,_,_,_,_,⟨_,⟨L,hL,hLs,_⟩,_⟩,_⟩ := mIY
    exact hLs ▸ dgw.restrict_finite L hL (hLs.subset.trans gR4)
  obtain ⟨equiv,hequiv⟩ := C.gR5 M
  let l := equiv k
  have hmatch : f '' M.pieces k = p '' C.pieces l := hequiv k
  have hCK : C.pieces l ⊆ K.space := fun x hx =>
    (C.bcY.subset (C.cover.symm.subset (mem_iUnion.mpr ⟨l,hx⟩))).1
  have apy : ∀ x∈J.space,∀ y∈K.space,f x=p y →
      (x∈frontier J.space ↔ y∈B) := by
    intro x hx y hy hxy
    rw [←aBq x hx,←hpp y hy,hxy]
  have hCl := C.qSf M hfi hpi apy awT l
  have hCA : M.pieces k ⊆ A := subset_union_right.trans hA.1
  have aaEd : M.pieces k ∩ frontier J.space = {u0,u1} := by
    apply Subset.antisymm
    · intro x hx
      exact hUC.subset ⟨hAq.subset ⟨hCA hx.1,hx.2⟩,hx.1⟩
    · intro x hx
      have hx' := hUC.symm.subset hx
      exact ⟨hx'.2,(hAq.symm.subset hx'.1).2⟩
  have dDT : p '' (C.pieces l ∩ B) = f '' {u0,u1} := by
    rw [←aaEd]
    apply Subset.antisymm
    · rintro _ ⟨y,hy,rfl⟩
      obtain ⟨x,hx,hxy⟩ := hmatch.symm.subset ⟨y,hy.1,rfl⟩
      exact ⟨x,⟨hx,(apy x (hAJ (hCA hx)) y (hCK hy.1) hxy).mpr hy.2⟩,hxy⟩
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨y,hy,hyx⟩ := hmatch.subset ⟨x,hx.1,rfl⟩
      exact ⟨y,⟨hy,(apy x (hAJ (hCA hx.1)) y (hCK hy) hyx.symm).mp hx.2⟩,hyx⟩
  have gR6 : aQP '' {c,d} = p '' (C.pieces l ∩ B) := by
    rw [dDT]
    simp only [image_insert_eq,image_singleton,h0,h1]
  have qSg : aQP '' Z ⊆ S ∩ frontier E := by
    intro x hx
    have hxs := hPS (image_mono hZP hx)
    have hxd := cW (image_mono gR4 hx)
    exact ⟨hxs,(b.dX0 he hdim hi (hSR hxs)).mpr hxd⟩
  have aaEe : p '' C.pieces l ∩ aQP '' Z = p '' (C.pieces l ∩ B) := by
    apply Subset.antisymm
    · rintro _ ⟨⟨x,hx,rfl⟩,hxZ⟩
      exact ⟨x,⟨hx,(hpp x (hCK hx)).mp (qSg hxZ).2⟩,rfl⟩
    · intro x hx
      exact ⟨image_mono inter_subset_left hx,image_mono hZ.1 (gR6.symm.subset hx)⟩
  have inI : ¬∃ D0 U0 : Set P2,c8 P2 D0 (U0∪C.pieces l) ∧
      c8 ℝ U0 (U0∩C.pieces l) ∧ D0⊆K.space ∧ D0∩B=U0 := by
    rintro ⟨D0,U0,hD0,hU0,hD0K,hD0B⟩
    exact hno ⟨l,D0,U0,hD0,hU0,hD0K,hD0B⟩
  have ad5 := b.bQQ he hdim hi
  exact s.aaDd he
    (b.dX2 he hdim hi) (bDR ι κ L)
    hSR hn isClosed_closure ad5.2.1 Q G hDQ hQ hCQ hG hGs hpres hGc hdegree mD hmin
    K hK p hp hpi hps hpp hCl hCK aQP hpZ (cQV.mono gR4) hZ qSg
    gR6 aaEe inI ad5.1 heW mIN hWS gR7 g hg hgi hgEW hgS
    (dtx.trans (congrArg (fun A0 => A0 ∪ aQP '' Z) hmatch))
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Poincare.Topology.Orientation.ProjectivePlane
open Set Metric Geometry Topology wZ
namespace PoincareMT.aY.dO.Annuli.cqa
open aht aht.aAr aqN
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Ann" => m9 8 1
local notation "I" => Icc (0 : ℝ) 1
open Classical in
theorem acn8
    {X ι : Type} [TopologicalSpace X] [T2Space X]
    (O : aqA X)
    (E : Bool → Type) [∀ b, NormedAddCommGroup (E b)]
    [∀ b, NormedSpace ℝ (E b)] [∀ b, FiniteDimensional ℝ (E b)]
    {e : ι → OpenPartialHomeomorph X V3} {R W : Set X}
    {C D : Set P2} {f₀ f₁ : P2 → X}
    (U : af0 e R W Ann Ann C D f₀ f₁)
    (hR : IsCompact R) (hI : alo e R) (hconn : IsPreconnected R)
    (hf₀ : e5 e f₀ Ann) (hf₁ : e5 e f₁ Ann)
    (hi₀ : InjOn f₀ Ann) (hi₁ : InjOn f₁ Ann)
    (hR₀ : MapsTo f₀ Ann R) (hR₁ : MapsTo f₁ Ann R)
    (hp₀ : ∀ z ∈ Ann, f₀ z ∈ frontier R ↔ z ∈ frontier Ann)
    (hp₁ : ∀ z ∈ Ann, f₁ z ∈ frontier R ↔ z ∈ frontier Ann)
    (bjM : (C ∩ {z : P2 | depth 8 z = -1}).Nonempty)
    (frh : (C ∩ {z : P2 | depth 8 z = 1}).Nonempty)
    (bKd : (D ∩ {z : P2 | depth 8 z = -1}).Nonempty)
    (dG4 : (D ∩ {z : P2 | depth 8 z = 1}).Nonempty)
    (nZ : Ann ∩ f₀ ⁻¹' (f₁ '' Ann) = C)
    (aDj : connectedComponentIn (frontier R) (U.map ((0,0),0)) ≠
      connectedComponentIn (frontier R) (U.map ((0,0),1)))
    (K : ∀ b, SimplicialComplex ℝ (E b)) (hK : ∀ b, (K b).faces.Finite)
    (hpure : ∀ b, ∀ s ∈ (K b).faces, ∃ t ∈ (K b).faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ b, ∀ s ∈ (K b).faces, s.card = 2 →
      {t : Finset (E b) | t ∈ (K b).faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (abz : ∀ b, ∀ q ∈ (K b).vertices, IsConnected ((K b).link q).space)
    (hcount : ∀ b, (K b).aiu = 0)
    (aHC : ∀ b, (K b).space ≃ₜ
      connectedComponentIn (frontier R) (U.map ((0,0),if b then 1 else 0)))
    (a : ∀ b, E b → X) (ha : ∀ b, e5 e (a b) (K b).space)
    (hav : ∀ b, ∀ z : (K b).space, a b z = (aHC b z : X)) :
    let Z₀ := connectedComponentIn (frontier R) (U.map ((0,0),0))
    let Z₁ := connectedComponentIn (frontier R) (U.map ((0,0),1))
    ∃ H : (Z₀ × I) ≃ₜ R,
      (∀ x, (H (x,⟨0,by norm_num⟩) : X) = x) ∧
      range (fun x => (H (x,⟨1,by norm_num⟩) : X)) = Z₁ ∧
      (∀ x t, (H (x,t) : X) ∈ frontier R ↔ (t : ℝ) = 0 ∨ (t : ℝ) = 1) ∧
      ∃ (s : Finset R) (G : X → (s → ℝ × V3))
        (HG : ((G '' Z₀) ×ˢ I) ≃ₜ (G '' R)),
        Continuous G ∧
        (∀ i, k7 (G ∘ (e i).symm) (e i).target) ∧
        (∀ x ∈ R, ∀ y : X, G x = G y → x = y) ∧
        HG.f8 ∧ HG.symm.f8 ∧
        (∀ (x : Z₀) (t : I),
          (HG ⟨(G x,t),⟨mem_image_of_mem G x.property,t.property⟩⟩ : s → ℝ × V3) =
            G (H (x,t))) ∧
        ∀ x ∈ R, ∃ (i : ι) (V : Set X) (b : (s → ℝ × V3) →ᴬ[ℝ] V3),
          IsOpen V ∧ x ∈ V ∧ V ⊆ (e i).source ∧ EqOn (b ∘ G) (e i) V := by
  classical
  obtain ⟨k,w,ρ,P,F,_,_,_,_,_,_,_,_,_,hw,hρ,hρr,hwρ,hmark,amI,ahi,hdis,hopen⟩ :=
    acko O U hR hI.1
      hf₀ hf₁ hi₀ hi₁ hR₀ hR₁ hp₀ hp₁ bjM frh bKd dG4 nZ
  exact acoA E U hR hI hconn hw (by norm_num)
    P F ρ hρ hρr hwρ hmark amI ahi hdis hopen aDj K hK hpure k9
    abz hcount aHC a ha hav
end PoincareMT.aY.dO.Annuli.cqa
end
