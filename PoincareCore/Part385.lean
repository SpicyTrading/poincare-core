/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.UniformApproximation
import PoincareCore.Part382
import PoincareCore.Part383
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => Continuous
local notation:max "Qd" => IsCompact
local notation:max "Qe" => AddCircle
local notation:max "Qf" => ChartedSpace
local notation:max "Qg" => ContDiff
local notation:max "Qh" => IsManifold
local notation:max "Qi" => TendstoUniformlyOn
local notation:max "Qj" => ContMDiffOn
local notation:max "Qk" => NormedAddCommGroup
local notation:max "Ql" => TangentSpace
local notation:max "Qm" => ContinuousOn
local notation:max "Qn" => MeasurableSpace
local notation:max "Qo" => ContDiffAt
local notation:max "Qp" => ContDiffOn
local notation:max "Qq" => HasDerivAt
local notation:max "Qr" => DifferentiableAt
local notation:max "Qs" => LinearIndependent
local notation:max "Qt" => ConnectedSpace
local notation:max "Qu" => IsLocalDiffeomorphAt
local notation:max "Qv" => ContMDiff
local notation:max "Qw" => NormedSpace
local notation:max "Qx" => BorelSpace
local notation:max "Qy" => MeasurableSet
local notation:max "Qz" => TangentBundle
local notation:max "Ja" => Monotone
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter Metric Complex
open scoped Topology ContDiff
namespace PoincareMT.M64
open amO atB ak2
theorem uvz {n : ℕ}
    {g : RiemannianMetric n (EuclideanSpace ℝ (Fin n))} (D : aO g)
    {H : ℂ → EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hHi : ContDiffOn ℝ ∞ H (ball (0 : ℂ) R ∩ {z | 0 < z.im}))
    (abP : ∀ z ∈ closedBall (0 : ℂ) R ∩ {w | 0 ≤ w.im},
      let L := fderivWithin ℝ H (closedBall (0 : ℂ) R ∩ {w | 0 ≤ w.im}) z
      g.inner (H z) (L 1) (L 1) = g.inner (H z) (L I) (L I) ∧
        g.inner (H z) (L 1) (L I) = 0)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) R ∩ {w | 0 < w.im})
    (hunit :
      let V := bdK (g.jd (H z)) (aEQ H R z)
      g.inner (H z) V.1 V.1 = 1) :
    let V := fun w => bdK (g.jd (H w))
      (aEQ H R w)
    0 < g.inner (H z) (fderiv ℝ H z 1) (fderiv ℝ H z 1) ∧
    g.inner (H z) (awK D H (fun w => (V w).1) z 1) (V z).2 =
      -fderiv ℝ (fun w => Real.log (g.inner (H w)
        (fderiv ℝ H w 1) (fderiv ℝ H w 1))) z I / 2 := by
  let U := ball (0 : ℂ) R ∩ {w | 0 < w.im}
  let V := fun w => bdK (g.jd (H w))
    (aEQ H R w)
  let F := fun w => bdK (g.jd (H w))
    (amD H w)
  have hU : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  have hVF : V =ᶠ[𝓝 z] F := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact congrArg (bdK (g.jd (H w)))
      (fdD D H hw).1
  have hpos : 0 < g.inner (H z) (fderiv ℝ H z 1) (fderiv ℝ H z 1) := by
    apply g.pos
    intro hzero
    have bWj : (V z).1 = 0 := by
      rw [hVF.self_of_nhds]
      simp only [F, bdK, (b97 H z).1,
        hzero, smul_zero]
    change g.inner (H z) (V z).1 (V z).1 = 1 at hunit
    rw [bWj, map_zero] at hunit
    exact zero_ne_one hunit
  have b8P : ∀ᶠ w in 𝓝 z,
      g.inner (H w) (fderiv ℝ H w 1) (fderiv ℝ H w 1) =
        g.inner (H w) (fderiv ℝ H w I) (fderiv ℝ H w I) ∧
      g.inner (H w) (fderiv ℝ H w 1) (fderiv ℝ H w I) = 0 := by
    filter_upwards [hU.mem_nhds hz] with w hw
    simpa only [fderivWithin_of_mem_nhds (dzH hw)] using
      abP w ⟨ball_subset_closedBall hw.1, (show 0 < w.im from hw.2).le⟩
  have aeS := oma D
    (hHi.contDiffAt (hU.mem_nhds hz)) hpos b8P
  have fO : (fun w => (V w).1) =ᶠ[𝓝 z] fun w => (F w).1 :=
    hVF.mono (fun _ hw => congrArg Prod.fst hw)
  refine ⟨hpos, ?_⟩
  change g.inner (H z) (awK D H (fun w => (V w).1) z 1)
    (V z).2 = _
  simpa only [awK, fO.fderiv_eq,
    hVF.self_of_nhds] using aeS
end PoincareMT.M64
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option warningAsError true
open Set Filter
open scoped Topology
namespace PoincareMT.M64
theorem jv5 {Y : Type*} {f : aW → Y}
    (p8 : ∀ x s, f (g8 (x + c9) s) = f (g8 x s))
    (k : ℤ) (p : aW) : f (g8 (k • c9) 0 + p) = f p := by
  have hp : g8 (p 0) (p 1) = p := by ext i; fin_cases i <;> rfl
  have hshift : g8 (k • c9) 0 + p =
      g8 (p 0 + k • c9) (p 1) := by
    ext i
    fin_cases i <;> simp [g8, add_comm]
  have hper : Function.Periodic (fun x => f (g8 x (p 1))) c9 :=
    fun x => p8 x (p 1)
  rw [hshift]
  exact (hper.zsmul k (p 0)).trans (congrArg f hp)
theorem oA9 (p : aW) (hp : p 1 ∈ Icc (0 : ℝ) 1) :
    ∃ (k : ℤ) (q : aW), q ∈ pJ ∧ q 0 < c9 ∧
      q 1 = p 1 ∧ g8 (k • c9) 0 + p = q := by
  have hP : 0 < c9 := by unfold c9; positivity
  let k := -toIcoDiv hP 0 (p 0)
  let q := g8 (toIcoMod hP 0 (p 0)) (p 1)
  have hx := toIcoMod_mem_Ico' hP (p 0)
  refine ⟨k, q, ⟨hx.1, hx.2.le, hp.1, hp.2⟩, hx.2, rfl, ?_⟩
  ext i
  fin_cases i <;> simp [q, k, g8, toIcoMod, neg_smul, sub_eq_add_neg, add_comm]
theorem uwH
    {E Y : Type*} [Qb E] [T2Space E] [Zero E]
    {f : aW → E} {u : aW → Y} {V : Set Y}
    (laM : ∀ x s, f (g8 (x + c9) s) = f (g8 x s))
    (jv9 : ∀ x s, u (g8 (x + c9) s) = u (g8 x s))
    (hW : IsOpen (aHP ∩ u ⁻¹' V))
    (hf : Qm f (aHP ∩ u ⁻¹' V))
    (heq : ∀ p ∈ ay3, u p ∈ V → f p = 0) :
    ∀ p ∈ aHP, u p ∈ V → f p = 0 := by
  intro p hp hV
  obtain ⟨k, q, hq, -, hq1, hpoint⟩ := oA9 p ⟨hp.1.le, hp.2.le⟩
  have hqf := jv5 laM k p
  have hqu := jv5 jv9 k p
  rw [hpoint] at hqf hqu
  let W := aHP ∩ u ⁻¹' V
  have hqW : q ∈ W := ⟨by change 0 < q 1 ∧ q 1 < 1; rw [hq1]; exact hp,
    by change u q ∈ V; rw [hqu]; exact hV⟩
  have hz : EqOn f (fun _ => 0) (W ∩ ay3) :=
    fun z hz => heq z hz.2 hz.1.2
  have hz' : EqOn f (fun _ => 0) (W ∩ closure ay3) :=
    hz.of_subset_closure (hf.mono inter_subset_left) continuousOn_const
      (inter_subset_inter Subset.rfl subset_closure) hW.inter_closure
  exact hqf.symm.trans (hz' ⟨hqW, by simpa only [dPK] using hq⟩)
end PoincareMT.M64
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter Metric MeasureTheory Complex
open scoped Topology ContDiff
namespace PoincareMT.M64
open amO atB ak2
theorem uvu {n : ℕ}
    {g : RiemannianMetric n (EuclideanSpace ℝ (Fin n))} (D : aO g)
    {H : ℂ → EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    {c : ℝ → EuclideanSpace ℝ (Fin n)} {J : Set ℝ} (hJ : IsOpen J)
    (hc : ContDiffOn ℝ ∞ c J) {sigma : ℝ → ℝ} (oO : ContDiff ℝ 1 sigma)
    (hmono : Monotone sigma ∨ Antitone sigma)
    (hs0 : sigma 0 ∈ J) (hc0 : deriv c (sigma 0) ≠ 0)
    (hH : ContDiffOn ℝ 1 H (closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im}))
    (hHi : ContDiffOn ℝ ∞ H (ball (0 : ℂ) R ∩ {z | 0 < z.im}))
    (fq : ∀ s : ℝ, ‖(s : ℂ)‖ ≤ R → H (s : ℂ) = c (sigma s))
    (abP : ∀ z ∈ closedBall (0 : ℂ) R ∩ {w | 0 ≤ w.im},
      let T := fderivWithin ℝ H (closedBall (0 : ℂ) R ∩ {w | 0 ≤ w.im}) z
      g.inner (H z) (T 1) (T 1) = g.inner (H z) (T I) (T I) ∧
        g.inner (H z) (T 1) (T I) = 0)
    (heq : ∀ z ∈ ball (0 : ℂ) R ∩ {w | 0 < w.im},
      ahO (amD H) z = bfp D H z (amD H z))
    (hzero : ∀ z ∈ closedBall (0 : ℂ) R ∩ {w | 0 ≤ w.im},
      fderivWithin ℝ H (closedBall (0 : ℂ) R ∩ {w | 0 ≤ w.im}) z ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ d < R ∧
      let K := closedBall (0 : ℂ) d ∩ {z | 0 ≤ z.im}
      let W := ball (0 : ℂ) d ∩ {z | 0 < z.im}
      let F := fun z => bdK (g.jd (H z))
        (aEQ H R z)
      ContinuousOn F K ∧ ContDiffOn ℝ 1 F W ∧
        (∀ z ∈ K, g.inner (H z) (F z).1 (F z).1 = 1 ∧
          g.inner (H z) (F z).1 (F z).2 = 0 ∧ g.inner (H z) (F z).2 (F z).2 = 1) ∧
        MemLp (fun z => fderiv ℝ F z 1) 2 (volume.restrict W) ∧
        MemLp (fun z => fderiv ℝ F z I) 2 (volume.restrict W) ∧
        (∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ K, ∀ w ∈ K,
          ‖F z - F w‖ ≤ B * Real.sqrt ‖z - w‖) ∧
        ContDiffAt ℝ 1 (fun t : ℝ => (F (t : ℂ)).1) 0 := by
  have h00 := hzero 0 (by simp [hR.le])
  obtain ⟨d, hd, hdR, hgi, hg1, hgI, C, hC, aru⟩ :=
    oBa D hR hJ hc oO hs0 hc0 hH hHi fq abP heq h00
  obtain ⟨hF, hF1, hunit, laE, uvv, k2Z⟩ :=
    uvy D hd hdR hH abP hzero hgi hg1 hgI hC aru
  have hsub := inter_subset_inter (closedBall_subset_closedBall (x := (0 : ℂ)) hdR.le)
    (Subset.rfl (s := {z : ℂ | 0 ≤ z.im}))
  have xg (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) d ∩ {w | 0 ≤ w.im}) :
      aEQ H d z = z ^ (0 : ℕ) • aEQ H R z := by
    simpa only [pow_zero, one_smul] using laF hd hdR.le hH hz
  have aak : ∀ᶠ t : ℝ in 𝓝 0, H (t : ℂ) = c (sigma t) := by
    have iJ : ∀ᶠ t : ℝ in 𝓝 0, ‖(t : ℂ)‖ < R :=
      continuous_ofReal.norm.continuousAt.eventually (gt_mem_nhds (by simpa using hR))
    exact iJ.mono (fun t ht => fq t ht.le)
  obtain ⟨-, -, -, hT⟩ := omj g hd (show Even (0 : ℕ) from ⟨0, rfl⟩)
    (hH.mono hsub) xg hF (fun z hz => (hunit z hz).1)
    ((hc.contDiffAt (hJ.mem_nhds hs0)).of_le (WithTop.coe_le_coe.mpr le_top))
    hc0 oO hmono aak
  exact ⟨d, hd, hdR, hF, hF1, hunit, laE, uvv, k2Z, hT⟩
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter InnerProductSpace
open scoped Topology
namespace PoincareMT
private theorem k68 (p : aW) :
    g8 (p 0) (p 1) = p := by
  ext i
  fin_cases i <;> rfl
private theorem udP {f : aW → ℝ}
    (p8 : ∀ x s, f (g8 (x + c9) s) = f (g8 x s))
    (p : aW) (hs : p 1 ∈ Icc (0 : ℝ) 1) :
    ∃ q ∈ pJ, q 1 = p 1 ∧ f q = f p := by
  have hP : 0 < c9 := by unfold c9; positivity
  let x := toIcoMod hP 0 (p 0)
  have hx := toIcoMod_mem_Ico' hP (p 0)
  refine ⟨g8 x (p 1), ⟨hx.1, hx.2.le, hs.1, hs.2⟩, rfl, ?_⟩
  have hper : Function.Periodic (fun r => f (g8 r (p 1))) c9 :=
    fun r => p8 r (p 1)
  have heq := hper.zsmul (toIcoDiv hP 0 (p 0)) x
  dsimp only [x] at heq ⊢
  rw [toIcoMod_add_toIcoDiv_zsmul] at heq
  exact heq.symm.trans (congrArg f (k68 p))
private theorem udQ {f : aW → ℝ} {c : ℝ}
    (hc : Qm f pJ)
    (heq : EqOn f (fun _ => c) aHP) :
    EqOn f (fun _ => c) pJ := by
  have hsub : ay3 ⊆ aHP := by
    intro p hp
    change p 1 ∈ Ioo (0 : ℝ) 1
    simpa only [Pi.zero_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      using hp 1 (mem_univ _)
  apply (heq.mono hsub).of_subset_closure hc continuousOn_const
  · rw [← dPK]
    exact subset_closure
  · rw [dPK]
theorem ouk
    {r : ℝ} (hr : 0 < r) {f : aW → ℝ}
    (hc : Qm f pJ)
    (hf : Qp ℝ 2 f aHP)
    (heq : ∀ p ∈ aHP,
      r * fderiv ℝ (fderiv ℝ f) p (EuclideanSpace.single (0 : Fin 2) 1)
          (EuclideanSpace.single (0 : Fin 2) 1) +
        r⁻¹ * fderiv ℝ (fderiv ℝ f) p (EuclideanSpace.single (1 : Fin 2) 1)
          (EuclideanSpace.single (1 : Fin 2) 1) = 0)
    (p8 : ∀ x s, f (g8 (x + c9) s) =
      f (g8 x s))
    (jG : ∀ x ∈ Icc (0 : ℝ) c9,
      0 ≤ f (g8 x 0))
    (j4 : ∀ x ∈ Icc (0 : ℝ) c9,
      0 ≤ f (g8 x 1)) :
    ∀ p ∈ aHP, 0 ≤ f p := by
  have hP : 0 < c9 := by unfold c9; positivity
  have hzero : g8 0 0 ∈ pJ :=
    ⟨le_rfl, hP.le, le_rfl, zero_le_one⟩
  obtain ⟨p, hp, hmin⟩ := aR3.exists_isMinOn
    ⟨_, hzero⟩ hc
  have ahv : ∀ q ∈ aHP, f p ≤ f q := by
    intro q hq
    obtain ⟨r', hr', -, heq'⟩ := udP p8 q
      ⟨hq.1.le, hq.2.le⟩
    exact heq' ▸ hmin hr'
  have hnonneg : 0 ≤ f p := by
    by_contra h
    have hneg : f p < 0 := lt_of_not_ge h
    have hs0 : p 1 ≠ 0 := by
      intro hs
      have heq' : g8 (p 0) 0 = p := hs ▸ k68 p
      have hb := jG (p 0) ⟨hp.1, hp.2.1⟩
      rw [heq'] at hb
      exact (not_lt_of_ge hb) hneg
    have hs1 : p 1 ≠ 1 := by
      intro hs
      have heq' : g8 (p 0) 1 = p := hs ▸ k68 p
      have hb := j4 (p 0) ⟨hp.1, hp.2.1⟩
      rw [heq'] at hb
      exact (not_lt_of_ge hb) hneg
    have h6M : p ∈ aHP :=
      ⟨lt_of_le_of_ne hp.2.2.1 hs0.symm, lt_of_le_of_ne hp.2.2.2 hs1⟩
    have heq' := udR hr
      bWt udT hf heq
      h6M ahv
    have fq := udQ hc heq' hzero
    have hb := jG 0 ⟨le_rfl, hP.le⟩
    rw [fq] at hb
    exact (not_lt_of_ge hb) hneg
  exact fun q hq => hnonneg.trans (ahv q hq)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PoincareMT
theorem k98
    (b : ℝ → ℝ) (hb : Ja b) {D B : ℝ}
    (hp : ∀ x, b (x + c9) = b x + D) (hB : |b 0| ≤ B)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) c9) : |b x| ≤ B + |D| := by
  have hl := hb hx.1
  have hu := hb hx.2
  have heq : b c9 = b 0 + D := by simpa only [zero_add] using hp 0
  have habs := abs_le.mp hB
  rw [abs_le]
  rw [heq] at hu
  constructor <;> linarith [abs_nonneg D, le_abs_self D]
theorem oAi
    {I : Type*} (b : I → ℝ → ℝ) (hb : ∀ j, Ja (b j)) {D B : ℝ}
    (hp : ∀ j x, b j (x + c9) = b j x + D) (hB : ∀ j, |b j 0| ≤ B) :
    ∀ x : ℝ, ∃ lo hi : ℝ, ∀ j, b j x ∈ Icc lo hi := by
  have hP : 0 < c9 := by unfold c9; positivity
  have hnat (j : I) (k : ℕ) (x : ℝ) :
      b j (x + (k : ℝ) * c9) = b j x + (k : ℝ) * D := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, hp, ih]
      ring
  intro x
  obtain ⟨N, hN⟩ := exists_nat_gt (|x| / c9)
  have hNx : |x| < (N : ℝ) * c9 := (div_lt_iff₀ hP).mp hN
  have hleft : -(N : ℝ) * c9 ≤ x := by linarith [neg_abs_le x]
  have hright : x ≤ (N : ℝ) * c9 := (le_abs_self x).trans hNx.le
  refine ⟨-B - (N : ℝ) * D, B + (N : ℝ) * D, ?_⟩
  intro j
  have hlo := hb j hleft
  have hhi := hb j hright
  have hshift := hnat j N (-(N : ℝ) * c9)
  have hzero : -(N : ℝ) * c9 + (N : ℝ) * c9 = 0 := by ring
  rw [hzero] at hshift
  have cZy : b j ((N : ℝ) * c9) = b j 0 + (N : ℝ) * D := by
    simpa only [zero_add] using hnat j N 0
  rw [cZy] at hhi
  have habs := abs_le.mp (hB j)
  constructor <;> linarith
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal
namespace PoincareMT
open Poincare.Analysis.Sobolev.Weak
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
local notation "T" => a4b
local notation "e0" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e1" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
theorem usd (f : ℝ → ℝ) :
    (∫ s in Icc (0 : ℝ) 1, f (1 - s)) = ∫ s in Icc (0 : ℝ) 1, f s := by
  have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1) f 1
  simpa only [sub_self, sub_zero, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc] using h
theorem oy2 (u : aW → ℝ) (V : Fin 2 → aW → ℝ)
    (D : ℝ)
    (ajN : ∀ phi : aW → ℝ, Qg ℝ 1 phi →
      (∀ s ∈ Icc (0 : ℝ) 1, phi (g8 c9 s) = phi (g8 0 s)) →
      (∫ p in S, phi p * V 0 p) + (∫ p in S, fderiv ℝ phi p e0 * u p) =
        D * ∫ s in Icc (0 : ℝ) 1, phi (g8 c9 s)) :
    ∀ phi : aW → ℝ, Qg ℝ 1 phi →
      (∀ s ∈ Icc (0 : ℝ) 1, phi (g8 c9 s) = phi (g8 0 s)) →
      (∫ p in S, phi p * V 0 (T p)) + (∫ p in S, fderiv ℝ phi p e0 * u (T p)) =
        D * ∫ s in Icc (0 : ℝ) 1, phi (g8 c9 s) := by
  intro phi hp hs
  have hpc : Qg ℝ 1 (phi ∘ T) :=
    hp.comp (eM1.of_le (by simp))
  have hs' : ∀ s ∈ Icc (0 : ℝ) 1,
      (phi ∘ T) (g8 c9 s) = (phi ∘ T) (g8 0 s) := by
    intro s hsI
    simp only [Function.comp_apply, cZX]
    exact hs (1 - s) ⟨by linarith [hsI.2], by linarith [hsI.1]⟩
  have ht := fey u (V 0) hp 0
  simp only [smul_eq_mul, ite_true, one_mul] at ht
  rw [ajN (phi ∘ T) hpc hs'] at ht
  simpa only [Function.comp_apply, cZX,
    usd (fun s => phi (g8 c9 s))] using ht
theorem usf (u : aW → ℝ) (v : aW → ℝ)
    (b : ℝ → ℝ)
    (j4 : ∀ phi : aW → ℝ, Qg ℝ 1 phi →
      (∀ x : ℝ, phi (g8 x 0) = 0) →
      (∫ p in S, phi p * v p) + (∫ p in S, fderiv ℝ phi p e1 * u p) =
        ∫ x in Icc (0 : ℝ) c9, phi (g8 x 1) * b x) :
    ∀ phi : aW → ℝ, Qg ℝ 1 phi →
      (∀ x : ℝ, phi (g8 x 1) = 0) →
      (∫ p in S, phi p * (-v (T p))) + (∫ p in S, fderiv ℝ phi p e1 * u (T p)) =
        -(∫ x in Icc (0 : ℝ) c9, phi (g8 x 0) * b x) := by
  intro phi hp ht
  have hpc : Qg ℝ 1 (phi ∘ T) :=
    hp.comp (eM1.of_le (by simp))
  have hb : ∀ x : ℝ, (phi ∘ T) (g8 x 0) = 0 := by
    intro x
    simpa only [Function.comp_apply, cZX, sub_zero] using ht x
  have hh := fey u v hp 1
  simp only [smul_eq_mul, show (1 : Fin 2) ≠ 0 from by decide, ite_false, neg_mul,
    one_mul] at hh
  rw [j4 (phi ∘ T) hpc hb] at hh
  simpa only [Function.comp_apply, cZX, sub_self] using hh
theorem ozr
    (u : aW → ℝ) (V : Fin 2 → aW → ℝ) (b : ℝ → ℝ) (D : ℝ)
    (hV : ∀ i, MemLp (V i) 2 mu) (hb : Ja b)
    (p8 : ∀ x, b (x + c9) = b x + D)
    (ajN : ∀ phi : aW → ℝ, Qg ℝ 1 phi →
      (∀ s ∈ Icc (0 : ℝ) 1, phi (g8 c9 s) = phi (g8 0 s)) →
      (∫ p in S, phi p * V 0 p) + (∫ p in S, fderiv ℝ phi p e0 * u p) =
        D * ∫ s in Icc (0 : ℝ) 1, phi (g8 c9 s))
    (j4 : ∀ phi : aW → ℝ, Qg ℝ 1 phi →
      (∀ x : ℝ, phi (g8 x 0) = 0) →
      (∫ p in S, phi p * V 1 p) + (∫ p in S, fderiv ℝ phi p e1 * u p) =
        ∫ x in Icc (0 : ℝ) c9, phi (g8 x 1) * b x) :
    Qc b := by
  let W := fun i p => (if i = 0 then (1 : ℝ) else -1) * V i (T p)
  have hW (i : Fin 2) : MemLp (W i) 2 mu :=
    ((hV i).comp_measurePreserving dPZ).const_mul _
  apply k9A (u ∘ T) W b D hW hb p8
  · simpa only [W, ite_true, one_mul, Function.comp_apply] using
      oy2 u V D ajN
  · simpa only [W, show (1 : Fin 2) ≠ 0 from by decide, ite_false, neg_mul, one_mul,
      Function.comp_apply] using usf u (V 1) b j4
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set
open scoped ContDiff
namespace PoincareMT
theorem oyc (a : aW) (s : ℝ) (hs : s ≠ 0) :
    aOu a s hs 0 = a := by
  change a + aIg s hs 0 = a
  rw [map_zero, add_zero]
theorem unS (a : aW) (s : ℝ) (hs : s ≠ 0) :
    (aOu a s hs).symm a = 0 := by
  calc
    _ = (aOu a s hs).symm (aOu a s hs 0) :=
      congrArg (aOu a s hs).symm (oyc a s hs).symm
    _ = 0 := (aOu a s hs).symm_apply_apply 0
theorem unT (a : aW) (s : ℝ) (hs : s ≠ 0)
    {k : ℕ∞ω} : Qg ℝ k (aOu a s hs).symm := by
  change ContDiff ℝ k (fun p => (aIg s hs).symm (-a + p))
  exact (aIg s hs).symm.contDiff.comp (contDiff_const.add contDiff_id)
theorem unU (x s : ℝ) (hs : s ≠ 0) (p : aW) :
    (aOu (g8 x 0) s hs).symm p 1 = s * p 1 := by
  change (aIg s hs).symm (-g8 x 0 + p) 1 = _
  simp [unV, aWo, g8]
theorem unW (x : ℝ) {s : ℝ} (hs : 0 < s) :
    MapsTo (aOu (g8 x 0) s hs.ne').symm
      {p : aW | 0 ≤ p 1} {p : aW | 0 ≤ p 1} := by
  intro p hp
  change 0 ≤ (aOu (g8 x 0) s hs.ne').symm p 1
  rw [unU]
  exact mul_nonneg hs.le hp
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
namespace PoincareMT
theorem unX {m n : ℕ}
    (u : aW → EuclideanSpace ℝ (Fin m))
    (V : Fin 2 → aW → EuclideanSpace ℝ (Fin m))
    (H : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (a : aW) (s : ℝ) (hs : s ≠ 0) {rho R kappa K C beta : ℝ} {O : Set aW}
    (hR : 0 < R) (hk : 0 < kappa) (hK : 0 ≤ K)
    (hD : ‖(aIg s hs).toContinuousLinearMap‖ ≤ kappa)
    (cQ : kappa * R ≤ rho) (hO : closedBall a (2 * rho) ⊆ O)
    (hV : ∀ i, MemLp (V i) 2 (volume.restrict O))
    (hDH : ∀ y, ‖fderiv ℝ H y‖ ≤ K)
    (zQ : ∀ b ∈ closedBall a rho, ∀ r ∈ Ioc (0 : ℝ) rho,
      (∫ p in closedBall b r, ∑ i : Fin 2, ‖V i p‖ ^ 2) ≤ C * r ^ beta)
    (hW : ∀ i, MemLp
      (fun p => fderiv ℝ H (u (aOu a s hs p))
        (aWo s i • V i (aOu a s hs p)))
      2 (volume.restrict (ball (0 : aW) R))) :
    let dQ := aOu a s hs
    let W := fun i p => fderiv ℝ H (u (dQ p)) (aWo s i • V i (dQ p))
    ∀ b ∈ closedBall (0 : aW) (R / 4), ∀ r : ℝ, 0 < r → r ≤ R / 4 →
      (∫ p in closedBall b r, ∑ i : Fin 2, ‖W i p‖ ^ 2) ≤
        ((K * kappa) ^ 2 * C * kappa ^ beta) * r ^ beta := by
  let dQ := aOu a s hs
  let W := fun i p => fderiv ℝ H (u (dQ p)) (aWo s i • V i (dQ p))
  have hzero : dQ 0 = a := by
    change a + aIg s hs 0 = a
    rw [map_zero, add_zero]
  change ∀ b ∈ closedBall (0 : aW) (R / 4), ∀ r : ℝ, 0 < r → r ≤ R / 4 →
    (∫ p in closedBall b r, ∑ i : Fin 2, ‖W i p‖ ^ 2) ≤
      ((K * kappa) ^ 2 * C * kappa ^ beta) * r ^ beta
  intro b hb r hr hrR
  have hb' : dQ b ∈ closedBall a rho := by
    have h := jvr a s hs hk.le hD 0 (R / 4) hb
    change dQ b ∈ closedBall (dQ 0) (kappa * (R / 4)) at h
    rw [hzero] at h
    exact closedBall_subset_closedBall
      ((mul_le_mul_of_nonneg_left (by linarith only [hR] : R / 4 ≤ R) hk.le).trans cQ) h
  have hr' : kappa * r ∈ Ioc (0 : ℝ) rho :=
    ⟨mul_pos hk hr, (mul_le_mul_of_nonneg_left (hrR.trans (by linarith : R / 4 ≤ R))
      hk.le).trans cQ⟩
  have hball : closedBall (dQ b) (kappa * r) ⊆ O :=
    (closedBall_subset_closedBall'
      (show kappa * r + dist (dQ b) a ≤ 2 * rho from by
        linarith [hr'.2, mem_closedBall.mp hb'])).trans hO
  have hlocal : closedBall b r ⊆ ball (0 : aW) R := by
    intro p hp
    apply mem_ball.mpr
    have hpb := mem_closedBall.mp hp
    have hb0 := mem_closedBall.mp hb
    linarith [dist_triangle p b (0 : aW)]
  have hnorm (i : Fin 2) (p : aW) : ‖W i p‖ ≤ (K * kappa) * ‖V i (dQ p)‖ := by
    calc
      _ ≤ K * ‖aWo s i • V i (dQ p)‖ :=
        ((fderiv ℝ H (u (dQ p))).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hDH _) (norm_nonneg _))
      _ = K * (‖aWo s i‖ * ‖V i (dQ p)‖) := by rw [norm_smul]
      _ ≤ K * (kappa * ‖V i (dQ p)‖) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right ((unY s hs i).trans hD)
          (norm_nonneg _)) hK
      _ = _ := by ring
  have hbound := ouL
    (oyd a s hs) dQ.measurableEmbedding
    isClosed_closedBall.measurableSet
    (jvr a s hs hk.le hD b r) V W
    (fun i => (hV i).mono_measure (Measure.restrict_mono_set volume hball))
    (fun i => (hW i).mono_measure (Measure.restrict_mono_set volume hlocal))
    (fun i p _ => hnorm i p)
  calc
    _ ≤ (K * kappa) ^ 2 * ∫ p in closedBall (dQ b) (kappa * r),
        ∑ i : Fin 2, ‖V i p‖ ^ 2 := hbound
    _ ≤ (K * kappa) ^ 2 * (C * (kappa * r) ^ beta) :=
      mul_le_mul_of_nonneg_left (zQ _ hb' _ hr') (sq_nonneg _)
    _ = _ := by rw [Real.mul_rpow hk.le hr.le]; ring
end PoincareMT
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
def bSB (H V : Plane → ℝ) (x : Plane) : Plane :=
  H x • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
    V x • EuclideanSpace.basisFun (Fin 2) ℝ 1
variable {g : RiemannianMetric 2 Plane} (D : aO g)
theorem owa {H V : Plane → ℝ} (hHc : Qc H)
    (hHs : Qj (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (ab7 : ∀ x ∈ aaP, D.laplacian H x = 0)
    (hinner : ∀ x : Plane, ‖x‖ = 1 → H x = 0)
    (o9 : ∀ x : Plane, ‖x‖ = 2 → H x = 1)
    (hVs : Qg ℝ ∞ V) {p : Plane} (hp : p ∈ aaP)
    (zF : ∀ᶠ x in 𝓝 p, HasFDerivAt V (bqy D H x) x) :
    (𝓝 (bSB H V p) ≤ map (bSB H V) (𝓝 p)) ∧
      ∀ᶠ y in 𝓝[≠] p, bSB H V y ≠ bSB H V p := by
  obtain ⟨e, a, lambda, ha, hap, he, hei, -, aaY, d7⟩ :=
    k70 g p
  let C := Complex.orthonormalBasisOneI.repr
  let q : OpenPartialHomeomorph ℂ Plane := C.toHomeomorph.toOpenPartialHomeomorph.trans e
  let z : ℂ := C.symm a
  let F : ℂ → ℂ := C.symm ∘ bSB H V ∘ q
  have hz : z ∈ q.source := by
    refine ⟨mem_univ _, ?_⟩
    change C (C.symm a) ∈ e.source
    rwa [C.apply_symm_apply]
  have hqz : q z = p := by
    change e (C (C.symm a)) = p
    rw [C.apply_symm_apply, hap]
  have hqt : Tendsto q (𝓝 z) (𝓝 p) := hqz ▸ (q.continuousAt hz).tendsto
  have bzN : ContinuousAt F z := C.symm.continuousAt.comp
    (((hHc.smul continuous_const).add (hVs.continuous.smul continuous_const)).continuousAt.comp
      (q.continuousAt hz))
  have hi := owb D hHc hHs ab7 hinner o9 hp
  rw [eventually_nhdsWithin_iff] at hi
  have owc : ∀ᶠ y in 𝓝[≠] z,
      Qo ℝ ∞ F y ∧ IsConformalMap (fderiv ℝ F y) := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [q.open_source.mem_nhds hz, hqt.eventually
      (a5t.mem_nhds hp), hqt.eventually zF, hqt.eventually hi]
      with y hy hyA hyV gug hyz
    have hneq : q y ≠ p := by
      intro heq
      exact hyz (q.injOn hy hz (heq.trans hqz.symm))
    have oR : D.gradient H (q y) ≠ 0 := by
      intro hzero
      apply gug hneq
      ext v
      have h := D.aha H (q y) v
      rw [hzero, map_zero, zero_apply] at h
      simpa only [mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace,
        ContinuousLinearMap.comp_apply, zero_apply] using! h.symm
    have heS : Qo ℝ ∞ (e : Plane → Plane) (C y) :=
      (contMDiffOn_iff_contDiffOn.mp he).contDiffAt (e.open_source.mem_nhds hy.2)
    have hqS : Qo ℝ ∞ (q : ℂ → Plane) y := heS.comp y C.contDiff.contDiffAt
    have hHS := (contMDiffOn_iff_contDiffOn.mp hHs).contDiffAt
      (a5t.mem_nhds hyA)
    have eHg : Qo ℝ ∞ (bSB H V) (q y) :=
      (hHS.smul contDiffAt_const).add (hVs.contDiffAt.smul contDiffAt_const)
    refine ⟨C.symm.contDiff.contDiffAt.comp y (eHg.comp y hqS), ?_⟩
    have dmw : HasFDerivAt (bSB H V)
        (fet D H (q y)) (q y) :=
      ((hHS.differentiableAt (by simp)).hasFDerivAt.smul_const _).add
        (hyV.smul_const _)
    have hqD := (heS.differentiableAt (by simp)).hasFDerivAt.comp y C.hasFDerivAt
    have hFD := C.symm.hasFDerivAt.comp y (dmw.comp y hqD)
    change HasFDerivAt F _ y at hFD
    apply (isConformalMap_iff _).mpr
    refine ⟨g.inner (q y) (D.gradient H (q y)) (D.gradient H (q y)) * lambda (C y),
      mul_pos (g.pos _ _ oR) (aaY _ hy.2), ?_⟩
    intro v w
    rw [hFD.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_coe, LinearIsometryEquiv.inner_map_map]
    rw [k71]
    have hm := d7 (C y) hy.2 (C v) (C w)
    simp only [RiemannianMetric.c7, mfderiv_eq_fderiv,
      ContinuousLinearMap.bilinearComp_apply] at hm
    erw [hm, C.inner_map_map]
    ring
  have hopen := uiN bzN owc
  have hmap := Filter.map_mono (m := C) hopen
  have hnhds : map C (𝓝 (F z)) = 𝓝 (bSB H V (q z)) := by
    calc
      map C (𝓝 (F z)) = 𝓝 (C (F z)) := C.toHomeomorph.map_nhds_eq _
      _ = _ := by simp only [F, Function.comp_apply, C.apply_symm_apply]
  rw [hnhds, map_map] at hmap
  have heq : C ∘ F = bSB H V ∘ q := by
    funext y
    exact C.apply_symm_apply _
  rw [heq, ← map_map, q.map_nhds_eq hz, hqz] at hmap
  refine ⟨hmap, ?_⟩
  have hfi := uiO bzN owc
  rw [eventually_nhdsWithin_iff] at hfi
  rw [← hqz, eventually_nhdsWithin_iff]
  filter_upwards [(q.tendsto_symm hz).eventually hfi, q.eventually_right_inverse' hz]
    with y hy hright hneq
  have hsymm : q.symm y ≠ z := by
    intro heq
    exact hneq (hright.symm.trans (congrArg q heq))
  intro hpair
  apply hy hsymm
  change C.symm (bSB H V (q (q.symm y))) =
    C.symm (bSB H V (q z))
  rw [hright, hpair]
theorem uiP {H V : Plane → ℝ} (hHc : Qc H)
    (hHs : Qj (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (ab7 : ∀ x ∈ aaP, D.laplacian H x = 0)
    (hinner : ∀ x : Plane, ‖x‖ = 1 → H x = 0)
    (o9 : ∀ x : Plane, ‖x‖ = 2 → H x = 1)
    (hVs : Qg ℝ ∞ V) {p : Plane} (hp : p ∈ aaP)
    (zF : ∀ᶠ x in 𝓝 p, HasFDerivAt V (bqy D H x) x) :
    𝓝 (bSB H V p) ≤ map (bSB H V) (𝓝 p) :=
  (owa D hHc hHs ab7 hinner o9 hVs hp zF).1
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
  [Qf (Qa ℝ (Fin n)) M]
  {e : M → Qa ℝ (Fin m)} {c0 c1 : ℝ → M}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
namespace amP
theorem uno
    (A : amP (n := n) e c0 c1)
    (Q : M → E →L[ℝ] E →L[ℝ] ℝ) (hQ : Qc Q) (hei : IsEmbedding e)
    {B : ℝ} (hb : ∀ q, ‖Q q‖ ≤ B) (hpos : ∀ q v, 0 ≤ Q q v v)
    {C : ℝ} (hC : 0 ≤ C)
    (atg : ∀ (q : M) (v : E), v ∈ range (mfderiv (𝓡 n) (𝓡 m) e q) →
      ‖v‖ ^ 2 ≤ C * Q q v v)
    (a : aW) (r : ℝ) (hball : Metric.ball a r ⊆ S) (i : Fin 2) :
    (∫ p in Metric.ball a r, ‖A.column i p‖ ^ 2) ≤ 2 * C * A.b5w Q a r := by
  have hl := (Lp.memLp (A.column i)).mono_measure (Measure.restrict_mono hball le_rfl)
  have hi := (memLp_two_iff_integrable_sq_norm hl.aestronglyMeasurable).mp hl
  have hEi := (A.boa Q hQ hei hb).mono_set hball
  unfold b5w
  rw [← integral_const_mul]
  apply integral_mono_ae hi (hEi.const_mul _)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hball (A.tangent i)] with p hp
  have hc := atg (A.map p) (A.column i p) hp
  have h0 := mul_nonneg hC (hpos (A.map p) (A.column 0 p))
  have h1 := mul_nonneg hC (hpos (A.map p) (A.column 1 p))
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] at hc ⊢ <;> nlinarith
end amP
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
namespace PoincareMT
def dmV (N : ajz) (S : Set ℝ)
    (height : ℝ → ℝ) (R : ℝ) : ℝ :=
  ∫ s in S ∩ {s | R ≤ height s}, aot N.metric 1 s
theorem uMB
    (N : ajz) {S : Set ℝ} (hS : Qy S)
    (hsub : S ⊆ Icc (0 : ℝ) acA) {height : ℝ → ℝ} (hh : Measurable height)
    {c R : ℝ} (hc : 0 < c) (hR : 0 < R)
    (aeW : ENNReal.ofReal (c ^ 2) *
        (∫⁻ s in S, ENNReal.ofReal (aot N.metric 1 s) *
          ENNReal.ofReal (height s)) ≤ ENNReal.ofReal (aAU N.metric)) :
    dmV N S height R ≤ aAU N.metric / (c ^ 2 * R) := by
  let A := S ∩ {s | R ≤ height s}
  let speed := aot N.metric 1
  have hA : Qy A := hS.inter (measurableSet_le measurable_const hh)
  have oM := (bWE N (by norm_num : (1 : ℝ) ≠ 0)).continuous
  have ld5 : IntegrableOn speed A :=
    oM.integrableOn_Icc.mono_set (inter_subset_left.trans hsub)
  have hnonneg : 0 ≤ᵐ[volume.restrict A] speed :=
    Eventually.of_forall (fun _ => Real.sqrt_nonneg _)
  have j8 : ENNReal.ofReal R * (∫⁻ s in A, ENNReal.ofReal (speed s)) ≤
      ∫⁻ s in S, ENNReal.ofReal (speed s) * ENNReal.ofReal (height s) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply (setLIntegral_mono' hA (fun s hs => ?_)).trans (lintegral_mono_set inter_subset_left)
    rw [mul_comm]
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hs.2)
  have aqO := (mul_le_mul' (le_refl (ENNReal.ofReal (c ^ 2))) j8).trans aeW
  rw [← ofReal_integral_eq_lintegral_ofReal ld5 hnonneg] at aqO
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top aqO
  have ld6 : 0 ≤ aAU N.metric := by
    rw [ld7]
    exact ENNReal.toReal_nonneg
  have uj : 0 ≤ ∫ s in A, speed s := integral_nonneg (fun _ => Real.sqrt_nonneg _)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg c),
    ENNReal.toReal_ofReal hR.le, ENNReal.toReal_ofReal uj,
    ENNReal.toReal_ofReal ld6] at hreal
  apply (le_div_iff₀ (mul_pos (sq_pos_of_pos hc) hR)).mpr
  change (∫ s in A, speed s) * (c ^ 2 * R) ≤ aAU N.metric
  nlinarith only [hreal]
theorem uGu
    (N : ajz) {S : Set ℝ} (hS : Qy S)
    (hsub : S ⊆ Icc (0 : ℝ) acA) {height : ℝ → ℝ} (hh : Measurable height)
    {c R r : ℝ} (hc : 0 < c) (hR : 0 < R)
    (fO : r < aki N.metric 1 0 acA)
    (aeW : ENNReal.ofReal (c ^ 2) *
        (∫⁻ s in S, ENNReal.ofReal (aot N.metric 1 s) *
          ENNReal.ofReal (height s)) ≤ ENNReal.ofReal (aAU N.metric))
    (cQ : aAU N.metric < c ^ 2 * R * (r / 10)) :
    dmV N S height R <
      aki N.metric 1 0 acA / 10 := by
  have hbound := uMB N hS hsub hh hc hR aeW
  have jg : 0 < c ^ 2 * R := mul_pos (sq_pos_of_pos hc) hR
  have hdiv : aAU N.metric / (c ^ 2 * R) < r / 10 := by
    apply (div_lt_iff₀ jg).mpr
    nlinarith only [cQ]
  exact (hbound.trans_lt hdiv).trans (by linarith)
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
theorem uMX
    (g : RiemannianMetric 2 d6)
    {gamma : ℝ → d6} {I : Set ℝ}
    (ow : g.og gamma I) {t : ℝ} (ht : t ∈ I) :
    Qq (deriv gamma)
      (-ajp g.jd (gamma t)
        (deriv gamma t) (deriv gamma t)) t := by
  have h := (ow.aQV ht (gamma t) (by simp)).2
  rw [leS] at h
  simpa only [extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, id_eq] using h
theorem uMY
    {g : RiemannianMetric 2 d6} (D : aO g)
    {gamma eta : ℝ → d6} {phi : ℝ → ℝ} {I : Set ℝ} {t c : ℝ}
    (ow : g.og gamma I) (ht : phi t ∈ I)
    (jw : Qr ℝ phi t)
    (jh : eta =ᶠ[𝓝 t] gamma ∘ phi)
    {W : d6 → d6}
    (hW : Qr ℝ W (eta t))
    (aaL : ∀ᶠ s in 𝓝 t, W (eta s) = c • deriv gamma (phi s)) :
    D.connection W (eta t) (deriv eta t) = 0 := by
  have kN : Qr ℝ gamma (phi t) :=
    contMDiffAt_iff_contDiffAt.mp (ow.contMDiffAt ht) |>.differentiableAt (by simp)
  have bHO : Qq eta (deriv phi t • deriv gamma (phi t)) t :=
    (kN.hasDerivAt.scomp t jw.hasDerivAt).congr_of_eventuallyEq jh
  have hleft := hW.hasFDerivAt.comp_hasDerivAt t bHO
  have hright := ((uMX g ow ht).scomp t
    jw.hasDerivAt).const_smul c
  have fL9 : W ∘ eta =ᶠ[𝓝 t] (fun s => c • deriv gamma (phi s)) := aaL
  have hderiv : fderiv ℝ W (eta t) (deriv eta t) =
      c • (deriv phi t • (-ajp g.jd
        (gamma (phi t)) (deriv gamma (phi t)) (deriv gamma (phi t)))) := by
    rw [bHO.deriv]
    exact hleft.deriv.symm.trans (fL9.deriv_eq.trans hright.deriv)
  rw [D.buP hW, hderiv]
  change _ + D.connection (fun _ => W (eta t)) (eta t) (deriv eta t) = 0
  rw [D.bbL, aaL.self_of_nhds, bHO.deriv,
    jh.self_of_nhds]
  change _ + ajp g.jd (gamma (phi t))
    (deriv phi t • deriv gamma (phi t)) (c • deriv gamma (phi t)) = 0
  change _ + abq.aaZ g.jd
    (gamma (phi t)) (deriv phi t • deriv gamma (phi t))
      (c • deriv gamma (phi t)) = 0
  simp only [map_smul, smul_apply, smul_neg]
  exact neg_add_cancel _
theorem uMZ
    {g : RiemannianMetric 2 d6} (D : aO g)
    {gamma eta : ℝ → d6} {phi : ℝ → ℝ} {I : Set ℝ} {t : ℝ}
    (hg : Qg ℝ ∞ gamma) (ow : g.og gamma I) (ht : phi t ∈ I)
    (jw : Qo ℝ 2 phi t) (hpd : deriv phi t ≠ 0)
    (jh : eta =ᶠ[𝓝 t] gamma ∘ phi)
    (hunit : ∀ᶠ s in 𝓝 (phi t), g.inner (gamma s) (deriv gamma s) (deriv gamma s) = 1)
    {V : d6 → d6}
    (hV : ∀ᶠ s in 𝓝 t, V (eta s) = deriv eta s)
    (hT : Qr ℝ (fun x =>
      (Real.sqrt (g.inner x (V x) (V x)))⁻¹ • V x) (eta t)) :
    D.connection (fun x => (Real.sqrt (g.inner x (V x) (V x)))⁻¹ • V x)
      (eta t) (deriv eta t) = 0 := by
  have hpc : ContinuousAt (deriv phi) t := by
    simpa only [fderiv_eq_smul_deriv, one_smul] using
      ((jw.fderiv_right (m := 1) (by norm_num)).clm_apply
        (contDiffAt_const (c := (1 : ℝ)))).continuousAt
  have lgp : ∀ᶠ s in 𝓝 t, Qr ℝ phi s :=
    (jw.eventually (by norm_num)).mono fun _ hs => hs.differentiableAt (by norm_num)
  have abx : ∀ᶠ s in 𝓝 t, V (eta s) = deriv phi s • deriv gamma (phi s) := by
    filter_upwards [hV, jh.deriv, lgp] with s hs heq hds
    rw [hs, heq]
    exact ((hg.differentiable (by simp) _).hasDerivAt.scomp s hds.hasDerivAt).deriv
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ᶠ s in 𝓝 t,
      |deriv phi s|⁻¹ * deriv phi s = c := by
    rcases lt_or_gt_of_ne hpd with hn | hp
    · refine ⟨-1, ?_⟩
      filter_upwards [hpc.eventually (Iio_mem_nhds hn)] with s hs
      rw [abs_of_neg hs, inv_neg, neg_mul, inv_mul_cancel₀ (ne_of_lt hs)]
    · refine ⟨1, ?_⟩
      filter_upwards [hpc.eventually (Ioi_mem_nhds hp)] with s hs
      rw [abs_of_pos hs, inv_mul_cancel₀ (ne_of_gt hs)]
  apply uMY D ow ht
    (jw.differentiableAt (by norm_num)) jh hT (c := c)
  filter_upwards [abx, jh, hc, jw.continuousAt.eventually hunit] with s hs heq hcs hus
  have hn : g.inner (eta s) (V (eta s)) (V (eta s)) = (deriv phi s) ^ 2 := by
    rw [hs, heq]
    simp only [Function.comp_apply, map_smul, smul_eq_mul]
    rw [g.symm _ (deriv phi s • deriv gamma (phi s)) (deriv gamma (phi s)),
      map_smul, smul_eq_mul, hus]
    ring
  rw [hn, Real.sqrt_sq_eq_abs, hs, smul_smul, hcs]
theorem oHs
    {g : RiemannianMetric 2 d6} (D : aO g)
    (e1 e2 : d6 → d6)
    {gamma eta : ℝ → d6} {phi : ℝ → ℝ} {I : Set ℝ} {t : ℝ}
    (hg : Qg ℝ ∞ gamma) (ow : g.og gamma I) (ht : phi t ∈ I)
    (jw : Qo ℝ 2 phi t) (hpd : deriv phi t ≠ 0)
    (jh : eta =ᶠ[𝓝 t] gamma ∘ phi)
    (hunit : ∀ᶠ s in 𝓝 (phi t), g.inner (gamma s) (deriv gamma s) (deriv gamma s) = 1)
    {V : d6 → d6}
    (hV : ∀ᶠ s in 𝓝 t, V (eta s) = deriv eta s)
    (hT : Qr ℝ (fun x =>
      (Real.sqrt (g.inner x (V x) (V x)))⁻¹ • V x) (eta t)) :
    D.aLc e1 e2
      (fun x => (Real.sqrt (g.inner x (V x) (V x)))⁻¹ • V x) V (eta t) = 0 := by
  unfold aO.aLc
  rw [hV.self_of_nhds,
    uMZ D hg ow ht jw hpd jh hunit hV hT]
  simp
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal Manifold ContDiff Bundle Matrix
namespace PoincareMT
theorem uM8
    (G : RiemannianMetric 2 d6)
    {e : d6 → d6} {S : Set d6}
    (hS : Qy S) (he : ∀ x ∈ S, Qr ℝ e x)
    (hinj : InjOn e S) :
    G.e6 (e '' S) =
      ∫⁻ x in S, ENNReal.ofReal (G.zR e x) := by
  have himage : Qy (e '' S) := hS.image_of_continuousOn_injOn
    (fun x hx => (he x hx).continuousAt.continuousWithinAt) hinj
  have hid := G.cYg
    (OpenPartialHomeomorph.refl d6) contMDiffOn_id contMDiffOn_id
    himage (subset_univ _)
  have apo := G.obL hS
    (fun _ _ => mdifferentiableAt_id) he hinj (fun _ => 1)
  have hid' : G.e6 (e '' S) =
      ∫⁻ x in e '' S, ENNReal.ofReal (G.zR id x) := by
    simpa using hid
  exact hid'.trans (by simpa using apo)
theorem uM9
    (G : RiemannianMetric 2 d6)
    {e : d6 → d6} {S : Set d6}
    (hS : Qy S) (he : ∀ x ∈ S, Qr ℝ e x)
    (hinj : InjOn e S) {c : ℝ} (speed : ℝ → ℝ)
    (hbound : ∀ x ∈ S, ∀ v : d6,
      c ^ 2 * (speed (x 0) ^ 2 * (v 0) ^ 2 + (v 1) ^ 2) ≤
        G.inner (e x) (mfderiv (𝓡 2) (𝓡 2) e x v) (mfderiv (𝓡 2) (𝓡 2) e x v))
    (himage : e '' S ⊆ ap4) :
    (∫⁻ x in S, ENNReal.ofReal (c ^ 2 * speed (x 0))) ≤
      ENNReal.ofReal (aAU G) := by
  have z9 := uM8 G hS he hinj
  have aeW := oGf G himage
  calc
    _ ≤ ∫⁻ x in S, ENNReal.ofReal (G.zR e x) := by
      apply setLIntegral_mono' hS
      intro x hx
      exact ENNReal.ofReal_le_ofReal (oHn G e x (hbound x hx))
    _ = G.e6 (e '' S) := z9.symm
    _ ≤ ENNReal.ofReal (aAU G) := by
      rw [← ENNReal.ofReal_toReal aeW.1.ne]
      exact ENNReal.ofReal_le_ofReal aeW.2
theorem oE6
    (G : RiemannianMetric 2 d6)
    {e : d6 → d6}
    (he : Differentiable ℝ e)
    {S : Set ℝ} (hS : Qy S) {height speed : ℝ → ℝ}
    (hh : Measurable height) (hs : Measurable speed) {c : ℝ}
    (hinj : InjOn e
      {z : d6 | z 0 ∈ S ∧ z 1 ∈ Icc 0 (height (z 0))})
    (hbound : ∀ x : d6, x 0 ∈ S → x 1 ∈ Icc 0 (height (x 0)) →
      ∀ v : d6,
        c ^ 2 * (speed (x 0) ^ 2 * (v 0) ^ 2 + (v 1) ^ 2) ≤
          G.inner (e x) (mfderiv (𝓡 2) (𝓡 2) e x v) (mfderiv (𝓡 2) (𝓡 2) e x v))
    (himage : e '' {z : d6 | z 0 ∈ S ∧ z 1 ∈ Icc 0 (height (z 0))} ⊆
      ap4) :
    ENNReal.ofReal (c ^ 2) *
        (∫⁻ s in S, ENNReal.ofReal (speed s) * ENNReal.ofReal (height s)) ≤
      ENNReal.ofReal (aAU G) := by
  have hp0 : Measurable (fun z : d6 => z 0) := by fun_prop
  have hp1 : Measurable (fun z : d6 => z 1) := by fun_prop
  have hD : Qy
      {z : d6 | z 0 ∈ S ∧ z 1 ∈ Icc 0 (height (z 0))} :=
    (hS.preimage hp0).inter ((measurableSet_le measurable_const hp1).inter
      (measurableSet_le hp1 (hh.comp hp0)))
  have aeW := uM9 G hD (fun x _ => he x) hinj speed
    (fun x hx => hbound x hx.1 hx.2) himage
  simp_rw [ENNReal.ofReal_mul (sq_nonneg c)] at aeW
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    uNa hS hh hs] at aeW
  exact aeW
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff
open Poincare.Topology.Plane.Curves
namespace PoincareMT
theorem oFn
    {alpha beta : ℝ → d6}
    (ha : Qg ℝ ∞ alpha) (hb : Qg ℝ ∞ beta)
    {A0 A B B1 c : ℝ} (haA : A0 < A) (hBb : B < B1) (hc : 0 < c)
    (hai : InjOn alpha (Icc A0 A)) (hbi : InjOn beta (Icc B B1))
    (j6 : alpha A = beta B) (hreg : deriv alpha A ≠ 0)
    (aks : deriv beta B = c • deriv alpha A)
    (nZ : ∀ s ∈ Icc A0 A, ∀ t ∈ Icc B B1,
      alpha s = beta t → s = A ∧ t = B)
    (ffc : ∀ t ∈ Ioo A0 A, deriv alpha t ≠ 0)
    (ffd : ∀ t ∈ Ioo B B1, deriv beta t ≠ 0)
    {K U V : Set d6} (hK : Qd K) (hpK : alpha A ∉ K)
    (cAb : ∀ t ∈ Ioo B B1, beta t ∉ K)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (cW : frontier U = alpha '' Icc A0 A ∪ beta '' Icc B B1 ∪ K)
    (hfV : frontier V = frontier U)
    (gvK : ∀ t ∈ Ioo A0 A, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      alpha t + r • ajJ (deriv alpha t) ∈ U) :
    ∀ t ∈ Ioo B B1, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      beta t + r • ajJ (deriv beta t) ∈ U := by
  have abZ : Qd (alpha '' Icc A0 A ∪ K) :=
    (isCompact_Icc.image ha.continuous).union hK
  have kO (t : ℝ) (ht : t ∈ Ioo B B1) : beta t ∉ alpha '' Icc A0 A ∪ K := by
    rintro (⟨s, hs, heq⟩ | hp)
    · exact ht.1.ne' (nZ s hs t (Ioo_subset_Icc_self ht) heq).2
    · exact cAb t ht hp
  have a6D : frontier U = beta '' Icc B B1 ∪ (alpha '' Icc A0 A ∪ K) := by
    rw [cW]
    ac_rfl
  obtain ⟨sigma, oO, oFq⟩ := h9R
    hb hBb hbi ffd abZ kO hU hV hUV a6D hfV
  rcases oO with rfl | rfl
  · simpa only [one_smul] using oFq
  · exfalso
    let w := ajJ (deriv alpha A)
    have hw : w ≠ 0 := by
      intro hz
      exact hreg (ajJ.injective (by simpa only [map_zero] using hz))
    have cAe : 0 < inner ℝ (ajJ (deriv beta B)) w := by
      rw [aks, map_smul, real_inner_smul_left]
      exact mul_pos hc (real_inner_self_pos.mpr hw)
    have hcont : Qc (fun t => inner ℝ (ajJ (deriv beta t)) w) :=
      (ajJ.continuous.comp (contDiff_infty_iff_deriv.mp hb).2.continuous).inner
        continuous_const
    have iJ : ∀ᶠ t in 𝓝 B, 0 < inner ℝ (ajJ (deriv beta t)) w :=
      hcont.continuousAt.eventually (isOpen_Ioi.mem_nhds cAe)
    obtain ⟨radius, aao, hball⟩ := Metric.mem_nhds_iff.mp iJ
    obtain ⟨epsilon, hepsilon, uHu, _, d69, L, R, G, H, f, g, hf, hg,
        P, Q, delta, hdelta, _, _, _, _, _, bFB, _, _, _, dAO, _, _⟩ :=
      oFr ha hb haA hBb hc aao hai hbi
        j6 hreg aks nZ ffc hK hpK hU hV hUV cW hfV gvK
    have hp : B + epsilon ∈ Ioo B B1 := ⟨lt_add_of_pos_right _ hepsilon, d69⟩
    have hpos : 0 < inner ℝ (ajJ (deriv beta (B + epsilon))) w := by
      apply hball
      simpa only [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hepsilon]
        using uHu
    obtain ⟨cutoff, aix, j8⟩ :=
      Q.right.eNE (lt_min hdelta Q.radius_pos)
    have aar : ∀ᶠ r in 𝓝[>] (0 : ℝ), beta (B + epsilon) + r • w ∈ closure U := by
      filter_upwards [Ioo_mem_nhdsGT aix] with r hr
      have hq := j8 r hr
      have hz : Q.right.parameter r ∈ Ioo (-Q.radius) Q.radius :=
        ⟨by linarith [hq.2.1, Q.radius_pos], hq.2.2.trans_le (min_le_right _ _)⟩
      have hi := (dAO 1 (by simp) (Q.right.parameter r)
        ⟨hq.2.1.le, (hq.2.2.trans_le (min_le_left _ _)).le⟩).2.1
      rw [Q.gvu R.symm H.open_target hg hz,
        Q.right.parameter.left_inv hq.1,
        ← bFB.2.2.2.1 _ (bFB.1 (right_mem_Icc.mpr hp.1.le)), R.symm_apply_apply] at hi
      simpa only [Prod.eta, R.symm_apply_apply] using hi
    have hsign := uHv hb hbi hp ffd
      abZ (kO _ hp) hU hV hUV a6D hfV (Or.inr rfl) (oFq _ hp)
      (w := w) (by simpa only [neg_one_smul, inner_neg_left] using neg_ne_zero.mpr hpos.ne')
      aar
    simp only [neg_one_smul, inner_neg_left] at hsign
    linarith
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff Manifold
namespace PoincareMT
theorem uIx
    (G : RiemannianMetric 2 d6)
    (L : d6 ≃L[ℝ] d6)
    {e : d6 → d6} {p : d6} {R : ℝ}
    (hL : ∀ v w, G.inner p (L v) (L w) = inner ℝ v w)
    (he0 : e 0 = p) (hed : HasFDerivAt e L.toContinuousLinearMap 0)
    (ads : ∀ v ∈ ball 0 R, G.og (fun t : ℝ => e (t • v))
      {t : ℝ | t • v ∈ ball 0 R})
    {q : ℝ → d6} (hq : Qg ℝ ∞ q) {T : ℝ}
    (hT : 0 < T) (hTR : T < R) (hq0 : q 0 = p)
    (ow : G.og q (Icc 0 T))
    (hunit : G.inner (q 0) (deriv q 0) (deriv q 0) = 1) :
    ∃ v : d6, ‖v‖ = T ∧ v ∈ ball 0 R ∧
      ∀ t ∈ Icc (0 : ℝ) 1, e (t • v) = q (T * t) := by
  let v : d6 := L.symm (T • deriv q 0)
  have hLv : L v = T • deriv q 0 := L.apply_symm_apply _
  have hnorm : ‖v‖ = T := by
    have h := hL v v
    rw [← hq0, hLv] at h
    simp only [map_smul, smul_apply, smul_eq_mul, hunit,
      real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg v]
  have hv : v ∈ ball 0 R := by simpa only [mem_ball, dist_zero_right, hnorm] using hTR
  have hrad : G.og (fun t : ℝ => e (t • v)) (Icc 0 1) := by
    intro t ht
    apply ads v hv t
    rw [mem_ofPred_eq, mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg v)).trans_lt
      (by simpa only [one_mul, hnorm] using hTR)
  have abK : G.og (fun t : ℝ => q (T * t)) (Icc 0 1) := by
    intro t ht
    apply ow.comp_mul T t
    exact ⟨mul_nonneg hT.le ht.1,
      (mul_le_mul_of_nonneg_left ht.2 hT.le).trans_eq (mul_one T)⟩
  have hdr : Qq (fun t : ℝ => e (t • v)) (L v) 0 := by
    have hs : Qq (fun t : ℝ => t • v) v 0 := by
      simpa only [one_smul, id_eq] using! (hasDerivAt_id (0 : ℝ)).smul_const v
    exact (show HasFDerivAt e L.toContinuousLinearMap ((0 : ℝ) • v) from
      by simpa only [zero_smul] using hed).comp_hasDerivAt 0 hs
  have hdq : Qq (fun t : ℝ => q (T * t)) (T • deriv q 0) 0 := by
    have hs : Qq (fun t : ℝ => T * t) T 0 := by
      simpa only [mul_one, id_eq] using! (hasDerivAt_id (0 : ℝ)).const_mul T
    simpa only [mul_zero, Function.comp_apply] using!
      ((hq.differentiable (by simp) (T * 0)).hasDerivAt.scomp 0 hs)
  have abx : deriv (fun t : ℝ => e (t • v)) 0 =
      deriv (fun t : ℝ => q (T * t)) 0 := hdr.deriv.trans (hLv.trans hdq.deriv.symm)
  have heq := hrad.dNj abK
    (show (0 : ℝ) ∈ Icc 0 1 from by norm_num) p (by simp)
    (by simpa only [zero_smul, mul_zero] using he0.trans hq0.symm)
    (by simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq] using abx)
  exact ⟨v, hnorm, hv, fun t ht => hrad.eok abK
    (convex_Icc (0 : ℝ) 1).isPreconnected (by norm_num) heq ht⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff Bundle
namespace PoincareMT
open RiemannianMetric
theorem oEz
    (G : RiemannianMetric 2 d6)
    {normal : ℝ → d6} {u : ℝ × ℝ → d6}
    (j6 : ∀ z : ℝ × ℝ, ∃ epsilon : ℝ, 0 < epsilon ∧
      ∃ gamma : ℝ → d6,
        G.og gamma (Ioo (-epsilon) (1 + epsilon)) ∧
        gamma 0 = r9 1 z.1 ∧
        Qq gamma (z.2 • normal z.1) 0 ∧ gamma 1 = u z)
    {a lo hi : ℝ} (hzero : (0 : ℝ) ∈ Ioo lo hi)
    {gamma : ℝ → d6} (kN : G.og gamma (Ioo lo hi))
    (oC : gamma 0 = r9 1 a)
    (hderiv : Qq gamma (normal a) 0) {t : ℝ} (ht : t ∈ Ioo lo hi) :
    u (a, t) = gamma t := by
  obtain ⟨epsilon, hepsilon, eta, jh, aqQ, fLl, a0o⟩ := j6 (a, t)
  have jg : G.og (fun s => gamma (t * s)) (Icc (0 : ℝ) 1) := by
    intro s hs
    apply kN.comp_mul t s
    have hm : (1 - s) • (0 : ℝ) + s • t ∈ Ioo lo hi :=
      (convex_Ioo lo hi) hzero ht (sub_nonneg.mpr hs.2) hs.1 (by ring)
    change (1 - s) * 0 + s * t ∈ Ioo lo hi at hm
    simp only [mul_zero, zero_add] at hm
    change t * s ∈ Ioo lo hi
    simpa only [mul_comm] using hm
  have fKF : G.og eta (Icc (0 : ℝ) 1) := by
    intro s hs
    exact jh s ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hd : Qq (fun s => gamma (t * s)) (t • normal a) 0 := by
    have hd' : Qq gamma (normal a) (t * 0) := by
      simpa only [mul_zero] using hderiv
    simpa only [Function.comp_def, id_eq, mul_one] using!
      hd'.scomp 0 ((hasDerivAt_id (0 : ℝ)).const_mul t)
  have abx : deriv (fun s => extChartAt (𝓡 2)
      (r9 1 a) (gamma (t * s))) 0 =
      deriv (fun s => extChartAt (𝓡 2) (r9 1 a) (eta s)) 0 := by
    simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq] using
      hd.deriv.trans fLl.deriv.symm
  have heq := jg.b4f fKF (convex_Icc _ _).isPreconnected
    (t₀ := 0) (by simp) (r9 1 a)
    (by simp) (by simpa only [mul_zero, oC] using aqQ.symm) abx
  simpa only [mul_one, a0o] using (heq 1 (by simp)).self_of_nhds.symm
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option warningAsError true
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal
namespace PoincareMT.M64.aES
open Poincare.Analysis.Sobolev
open Euclidean aPG
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Half" => acT 2
variable {n : ℕ}
local notation "Target" => EuclideanSpace ℝ (Fin (n + 1))
local instance : Qk (Target →L[ℝ] Target →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : Qw ℝ (Target →L[ℝ] Target →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance : Qk (Target →L[ℝ] Target →L[ℝ] Target →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : Qw ℝ (Target →L[ℝ] Target →L[ℝ] Target →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance : Qk
    (Target →L[ℝ] Target →L[ℝ] Target →L[ℝ] Target →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : Qw ℝ
    (Target →L[ℝ] Target →L[ℝ] Target →L[ℝ] Target →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem oCl
    (k : ℕ) {W V : Set Plane} (hW : IsOpen W) (hWc : Qd (closure W))
    (hV : IsOpen V) (hVc : Qd (closure V)) (hVW : closure V ⊆ W)
    {u : Plane → Target} {f : Fin (n + 1) → Plane → ℝ} {v : Plane → ℝ}
    (huc : Qc u) (hus : Qp ℝ 1 u (W ∩ Half))
    (hu : ∀ j, ac4 (k + 2) 2 (fun z => u z j) (W ∩ Half))
    (hf : ∀ j, ac4 (k + 1) 2 (f j) (W ∩ Half))
    (hvc : Qc v) (hn : ∀ z ∈ W, z 0 = 0 → v z = 0)
    (hv : ∀ z ∈ W ∩ Half, v z = bSI 0 u z 0)
    (ht : ∀ j : Fin (n + 1), j ≠ 0 → ∀ z ∈ W, z 0 = 0 → u z j = 0)
    (heq : ∀ j, ∀ phi : Plane → ℝ, Qg ℝ ∞ phi → HasCompactSupport phi →
      tsupport phi ⊆ W ∩ Half →
      (∫ z in W ∩ Half, ∑ i, afg 2 i (fun p => u p j) (W ∩ Half) z *
        fderiv ℝ phi z (EuclideanSpace.single i 1)) =
          ∫ z in W ∩ Half, f j z * phi z) :
    ∀ j, ac4 (k + 3) 2 (fun z => u z j) (V ∩ Half) := by
  intro j
  by_cases hj : j = 0
  · subst j
    apply uyL k hW hWc hV hVc hVW (hu 0)
      ((contDiffOn_piLp 2).mp hus 0) (hf 0) hvc hn
    · intro z hz
      exact (hv z hz).trans (h8A
        ((hus.contDiffAt ((hW.inter ayw).mem_nhds hz)).differentiableAt
          (by simp)) 0 0).symm
    · exact heq 0
  · apply oCm (k + 1) fKN
      hW hWc hV hVc hVW
      (show Continuous (fun z => u z j) from
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp huc) (ht j hj)
      (hu j).aDZ (hf j)
    intro phi jw hc hsupp
    simpa [fKN, Matrix.one_apply] using heq j phi jw hc hsupp
theorem uyM
    {W0 W1 W2 W3 O : Set Plane} {T : Set Target}
    (hW0 : IsOpen W0) (jws : Qd (closure W0))
    (hW1 : IsOpen W1) (lbb : Qd (closure W1)) (h10 : closure W1 ⊆ W0)
    (hW2 : IsOpen W2) (jwt : Qd (closure W2)) (h21 : closure W2 ⊆ W1)
    (hW3 : IsOpen W3) (lbc : Qd (closure W3)) (h32 : closure W3 ⊆ W2)
    (hO : IsOpen O) (hOc : Qd (closure O)) (hconv : Convex ℝ O)
    (hOH : O ⊆ Half) (hO3 : closure O ⊆ W3) (hT : IsOpen T)
    {u : Plane → Target} {v : Plane → ℝ}
    {B : Fin (n + 1) → Target → Target →L[ℝ] Target →L[ℝ] ℝ}
    (huc : Qc u) (hs : Qp ℝ ∞ u (W0 ∩ Half))
    (hu : ∀ j, ac4 2 2 (fun z => u z j) (W0 ∩ Half))
    (hB : ∀ j, Qp ℝ 2 (B j) T) (huT : MapsTo u (W0 ∩ Half) T)
    {C0 C1 C2 A : ℝ}
    (hBb : ∀ j z, z ∈ W0 ∩ Half → ‖B j (u z)‖ ≤ C0)
    (d6I : ∀ j z, z ∈ W0 ∩ Half → ‖fderiv ℝ (B j) (u z)‖ ≤ C1)
    (h8C : ∀ j z, z ∈ W0 ∩ Half → ‖fderiv ℝ (fderiv ℝ (B j)) (u z)‖ ≤ C2)
    (hVb : ∀ i z, z ∈ W0 ∩ Half → ‖bSI i u z‖ ≤ A)
    (hvc : Qc v) (hn : ∀ z ∈ W0, z 0 = 0 → v z = 0)
    (hv : ∀ z ∈ W0 ∩ Half, v z = bSI 0 u z 0)
    (ht : ∀ j : Fin (n + 1), j ≠ 0 → ∀ z ∈ W0, z 0 = 0 → u z j = 0)
    (heq : ∀ j z, z ∈ W0 ∩ Half →
      -(∑ i : Fin 2, (fderiv ℝ (fderiv ℝ u) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) j) =
      cz6 (B j) u (fun i => bSI i u) z) :
    Qp ℝ 2 u (closure O) := by
  have hS0 := hW0.inter ayw
  have hS1 := hW1.inter ayw
  have hS2 := hW2.inter ayw
  have jwv : W1 ⊆ W0 := subset_closure.trans h10
  have jww : W2 ⊆ W1 := subset_closure.trans h21
  have uyN : W3 ⊆ W2 := subset_closure.trans h32
  have h20 : W2 ⊆ W0 := jww.trans jwv
  have uyO : W1 ∩ Half ⊆ W0 ∩ Half := inter_subset_inter_left _ jwv
  have eNk : W2 ∩ Half ⊆ W0 ∩ Half := inter_subset_inter_left _ h20
  have uyP : W2 ∩ Half ⊆ W1 ∩ Half := inter_subset_inter_left _ jww
  let F := fun j => cz6 (B j) u (fun i => bSI i u)
  have hfinite : volume (W0 ∩ Half) < ⊤ :=
    lt_of_le_of_lt (measure_mono (inter_subset_left.trans subset_closure)) jws.measure_lt_top
  have hF1 (j : Fin (n + 1)) : ac4 1 2 (F j) (W0 ∩ Half) :=
    uyQ hS0 hfinite hT ((hB j).of_le (by norm_num))
      hs hu huT (hBb j) (d6I j) hVb
  have uyR := fun j => oCn hS0 hs j (hu j) (heq j)
  have hu3 : ∀ j, ac4 3 2 (fun z => u z j) (W1 ∩ Half) :=
    oCl 0 hW0 jws hW1 lbb h10 huc
      (hs.of_le (by simp)) hu hF1 hvc hn hv ht uyR
  have hF2 (j : Fin (n + 1)) : ac4 2 2 (F j) (W2 ∩ Half) :=
    uyS hW1 hW2 jwt h21 hT (hB j)
      (hs.mono uyO) hu3 (fun _ hz => huT (eNk hz))
      (fun z hz => hBb j z (eNk hz)) (fun z hz => d6I j z (eNk hz))
      (fun z hz => h8C j z (eNk hz)) (fun i z hz => hVb i z (eNk hz))
  have oCo (j : Fin (n + 1)) : ac4 3 2 (fun z => u z j) (W2 ∩ Half) :=
    (hu3 j).mono_set (by norm_num) hS2 uyP
  have uyT := fun j => oCn hS2 (hs.mono eNk)
    j (oCo j).le_succ (fun z hz => heq j z (eNk hz))
  have hu4 : ∀ j, ac4 4 2 (fun z => u z j) (W3 ∩ Half) :=
    oCl 1 hW2 jwt hW3 lbc h32 huc
      ((hs.mono eNk).of_le (by simp)) oCo hF2 hvc
      (fun z hz => hn z (h20 hz)) (fun z hz => hv z (eNk hz))
      (fun j hj z hz => ht j hj z (h20 hz)) uyT
  apply uyU hW3 hO hOc hconv hOH hO3 hu4
  · apply hs.mono
    intro z hz
    exact ⟨h20 (uyN (hO3 (subset_closure hz))), hOH hz⟩
  · exact huc.continuousOn
end PoincareMT.M64.aES
end
end
section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Matrix.Norms.Elementwise
namespace Matrix
theorem tZg
    (H : ℂ → Matrix (Fin 2) (Fin 2) ℝ) (hH : LocallyIntegrable H volume)
    {C : ℝ} (hbound : ∀ᵐ z ∂volume, (H z).PosSemidef ∧ ‖H z‖ ≤ C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℂ → Matrix (Fin 2) (Fin 2) ℝ) (δ : ℝ), 0 < δ ∧
      Qg ℝ ∞ K ∧ (∀ z, (K z).PosDef) ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), K z = δ • 1) ∧
      (∀ z, 1 ≤ ‖z‖ → K z = δ • 1) ∧
      IntegrableOn (fun z => cfJ (K z) (H z)) (closedBall 0 1) volume ∧
      (∫ z in closedBall 0 1, cfJ (K z) (H z)) <
        (∫ z in closedBall 0 1, Real.sqrt (H z).det) + ε := by
  let μ := volume.restrict (closedBall (0 : ℂ) 1)
  let : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall (0 : ℂ) 1).measure_ne_top
  have hHm : AEStronglyMeasurable H μ :=
    (hH.integrableOn_isCompact (isCompact_closedBall 0 1)).aestronglyMeasurable
  have hHb : ∀ᵐ z ∂μ, (H z).PosSemidef ∧ ‖H z‖ ≤ C := ae_restrict_of_ae hbound
  obtain ⟨G, hG, hlim⟩ := t6d H hH hbound
  have hGm (n : ℕ) : AEStronglyMeasurable (G n) μ := (hG n).1.continuous.aestronglyMeasurable
  have hGb (n : ℕ) : ∀ᵐ z ∂μ, (G n z).PosSemidef ∧ ‖G n z‖ ≤ C :=
    ae_of_all _ (hG n).2.2.1
  have hnzero : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := ae_iff.mpr (by simp)
  have t6v : ∀ᵐ z : ℂ ∂volume, z ∉ sphere (0 : ℂ) 1 :=
    measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_sphere volume (0 : ℂ) 1)
  have hlim' : ∀ᵐ z ∂μ, Tendsto (fun n => G n z) atTop (𝓝 (H z)) := by
    filter_upwards [ae_restrict_of_ae hlim, ae_restrict_of_ae hnzero,
      ae_restrict_of_ae t6v, ae_restrict_mem isClosed_closedBall.measurableSet]
      with z hz hz0 hzs hzd
    apply hz hz0
    exact (lt_or_eq_of_le (mem_closedBall_zero_iff.mp hzd)).resolve_right
      (fun heq => hzs (mem_sphere_zero_iff_norm.mpr heq))
  let d (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have akF (n : ℕ) : 0 < d n := by dsimp only [d]; positivity
  have hdb (n : ℕ) : d n ∈ Icc (0 : ℝ) 1 := by
    refine ⟨(akF n).le, ?_⟩
    exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have a6o : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have aeW := t6w μ H hHm (hHb.mono (fun _ h => h.2))
    d hdb a6o
  obtain ⟨n, hn⟩ := (aeW.eventually_lt_const
    (lt_add_of_pos_right _ (half_pos hε))).exists
  have aiL := t6x μ H hHm hHb G hGm hGb hlim'
    (akF n)
  obtain ⟨j, hj⟩ := (aiL.eventually_lt_const
    (lt_add_of_pos_right _ (half_pos hε))).exists
  have hle : (∫ z, cfJ (H z + d n • 1) (H z) ∂μ) ≤
      ∫ z, Real.sqrt (H z + d n • 1).det ∂μ := by
    apply integral_mono_ae
      (ork μ H H hHm hHm hHb (hHb.mono (fun _ h => h.2))
        (akF n))
      (t6y μ H hHm (hHb.mono (fun _ h => h.2)) (d n))
    filter_upwards [hHb] with z hz
    exact t6z (H z) hz.1 (akF n)
  let K := fun z => G j z + d n • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  refine ⟨K, d n, akF n, (hG j).1.add contDiff_const,
    fun z => jtO (G j z) ((hG j).2.2.1 z).1 (akF n), ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, _, ha, _, haG⟩ := (hG j).2.2.2
    filter_upwards [closedBall_mem_nhds (0 : ℂ) ha] with z hz
    dsimp only [K]
    rw [haG z (Or.inl (mem_closedBall_zero_iff.mp hz)), zero_add]
  · intro z hz
    obtain ⟨_, b, _, hb, hbG⟩ := (hG j).2.2.2
    dsimp only [K]
    rw [hbG z (Or.inr (hb.le.trans hz)), zero_add]
  · exact ork μ (G j) H (hGm j) hHm (hGb j)
      (hHb.mono (fun _ h => h.2)) (akF n)
  · change (∫ z, cfJ (G j z + d n • 1) (H z) ∂μ) <
      (∫ z, Real.sqrt (H z).det ∂μ) + ε
    linarith only [hn, hj, hle]
end Matrix
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter Bundle
open scoped Topology ContDiff Manifold
namespace PoincareMT
variable {M : Type*} [Qb M] [Qf lQ M]
  [Qh (𝓡 3) ∞ M]
omit [Qf lQ M] [Qh (𝓡 3) ∞ M] in
theorem t9Z {J : Set ℝ}
    (f : ℕ → C((J ×ˢ (univ : Set ℝ) : Set (ℝ × ℝ)), M))
    (g : C((J ×ˢ (univ : Set ℝ) : Set (ℝ × ℝ)), M))
    (h : Tendsto f atTop (𝓝 g)) {t : ℝ} (ht : t ∈ J) (x : ℝ) :
    Tendsto (fun p : ℕ × ℝ => f p.1 ⟨(t, p.2), ht, mem_univ _⟩)
      (atTop ×ˢ 𝓝 x) (𝓝 (g ⟨(t, x), ht, mem_univ _⟩)) := by
  let slice : C(ℝ, (J ×ˢ (univ : Set ℝ) : Set (ℝ × ℝ))) :=
    ⟨fun y => ⟨(t, y), ht, mem_univ _⟩, by fun_prop⟩
  have hs := ((ContinuousMap.continuous_precomp slice).tendsto g).comp h
  exact (continuous_eval.tendsto (g.comp slice, x)).comp
    ((hs.comp tendsto_fst).prodMk_nhds tendsto_snd)
omit [Qh (𝓡 3) ∞ M] in
private theorem osE {J : Set ℝ} (hJ : IsOpen J)
    {c : ℝ × ℝ → M}
    (hc : Qj 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ c (J ×ˢ univ))
    {t : ℝ} (ht : t ∈ J) : Qv 𝓘(ℝ, ℝ) (𝓡 3) 1 (fun x => c (t, x)) := by
  intro x
  have h := hc.contMDiffAt (x := (t, x))
    ((hJ.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)
  have hs : Qg ℝ ∞ (fun y : ℝ => (t, y)) := contDiff_const.prodMk contDiff_id
  exact (h.comp x hs.contMDiff.contMDiffAt).of_le (by simp)
private theorem osF {V : Type*} [Qk V] [Qw ℝ V]
    {f : ℝ × ℝ → V} {t x : ℝ} (hf : Qr ℝ f (t, x)) :
    deriv (fun y => f (t, y)) x =
      iteratedFDeriv ℝ 1 f (t, x) (fun _ => (0, 1)) := by
  rw [iteratedFDeriv_one_apply]
  exact (hf.hasFDerivAt.comp x
    ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))).hasDerivAt.deriv
set_option maxHeartbeats 800000 in
theorem t90
    {J : Set ℝ} (hJ : IsOpen J) (c : ℕ → ℝ × ℝ → M) (c0 : ℝ × ℝ → M)
    (hc : ∀ k, Qj 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (c k) (J ×ˢ univ))
    (hc0 : Qj 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ c0 (J ×ˢ univ))
    (hbase : ∀ t ∈ J, ∀ x, Tendsto (fun p : ℕ × ℝ => c p.1 (t, p.2))
      (atTop ×ˢ 𝓝 x) (𝓝 (c0 (t, x))))
    (lC : ∀ z ∈ J ×ˢ (univ : Set ℝ), ∃ (p : M) (U V : Set ℝ),
      IsOpen U ∧ IsOpen V ∧ z.1 ∈ U ∧ z.2 ∈ V ∧ U ×ˢ V ⊆ J ×ˢ univ ∧
      (∀ w ∈ U ×ˢ V, c0 w ∈ (chartAt lQ p).source) ∧
      ∀ K, Qd K → K ⊆ U ×ˢ V → Qi
        (fun k => iteratedFDeriv ℝ 1 (fun w => (chartAt lQ p) (c k w)))
        (iteratedFDeriv ℝ 1 (fun w => (chartAt lQ p) (c0 w))) atTop K)
    {t : ℝ} (ht : t ∈ J) (loops : ℕ → yW (M := M))
    (gamma : yW (M := M))
    (hloops : ∀ k x, qo (loops k) x = c k (t, x))
    (kN : ∀ x, qo gamma x = c0 (t, x)) :
    Tendsto loops atTop (𝓝 gamma) := by
  have hΩ : IsOpen (J ×ˢ (univ : Set ℝ)) := hJ.prod isOpen_univ
  have hvalue (x : ℝ) := hbase t ht x
  apply k50 loops gamma
  · intro x
    simpa only [hloops, kN] using hvalue x
  intro x
  have abx : Tendsto (fun q : ℕ × ℝ =>
      (⟨c q.1 (t, q.2), jV (fun y => c q.1 (t, y)) q.2⟩ :
        Qz (𝓡 3) M)) (atTop ×ˢ 𝓝 x)
      (𝓝 (⟨c0 (t, x), jV (fun y => c0 (t, y)) x⟩ :
        Qz (𝓡 3) M)) := by
    obtain ⟨p, U, V, hU, hV, htU, hxV, hUV, hsource, nQ⟩ :=
      lC (t, x) ⟨ht, mem_univ x⟩
    have h0 := hsource (t, x) ⟨htU, hxV⟩
    apply t91 (fun k y => c k (t, y))
      (fun y => c0 (t, y)) (fun k => osE hJ (hc k) ht)
      (osE hJ hc0 ht) x p h0 (hvalue x)
    have hs0 : Qo ℝ ∞ (fun w => (chartAt lQ p) (c0 w)) (t, x) :=
      ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) h0).comp
        (t, x) (hc0.contMDiffAt (hΩ.mem_nhds ⟨ht, mem_univ x⟩))).contDiffAt
    obtain ⟨K, hK, hxK, t92⟩ := exists_compact_subset (hU.prod hV) ⟨htU, hxV⟩
    have hj : Qi
        (fun q : ℕ × ℝ => iteratedFDeriv ℝ 1
          (fun w => (chartAt lQ p) (c q.1 w)))
        (iteratedFDeriv ℝ 1 (fun w => (chartAt lQ p) (c0 w)))
        (atTop ×ˢ 𝓝 x) K := by
      intro W hW
      exact tendsto_fst.eventually (nQ K hK t92 W hW)
    have harg : Tendsto (fun q : ℕ × ℝ => (t, q.2))
        (atTop ×ˢ 𝓝 x) (𝓝[K] (t, x)) := by
      rw [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hxK)]
      exact tendsto_const_nhds.prodMk_nhds tendsto_snd
    have hlim := hj.tendsto_comp
      (hs0.continuousAt_iteratedFDeriv (by simp)).continuousWithinAt harg
    have happ := ((continuous_eval_const (fun _ => (0, 1))).tendsto _).comp hlim
    rw [osF (hs0.differentiableAt (by simp))]
    apply happ.congr'
    have hsrc := (hvalue x).eventually ((chartAt lQ p).open_source.mem_nhds h0)
    filter_upwards [hsrc] with q hq
    have hs : Qo ℝ ∞ (fun w => (chartAt lQ p) (c q.1 w)) (t, q.2) :=
      ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hq).comp
        (t, q.2) ((hc q.1).contMDiffAt (hΩ.mem_nhds ⟨ht, mem_univ q.2⟩))).contDiffAt
    exact (osF (hs.differentiableAt (by simp))).symm
  have hl (k : ℕ) : qo (loops k) = fun y => c k (t, y) := funext (hloops k)
  have hg : qo gamma = fun y => c0 (t, y) := funext kN
  convert abx using 1
  · funext p
    exact congrArg (fun f : ℝ → M =>
      (⟨f p.2, jV f p.2⟩ : Qz (𝓡 3) M)) (hl p.1)
  · exact congrArg (fun f : ℝ → M =>
      𝓝 (⟨f x, jV f x⟩ : Qz (𝓡 3) M)) hg
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option maxSynthPendingDepth 3
open Set Filter Bundle
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  [T2Space M] {a b : ℝ} {F : bY n M (Icc a b)}
set_option maxHeartbeats 1600000 in
theorem uay {κ : Type*}
    (hcompact : Qd (univ : Set M)) {circumference : κ → ℝ}
    (P : ∀ k, oY.ac5 F (circumference k))
    (c : ∀ k, ℝ → ℝ → (P k).charts.Point)
    (hc : ∀ k, aeE (P k).flow (c k))
    {r s : ℝ} (hrs : r ≤ s) (hsub : Icc r s ⊆ Ioo a b)
    (v₀ : κ → ℝ) (oC : ∀ k x, oc (P k).flow (c k) r x = v₀ k)
    (aom : ∃ B : ℝ, 0 ≤ B ∧ ∀ k t x, t ∈ Icc r s →
      |oc (P k).flow (c k) t x| ≤ B)
    (hbound : ∀ j, ∃ B : ℝ, 0 ≤ B ∧ ∀ k t x, t ∈ Icc r s →
      ((P k).flow.metric t).cV (c k x t)
        (cao (P k).flow (c k) j t x) ≤ B) :
    ∃ (N : ℕ) (p : Fin N → M) (K : Fin N → Set M),
      (∀ i, Qd (K i)) ∧
      (∀ i, K i ⊆ (chartAt (Qa ℝ (Fin n)) (p i)).source) ∧
      (∀ y : M, ∃ i, y ∈ interior (K i)) ∧
      ∀ m : ℕ,
        (∃ B : ℝ, 0 ≤ B ∧ ∀ k t x, t ∈ Icc r s →
          ‖iteratedFDeriv ℝ m (oc (P k).flow (c k) t) x‖ ≤ B) ∧
        ∀ i j, ∃ B : ℝ, 0 ≤ B ∧ ∀ k t x, t ∈ Icc r s → (c k x t).1 ∈ K i →
          ‖iteratedFDeriv ℝ m (dAa (P k) (c k) (p i) j t) x‖ ≤ B := by
  classical
  obtain ⟨N, p, K, hK, hKs, hcover⟩ := uaA (n := n) hcompact
  let v : κ → ℝ × ℝ → ℝ := fun k z => oc (P k).flow (c k) z.1 z.2
  let α : κ → ℝ × ℝ → ℝ := fun k z =>
    -(ajm (P k).flow (c k) z.1 z.2 +
      abB (P k).flow (c k) z.1 z.2)
  let S : Fin N → κ × Icc r s → Set ℝ := fun i k => {x | (c k.1 x k.2).1 ∈ K i}
  let f : Fin N → ℕ → κ × Icc r s → ℝ → Qa ℝ (Fin n) × ℝ :=
    fun i j k => dAa (P k.1) (c k.1) (p i) j k.2
  have hv (k : κ) : Qp ℝ ∞ (v k) (Ioo a b ×ˢ univ) :=
    (oY.bqj (P k).flow (c k) (hc k)).comp
      (contDiff_snd.prodMk contDiff_fst).contDiffOn (fun _ hz => ⟨mem_univ _, hz.1⟩)
  have hα (k : κ) : Qp ℝ ∞ (α k) (Ioo a b ×ˢ univ) :=
    (oY.czi (P k).flow (c k) (hc k)).neg.comp
      (contDiff_snd.prodMk contDiff_fst).contDiffOn (fun _ hz => ⟨mem_univ _, hz.1⟩)
  have hf (i : Fin N) (j : ℕ) (k : κ × Icc r s) (x : ℝ) (hx : x ∈ S i k) :
      Qo ℝ ∞ (f i j k) x :=
    k58 (P k.1) (c k.1) (hc k.1) (p i) j
      (hsub k.2.property) (hKs i hx)
  have iJ (i : Fin N) (k : κ × Icc r s) (x : ℝ) (hx : x ∈ S i k) :
      ∀ᶠ y in 𝓝 x, (c k.1 y k.2).1 ∈
        (chartAt (Qa ℝ (Fin n)) (p i)).source := by
    let := (P k.1).charts.chartedSpace
    have hbase : Qc (fun y => (c k.1 y k.2).1) :=
      continuous_fst.comp
        ((hc k.1).wA_regular k.2 (Ioo_subset_Icc_self (hsub k.2.property))).continuous
    exact hbase.continuousAt
      ((chartAt (Qa ℝ (Fin n)) (p i)).open_source.mem_nhds (hKs i hx))
  have hrec (i : Fin N) (j : ℕ) (k : κ × Icc r s) (x : ℝ) (hx : x ∈ S i k) :
      deriv (f i j k) =ᶠ[𝓝 x] fun y => fJY F (p i) j
        (v k.1 (k.2, y), fun l : Fin (j + 2) => f i l k y) := by
    filter_upwards [iJ i k x hx] with y hy
    exact (uaB (P k.1) (c k.1) (hc k.1)
      (p i) j (hsub k.2.property) hy).deriv
  have h6B (i : Fin N) (k : κ × Icc r s) (x : ℝ) (hx : x ∈ S i k) :
      (fun y => α k.1 (k.2, y)) =ᶠ[𝓝 x]
        fun y => gtO F (p i) (fun l : Fin 3 => f i l k y) := by
    filter_upwards [iJ i k x hx] with y hy
    exact (uaC (P k.1) (c k.1) (p i)
      (hsub k.2.property) hy).symm
  have eqQ (i : Fin N) (j : ℕ) :
      ∃ C : Set (ℝ × (Fin (j + 2) → Qa ℝ (Fin n) × ℝ)), Qd C ∧
        C ⊆ h6C (a := a) (b := b) (p i) j ∧
        ∀ k x, x ∈ S i k → (v k.1 (k.2, x), fun l : Fin (j + 2) => f i l k x) ∈ C := by
    obtain ⟨C, hC, hCd, hCr⟩ := uaD P c (p i)
      hsub (hK i) (hKs i) hbound aom j
    exact ⟨C, hC, hCd, fun k x hx => hCr k.1 k.2 x k.2.property hx⟩
  have hAcompact (i : Fin N) :
      ∃ C : Set (Fin 3 → Qa ℝ (Fin n) × ℝ), Qd C ∧
        C ⊆ juf (a := a) (b := b) (p i) ∧
        ∀ k x, x ∈ S i k → (fun l : Fin 3 => f i l k x) ∈ C := by
    obtain ⟨C, hC, hCd, hCr⟩ := osV P c (p i)
      hsub (hK i) (hKs i) hbound 3 (by norm_num)
    exact ⟨C, hC, hCd, fun k x hx => hCr k.1 k.2 x k.2.property hx⟩
  have hvb : ∃ B : ℝ, 0 ≤ B ∧ ∀ k : κ × Icc r s, ∀ x, |v k.1 (k.2, x)| ≤ B := by
    obtain ⟨B, hB, hb⟩ := aom
    exact ⟨B, hB, fun k x => hb k.1 k.2 x k.2.property⟩
  have hfb (i : Fin N) (j : ℕ) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ k x, x ∈ S i k → ‖f i j k x‖ ≤ B := by
    obtain ⟨B, hB, hb⟩ :=
      osW P c (p i) hsub (hK i) (hKs i) hbound j
    exact ⟨B, hB, fun k x hx => hb k.1 k.2 x k.2.property hx⟩
  have qO := uaE hrs hsub v α v₀ S f
    (fun i => fJY F (p i))
    (fun i => gtO F (p i))
    (fun i => h6C (a := a) (b := b) (p i))
    (fun i => juf (a := a) (b := b) (p i))
    (fun i => uaF (p i))
    (fun i => uaG (p i))
    (fun i => uaH (F := F) (p i))
    (fun i => uaI (F := F) (p i))
    eqQ hAcompact (fun k x => by
      obtain ⟨i, hi⟩ := hcover (c k.1 x k.2).1 (mem_univ _)
      exact ⟨i, show (c k.1 x k.2).1 ∈ K i from interior_subset hi⟩)
    hv hα hf (fun k t x ht => oY.czh (P k).flow (c k) (hc k) ht x)
    oC hvb hfb hrec h6B
  refine ⟨N, p, K, hK, hKs, fun y => hcover y (mem_univ y), ?_⟩
  intro m
  obtain ⟨hvm, hfm⟩ := qO m
  constructor
  · obtain ⟨B, hB, hb⟩ := hvm
    exact ⟨B, hB, fun k t x ht => hb (k, ⟨t, ht⟩) x⟩
  · intro i j
    obtain ⟨B, hB, hb⟩ := hfm i j
    exact ⟨B, hB, fun k t x ht hx => hb (k, ⟨t, ht⟩) x hx⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric Complex MeasureTheory
open scoped Topology ContDiff Manifold
namespace PoincareMT.ak2
open amO atB
theorem olK {ι : Type*} {a b : ℝ}
    (hab : a < b) (U : ι → Set ℝ) (hU : ∀ i, IsOpen (U i))
    (hcover : Icc a b ⊆ ⋃ i, U i) :
    ∃ (N : ℕ), 0 < N ∧ ∃ tag : Fin N → ι,
      ∀ i : Fin N, Icc (a + (b - a) * (i : ℝ) / N)
        (a + (b - a) * ((i : ℝ) + 1) / N) ⊆ U (tag i) := by
  classical
  obtain ⟨d, hd, hsub⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hU hcover
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / d)
  have hNR : 0 < (N : ℝ) := (div_pos (sub_pos.mpr hab) hd).trans hN
  have aF8 : 0 < N := by exact_mod_cast hNR
  have hstep : (b - a) / N < d := by
    apply (div_lt_iff₀ hNR).mpr
    have hh := (div_lt_iff₀ hd).mp hN
    nlinarith only [hh]
  have hleft (i : Fin N) : a + (b - a) * (i : ℝ) / N ∈ Icc a b := by
    have hi0 : 0 ≤ (i : ℝ) := Nat.cast_nonneg i.val
    have hiN : (i : ℝ) ≤ N := by exact_mod_cast i.isLt.le
    have hnonneg : 0 ≤ (b - a) * (i : ℝ) / N :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hab.le) hi0) hNR.le
    have hle : (b - a) * (i : ℝ) / N ≤ b - a := by
      apply (div_le_iff₀ hNR).mpr
      exact mul_le_mul_of_nonneg_left hiN (sub_nonneg.mpr hab.le)
    exact ⟨by linarith, by linarith⟩
  choose tag cx6 using fun i : Fin N => hsub _ (hleft i)
  refine ⟨N, aF8, tag, ?_⟩
  intro i t ht
  apply cx6 i
  rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
  have oT :
      (a + (b - a) * ((i : ℝ) + 1) / N) - (a + (b - a) * (i : ℝ) / N) =
        (b - a) / N := by ring
  exact (sub_le_sub_right ht.2 _).trans_lt (oT ▸ hstep)
theorem olO (a t h : ℝ) :
    let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
    e (awh (e.symm (Proofs.lT.lO a))
      ((t : ℂ) + (h : ℂ) * I)) =
      Real.exp (-h) • Proofs.lT.lO (t + a) := by
  let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
  have hangle (s : ℝ) : e.symm (Proofs.lT.lO s) =
      Complex.exp ((s : ℂ) * I) := by
    rw [Complex.exp_ofReal_mul_I]
    rfl
  apply e.symm.injective
  change e.symm (e _) = e.symm (Real.exp (-h) • Proofs.lT.lO (t + a))
  rw [e.symm_apply_apply, map_smul, hangle, hangle]
  change Complex.exp ((a : ℂ) * I) *
    Complex.exp (I * ((t : ℂ) + (h : ℂ) * I)) = _
  rw [show I * ((t : ℂ) + (h : ℂ) * I) = (-h : ℝ) + (t : ℂ) * I by
    push_cast
    linear_combination (h : ℂ) * I_mul_I]
  rw [Complex.exp_add, ← Complex.ofReal_exp, ofReal_add, add_mul, Complex.exp_add]
  change Complex.exp ((a : ℂ) * I) *
    ((Real.exp (-h) : ℂ) * Complex.exp ((t : ℂ) * I)) =
      (Real.exp (-h) : ℂ) *
        (Complex.exp ((t : ℂ) * I) * Complex.exp ((a : ℂ) * I))
  ring
end PoincareMT.ak2
namespace PoincareMT.aAy
open amO atB ak2
variable {M : Type*} [Qb M] [T2Space M]
  [Qf lQ M] [Qh (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {connection : aO g}
  {gamma : yW (M := M)}
theorem olJ (S : aAy g connection gamma)
    (hinj : Function.Injective (gamma : q9 → M))
    (hsmooth : ContMDiff (𝓘(ℝ, ℝ)) (𝓡 3) ∞ (qo gamma))
    (l7 : ∀ t : ℝ, jV (n := 3) (qo gamma) t ≠ 0)
    (W : (p : M) → TangentSpace (𝓡 3) p)
    (hW : ∀ s, W (qo gamma s) = bSv.dzK connection gamma s)
    (a : ℝ) :
    let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
    let x := Proofs.lT.lO a
    let p := e.symm x
    let P := e ∘ awh p
    let H := (chartAt lQ (S.disk.map x)) ∘ S.disk.map ∘ P
    let B := fun theta => g.inner (S.disk.map (Proofs.lT.lO theta))
      (W (S.disk.map (Proofs.lT.lO theta)))
      (mfderivWithin (𝓡 2) (𝓡 3) S.disk.map n7
        (Proofs.lT.lO theta) (Proofs.lT.lO theta))
    ∃ (gE : RiemannianMetric 3 lQ) (DE : aO gE)
      (r d C : ℝ) (F : ℂ → lQ × lQ),
      0 < r ∧ 0 < d ∧ d < r / 4 ∧ 0 ≤ C ∧
      let K := closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}
      let U := ball (0 : ℂ) r ∩ {z | 0 < z.im}
      ContDiffOn ℝ 1 H K ∧ ContinuousOn F K ∧ ContDiffOn ℝ 1 F U ∧
      MemLp (fun z => fderiv ℝ F z 1) 2 (volume.restrict U) ∧
      (∀ z ∈ K, ∀ w ∈ K, ‖F z - F w‖ ≤ C * Real.sqrt ‖z - w‖) ∧
      (∀ z ∈ U,
        fderiv ℝ (fun w => Real.log (S.aAf (e w)))
            (awh p z) (awh p z) / 2 ≤
          gE.inner (H z) (awK DE H (fun w => (F w).1) z 1)
            (F z).2 - 1) ∧
      ∀ t ∈ Icc (-d) d,
        ContDiffAt ℝ 1 (fun s : ℝ => (F (s : ℂ)).1) t ∧
        gE.inner (H (t : ℂ))
          (deriv (fun s : ℝ => (F (s : ℂ)).1) t +
            ajw DE (H (t : ℂ))
              (fderivWithin ℝ H K (t : ℂ) 1) (F (t : ℂ)).1) (F (t : ℂ)).2 =
          -B (t + a) := by
  let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let x := Proofs.lT.lO a
  let p := e.symm x
  let P := e ∘ awh p
  let H := (chartAt lQ (S.disk.map x)) ∘ S.disk.map ∘ P
  have hx : ‖x‖ = 1 := Proofs.lT.amC a
  have aDY : qo gamma = gamma ∘ al7 := by
    funext t
    exact gamma.boundary (al7 t)
  obtain ⟨gE, DE, r, m, Q, hr, hm, hP, hsource, hH, _hHi, d7, _hnorm,
      _hQ, _hQ1, _hQne, xg, hF, hF1, hunit, hDF, _hDFI, aru, ads⟩ :=
    S.tSr hinj (aDY ▸ hsmooth)
      (aDY ▸ l7) hx
  let K := closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}
  let F := fun z => bdK (gE.jd (H z)) (Q z)
  obtain ⟨C, hC, hbound⟩ := aru
  have fq := S.tTh hsmooth l7 hx
    gE DE hr hm Q W hW hP hsource hH d7 xg hF (fun z hz => (hunit z hz).1)
  obtain ⟨eta, jh, fI1⟩ := Metric.mem_nhds_iff.mp fq
  let d := min (r / 8) (eta / 2)
  have hd : 0 < d := lt_min (by positivity) (half_pos jh)
  have hdr : d < r / 4 := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨gE, DE, r, d, C, F, hr, hd, hdr, hC, hH, hF, hF1, hDF, hbound, ads, ?_⟩
  intro t ht
  have hX4 : t ∈ ball (0 : ℝ) eta := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    exact (abs_le.mpr ht).trans_lt ((min_le_right _ _).trans_lt (by linarith))
  have hh := fI1 hX4
  change ContDiffAt ℝ 1 (fun s : ℝ => (F (s : ℂ)).1) t ∧
    gE.inner (H (t : ℂ))
      (deriv (fun s : ℝ => (F (s : ℂ)).1) t +
        ajw DE (H (t : ℂ))
          (fderivWithin ℝ H K (t : ℂ) 1) (F (t : ℂ)).1) (F (t : ℂ)).2 =
      -g.inner (S.disk.map (P (t : ℂ))) (W (S.disk.map (P (t : ℂ))))
        (mfderivWithin (𝓡 2) (𝓡 3) S.disk.map n7
          (P (t : ℂ)) (P (t : ℂ))) at hh
  have k2U : P (t : ℂ) = Proofs.lT.lO (t + a) := by
    simpa only [P, p, x, Function.comp_apply, ofReal_zero, zero_mul, add_zero,
      neg_zero, Real.exp_zero, one_smul]
      using olO a t 0
  refine ⟨hh.1, hh.2.trans ?_⟩
  exact congrArg (fun y : aW => -g.inner (S.disk.map y) (W (S.disk.map y))
    (mfderivWithin (𝓡 2) (𝓡 3) S.disk.map n7 y y)) k2U
end PoincareMT.aAy
end
end
section
noncomputable section
open Set Metric MeasureTheory
open scoped Topology ContDiff ENNReal
namespace PoincareMT.avb
open aqW
def bmy (r : ℝ) (a b : lQ) (s : ℝ) : lQ :=
  AffineMap.lineMap b a ((s + r) / (2 * r))
private theorem h5T {r : ℝ} (hr : r ≠ 0)
    (v : ℝ → lQ) (s : ℝ) :
    let m := (1 / 2 : ℝ) • (v 0 + v Real.pi)
    asZ r m v s 0 = bmy r (v 0) (v Real.pi) s ∧
      asZ r m v s Real.pi = bmy r (v 0) (v Real.pi) (-s) := by
  constructor <;> ext j <;>
    simp only [asZ, bmy, AffineMap.lineMap_apply_module,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply] <;>
    field_simp <;> ring
private theorem fJB {ρ : ℝ} {a b : lQ}
    (ha : a ∈ closedBall 0 ρ) (hb : b ∈ closedBall 0 ρ) :
    (1 / 2 : ℝ) • (a + b) ∈ closedBall 0 ρ := by
  have h := (convex_closedBall (0 : lQ) ρ) ha hb
    (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)
  simpa only [smul_add] using h
theorem jtk {g : lQ → ℝ}
    {v d : ℝ → lQ} {r ρ K : ℝ}
    (hr : 0 < r) (hρ : 0 < ρ) (hK : 0 ≤ K)
    (hv : AbsolutelyContinuousOnInterval v 0 Real.pi)
    (hg : ContDiffOn ℝ 1 g (ball 0 (2 * ρ)))
    (hvb : MapsTo v (Icc (0 : ℝ) Real.pi) (closedBall 0 ρ))
    (hd : MemLp d 2 (volume.restrict (Icc (0 : ℝ) Real.pi)))
    (hinc : ∀ s ∈ Icc (0 : ℝ) Real.pi, ∀ t ∈ Icc (0 : ℝ) Real.pi,
      v t - v s = ∫ θ in s..t, d θ)
    (hD : ∀ y ∈ closedBall (0 : lQ) ρ, ‖fderiv ℝ g y‖ ≤ K)
    (test : aW → ℝ) (ht : ContDiff ℝ 1 test) (i : Fin 2) :
    let m := (1 / 2 : ℝ) • (v 0 + v Real.pi)
    IntegrableOn (fun z => aTu g r m v d 0 i z * test z +
      aYN g r m v 0 z *
        fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i))
        (closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}) ∧
    (∫ z in closedBall (0 : aW) r ∩ {z | 0 ≤ z 1},
      aTu g r m v d 0 i z * test z + aYN g r m v 0 z *
        fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
      r * (∫ θ in (0 : ℝ)..Real.pi,
        g (v θ) * test (r • Proofs.lT.lO θ) * Proofs.lT.lO θ i) -
      (EuclideanSpace.basisFun (Fin 2) ℝ 1) i *
        ∫ s in (-r)..r, g (bmy r (v 0) (v Real.pi) s) *
          test (s • EuclideanSpace.basisFun (Fin 2) ℝ 0) := by
  let m := (1 / 2 : ℝ) • (v 0 + v Real.pi)
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let L := bmy r (v 0) (v Real.pi)
  let h := fun s => g (L s) * test (s • e 0)
  have h0 : m ∈ closedBall 0 ρ := fJB
    (hvb (by exact ⟨le_rfl, Real.pi_pos.le⟩)) (hvb (by exact ⟨Real.pi_pos.le, le_rfl⟩))
  have hLc : Continuous L := by
    change Continuous (fun s => bmy r (v 0) (v Real.pi) s)
    simp only [bmy, AffineMap.lineMap_apply_module]
    fun_prop
  have hLm : MapsTo L (Icc (-r) r) (ball 0 (2 * ρ)) := by
    intro s hs
    apply (closedBall_subset_ball (by linarith : ρ < 2 * ρ))
    apply (convex_closedBall (0 : lQ) ρ).mapsTo_lineMap
      (hvb (by exact ⟨Real.pi_pos.le, le_rfl⟩)) (hvb (by exact ⟨le_rfl, Real.pi_pos.le⟩))
    exact ⟨div_nonneg (by linarith [hs.1]) (by linarith),
      (div_le_one (by linarith : 0 < 2 * r)).mpr (by linarith [hs.2])⟩
  have hc : ContinuousOn h (Icc (-r) r) :=
    (hg.continuousOn.comp hLc.continuousOn hLm).mul
      (ht.continuous.comp (continuous_id.smul continuous_const)).continuousOn
  have hi : IntervalIntegrable h volume (-r) r := hc.intervalIntegrable_of_Icc (by linarith)
  have hi0 : IntervalIntegrable h volume 0 r := hi.mono_set (by
    rw [uIcc_of_le hr.le, uIcc_of_le (by linarith : -r ≤ r)]
    exact Icc_subset_Icc (by linarith) le_rfl)
  have hi1 : IntervalIntegrable h volume (-r) 0 := hi.mono_set (by
    rw [uIcc_of_le (by linarith : -r ≤ 0), uIcc_of_le (by linarith : -r ≤ r)]
    exact Icc_subset_Icc le_rfl hr.le)
  have hneg : IntervalIntegrable (fun s => h (-s)) volume 0 r := by
    have a9Y : ContinuousOn (fun s => h (-s)) (Icc (0 : ℝ) r) :=
      hc.comp continuous_neg.continuousOn (by
        intro s hs
        exact ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    exact a9Y.intervalIntegrable_of_Icc hr.le
  have hpi : Proofs.lT.lO Real.pi = -(e 0) := by
    ext j
    fin_cases j <;> simp [e, Proofs.lT.lO, EuclideanSpace.basisFun_apply]
  have hz : Proofs.lT.lO 0 = e 0 := by
    ext j
    fin_cases j <;> simp [e, Proofs.lT.lO, EuclideanSpace.basisFun_apply]
  have h5U : Proofs.lT.aoc Real.pi = -(e 1) := by
    ext j
    fin_cases j <;> simp [e, Proofs.lT.aoc, EuclideanSpace.basisFun_apply]
  have htz : Proofs.lT.aoc 0 = e 1 := by
    ext j
    fin_cases j <;> simp [e, Proofs.lT.aoc, EuclideanSpace.basisFun_apply]
  have u6 : (∫ s in (0 : ℝ)..r,
      bg3 g r m v 0 test i s Real.pi - bg3 g r m v 0 test i s 0) =
        -(e 1 i * ∫ s in (-r)..r, h s) := by
    have heq (s : ℝ) : bg3 g r m v 0 test i s Real.pi -
        bg3 g r m v 0 test i s 0 = -(e 1 i * (h (-s) + h s)) := by
      dsimp only [bg3, ad2]
      rw [(h5T hr.ne' v s).1, (h5T hr.ne' v s).2]
      simp only [hpi, hz, h5U, htz, zero_add, PiLp.neg_apply, smul_neg, ← neg_smul]
      dsimp only [h, L]
      ring
    simp_rw [heq]
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hneg hi0, intervalIntegral.integral_comp_neg, neg_zero,
      intervalIntegral.integral_add_adjacent_intervals hi1 hi0]
  have alh := k4C hr hρ hK hv hg h0 hvb hd hinc hD 0 test ht i
  rw [u6] at alh
  refine ⟨alh.1, ?_⟩
  simpa [ad2, m, e, h, L, sub_eq_add_neg] using alh.2
theorem k4D {v d : ℝ → lQ}
    (hv : Qm v (Icc (0 : ℝ) Real.pi))
    (hd : MemLp d 2 (volume.restrict (Icc (0 : ℝ) Real.pi)))
    (hinc : ∀ s ∈ Icc (0 : ℝ) Real.pi, ∀ t ∈ Icc (0 : ℝ) Real.pi,
      v t - v s = ∫ θ in s..t, d θ) :
    (∫ θ in Icc (0 : ℝ) Real.pi,
      (‖v θ - (1 / 2 : ℝ) • (v 0 + v Real.pi)‖ ^ 2 + ‖d θ‖ ^ 2)) ≤
      (1 + Real.pi ^ 2) * ∫ θ in Icc (0 : ℝ) Real.pi, ‖d θ‖ ^ 2 := by
  let m := (1 / 2 : ℝ) • (v 0 + v Real.pi)
  let E := ∫ θ in Icc (0 : ℝ) Real.pi, ‖d θ‖ ^ 2
  have h0 := gta Real.pi_pos.le hd hinc 0 ⟨le_rfl, Real.pi_pos.le⟩
  have hπ := gta Real.pi_pos.le hd hinc Real.pi ⟨Real.pi_pos.le, le_rfl⟩
  have hp (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) Real.pi) : ‖v θ - m‖ ^ 2 ≤ Real.pi * E := by
    let A := v θ - v 0
    let B := v θ - v Real.pi
    have he : v θ - m = (1 / 2 : ℝ) • (A + B) := by
      dsimp only [m, A, B]
      module
    have hn := pow_le_pow_left₀ (norm_nonneg (A + B)) (norm_add_le A B) 2
    have hA := h0 θ hθ
    have hB := hπ θ hθ
    simp only [sub_zero] at hA hB
    rw [he, norm_smul]
    norm_num
    change ‖A‖ ^ 2 ≤ Real.pi * E at hA
    change ‖B‖ ^ 2 ≤ Real.pi * E at hB
    nlinarith [sq_nonneg (‖A‖ - ‖B‖)]
  have hm : IntegrableOn (fun θ => ‖v θ - m‖ ^ 2) (Icc (0 : ℝ) Real.pi) :=
    ((hv.sub continuousOn_const).norm.pow 2).integrableOn_compact isCompact_Icc
  have hle := integral_mono_ae hm (integrable_const (Real.pi * E))
    (ae_restrict_of_forall_mem measurableSet_Icc hp)
  have hle' : (∫ θ in Icc (0 : ℝ) Real.pi, ‖v θ - m‖ ^ 2) ≤ Real.pi ^ 2 * E := by
    simpa only [integral_const, Measure.restrict_apply_univ, Measure.real,
      Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal Real.pi_pos.le, smul_eq_mul,
      ← mul_assoc, ← sq] using hle
  rw [integral_add hm hd.norm.integrable_sq]
  dsimp only [E] at hle'
  nlinarith only [hle']
end PoincareMT.avb
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric MeasureTheory
open scoped Topology ContDiff intervalIntegral
namespace PoincareMT.avb
theorem t2e (X : aW → aW)
    (hX : Qg ℝ 1 X) {r : ℝ} (hr : 0 < r) :
    (∫ z in closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}, ∑ i : Fin 2,
      inner ℝ (fderiv ℝ X z (EuclideanSpace.basisFun (Fin 2) ℝ i))
        (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
      r * (∫ θ in (0 : ℝ)..Real.pi,
        inner ℝ (X (r • Proofs.lT.lO θ)) (Proofs.lT.lO θ)) +
      ∫ s in (0 : ℝ)..r,
        cHk X s Real.pi - cHk X s 0 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let D := fun z => ∑ i : Fin 2, inner ℝ (fderiv ℝ X z (b i)) (b i)
  let polar := fun p : ℝ × ℝ => p.1 • Proofs.lT.lO p.2
  let P : ℝ × ℝ → ℝ := Function.uncurry (c9t X)
  let Q : ℝ × ℝ → ℝ := Function.uncurry (cHk X)
  let K := Icc (0 : ℝ) r ×ˢ Icc (0 : ℝ) Real.pi
  have hK : Qd K := isCompact_Icc.prod isCompact_Icc
  have aA8 : Qg ℝ 1 polar :=
    contDiff_fst.smul ((Proofs.lT.aDi.of_le (by simp)).comp contDiff_snd)
  have hτ : Qg ℝ 1 Proofs.lT.aoc := by
    apply contDiff_euclidean.mpr
    intro i
    fin_cases i
    · exact Real.contDiff_sin.neg
    · exact Real.contDiff_cos
  have hP : Qg ℝ 1 P :=
    contDiff_fst.mul ((hX.comp aA8).inner ℝ
      ((Proofs.lT.aDi.of_le (by simp)).comp contDiff_snd))
  have hQ : Qg ℝ 1 Q := (hX.comp aA8).inner ℝ (hτ.comp contDiff_snd)
  have hD (p : ℝ × ℝ) :
      fderiv ℝ P p (1, 0) + fderiv ℝ Q p (0, 1) = p.1 * D (polar p) := by
    have hPr : fderiv ℝ P p (1, 0) =
        deriv (fun s : ℝ => c9t X s p.2) p.1 := by
      have h := (hP.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1
        ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
      simpa +instances only [P, Function.comp_def, Function.uncurry_apply_pair,
        Prod.eta, id_eq] using! h.deriv.symm
    have hQr : fderiv ℝ Q p (0, 1) =
        deriv (fun t : ℝ => cHk X p.1 t) p.2 := by
      have h := (hQ.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
      simpa +instances only [Q, Function.comp_def, Function.uncurry_apply_pair,
        Prod.eta, id_eq] using! h.deriv.symm
    rw [hPr, hQr, jrV X hX.contDiffAt, jrW]
  have hdiv : Qc (fun p : ℝ × ℝ =>
      fderiv ℝ P p (1, 0) + fderiv ℝ Q p (0, 1)) :=
    ((hP.continuous_fderiv one_ne_zero).clm_apply continuous_const).add
      ((hQ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have jkp : IntegrableOn (fun p : ℝ × ℝ =>
      fderiv ℝ P p (1, 0) + fderiv ℝ Q p (0, 1)) K :=
    hdiv.continuousOn.integrableOn_compact hK
  have ae0E : IntegrableOn (fun p : ℝ × ℝ => p.1 * D (polar p)) K := by
    exact jkp.congr (ae_of_all _ hD)
  have afm := integral2_divergence_prod_of_hasFDerivAt
    P Q (fderiv ℝ P) (fderiv ℝ Q) 0 0 r Real.pi
    hP.continuous.continuousOn hQ.continuous.continuousOn
    (fun p _ => (hP.differentiable one_ne_zero p).hasFDerivAt)
    (fun p _ => (hQ.differentiable one_ne_zero p).hasFDerivAt)
    (by simpa only [uIcc_of_le hr.le, uIcc_of_le Real.pi_pos.le] using jkp)
  have t2f : (∫ z in closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}, D z) =
      ∫ s in (0 : ℝ)..r, ∫ θ in (0 : ℝ)..Real.pi, s * D (polar (s, θ)) := by
    have hh := h5R D 0 r
    simp only [PiLp.zero_apply, aqW.ad2, zero_add] at hh
    rw [hh]
    have hpI : Integrable (fun p : ℝ × ℝ => p.1 * D (polar p))
        ((volume.restrict (Icc (0 : ℝ) r)).prod
          (volume.restrict (Icc (0 : ℝ) Real.pi))) := by
      rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hf := integral_prod (fun p : ℝ × ℝ => p.1 * D (polar p)) hpI
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hf
    rw [hf, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr.le]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le]
  have hid : (∫ s in (0 : ℝ)..r, ∫ θ in (0 : ℝ)..Real.pi, s * D (polar (s, θ))) =
      ∫ s in (0 : ℝ)..r, ∫ θ in (0 : ℝ)..Real.pi,
        fderiv ℝ P (s, θ) (1, 0) + fderiv ℝ Q (s, θ) (0, 1) := by
    apply intervalIntegral.integral_congr
    intro s _
    apply intervalIntegral.integral_congr
    intro θ _
    exact (hD (s, θ)).symm
  change (∫ z in closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}, D z) = _
  rw [t2f, hid, afm]
  simp only [P, Q, Function.uncurry_apply_pair, c9t, zero_mul,
    intervalIntegral.integral_zero, sub_zero, intervalIntegral.integral_const_mul]
  have hqI (t : ℝ) : IntervalIntegrable (fun s => cHk X s t) volume 0 r :=
    (hQ.continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub (hqI Real.pi) (hqI 0)]
  ring
theorem t2g (f test : aW → ℝ)
    (hf : Qg ℝ 1 f) (ht : Qg ℝ 1 test) (i : Fin 2)
    {r : ℝ} (hr : 0 < r) :
    (∫ z in closedBall (0 : aW) r ∩ {z | 0 ≤ z 1},
      fderiv ℝ f z (EuclideanSpace.basisFun (Fin 2) ℝ i) * test z +
        f z * fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
      r * (∫ θ in (0 : ℝ)..Real.pi,
        f (r • Proofs.lT.lO θ) * test (r • Proofs.lT.lO θ) *
          Proofs.lT.lO θ i) +
      ∫ s in (0 : ℝ)..r,
        (f (s • Proofs.lT.lO Real.pi) * test (s • Proofs.lT.lO Real.pi) *
          Proofs.lT.aoc Real.pi i) -
        (f (s • Proofs.lT.lO 0) * test (s • Proofs.lT.lO 0) *
          Proofs.lT.aoc 0 i) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let X := fun z => (f z * test z) • b i
  have hX : Qg ℝ 1 X := (hf.mul ht).smul contDiff_const
  have hdiv (z : aW) :
      (∑ j : Fin 2, inner ℝ (fderiv ℝ X z (b j)) (b j)) =
        fderiv ℝ f z (b i) * test z + f z * fderiv ℝ test z (b i) := by
    have hd := ((hf.differentiable one_ne_zero z).hasFDerivAt.mul
      (ht.differentiable one_ne_zero z).hasFDerivAt).smul_const (b i)
    change HasFDerivAt X _ z at hd
    rw [hd.fderiv]
    simp only [ContinuousLinearMap.smulRight_apply, real_inner_smul_left]
    rw [Finset.sum_eq_single i]
    · simp only [b.inner_eq_one, mul_one, add_apply, smul_apply, smul_eq_mul]
      ring
    · intro j _ hji
      rw [b.inner_eq_zero hji.symm, mul_zero]
    · simp
  have heq := t2e X hX hr
  change (∫ z in closedBall (0 : aW) r ∩ {z | 0 ≤ z 1},
    ∑ j : Fin 2, inner ℝ (fderiv ℝ X z (b j)) (b j)) = _ at heq
  simp_rw [hdiv] at heq
  simpa only [X, cHk, real_inner_smul_left,
    b, EuclideanSpace.basisFun_inner] using heq
end PoincareMT.avb
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric Complex
open scoped Topology ContDiff Matrix.Norms.Elementwise
namespace PoincareMT
private theorem tW6
    (K : Matrix (Fin 2) (Fin 2) ℝ) (hK : K.IsHermitian)
    (φ : ℂ → ℂ) (z : aW) (hφ : DifferentiableAt ℝ φ
      (orthonormalBasisOneI.repr.symm z)) (c : ℝ)
    (hq : ∀ v : ℂ,
      K 0 0 * (fderiv ℝ φ (orthonormalBasisOneI.repr.symm z) v).re ^ 2 +
        2 * K 0 1 * (fderiv ℝ φ (orthonormalBasisOneI.repr.symm z) v).re *
          (fderiv ℝ φ (orthonormalBasisOneI.repr.symm z) v).im +
        K 1 1 * (fderiv ℝ φ (orthonormalBasisOneI.repr.symm z) v).im ^ 2 =
          c * ‖v‖ ^ 2) :
    let Φ := fun w : aW =>
      orthonormalBasisOneI.repr (φ (orthonormalBasisOneI.repr.symm w))
    let B := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ Φ z).toLinearMap
    B.transpose * K * B = c • 1 := by
  let e := orthonormalBasisOneI.repr
  let A := fderiv ℝ φ (e.symm z)
  let Φ := fun w : aW => e (φ (e.symm w))
  let B := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ Φ z).toLinearMap
  have hd := e.toContinuousLinearEquiv.hasFDerivAt.comp z
    (hφ.hasFDerivAt.comp z e.symm.toContinuousLinearEquiv.hasFDerivAt)
  change HasFDerivAt Φ _ z at hd
  have hb (i j : Fin 2) : B i j =
      (e (A (e.symm (EuclideanSpace.basisFun (Fin 2) ℝ j)))) i := by
    simp only [B, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr]
    rw [hd.fderiv]
    rfl
  have h5p : B 0 0 = (A 1).re := by
    rw [hb]
    simp [e, orthonormalBasisOneI_repr_apply, EuclideanSpace.basisFun_apply]
  have tW7 : B 1 0 = (A 1).im := by
    rw [hb]
    simp [e, orthonormalBasisOneI_repr_apply, EuclideanSpace.basisFun_apply]
  have hb01 : B 0 1 = (A I).re := by
    rw [hb]
    simp [e, orthonormalBasisOneI_repr_apply, EuclideanSpace.basisFun_apply]
  have h5q : B 1 1 = (A I).im := by
    rw [hb]
    simp [e, orthonormalBasisOneI_repr_apply, EuclideanSpace.basisFun_apply]
  have h0 := hq 1
  have h1 := hq I
  have h2 := hq (1 + I)
  change K 0 0 * (A 1).re ^ 2 + 2 * K 0 1 * (A 1).re * (A 1).im +
    K 1 1 * (A 1).im ^ 2 = c * ‖(1 : ℂ)‖ ^ 2 at h0
  change K 0 0 * (A I).re ^ 2 + 2 * K 0 1 * (A I).re * (A I).im +
    K 1 1 * (A I).im ^ 2 = c * ‖I‖ ^ 2 at h1
  change K 0 0 * (A (1 + I)).re ^ 2 +
    2 * K 0 1 * (A (1 + I)).re * (A (1 + I)).im +
    K 1 1 * (A (1 + I)).im ^ 2 = c * ‖1 + I‖ ^ 2 at h2
  simp only [norm_one, norm_I, one_pow, mul_one] at h0 h1
  simp only [map_add, add_re, add_im, ← normSq_eq_norm_sq, normSq_apply,
    one_re, one_im, I_re, I_im, add_zero, zero_add] at h2
  have hsym : K 1 0 = K 0 1 := by simpa only [star_trivial] using hK.apply 0 1
  change B.transpose * K * B = c • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
      h5p, tW7, hb01, h5q, hsym] <;>
    nlinarith only [h0, h1, h2]
theorem onU
    (K : aW → Matrix (Fin 2) (Fin 2) ℝ)
    (hK : ContDiff ℝ ∞ K) (hpos : ∀ z, (K z).PosDef) (δ : ℝ)
    (hzero : ∀ᶠ z in 𝓝 (0 : aW), K z = δ • 1)
    (hout : ∀ z, 1 ≤ ‖z‖ → K z = δ • 1) :
    ∃ Φ : aW ≃ₜ aW,
      ContDiff ℝ ∞ (Φ : aW → aW) ∧
      ContDiff ℝ ∞ (Φ.symm : aW → aW) ∧
      (∀ z, ‖Φ z‖ ≤ 1 ↔ ‖z‖ ≤ 1) ∧ (∀ z, ‖Φ z‖ < 1 ↔ ‖z‖ < 1) ∧
      ∀ z ∈ n7, ∃ c : ℝ, 0 < c ∧
        let B := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
            (fderiv ℝ (Φ : aW → aW) z).toLinearMap
        B.transpose * K (Φ z) * B = c • 1 := by
  let e := orthonormalBasisOneI.repr
  have cac : ∀ᶠ z in 𝓝 (0 : ℂ), K (e z) = δ • 1 := by
    have ht : Tendsto e (𝓝 (0 : ℂ)) (𝓝 (0 : aW)) := by
      simpa only [map_zero] using e.continuous.tendsto (0 : ℂ)
    exact ht.eventually hzero
  obtain ⟨φ, hφ, hψ, _, _, hclosed, hopen, hiso⟩ :=
    Complex.tW8 (fun z => K (e z))
      (hK.comp e.toContinuousLinearEquiv.contDiff) (fun z => hpos (e z)) δ cac
      (fun z hz => hout (e z) (by simpa only [e.norm_map] using hz))
  let Φ : aW ≃ₜ aW := e.symm.toHomeomorph.trans (φ.trans e.toHomeomorph)
  have hΦ : ContDiff ℝ ∞ (Φ : aW → aW) :=
    e.toContinuousLinearEquiv.contDiff.comp
      (hφ.comp e.symm.toContinuousLinearEquiv.contDiff)
  have hΨ : ContDiff ℝ ∞ (Φ.symm : aW → aW) :=
    e.toContinuousLinearEquiv.contDiff.comp
      (hψ.comp e.symm.toContinuousLinearEquiv.contDiff)
  refine ⟨Φ, hΦ, hΨ, ?_, ?_, ?_⟩
  · intro z
    change ‖e (φ (e.symm z))‖ ≤ 1 ↔ ‖z‖ ≤ 1
    simpa only [e.norm_map, e.symm.norm_map] using hclosed (e.symm z)
  · intro z
    change ‖e (φ (e.symm z))‖ < 1 ↔ ‖z‖ < 1
    simpa only [e.norm_map, e.symm.norm_map] using hopen (e.symm z)
  · intro z hz
    have hzc : ‖e.symm z‖ ≤ 1 := by
      simpa only [e.symm.norm_map] using mem_closedBall_zero_iff.mp hz
    obtain ⟨c, hc, hq⟩ := hiso (e.symm z) hzc
    exact ⟨c, hc, tW6 (K (Φ z))
      (hpos (Φ z)).isHermitian φ z ((hφ.differentiable (by simp)).differentiableAt) c hq⟩
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric MeasureTheory
open scoped Topology ContDiff SchwartzMap
namespace PoincareMT.atO
open aqW
theorem tXm {M : Type*} {N : ℕ}
    {e : M → Qa ℝ (Fin N)} {U : Set aW}
    (F : atO e U) (x : aW)
    {r ρ K : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hK : 0 ≤ K)
    (hDU : closedBall x r ⊆ U) (P : Qa ℝ (Fin 3) → M)
    {v d : ℝ → Qa ℝ (Fin 3)} {v0 : Qa ℝ (Fin 3)}
    (hv : AbsolutelyContinuousOnInterval v (-Real.pi) Real.pi)
    (hper : v (-Real.pi) = v Real.pi)
    (hg : Qp ℝ 1 (e ∘ P) (ball 0 (2 * ρ)))
    (h0 : v0 ∈ closedBall 0 ρ)
    (hvb : MapsTo v (Icc (-Real.pi) Real.pi) (closedBall 0 ρ))
    (hd : MemLp d 2 (volume.restrict (Icc (-Real.pi) Real.pi)))
    (hinc : ∀ t ∈ Icc (-Real.pi) Real.pi, ∀ u ∈ Icc (-Real.pi) Real.pi,
      v u - v t = ∫ θ in t..u, d θ)
    (hD : ∀ y ∈ closedBall (0 : Qa ℝ (Fin 3)) ρ, ‖fderiv ℝ (e ∘ P) y‖ ≤ K)
    (htrace : (fun θ => P (v θ)) =ᵐ[volume.restrict (Icc (-Real.pi) Real.pi)]
      fun θ => F.value (ad2 x (r, θ)))
    (alh : ∀ (test : 𝓢(aW, ℝ)) (i : Fin 2) (j : Fin N),
      (∫ z in closedBall x r, F.derivative i z j * test z +
        e (F.value z) j * fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
        r * ∫ θ in (-Real.pi)..Real.pi,
          e (F.value (ad2 x (r, θ))) j * test (ad2 x (r, θ)) *
            Proofs.lT.lO θ i) :
    ∃ G : atO e U,
      (∀ z ∈ closedBall x r, G.value z = aYN P r v0 v x z ∧
        ∀ i, G.derivative i z = aTu (e ∘ P) r v0 v d x i z) ∧
      ∀ z ∉ closedBall x r, G.value z = F.value z ∧
        ∀ i, G.derivative i z = F.derivative i z := by
  have hπ : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hvc : Qm v (Icc (-Real.pi) Real.pi) := by
    simpa only [uIcc_of_le hπ] using hv.continuousOn
  have hL := k3s hr hρ hK hvc hg h0 hvb hd hD x
  apply F.onX x r hDU (aYN P r v0 v x)
    (aTu (e ∘ P) r v0 v d x) hL.1 hL.2
  intro test i j
  let L : Qa ℝ (Fin N) →L[ℝ] ℝ := EuclideanSpace.proj j
  calc
    _ = ∫ z in closedBall x r, L (aTu (e ∘ P) r v0 v d x i z) * test z +
        L (aYN (e ∘ P) r v0 v x z) *
          fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
      apply setIntegral_congr_fun isClosed_closedBall.measurableSet
      intro z _
      change test z * _ + _ * e (aYN P r v0 v x z) j =
        aTu (e ∘ P) r v0 v d x i z j * test z +
          e (aYN P r v0 v x z) j * _
      ring
    _ = r * ∫ θ in (-Real.pi)..Real.pi,
        e (P (v θ)) j * test (ad2 x (r, θ)) * Proofs.lT.lO θ i :=
      tWF L hr hρ hK hv hper hg h0 hvb hd hinc hD x test (test.smooth 1) i
    _ = r * ∫ θ in (-Real.pi)..Real.pi,
        e (F.value (ad2 x (r, θ))) j * test (ad2 x (r, θ)) *
          Proofs.lT.lO θ i := by
      congr 1
      apply intervalIntegral.integral_congr_ae_restrict
      rw [uIoc_of_le hπ]
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self htrace]
        with θ hθ
      rw [hθ]
    _ = ∫ z in closedBall x r, F.derivative i z j * test z +
        e (F.value z) j * fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i) :=
      (alh test i j).symm
    _ = _ := by
      apply setIntegral_congr_fun isClosed_closedBall.measurableSet
      intro z _
      ring
end PoincareMT.atO
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology Manifold ContDiff
universe u
namespace PoincareMT
set_option maxHeartbeats 1600000 in
theorem t1X
    {M : Type u} [Qb M] [T2Space M]
    [Qf lQ M] [Qh (𝓡 3) ∞ M] {N : ℕ}
    (g : RiemannianMetric 3 M) (e : M → Qa ℝ (Fin N))
    (he : Qv (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p))
    (compact : Qd (univ : Set M)) {γ : yW (M := M)}
    (D : aok g γ) :
    ∃ G : awE e γ, G.value = D.map ∧
      G.parameter = ⟨D.reparameterization.map, D.reparameterization.continuous_map⟩ ∧
      G.energy g = ∫ z in n7, agl g D.map z := by
  classical
  let mu : Measure aW := volume.restrict n7
  let f := e ∘ D.map
  let B := EuclideanSpace.basisFun (Fin 2) ℝ
  obtain ⟨C, zO⟩ := t1S g e he hinj compact D
  have hscalar (j : Fin N) := tZt
    ((EuclideanSpace.proj j : Qa ℝ (Fin N) →L[ℝ] ℝ).lipschitz.comp_lipschitzOnWith
      zO)
  choose u d b hu hd hb htrace using hscalar
  have hdiff : ∀ᵐ z ∂mu, Qr ℝ f z := by
    filter_upwards [ae_restrict_of_ae D.beY,
      ae_restrict_mem measurableSet_closedBall] with z hz hzs
    exact ((he.mdifferentiableAt (by simp)).comp z (hz hzs)).differentiableAt
  have oR (j : Fin N) (i : Fin 2) : d j i =ᵐ[mu]
      fun z => (fderiv ℝ f z (B i)) j := by
    filter_upwards [hd j i, hdiff] with z hz hdf
    rw [hz]
    have hh := ((EuclideanSpace.proj j : Qa ℝ (Fin N) →L[ℝ] ℝ).hasFDerivAt.comp
      z hdf.hasFDerivAt).fderiv
    change fderiv ℝ ((EuclideanSpace.proj j) ∘ f) z (B i) = _
    rw [hh]
    rfl
  have hf : MemLp f 2 mu := MemLp.of_eval_piLp fun j => (Lp.memLp (u j)).ae_eq (hu j)
  have hdv (i : Fin 2) : MemLp (fun z => fderiv ℝ f z (B i)) 2 mu :=
    MemLp.of_eval_piLp fun j => (Lp.memLp (d j i)).ae_eq (oR j i)
  let U := hf.toLp f
  let V (i : Fin 2) := (hdv i).toLp (fun z => fderiv ℝ f z (B i))
  have hU (j : Fin N) : bmx U j = u j := by
    apply Lp.ext
    filter_upwards [cHp U j, hf.coeFn_toLp, hu j] with z hz hfz huj
    rw [hz, hfz, huj]
    rfl
  have hV (j : Fin N) (i : Fin 2) : bmx (V i) j = d j i := by
    apply Lp.ext
    filter_upwards [cHp (V i) j, (hdv i).coeFn_toLp,
      oR j i] with z hz hvz hdj
    rw [hz, hvz, hdj]
  let β : C(q9, q9) :=
    ⟨D.reparameterization.map, D.reparameterization.continuous_map⟩
  let H : q9 ≃ₜ q9 := {
    toFun := D.reparameterization.map
    invFun := D.reparameterization.inverse
    left_inv := D.reparameterization.tA
    right_inv := D.reparameterization.z7
    continuous_toFun := D.reparameterization.continuous_map
    continuous_invFun := D.reparameterization.bp3 }
  have hβ : czF β := subset_closure ⟨H, rfl⟩
  let Γ (j : Fin N) : C(q9, ℝ) :=
    ⟨fun z => e (γ (β z)) j,
      (EuclideanSpace.proj j).continuous.comp (he.continuous.comp
        (γ.continuous.comp β.continuous))⟩
  choose b0 hb0 using fun j => k4k (Γ j)
  have fq (j : Fin N) : b j = a5q (b0 j) := by
    apply Lp.ext
    filter_upwards [hb j, hb0 j] with t ht h0
    rw [ht, h0]
    change e (D.map (Proofs.lT.lO t)) j =
      e (γ (D.reparameterization.map
        ⟨Proofs.lT.lO t, Proofs.lT.amC t⟩)) j
    rw [D.aBy ⟨Proofs.lT.lO t, Proofs.lT.amC t⟩]
  let G : awE e γ := {
    value := D.map
    bAb := U
    czJ := hf.coeFn_toLp
    derivative := V
    parameter := β
    cZG := hβ
    boundary := b0
    eqq := hb0
    d56 := by
      intro j
      rw [hU j]
      simp_rw [hV j]
      rw [← fq j]
      exact htrace j }
  refine ⟨G, rfl, rfl, ?_⟩
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae D.beY,
    ae_restrict_mem measurableSet_closedBall, ae_all_iff.mpr (fun i => (hdv i).coeFn_toLp)]
      with z hdf hzs hVz
  have hchain (i : Fin 2) : V i z = mfderiv (𝓡 3) (𝓡 N) e (D.map z)
      (mfderiv (𝓡 2) (𝓡 3) D.map z (B i)) := by
    rw [hVz i]
    change fderiv ℝ (e ∘ D.map) z (B i) = _
    rw [← mfderiv_eq_fderiv, mfderiv_comp z (he.mdifferentiableAt (by simp)) (hdf hzs)]
    rfl
  change (1 / 2 : ℝ) * ∑ i, aTv g e (D.map z) (V i z) (V i z) =
    (1 / 2 : ℝ) * ∑ i, g.inner (D.map z)
      (mfderiv (𝓡 2) (𝓡 3) D.map z (B i)) (mfderiv (𝓡 2) (𝓡 3) D.map z (B i))
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [hchain i, jsA g e (D.map z) (hinj (D.map z))]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aKP
local notation "ang" => (fun x : ℝ =>
  (Subtype.mk (Proofs.lT.lO x) (Proofs.lT.amC x) : q9))
variable {P : Type*} [Qk P] [Qw ℝ P]
  {M : Type u} [Qb M] [Qf lQ M]
  [Qh (𝓡 3) ∞ M]
def dPF (Gamma : P → ℝ → yW (M := M))
    (q : M) (w : P × lQ) : lQ :=
  (chartAt lQ q) (qo (Gamma w.1 (w.2 2)) (w.2 0)) -
    (chartAt lQ q) (qo (Gamma w.1 (w.2 2)) (w.2 1))
theorem t8K
    (Gamma : P → ℝ → yW (M := M)) (J : Set ℝ) (d : ℝ) (hJ : IsOpen J)
    (ahj : Qj 𝓘(ℝ, P × (ℝ × ℝ)) (𝓡 3) ∞
      (fun w => qo (Gamma w.1 w.2.2) w.2.1) (ball 0 d ×ˢ (univ ×ˢ J)))
    (q : M) (w : P × lQ) (hp : w.1 ∈ ball 0 d) (ht : w.2 2 ∈ J)
    (hx : qo (Gamma w.1 (w.2 2)) (w.2 0) ∈ (chartAt lQ q).source)
    (hy : qo (Gamma w.1 (w.2 2)) (w.2 1) ∈ (chartAt lQ q).source) :
    Qo ℝ ∞ (dPF Gamma q) w := by
  have hpart (i : Fin 3)
      (hi : qo (Gamma w.1 (w.2 2)) (w.2 i) ∈ (chartAt lQ q).source) :
      Qo ℝ ∞ (fun z : P × lQ =>
        (chartAt lQ q) (qo (Gamma z.1 (z.2 2)) (z.2 i))) w :=
    ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas q) hi).comp w
      (jt3 Gamma J d hJ ahj w hp ht i)).contDiffAt
  exact (hpart 0 hx).sub (hpart 1 hy)
variable [T2Space M] [CompactSpace M]
  {a b : ℝ} {F : bY 3 M (Icc a b)} {J : Set ℝ}
set_option maxHeartbeats 1400000 in
theorem t8L (C : bFj F J)
    (hJ : IsOpen J) (K : Set ℝ) (hK : Qd K) (hKJ : K ⊆ J)
    (rho : ℝ) (jD : 0 < rho) :
    ∃ (k : ℕ) (d : ℝ) (Gamma : (Fin (k * 3) → ℝ) → ℝ → yW (M := M))
        (q : Fin k → M) (O : Set ((Fin (k * 3) → ℝ) × lQ)),
      0 < d ∧ IsOpen O ∧
      Qj 𝓘(ℝ, (Fin (k * 3) → ℝ) × (ℝ × ℝ)) (𝓡 3) ∞
        (fun w => qo (Gamma w.1 w.2.2) w.2.1) (ball 0 d ×ˢ (univ ×ˢ J)) ∧
      (∀ t ∈ J, ∀ x, qo (Gamma 0 t) x = qo (C.loops t) x) ∧
      (∀ z : lQ, z 2 ∈ K → rho ≤ dist (ang (z 0)) (ang (z 1)) →
        qo (C.loops (z 2)) (z 0) = qo (C.loops (z 2)) (z 1) →
          (0, z) ∈ O) ∧
      ∀ w ∈ O, ∃ i : Fin k,
        Qo ℝ 1 (dPF Gamma (q i)) w ∧
        Function.Bijective ((fderiv ℝ (fun p => dPF Gamma (q i) (p, w.2))
          w.1).comp (cQn i)) := by
  classical
  obtain ⟨k, d, beta, dQ, q, U, hd, aam, hbound, aaV, hzero, _hU, hsource, _hQU, hBU,
      hcover⟩ := t8M C hJ K hK hKJ rho jD
  obtain ⟨delta, Gamma, hdelta, _hle, t8N, ahj, hbase⟩ :=
    t8v C d hd beta aam hbound dQ aaV hzero
  let eqO : Fin (k * 3) → M × ℝ → M :=
    fun j => dQ (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  let fJT : Fin (k * 3) → aW → ℝ := fun j => beta (finProdFinEquiv.symm j).1
  let D : Set lQ := {z | z 2 ∈ K ∧ rho ≤ dist (ang (z 0)) (ang (z 1)) ∧
    qo (C.loops (z 2)) (z 0) = qo (C.loops (z 2)) (z 1)}
  have hlocal (z : D) : ∃ (i : Fin k) (V : Set ((Fin (k * 3) → ℝ) × lQ)),
      IsOpen V ∧ (0, z.1) ∈ V ∧ Qp ℝ 1 (dPF Gamma (q i)) V ∧
      ∀ w ∈ V, Function.Bijective
        ((fderiv ℝ (fun p => dPF Gamma (q i) (p, w.2)) w.1).comp
          (cQn i)) := by
    have agL : C.loops (z.1 2) (ang (z.1 0)) = C.loops (z.1 2) (ang (z.1 1)) :=
      ((C.loops (z.1 2)).boundary (ang (z.1 0))).symm.trans
        (z.2.2.2.trans ((C.loops (z.1 2)).boundary (ang (z.1 1))))
    obtain ⟨i, v, hv, h6t⟩ := hcover (dPE z.1) z.2.1 z.2.2.1 agL
    have osg : dPE z.1 = dPE v := h6t.symm
    obtain ⟨_ht, hcx, hcy⟩ := or4 C z.1 v osg
    obtain ⟨_htv, hxv, hyv⟩ := hsource i (0, v) hv
    have hx : qo (C.loops (z.1 2)) (z.1 0) ∈ (chartAt lQ (q i)).source :=
      hcx ▸ hxv
    have hy : qo (C.loops (z.1 2)) (z.1 1) ∈ (chartAt lQ (q i)).source :=
      hcy ▸ hyv
    have dOs : (fun p => cal C (dQ i)
        (fun _ x => beta i (Proofs.lT.lO x)) (List.finRange 3) (q i) (p, z.1)) =
        (fun p => cal C (dQ i)
        (fun _ x => beta i (Proofs.lT.lO x)) (List.finRange 3) (q i) (p, v)) :=
      funext (t8k C (dQ i) (fun _ => beta i)
        (List.finRange 3) (q i) z.1 v osg)
    have kL : Function.Bijective ((fderiv ℝ (fun p => cal C eqO
        (fun j x => fJT j (Proofs.lT.lO x)) (List.finRange (k * 3)) (q i)
          (p, z.1)) 0).comp (cQn i)) := by
      rw [t8s C d hd beta aam hbound dQ aaV hzero i (q i) z.1 hx hy,
        dOs]
      exact hBU i (0, v) hv
    have apA : (fun p => dPF Gamma (q i) (p, z.1)) =ᶠ[𝓝 0]
        (fun p => cal C eqO
          (fun j x => fJT j (Proofs.lT.lO x))
          (List.finRange (k * 3)) (q i) (p, z.1)) := by
      filter_upwards [Metric.ball_mem_nhds (0 : Fin (k * 3) → ℝ) hdelta] with p hp
      simp only [dPF, cal,
        t8N p hp (z.1 2) (hKJ z.2.1), eqO, fJT]
    have aPN : Function.Bijective
        ((fderiv ℝ (fun p => dPF Gamma (q i) (p, z.1)) 0).comp
          (cQn i)) := by
      rw [apA.fderiv_eq]
      exact kL
    have hxG : qo (Gamma 0 (z.1 2)) (z.1 0) ∈ (chartAt lQ (q i)).source := by
      rw [hbase (z.1 2) (hKJ z.2.1)]
      exact hx
    have hyG : qo (Gamma 0 (z.1 2)) (z.1 1) ∈ (chartAt lQ (q i)).source := by
      rw [hbase (z.1 2) (hKJ z.2.1)]
      exact hy
    have hQ := t8K Gamma J delta hJ ahj (q i) (0, z.1)
      (mem_ball_self hdelta) (hKJ z.2.1) hxG hyG
    obtain ⟨V, hV, hzV, hQV, hBV⟩ := t8l i
      (dPF Gamma (q i)) (0, z.1) (hQ.of_le (by simp)) aPN
    exact ⟨i, V, hV, hzV, hQV, hBV⟩
  choose i V hV hzV hQV hBV using hlocal
  refine ⟨k, delta, Gamma, q, ⋃ z : D, V z, hdelta, isOpen_iUnion hV, ahj, hbase, ?_, ?_⟩
  · intro z ht hsep heq
    exact mem_iUnion.mpr ⟨⟨z, ht, hsep, heq⟩, hzV ⟨z, ht, hsep, heq⟩⟩
  · intro w hw
    obtain ⟨z, hz⟩ := mem_iUnion.mp hw
    exact ⟨i z, (hQV z).contDiffAt ((hV z).mem_nhds hz), hBV z w hz⟩
end PoincareMT.aKP
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle intervalIntegral
universe u v
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
theorem tHJ
    (F : bY n M (Icc a b)) (hcompact : Qd (univ : Set M))
    {e : M → W} (he : Qv (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {ρ : W → M}
    (hρ : Qj 𝓘(ℝ, W) (𝓡 n) ∞ ρ U) (hρe : ∀ p, ρ (e p) = p)
    (gamma : ℝ → M) (p8 : Function.Periodic gamma c9)
    (kN : Qv 𝓘(ℝ, ℝ) (𝓡 n) 2 gamma)
    (ajq : ∀ x, jV (n := n) gamma x ≠ 0) :
    ∃ T : ℝ, a < T ∧ T < b ∧ ∃ c : ℝ → ℝ → M,
      akG F c (Icc a T) ∧
      (∀ x, c x a = gamma x) ∧ bom F c (Icc a T) := by
  let L := ∫ x in (0 : ℝ)..c9, oc F (fun y _ => gamma y) a x
  obtain ⟨hL, σ, _hσformula, hσ, _hσinv, _hσzero, a6u, _hσinvpos, fHP,
      _hσinvshift, fH6, axj, d5u, a0A, _hprincipal0, _hrecover⟩ :=
    hT6 F gamma a p8 kN ajq
  let κ := L / c9
  have hκ : 0 < κ := div_pos hL Real.two_pi_pos
  obtain ⟨S, haS, hSb, d, hd, hd0, hi⟩ :=
    tHD F hcompact
      he hU heU hρ hρe hL fH6 axj d5u a0A
  let phi : ℝ → ℝ := fun x => σ x / κ
  have jw : Qg ℝ 2 phi := hσ.div_const κ
  have ohe (x : ℝ) : 0 < deriv phi x := by
    have c7M := ((hσ.differentiable (by norm_num) x).hasDerivAt).div_const κ
    rw [c7M.deriv]
    exact div_pos (a6u x) hκ
  have tHK (x : ℝ) : phi (x + c9) = phi x + c9 := by
    change σ (x + c9) / κ = σ x / κ + c9
    rw [fHP, add_div]
    congr 1
    dsimp only [κ, L]
    field_simp [hL.ne', Real.two_pi_pos.ne']
  have hcancel (x : ℝ) : κ * phi x = σ x := by
    dsimp only [phi]
    field_simp [hκ.ne']
  let T := (a + S) / 2
  have haT : a < T := by dsimp only [T]; linarith only [haS]
  have hTS : T < S := by dsimp only [T]; linarith only [haS]
  have hsub : Icc a T ⊆ Icc a S := Icc_subset_Icc_right hTS.le
  let c := fun x t => d (phi x) t
  have hc : akG F c (Icc a T) :=
    bsM (epL F hd jw ohe tHK) hsub
  have sO (i : ℕ) (t : ℝ) (ht : t ∈ Ioo a S) :
      Qv 𝓘(ℝ, ℝ) ((𝓡 n).prod (𝓡 n)) 1
        (fun y => (⟨d y t, abb F d i t y⟩ : Qz (𝓡 n) M)) := by
    intro x
    have hm : (x, t) ∈ univ ×ˢ interior (Icc a S) :=
      ⟨mem_univ _, by simpa only [interior_Icc] using ht⟩
    have kY5 := ((hi.cG0 i) (x, t) hm).contMDiffAt
      ((isOpen_univ.prod isOpen_interior).mem_nhds hm)
    have w8 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) 1 (fun y : ℝ => (y, t)) x :=
      (contDiffAt_id.prodMk contDiffAt_const).contMDiffAt
    exact kY5.comp x w8
  have nQ (i : ℕ) (t : ℝ) (ht : t ∈ Ioo a S) (x : ℝ) :
      abb F c i t x = abb F d i t (phi x) :=
    jpX F d ((hd.wA_regular t (Ioo_subset_Icc_self ht)).mdifferentiable
      (by norm_num)) (jw.differentiable (by norm_num)) ohe
      (fun y => (b9M F d
        (hd.wA_regular t (Ioo_subset_Icc_self ht))
        (hd.immersed t (Ioo_subset_Icc_self ht)) (phi y)).mdifferentiableAt (by norm_num))
      (fun k y => (sO k t ht (phi y)).mdifferentiableAt (by norm_num)) i x
  let B : ℝ × ℝ → ℝ × ℝ := fun z => (phi z.1, z.2)
  have hB : Qg ℝ 1 B :=
    ((jw.of_le (by norm_num)).comp contDiff_fst).prodMk contDiff_snd
  have hnew (i : ℕ) : Qj 𝓘(ℝ, ℝ × ℝ) ((𝓡 n).prod (𝓡 n)) 1
      (fun z : ℝ × ℝ =>
        (⟨c z.1 z.2, abb F c i z.2 z.1⟩ : Qz (𝓡 n) M))
      (univ ×ˢ Ioo a S) := by
    have hold := hi.cG0 i
    rw [interior_Icc] at hold
    have hcomp := hold.comp (s := univ ×ˢ Ioo a S) (f := B)
      hB.contMDiff.contMDiffOn (fun _ hz => ⟨mem_univ _, hz.2⟩)
    apply hcomp.congr
    intro z hz
    change (⟨c z.1 z.2, abb F c i z.2 z.1⟩ : TangentBundle (𝓡 n) M) =
      (⟨c z.1 z.2, abb F d i z.2 (phi z.1)⟩ : Qz (𝓡 n) M)
    rw [nQ i z.2 hz.2 z.1]
  refine ⟨T, haT, hTS.trans hSb, c, hc, ?_, ?_⟩
  · intro x
    change d (phi x) a = gamma x
    rw [hd0]
    change gamma (σ.symm (κ * phi x)) = gamma x
    rw [hcancel, σ.symm_apply_apply]
  · refine { cG0 := ?_, dOp := ?_ }
    · intro i
      rw [interior_Icc]
      exact (hnew i).mono (prod_mono Subset.rfl
        (fun _ ht => ⟨ht.1, ht.2.trans hTS⟩))
    · intro tau s hat _hts abC i
      exact (hnew i).continuousOn.mono (prod_mono Subset.rfl
        (fun t ht => ⟨hat.trans_le ht.1, (abC ht).2.trans_lt hTS⟩))
theorem kX3 [CompactSpace M]
    (F : bY n M (Icc a b)) (gamma : ℝ → M)
    (p8 : Function.Periodic gamma c9)
    (kN : Qv 𝓘(ℝ, ℝ) (𝓡 n) 2 gamma)
    (ajq : ∀ x, jV (n := n) gamma x ≠ 0) :
    ∃ T : ℝ, a < T ∧ T < b ∧ ∃ c : ℝ → ℝ → M,
      akG F c (Icc a T) ∧
      (∀ x, c x a = gamma x) ∧ bom F c (Icc a T) := by
  let : Nonempty M := ⟨gamma 0⟩
  obtain ⟨N, e, he, hemb, hinj⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 n) (M := M)
  obtain ⟨U, ρ, hU, heU, hρ, hρe, _hmin, _huniq⟩ :=
    czj e hemb he hinj
  exact tHJ F isCompact_univ
    he hU heU hρ hρe gamma p8 kN ajq
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Manifold ContDiff Topology
universe u v w
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {Z : Type w} [MetricSpace Z] [CompactSpace Z]
  {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
open amv
omit [T2Space M] [CompactSpace Z] in
private theorem tGt
    (F : bY n M (Icc a b)) (hab : a < b)
    {e : M → W} (he : Qv (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {ρ : W → M}
    (hρ : Qj 𝓘(ℝ, W) (𝓡 n) ∞ ρ U) (hρe : ∀ p, ρ (e p) = p)
    (gamma : Z → ℝ → M)
    (p8 : ∀ z, Function.Periodic (gamma z) c9)
    (hC2 : ∀ z, Qv 𝓘(ℝ, ℝ) (𝓡 n) 2 (gamma z))
    (ajq : ∀ z x, jV (n := n) (gamma z) x ≠ 0)
    (hzero : Qc (fun p : Z × ℝ => e (gamma p.1 p.2)))
    (fO : Qc (fun p : Z × ℝ => deriv (fun y => e (gamma p.1 y)) p.2))
    (kJ : Qc (fun p : Z × ℝ =>
      deriv (deriv (fun y => e (gamma p.1 y))) p.2)) (z0 : Z) :
    ∃ L : ℝ, 0 < L ∧ ∃ (g : Z → ℝ → M) (m : Z → ℝ) (phi : Z → ℝ → ℝ),
      (∀ z, Function.Periodic (g z) L) ∧
      (∀ z, Qv 𝓘(ℝ, ℝ) (𝓡 n) 2 (g z)) ∧
      (∀ z x, jV (n := n) (g z) x ≠ 0) ∧
      (∀ z x, oc F (fun y _ => g z y) a x = m z) ∧
      Qc m ∧ m z0 = 1 ∧
      Qc (fun z : Z × ℝ => e (g z.1 z.2)) ∧
      Qc (fun z : Z × ℝ => deriv (fun y => e (g z.1 y)) z.2) ∧
      Qc (fun z : Z × ℝ => deriv (deriv (fun y => e (g z.1 y))) z.2) ∧
      (∀ z, Qg ℝ 2 (phi z) ∧ (∀ x, 0 < deriv (phi z) x) ∧
        ∀ x, phi z (x + c9) = phi z x + c9) ∧
      Qc (fun z : Z × ℝ => phi z.1 z.2) ∧
      Qc (fun z : Z × ℝ => deriv (phi z.1) z.2) ∧
      Qc (fun z : Z × ℝ => deriv (deriv (phi z.1)) z.2) ∧
      ∀ z x, g z ((L / c9) * phi z x) = gamma z x := by
  classical
  let mean := fun z =>
    (∫ x in (0 : ℝ)..c9, oc F (fun y _ => gamma z y) a x) / c9
  have acg := tGu F
    (show a ∈ Icc a b from ⟨le_rfl, hab.le⟩) Real.two_pi_pos
    he hU heU hρ hρe gamma p8 hC2 ajq hzero fO kJ
  dsimp only at acg
  obtain ⟨a2D, hmc, phi, jw, bKZ, hX6, hX7,
    _hpsic, _hpsidc, _hpsiddc, hnormal, hq0, hq1, hq2⟩ := acg
  let M0 := mean z0
  have hM0 : 0 < M0 := a2D z0
  let L := c9 * M0
  have hL : 0 < L := mul_pos Real.two_pi_pos hM0
  let gn : Z → ℝ → M := fun z y => gamma z ((phi z).symm y)
  let qn : Z → ℝ → W := fun z y => e (gn z y)
  let g : Z → ℝ → M := fun z y => gn z (y / M0)
  let m : Z → ℝ := fun z => mean z / M0
  have jg (x : ℝ) : Qq (fun y : ℝ => y / M0) (1 / M0) x :=
    (hasDerivAt_id x).div_const M0
  have fcW : 0 < 1 / M0 := one_div_pos.mpr hM0
  have hgn (z : Z) : Qv 𝓘(ℝ, ℝ) (𝓡 n) 2 (gn z) := (hnormal z).2.1
  have cfr (z : Z) : Qg ℝ 2 (qn z) :=
    ((he.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).comp (hgn z)).contDiff
  have cG7 (z : Z) (x : ℝ) : Qq (qn z) (deriv (qn z) x) x :=
    ((cfr z).differentiable (by norm_num) x).hasDerivAt
  have tGv (z : Z) (x : ℝ) : Qq (deriv (qn z))
      (deriv (deriv (qn z)) x) x :=
    (((cfr z).deriv' (n := 1)).differentiable (by norm_num) x).hasDerivAt
  have hg1 (z : Z) (x : ℝ) :
      deriv (fun y => e (g z y)) x = (1 / M0) • deriv (qn z) (x / M0) := by
    have hd := (cG7 z (x / M0)).scomp x (jg x)
    simpa only [Function.comp_def, g, qn] using hd.deriv
  have hg2 (z : Z) (x : ℝ) :
      deriv (deriv (fun y => e (g z y))) x =
        (1 / M0) ^ 2 • deriv (deriv (qn z)) (x / M0) := by
    rw [show deriv (fun y => e (g z y)) =
      (fun y => (1 / M0) • deriv (qn z) (y / M0)) from funext (hg1 z)]
    have hd := ((tGv z (x / M0)).scomp x (jg x)).fun_const_smul (1 / M0)
    simpa only [Function.comp_def, smul_smul, ← pow_two] using hd.deriv
  have hmap : Qc (fun z : Z × ℝ => (z.1, z.2 / M0)) :=
    continuous_fst.prodMk (continuous_snd.div_const M0)
  have fIb : Qc (fun z : Z × ℝ => e (g z.1 z.2)) := hq0.comp hmap
  have kYB : Qc (fun z : Z × ℝ => deriv (fun y => e (g z.1 y)) z.2) := by
    have hs : Qc (fun _ : Z × ℝ => (1 / M0 : ℝ)) := continuous_const
    have hv : Qc (fun z : Z × ℝ => deriv (qn z.1) (z.2 / M0)) := hq1.comp hmap
    exact (hs.smul hv).congr (fun z => (hg1 z.1 z.2).symm)
  have kYC : Qc (fun z : Z × ℝ =>
      deriv (deriv (fun y => e (g z.1 y))) z.2) := by
    have hs : Qc (fun _ : Z × ℝ => (1 / M0 : ℝ) ^ 2) := continuous_const
    have hv : Qc (fun z : Z × ℝ => deriv (deriv (qn z.1)) (z.2 / M0)) :=
      hq2.comp hmap
    exact (hs.smul hv).congr (fun z => (hg2 z.1 z.2).symm)
  refine ⟨L, hL, g, m, fun z x => phi z x, ?_, ?_, ?_, ?_,
    hmc.div_const M0, div_self hM0.ne', fIb, kYB, kYC,
    ?_, bKZ, hX6, hX7, ?_⟩
  · intro z x
    change gn z ((x + L) / M0) = gn z (x / M0)
    have hshift : (x + L) / M0 = x / M0 + c9 := by
      simp only [L, add_div, mul_div_cancel_right₀ _ hM0.ne']
    rw [hshift]
    exact (hnormal z).1 _
  · intro z
    exact (hgn z).comp (contDiff_id.div_const M0).contMDiff
  · intro z x
    rw [b47 ((hgn z).mdifferentiable (by norm_num) _) (jg x)]
    exact smul_ne_zero fcW.ne' ((hnormal z).2.2.1 _)
  · intro z x
    have hs := cr5 F (fun y (_ : ℝ) => gn z y) (t := a) (x := x)
      ((hgn z).mdifferentiable (by norm_num) _) (jg x) fcW.le
    change oc F (fun y (_ : ℝ) => gn z (y / M0)) a x = mean z / M0
    rw [hs, (hnormal z).2.2.2.1]
    change (1 / M0) * mean z = mean z / M0
    ring
  · intro z
    obtain ⟨_hform, hpc, _hpic, _hpzero, hshift, _hishift, hpos⟩ := jw z
    exact ⟨hpc, fun x => (hpos x).1, hshift⟩
  · intro z x
    have aaS : L / c9 = M0 := mul_div_cancel_left₀ M0 Real.two_pi_pos.ne'
    change gamma z ((phi z).symm (((L / c9) * phi z x) / M0)) = gamma z x
    rw [aaS, mul_div_cancel_left₀ _ hM0.ne', (phi z).symm_apply_apply]
omit [Fintype ι] in
private theorem jpU
    {P : Type w} [Qb P] {L : ℝ} [Fact (0 < L)]
    (f : P → ℝ → W) (hf : Qc (fun z : P × ℝ => f z.1 z.2))
    (p8 : ∀ p, Function.Periodic (f p) L) :
    ∃ Q : P → C(Qe L, W), Qc Q ∧
      ∀ p (x : ℝ), Q p (x : Qe L) = f p x := by
  let Q : P → C(Qe L, W) := fun p => ⟨(p8 p).lift,
    (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples L)).continuous_iff.mpr
      (hf.comp (continuous_const.prodMk continuous_id))⟩
  have hrep (p : P) (x : ℝ) : Q p (x : Qe L) = f p x := by
    change (p8 p).lift (x : AddCircle L) = f p x
    exact Function.Periodic.lift_coe (p8 p) x
  refine ⟨Q, ?_, hrep⟩
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hquot : IsOpenQuotientMap (fun z : P × ℝ => (z.1, (z.2 : Qe L))) :=
    IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
  apply hquot.continuous_comp_iff.mp
  simpa only [Function.comp_def, Function.uncurry, hrep] using hf
private theorem tGw
    {L : ℝ} [Fact (0 < L)]
    (F : bY n M (Icc a b)) (hab : a < b)
    (hcompact : Qd (univ : Set M))
    {e : M → W} (he : Qv (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {ρ : W → M}
    (hρ : Qj 𝓘(ℝ, W) (𝓡 n) ∞ ρ U) (hρe : ∀ p, ρ (e p) = p)
    (g : Z → ℝ → M) (p8 : ∀ z, Function.Periodic (g z) L)
    (hC2 : ∀ z, Qv 𝓘(ℝ, ℝ) (𝓡 n) 2 (g z))
    (ajq : ∀ z x, jV (n := n) (g z) x ≠ 0)
    (Q : Z → ((C(Qe L, W) × C(Qe L, W)) × C(Qe L, W)) × ℝ)
    (hQ : Qc Q)
    (qO : ∀ z (x : ℝ), (Q z).1.1.1 (x : Qe L) = e (g z x) ∧
      (Q z).1.1.2 (x : Qe L) = deriv (fun y => e (g z y)) x ∧
      (Q z).1.2 (x : Qe L) = deriv (deriv (fun y => e (g z y))) x)
    (oM : ∀ z x, oc F (fun y _ => g z y) a x = (Q z).2)
    (z0 : Z) (hcenter : (Q z0).2 = 1) :
    ∃ N : Set Z, IsClosed N ∧ z0 ∈ interior N ∧
      ∃ T : ℝ, a < T ∧ T ≤ b ∧ ∃ d : N → ℝ → ℝ → M,
        (∀ z, akG F (d z) (Icc a T)) ∧
        (∀ z x, d z x a = g z ((L / c9) * x)) ∧
        Qc (fun z : (N × ℝ) × Icc a T => e (d z.1.1 z.1.2 z.2)) ∧
        Qc (fun z : (N × ℝ) × Icc a T =>
          deriv (fun x => e (d z.1.1 x z.2)) z.1.2) ∧
        Qc (fun z : (N × ℝ) × Icc a T =>
          deriv (deriv (fun x => e (d z.1.1 x z.2))) z.1.2) := by
  classical
  let X := C(Qe L, W)
  let J := ((X × X) × X) × ℝ
  let SV := State ((ℤ × Fin 2) × ι)
  let eps : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have oQ (j : ℕ) : 0 < eps j := by dsimp only [eps]; positivity
  have bfj : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨A, N, hN, hzN, T, hT, bLs, hT1, B, u, P, R0,
      hB, _hcenterB, htrace, _hKcompact, hAK, dON, fcV, grB,
      kYA, tGx, bIh, dzi, _hPnear, a38, hR0,
      csc, _hqc, _hqxc, b9K, ajO, cG6, kYz⟩ :=
    tGn F he hU heU hρ hρe g p8 hC2 ajq Q hQ
      qO oM z0 hcenter
      (show 0 < (b - a) / 2 by linarith only [hab])
      (show (b - a) / 2 < b - a by linarith only [hab]) eps oQ bfj
  let K : Set J := Q '' N ∪ ⋃ j, (P j : Set J)
  let I := Σ j : ℕ, {p : J // p ∈ P j}
  let tuple : I → J := fun i => i.2.1
  obtain ⟨p0, hp0⟩ := bIh 0
  let : Nonempty I := ⟨⟨0, p0, hp0⟩⟩
  have hpK (i : I) : tuple i ∈ K := Or.inr (mem_iUnion.mpr ⟨i.1, i.2.2⟩)
  have hzK (z : N) : Q z ∈ K := Or.inl ⟨z, z.2, rfl⟩
  have hAB (p : J) (hp : p ∈ K) : A p ∈ B := hAK ⟨p, hp, rfl⟩
  let q : J → ℝ → ℝ → W := fun p =>
    bOL (L := L) hT.le (A p) (u (A p))
  have hzero (p : J) (hp : p ∈ K) (x : ℝ) : q p 0 x = p.1.1.1 (x : Qe L) :=
    (ajO (A p) (hAB p hp) x).trans (congrArg Prod.fst (tGx p hp _))
  have fO (p : J) (hp : p ∈ K) (x : ℝ) :
      deriv (fun y : ℝ => p.1.1.1 (y : Qe L)) x = p.1.1.2 (x : Qe L) :=
    (fcV p hp x).1.deriv
  have kJ (p : J) (hp : p ∈ K) (x : ℝ) :
      deriv (deriv (fun y : ℝ => p.1.1.1 (y : Qe L))) x = p.1.2 (x : Qe L) := by
    rw [show deriv (fun y : ℝ => p.1.1.1 (y : AddCircle L)) =
      (fun y : ℝ => p.1.1.2 (y : AddCircle L)) from funext (fO p hp)]
    exact (fcV p hp x).2.deriv
  have an1 (i : I) := kYz (A (tuple i)) (hAB _ (hpK i))
    ((dzi i.1 _ i.2.2).2.contDiffAt)
  have nT (i : I) (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) :
      q (tuple i) t x = e (ρ (q (tuple i) t x)) := by
    apply (an1 i).2.2.2 _ t ht x
    intro y
    change q (tuple i) 0 y = e (ρ (q (tuple i) 0 y))
    rw [hzero _ (hpK i)]
    exact (grB _ (hpK i) y).2.1.symm
  have htime (i : I) : ∀ t ∈ Ioo 0 T, ∀ x, Qq (fun s => q (tuple i) s x)
      (awC F ρ (a + t) (q (tuple i) t x) (deriv (q (tuple i) t) x) •
        deriv (deriv (q (tuple i) t)) x +
        aHn F e ρ (a + t) (q (tuple i) t x) (deriv (q (tuple i) t) x)) t := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using (an1 i).2.2.1
  have bHF (i : I) (x : ℝ) :
      oc F (fun y _ => ρ (q (tuple i) 0 y)) a x = (tuple i).2 := by
    rw [d5e F
      (d := fun y (_ : ℝ) => ρ ((tuple i).1.1.1 (y : AddCircle L)))
      (fun y => congrArg ρ (hzero _ (hpK i) y))]
    exact kYA _ (hpK i) x
  let κ := L / c9
  have hκ : 0 < κ := div_pos (Fact.out : 0 < L) Real.two_pi_pos
  have z5 (i : I) (x : ℝ) : abB F
      (fun y (_ : ℝ) => ρ (q (tuple i) 0 (κ * y))) a x ≤ R0 := by
    rw [fH7 F
      (d := fun y (_ : ℝ) => ρ ((tuple i).1.1.1 ((κ * y : ℝ) : AddCircle L)))
      (fun y => congrArg ρ (hzero _ (hpK i) (κ * y)))]
    exact csc _ (hpK i) κ hκ x
  obtain ⟨psi, hnormal, _hinitspeed, _hspeedband, delta, hdelta, csb,
      grC, tGy, R, J1, hR, hJ1, hcap, nQ⟩ :=
    tGh F hcompact he hU heU hρ hρe
      (Fact.out : 0 < L) hT hT1 (by linarith only [bLs, hab])
      (fun i => q (tuple i)) (fun i => (an1 i).1)
      (fun i t _ => b9K (A (tuple i)) (hAB _ (hpK i)) t)
      (fun i => cG6 (A (tuple i)) (hAB _ (hpK i))) nT htime
      (fun i => (tuple i).2) (fun i => ⟨(dON _ (hpK i)).1.le, (dON _ (hpK i)).2.le⟩)
      bHF (show 0 ≤ R0 from (by norm_num : (0 : ℝ) ≤ 1).trans hR0) z5
  let cn : I → ℝ → ℝ → M := fun i x t =>
    ρ (q (tuple i) (t - a) (psi i (t - a) (κ * x)))
  have hcn (i : I) : bxP F (cn i) (Icc a (a + T / 4)) :=
    (hnormal i).2.2.2.2.2.2.1
  have tGz (i : I) : Qj 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞
      (fun z : ℝ × ℝ => cn i z.1 z.2) (univ ×ˢ Icc a (a + T / 4)) :=
    (hnormal i).2.2.2.2.2.2.2.2
  have haD : a < a + delta := by linarith only [hdelta]
  have ogO : Icc a (a + delta) ⊆ Icc a (a + T / 4) :=
    Icc_subset_Icc_right (by linarith only [csb, hdelta])
  have ogP : Icc a (a + 2 * delta) ⊆ Icc a (a + T / 4) :=
    Icc_subset_Icc_right csb
  have hds : delta ≤ T / 4 := by linarith only [csb, hdelta]
  have hdT : delta ≤ T := by linarith only [hds, hT]
  have hsub (t : ℝ) (ht : t ∈ Icc 0 delta) : t ∈ Icc 0 T :=
    ⟨ht.1, ht.2.trans hdT⟩
  have csd (t : ℝ) (ht : t ∈ Icc 0 delta) : t ∈ Icc 0 (T / 4) :=
    ⟨ht.1, ht.2.trans hds⟩
  let : Fact (0 < c9) := ⟨Real.two_pi_pos⟩
  let CP := C(Icc a (a + delta), C(AddCircle c9, W))
  let Y := (CP × CP) × CP
  have cZn {f : ℝ → W} (hf : Function.Periodic f c9) :
      Function.Periodic (deriv f) c9 := by
    intro x
    rw [← deriv_comp_add_const]
    exact congrArg (fun f : ℝ → W => deriv f x) (funext hf)
  have bundle (f : ℝ → ℝ → W)
      (hf : ContinuousOn (Function.uncurry f) (Icc a (a + delta) ×ˢ univ))
      (hp : ∀ t ∈ Icc a (a + delta), Function.Periodic (f t) c9) :
      ∃ A : CP, ∀ (t : Icc a (a + delta)) (x : ℝ),
        A t (x : Qe c9) = f t x := by
    obtain ⟨A, hA, hrep⟩ := jpU
      (fun (t : Icc a (a + delta)) x => f t x)
      (hf.comp_continuous (continuous_subtype_val.prodMap continuous_id)
        (fun z => ⟨z.1.2, mem_univ _⟩)) (fun t => hp t t.2)
    exact ⟨⟨A, hA⟩, hrep⟩
  have tGA (i : I) : ∃ A0 A1 A2 : CP, ∀ (t : Icc a (a + delta)) (x : ℝ),
      A0 t (x : Qe c9) = e (cn i x t) ∧
      A1 t (x : Qe c9) = deriv (fun y => e (cn i y t)) x ∧
      A2 t (x : Qe c9) = deriv (deriv (fun y => e (cn i y t))) x := by
    let f : ℝ → ℝ → W := fun t x => e (cn i x t)
    have z8 : Qp ℝ ∞ (fun z : ℝ × ℝ => e (cn i z.1 z.2))
        (univ ×ˢ Icc a (a + T / 4)) :=
      (he.comp_contMDiffOn (tGz i)).contDiffOn
    have hswap : Qg ℝ ∞ (fun z : ℝ × ℝ => (z.2, z.1)) :=
      contDiff_snd.prodMk contDiff_fst
    have hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Icc a (a + delta) ×ˢ univ) :=
      z8.comp (f := fun z : ℝ × ℝ => (z.2, z.1)) hswap.contDiffOn
        (fun z hz => ⟨mem_univ _, ogO hz.1⟩)
    have hf1 : Qp ℝ ∞ (fun z : ℝ × ℝ => deriv (f z.1) z.2)
        (Icc a (a + delta) ×ˢ univ) :=
      eLc (uniqueDiffOn_Icc haD) (by simp) hf
    have hf2 : Qp ℝ ∞ (fun z : ℝ × ℝ => deriv (deriv (f z.1)) z.2)
        (Icc a (a + delta) ×ˢ univ) :=
      eLc (q := fun t => deriv (f t))
        (m := ∞) (n := ∞) (uniqueDiffOn_Icc haD) (by simp) hf1
    have hp (t : ℝ) (ht : t ∈ Icc a (a + delta)) : Function.Periodic (f t) c9 :=
      fun x => congrArg e ((hcn i).1.periodic t (ogO ht) x)
    obtain ⟨A0, h0⟩ := bundle f hf.continuousOn hp
    obtain ⟨A1, h1⟩ := bundle (fun t => deriv (f t)) hf1.continuousOn
      (fun t ht => cZn (hp t ht))
    obtain ⟨A2, h2⟩ := bundle (fun t => deriv (deriv (f t))) hf2.continuousOn
      (fun t ht => cZn (cZn (hp t ht)))
    exact ⟨A0, A1, A2, fun t x => ⟨h0 t x, h1 t x, h2 t x⟩⟩
  choose f0 f1 f2 hfp using tGA
  let fp : I → Y := fun i => ((f0 i, f1 i), f2 i)
  let lambda := fun p : (ℤ × Fin 2) × ι => aTn L p.1
  let V := fun z : SV => avR lambda z hT.le (u z)
  let inc : C(Icc (0 : ℝ) delta, Icc (0 : ℝ) T) :=
    ⟨fun t => ⟨t, hsub t t.2⟩, continuous_subtype_val.subtype_mk _⟩
  let VP := fun p : J => (V (A p)).comp inc
  let E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm
  let jet := fun (z : SV) (x : Qe L) =>
    (E (akB (L := L) 1 0 (by omega) z x),
      E (akB (L := L) 1 1 (by omega) z x))
  have aWj (p : J) (t : Icc (0 : ℝ) delta) (x : ℝ) :
      jet (VP p t) (x : Qe L) = (q p t x, deriv (q p t) x) := by
    have r8 : projIcc 0 T hT.le (t : ℝ) = inc t := projIcc_of_mem hT.le (hsub t t.2)
    apply Prod.ext
    · change _ = bOL (L := L) hT.le (A p) (u (A p)) t x
      simp only [bOL, r8]
      rfl
    · have hd := (grf (L := L) hT.le (A p) (u (A p))).2.2.2 t x
      rw [r8] at hd
      exact hd.deriv.symm
  have ogQ (z : N) (ii : ℕ → I)
      (hi : Tendsto (fun j => tuple (ii j)) atTop (𝓝 (Q z))) :
      ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ d : ℝ → ℝ → M,
        akG F d (Icc a (a + delta)) ∧
        (∀ x, d x a = g z (κ * x)) ∧ ∃ G : Y,
          Tendsto (fun j => fp (ii (sigma j))) atTop (𝓝 G) ∧
          ∀ (t : Icc a (a + delta)) (x : ℝ),
            G.1.1 t (x : Qe c9) = e (d x t) ∧
            G.1.2 t (x : Qe c9) = deriv (fun y => e (d y t)) x ∧
            G.2 t (x : Qe c9) = deriv (deriv (fun y => e (d y t))) x := by
    have bB3 := A.continuous.continuousAt.tendsto.comp hi
    have abf := (htrace.continuousOn.continuousAt (hB.mem_nhds (hAB _ (hzK z)))).tendsto.comp
      bB3
    have hVP : Tendsto (fun j => VP (tuple (ii j))) atTop (𝓝 (VP (Q z))) :=
      (inc.continuous_precomp.tendsto (V (A (Q z)))).comp abf
    have dOw := (continuous_fst.fst.fst.tendsto (Q z)).comp hi
    have hX8 := (continuous_fst.fst.snd.tendsto (Q z)).comp hi
    have tGB := (continuous_fst.snd.tendsto (Q z)).comp hi
    have oC : ∀ r > 0, ∃ N0 : ℕ, ∀ j ≥ N0, ∀ x : ℝ,
        ‖q (tuple (ii j)) 0 x - (Q z).1.1.1 (x : Qe L)‖ < r ∧
        ‖deriv (q (tuple (ii j)) 0) x -
          deriv (fun y : ℝ => (Q z).1.1.1 (y : Qe L)) x‖ < r ∧
        ‖deriv (deriv (q (tuple (ii j)) 0)) x -
          deriv (deriv (fun y : ℝ => (Q z).1.1.1 (y : Qe L))) x‖ < r := by
      intro r hr
      obtain ⟨N0, hN0⟩ := eventually_atTop.mp
        ((Metric.tendsto_nhds.mp dOw r hr).and
          ((Metric.tendsto_nhds.mp hX8 r hr).and (Metric.tendsto_nhds.mp tGB r hr)))
      refine ⟨N0, fun j hj x => ?_⟩
      have heq : q (tuple (ii j)) 0 =
          fun y : ℝ => (tuple (ii j)).1.1.1 (y : Qe L) :=
        funext (hzero _ (hpK (ii j)))
      rw [heq, fO _ (hpK (ii j)), fO _ (hzK z),
        kJ _ (hpK (ii j)), kJ _ (hzK z)]
      simpa only [dist_eq_norm] using
        And.intro ((ContinuousMap.dist_apply_le_dist
          (f := (tuple (ii j)).1.1.1) (g := (Q z).1.1.1) (x : Qe L)).trans_lt
            (hN0 j hj).1)
          (And.intro ((ContinuousMap.dist_apply_le_dist
            (f := (tuple (ii j)).1.1.2) (g := (Q z).1.1.2) (x : Qe L)).trans_lt
              (hN0 j hj).2.1)
            ((ContinuousMap.dist_apply_le_dist
              (f := (tuple (ii j)).1.2) (g := (Q z).1.2) (x : Qe L)).trans_lt
                (hN0 j hj).2.2))
    have hf : Qg ℝ 2 (fun x : ℝ => (Q z).1.1.1 (x : Qe L)) := by
      have heq : (fun x : ℝ => (Q z).1.1.1 (x : Qe L)) = fun x => e (g z x) :=
        funext fun x => (qO z x).1
      rw [heq]
      exact ((he.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).comp (hC2 z)).contDiff
    have aMf (i : I) : bxP F (cn i) (Icc a (a + 2 * delta)) :=
      ⟨bsM (hcn i).1 ogP,
        (hcn i).2.mono (prod_mono Subset.rfl (interior_mono ogP))⟩
    obtain ⟨sigma, oO, d, hd, hd0, _hdspeed, A0, A1, A2, G0, G1, G2,
        hA0, hA1, hA2, d5n, cfa, _huniform⟩ :=
      tD1 F hcompact hdelta tGy grC hR hJ1
        he hU heU hρ hρe (fun j => VP (tuple (ii j))) (VP (Q z)) hVP
        (fun j => q (tuple (ii j)))
        (fun j => (an1 (ii j)).1.mono (prod_mono (Icc_subset_Icc_right hdT) Subset.rfl))
        (fun j t => ((an1 (ii j)).2.1 (inc t)).differentiableAt (by simp))
        (fun j => psi (ii j))
        (fun j => ((hnormal (ii j)).2.2.1.of_le
          (ENat.natCast_le_of_coe_top_le_withTop le_rfl 1)).mono
            (prod_mono (Icc_subset_Icc_right hds) Subset.rfl))
        (fun j t ht => (hnormal (ii j)).2.1 t (csd t ht))
        (fun j => (hnormal (ii j)).1)
        (fun j t ht => (hnormal (ii j)).2.2.2.2.1 t (csd t ht))
        (fun j t ht x => ((hnormal (ii j)).2.2.2.1 t
          (csd t (Ioo_subset_Icc_self ht)) x).hasDerivAt
            (Icc_mem_nhds ht.1 (ht.2.trans_le hds)))
        (fun j => (tuple (ii j)).2) (Q z).2
        (fun j => ⟨(dON _ (hpK (ii j))).1.le, (dON _ (hpK (ii j))).2.le⟩)
        ⟨(dON _ (hzK z)).1.le, (dON _ (hzK z)).2.le⟩
        ((continuous_snd.tendsto (Q z)).comp hi) (fun j => bHF (ii j))
        (Q z).1.1.1 hf oC
        (fun j => aWj (tuple (ii j)))
        (fun j t => cG6 (A (tuple (ii j))) (hAB _ (hpK (ii j))) t (hsub t t.2))
        (fun j t => nT (ii j) t (hsub t t.2))
        (by
          intro t x
          obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
          change (jet (VP (Q z) t) (y : AddCircle L)).1 ∈ U ∧
            mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (jet (VP (Q z) t) (y : Qe L)).1
              (jet (VP (Q z) t) (y : Qe L)).2 ≠ 0
          erw [aWj]
          exact cG6 (A (Q z)) (hAB _ (hzK z)) t (hsub t t.2) y)
        (fun x => (congrArg Prod.fst (aWj (Q z) _ x)).trans (hzero _ (hzK z) x))
        (fun j => aMf (ii j)) (fun j => hcap (ii j)) (fun j => nQ (ii j))
    have heq0 : (fun j => f0 (ii (sigma j))) = A0 := by
      funext j
      apply ContinuousMap.ext
      intro t
      apply ContinuousMap.ext
      intro y
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
      exact (hfp _ t x).1.trans (d5n j t x).1.symm
    have heq1 : (fun j => f1 (ii (sigma j))) = A1 := by
      funext j
      apply ContinuousMap.ext
      intro t
      apply ContinuousMap.ext
      intro y
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
      exact (hfp _ t x).2.1.trans (d5n j t x).2.1.symm
    have heq2 : (fun j => f2 (ii (sigma j))) = A2 := by
      funext j
      apply ContinuousMap.ext
      intro t
      apply ContinuousMap.ext
      intro y
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
      exact (hfp _ t x).2.2.trans (d5n j t x).2.2.symm
    refine ⟨sigma, oO, d, hd, ?_, ((G0, G1), G2), ?_, cfa⟩
    · intro x
      rw [hd0, (qO z (κ * x)).1, hρe]
    · have h0 : Tendsto (fun j => f0 (ii (sigma j))) atTop (𝓝 G0) := heq0.symm ▸ hA0
      have h1 : Tendsto (fun j => f1 (ii (sigma j))) atTop (𝓝 G1) := heq1.symm ▸ hA1
      have h2 : Tendsto (fun j => f2 (ii (sigma j))) atTop (𝓝 G2) := heq2.symm ▸ hA2
      exact (h0.prodMk_nhds h1).prodMk_nhds h2
  have members (z : N) : ∃ d : ℝ → ℝ → M,
      akG F d (Icc a (a + delta)) ∧
      (∀ x, d x a = g z (κ * x)) ∧ ∃ G : Y,
        (∀ (t : Icc a (a + delta)) (x : ℝ),
          G.1.1 t (x : Qe c9) = e (d x t) ∧
          G.1.2 t (x : Qe c9) = deriv (fun y => e (d y t)) x ∧
          G.2 t (x : Qe c9) = deriv (deriv (fun y => e (d y t))) x) ∧
        ∃ ii : ℕ → I, Tendsto (fun j => tuple (ii j)) atTop (𝓝 (Q z)) ∧
          Tendsto (fun j => fp (ii j)) atTop (𝓝 G) := by
    choose p hp iJ using fun j => a38 j z z.2
    let ii : ℕ → I := fun j => ⟨j, p j, hp j⟩
    have hi : Tendsto (fun j => tuple (ii j)) atTop (𝓝 (Q z)) := by
      apply Metric.tendsto_nhds.mpr
      intro r hr
      filter_upwards [bfj.eventually (gt_mem_nhds hr)] with j hj
      exact (iJ j).trans hj
    obtain ⟨sigma, oO, d, hd, hd0, G, hG, hrep⟩ := ogQ z ii hi
    exact ⟨d, hd, hd0, G, hrep, fun j => ii (sigma j), hi.comp oO.tendsto_atTop, hG⟩
  choose d hd hd0 G cfa akM using members
  have hX9 (z : N) (ii : ℕ → I)
      (hi : Tendsto (fun j => tuple (ii j)) atTop (𝓝 (Q z))) :
      ∃ sigma : ℕ → ℕ, StrictMono sigma ∧
        Tendsto (fun j => fp (ii (sigma j))) atTop (𝓝 (G z)) := by
    obtain ⟨sigma, oO, d', hd', cGw, G', hG', cP0⟩ := ogQ z ii hi
    have heq := fH5 F hcompact hd' (hd z)
      (fun x => (cGw x).trans (hd0 z x).symm)
    have sO (t : Icc a (a + delta)) :
        (fun x => e (d' x t)) = fun x => e (d z x t) :=
      funext fun x => congrArg e (heq t t.2 x)
    have aQ4 : G' = G z := by
      apply Prod.ext
      · apply Prod.ext
        · ext t y
          obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
          rw [(cP0 t x).1, (cfa z t x).1, heq t t.2 x]
        · ext t y
          obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
          rw [(cP0 t x).2.1, (cfa z t x).2.1, sO]
      · ext t y
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
        rw [(cP0 t x).2.2, (cfa z t x).2.2, sO]
    exact ⟨sigma, oO, aQ4 ▸ hG'⟩
  have hGc : Qc G := tGC
    (fun z : N => Q z) (hQ.comp continuous_subtype_val) tuple fp G akM hX9
  have kYD (A : N → CP) (hA : Qc A) :
      Continuous (fun z : (N × ℝ) × Icc a (a + delta) =>
        A z.1.1 z.2 (z.1.2 : Qe c9)) :=
    ((hA.comp continuous_fst.fst).eval continuous_snd).eval
      ((AddCircle.continuous_mk' c9).comp continuous_fst.snd)
  exact ⟨N, hN, hzN, a + delta, haD, (by linarith only [grC, hdelta]), d, hd, hd0,
    (kYD _ hGc.fst.fst).congr (fun z => (cfa z.1.1 z.2 z.1.2).1),
    (kYD _ hGc.fst.snd).congr (fun z => (cfa z.1.1 z.2 z.1.2).2.1),
    (kYD _ hGc.snd).congr (fun z => (cfa z.1.1 z.2 z.1.2).2.2)⟩
theorem tGD
    (F : bY n M (Icc a b)) (hab : a < b)
    (hcompact : Qd (univ : Set M))
    {e : M → W} (he : Qv (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {ρ : W → M}
    (hρ : Qj 𝓘(ℝ, W) (𝓡 n) ∞ ρ U) (hρe : ∀ p, ρ (e p) = p)
    (gamma : Z → ℝ → M)
    (p8 : ∀ z, Function.Periodic (gamma z) c9)
    (hC2 : ∀ z, Qv 𝓘(ℝ, ℝ) (𝓡 n) 2 (gamma z))
    (ajq : ∀ z x, jV (n := n) (gamma z) x ≠ 0)
    (hzero : Qc (fun p : Z × ℝ => e (gamma p.1 p.2)))
    (fO : Qc (fun p : Z × ℝ =>
      deriv (fun y => e (gamma p.1 y)) p.2))
    (kJ : Qc (fun p : Z × ℝ =>
      deriv (deriv (fun y => e (gamma p.1 y))) p.2))
    (z0 : Z) :
    ∃ N : Set Z, IsClosed N ∧ z0 ∈ interior N ∧
      ∃ T : ℝ, a < T ∧ T ≤ b ∧ ∃ c : N → ℝ → ℝ → M,
        (∀ z, akG F (c z) (Icc a T)) ∧
        (∀ z x, c z x a = gamma z x) ∧
        Qc (fun z : (N × ℝ) × Icc a T => e (c z.1.1 z.1.2 z.2)) ∧
        Qc (fun z : (N × ℝ) × Icc a T =>
          deriv (fun x => e (c z.1.1 x z.2)) z.1.2) ∧
        Qc (fun z : (N × ℝ) × Icc a T =>
          deriv (deriv (fun x => e (c z.1.1 x z.2))) z.1.2) := by
  classical
  obtain ⟨L, hL, g, m, phi, hgp, ogR, hgi, jpV, hmc, tGE,
      fIb, kYB, kYC, jw, bKZ, hX6, hX7, b0v⟩ :=
    tGt F hab he hU heU hρ hρe gamma
      p8 hC2 ajq hzero fO kJ z0
  let : Fact (0 < L) := ⟨hL⟩
  let f : Z → ℝ → W := fun z x => e (g z x)
  have hf (z : Z) : Qg ℝ 2 (f z) :=
    ((he.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).comp (ogR z)).contDiff
  have hfp (z : Z) : Function.Periodic (f z) L := fun x => congrArg e (hgp z x)
  have ogS (z : Z) : Function.Periodic (deriv (f z)) L :=
    (hfp z).a2J ((hf z).differentiable (by norm_num))
  have tGF (z : Z) : Function.Periodic (deriv (deriv (f z))) L :=
    (ogS z).a2J (((hf z).deriv' (n := 1)).differentiable (by norm_num))
  obtain ⟨Q0, hQ0, kYE⟩ := jpU f fIb hfp
  obtain ⟨Q1, hQ1, tGG⟩ := jpU
    (fun z => deriv (f z)) kYB ogS
  obtain ⟨Q2, hQ2, tGH⟩ := jpU
    (fun z => deriv (deriv (f z))) kYC tGF
  let Q := fun z => (((Q0 z, Q1 z), Q2 z), m z)
  have hQ : Qc Q := ((hQ0.prodMk hQ1).prodMk hQ2).prodMk hmc
  obtain ⟨N, hN, hzN, T, haT, hTb, d, hd, hd0, hD0, hD1, hD2⟩ :=
    tGw F hab hcompact he hU heU hρ hρe g hgp ogR hgi Q hQ
      (fun z x => ⟨kYE z x, tGG z x, tGH z x⟩) jpV z0 tGE
  let c : N → ℝ → ℝ → M := fun z x t => d z (phi z x) t
  have hc (z : N) : akG F (c z) (Icc a T) :=
    epL F (hd z) (jw z).1 (jw z).2.1 (jw z).2.2
  have d5a (z : Z) (x : ℝ) : Qq (phi z) (deriv (phi z) x) x :=
    (((jw z).1.differentiable (by norm_num)) x).hasDerivAt
  have tGI (z : Z) (x : ℝ) :
      Qq (deriv (phi z)) (deriv (deriv (phi z)) x) x :=
    ((((jw z).1.deriv' (n := 1)).differentiable (by norm_num)) x).hasDerivAt
  have hreg (z : N) (t : Icc a T) : Qg ℝ 2 (fun x => e (d z x t)) :=
    ((he.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).comp
      ((hd z).wA_regular t t.2)).contDiff
  have hder (z : N) (t : Icc a T) (x : ℝ) :
      Qq (fun y => e (d z y t)) (deriv (fun y => e (d z y t)) x) x :=
    ((hreg z t).differentiable (by norm_num) x).hasDerivAt
  have eIO (z : N) (t : Icc a T) (x : ℝ) : Qq
      (deriv (fun y => e (d z y t))) (deriv (deriv (fun y => e (d z y t))) x) x :=
    (((hreg z t).deriv' (n := 1)).differentiable (by norm_num) x).hasDerivAt
  have ogT (z : N) (t : Icc a T) (x : ℝ) :
      deriv (fun y => e (c z y t)) x =
        deriv (phi z) x • deriv (fun y => e (d z y t)) (phi z x) :=
    ((hder z t (phi z x)).scomp x (d5a z x)).deriv
  have tGJ (z : N) (t : Icc a T) (x : ℝ) :
      deriv (deriv (fun y => e (c z y t))) x =
        deriv (phi z) x ^ 2 • deriv (deriv (fun y => e (d z y t))) (phi z x) +
          deriv (deriv (phi z)) x • deriv (fun y => e (d z y t)) (phi z x) := by
    rw [show deriv (fun y => e (c z y t)) =
      (fun y => deriv (phi z) y • deriv (fun x => e (d z x t)) (phi z y))
      from funext (ogT z t)]
    have hdiff := (tGI z x).fun_smul ((eIO z t (phi z x)).scomp x (d5a z x))
    simpa only [Function.comp_def, smul_smul, ← pow_two] using hdiff.deriv
  have harg : Qc (fun z : (N × ℝ) × Icc a T => ((z.1.1 : Z), z.1.2)) :=
    (continuous_subtype_val.comp continuous_fst.fst).prodMk continuous_fst.snd
  have agN : Qc (fun z : (N × ℝ) × Icc a T => phi z.1.1 z.1.2) :=
    bKZ.comp harg
  have cP1 : Qc (fun z : (N × ℝ) × Icc a T => deriv (phi z.1.1) z.1.2) :=
    hX6.comp harg
  have tGK : Qc (fun z : (N × ℝ) × Icc a T =>
      deriv (deriv (phi z.1.1)) z.1.2) := hX7.comp harg
  let B : (N × ℝ) × Icc a T → (N × ℝ) × Icc a T :=
    fun z => ((z.1.1, phi z.1.1 z.1.2), z.2)
  have hB : Qc B := (continuous_fst.fst.prodMk agN).prodMk continuous_snd
  refine ⟨N, hN, hzN, T, haT, hTb, c, hc, ?_, hD0.comp hB, ?_, ?_⟩
  · intro z x
    exact (hd0 z (phi z x)).trans (b0v z x)
  · exact (cP1.smul (hD1.comp hB)).congr (fun z => (ogT z.1.1 z.2 z.1.2).symm)
  · exact (((cP1.pow 2).smul (hD2.comp hB)).add
      (tGK.smul (hD1.comp hB))).congr (fun z => (tGJ z.1.1 z.2 z.1.2).symm)
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option synthInstance.maxHeartbeats 400000
open Set Filter Poincare.Analysis.Calculus
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.afq
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space bY.aK7 bY.aK8
  bY.aK9 bY.bsl
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  [Qn M] [Qx M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qt M] {K : oz n M}
theorem yDV (S : afq K)
    (P : agf K) {σ : ℕ → ℕ}
    (kH : ∀ j, S.blv P j ''
      closure ((S.ar9 P 0).apv.exhaustion j) ⊆
        (S.ar9 P j).apv.exhaustion (σ j)) :
    ∀ x : (S.ar9 P 0).apv.f9.carrier,
      ∃ V, IsOpen V ∧ x ∈ V ∧ ∀ᶠ j in atTop,
        Qj (𝓡 n) (𝓡 n) ∞ (S.eyH P j (σ j)) V := by
  intro x
  obtain ⟨V, hV, hxV, hmaps⟩ := S.p43 P kH x
  exact ⟨V, hV, hxV, hmaps.mono fun j hj =>
    (Poincare.Manifold.buK (𝓡 n) M).symm.contMDiff.comp_contMDiffOn hj⟩
set_option maxHeartbeats 800000 in
theorem yDH (S : afq K)
    (P : agf K) {σ : ℕ → ℕ}
    (kH : ∀ j, S.blv P j ''
      closure ((S.ar9 P 0).apv.exhaustion j) ⊆
        (S.ar9 P j).apv.exhaustion (σ j))
    (q : (S.ar9 P 0).apv.f9.carrier)
    (qO : ∀ r : ℕ, ∀ A : Set (ℝ × Qa ℝ (Fin n)), Qd A →
      A ⊆ Iio 0 ×ˢ (extChartAt (𝓡 n) q).target → Qi
        (fun j => iteratedFDeriv ℝ r (S.fpt P q j (σ j)))
        (iteratedFDeriv ℝ r (fun z : ℝ × Qa ℝ (Fin n) =>
          ((S.dee P).flow.metric z.1).c7
            (extChartAt (𝓡 n) q).symm z.2)) atTop A)
    (r : ℕ) (a b : Fin n) {A : Set (ℝ × Qa ℝ (Fin n))} (hA : Qd A)
    (hAU : A ⊆ Iio 0 ×ˢ (extChartAt (𝓡 n) q).target) :
    Qi (fun j => iteratedFDeriv ℝ r (fun z =>
      S.fpt P q j (σ j) z
        (EuclideanSpace.basisFun (Fin n) ℝ a) (EuclideanSpace.basisFun (Fin n) ℝ b)))
      (iteratedFDeriv ℝ r ((S.dee P).carrier.ahT q
        (fun t x v w => ((S.dee P).flow.metric t).inner x v w) a b)) atTop A := by
  let L : (Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin n) ℝ b)).comp
      (ContinuousLinearMap.apply ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ)
        (EuclideanSpace.basisFun (Fin n) ℝ a))
  have hlocal := RiemannianMetric.p5c
    isOpen_Iio
    (fun j => (S.rescaling ((S.ar9 P j).apv.subsequence (σ j))).flow.smooth)
    (S.yDV P kH)
    (isOpen_extChartAt_target (I := 𝓡 n) q) (contMDiffOn_extChartAt_symm (n := ∞) q)
  have abE : Qp ℝ ∞ (fun z : ℝ × Qa ℝ (Fin n) =>
      ((S.dee P).flow.metric z.1).c7
        (extChartAt (𝓡 n) q).symm z.2) (Iio 0 ×ˢ (extChartAt (𝓡 n) q).target) := by
    intro z hz
    exact ((S.dee P).flow.smooth.cbK
      isOpen_Iio ((contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
        ((isOpen_extChartAt_target (I := 𝓡 n) q).mem_nhds hz.2)) hz.1).contDiffWithinAt
  exact (eSh L
    (isOpen_Iio.prod (isOpen_extChartAt_target (I := 𝓡 n) q)) abE hlocal qO).2 r A hA hAU
theorem yDJ (S : afq K)
    (P : agf K) (j k : ℕ)
    (agz : S.blv P j ''
      ((S.ar9 P 0).apv.exhaustion j) ⊆
        (S.ar9 P j).apv.exhaustion k)
    (q : (S.ar9 P 0).apv.f9.carrier)
    (a b : Fin n) {z : ℝ × Qa ℝ (Fin n)}
    (hz : z.2 ∈ (extChartAt (𝓡 n) q).target ∧
      (extChartAt (𝓡 n) q).symm z.2 ∈ (S.ar9 P 0).apv.exhaustion j) :
    bUk (S.mde P j k agz) q a b z =
      S.fpt P q j k z
        (EuclideanSpace.basisFun (Fin n) ℝ a) (EuclideanSpace.basisFun (Fin n) ℝ b) := by
  let f := S.eyH P j k
  let c := (extChartAt (𝓡 n) q).symm
  have hf := (S.p48 P j k
    (agz (mem_image_of_mem _ hz.2))).mdifferentiableAt (by simp)
  have hc := ((contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
    ((isOpen_extChartAt_target (I := 𝓡 n) q).mem_nhds hz.1)).mdifferentiableAt (by simp)
  have hd := mfderiv_comp z.2 hf hc
  change ((S.rescaling ((S.ar9 P j).apv.subsequence k)).flow.metric z.1).inner
    (f (c z.2))
    (mfderiv (𝓡 n) (𝓡 n) f (c z.2) (mfderiv (𝓡 n) (𝓡 n) c z.2 (EuclideanSpace.basisFun (Fin n) ℝ a)))
    (mfderiv (𝓡 n) (𝓡 n) f (c z.2) (mfderiv (𝓡 n) (𝓡 n) c z.2 (EuclideanSpace.basisFun (Fin n) ℝ b))) =
    ((S.rescaling ((S.ar9 P j).apv.subsequence k)).flow.metric z.1).inner
      (f (c z.2))
      (mfderiv (𝓡 n) (𝓡 n) (f ∘ c) z.2 (EuclideanSpace.basisFun (Fin n) ℝ a))
      (mfderiv (𝓡 n) (𝓡 n) (f ∘ c) z.2 (EuclideanSpace.basisFun (Fin n) ℝ b))
  rw [hd]
  rfl
end PoincareMT.afq
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.ahf
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  [Qn M] [Qx M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qt M]
  {K : oz n M} {S : afq K}
theorem yDa (G : ahf S)
    (q : G.limit.carrier.carrier) (p : ℝ × Qa ℝ (Fin n))
    (ht : p.1 < 0) (hp : p.2 ∈ (extChartAt (𝓡 n) q).target) :
    Tendsto (fun z : ℕ × (ℝ × Qa ℝ (Fin n)) =>
      ((S.rescaling (G.subsequence z.1)).flow.connection z.2.1).aF
        ((G.embedding z.1).toFun (z.2.1, (extChartAt (𝓡 n) q).symm z.2.2)).2)
      (atTop ×ˢ 𝓝 p) (𝓝 ((G.limit.flow.connection p.1).aF
        ((extChartAt (𝓡 n) q).symm p.2))) := by
  classical
  obtain ⟨g, D, V, hVo, hpV, _, heq⟩ := G.limit.carrier.bDa
    (G.limit.flow.metric p.1) q p.1 p.2 hp
  have hg := Filter.Eventually.mono (hVo.mem_nhds hpV) heq
  have hev := G.eWN q p ht hp
  have hreal : ∀ᶠ z : ℕ × (ℝ × Qa ℝ (Fin n)) in atTop ×ˢ 𝓝 p,
      ∃ gd : Σ g : RiemannianMetric n (Qa ℝ (Fin n)), aO g,
        ∀ᶠ y in 𝓝 z.2.2, ∀ a b : Fin n,
          gd.1.jd y (EuclideanSpace.basisFun (Fin n) ℝ a)
            (EuclideanSpace.basisFun (Fin n) ℝ b) =
          bUk (G.embedding z.1) q a b (z.2.1, y) := by
    filter_upwards [hev] with z hz
    obtain ⟨gi, Di, hi⟩ := (G.embedding z.1).bDa
      (G.ae9 z.1) q z.2 hz.1 hz.2
    exact ⟨⟨gi, Di⟩, hi⟩
  obtain ⟨gd, hgd⟩ := hreal.choice
  have hs := aO.yDb
    (fun z => (gd z).2) D (fun z => z.2.2) p.2
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (by
      intro r _ a b
      simp only [OrthonormalBasis.coe_toBasis]
      erw [G.limit.carrier.bXw
        q _ p.1 p.2 g hg r a b]
      apply (G.gK5 q r a b p ht hp).congr'
      filter_upwards [hgd] with z hz
      exact (G.limit.carrier.bXw
        q (dFS (G.embedding z.1)) z.2.1 z.2.2
        (gd z).1 hz r a b).symm)
  rw [G.limit.carrier.dpg
    (G.limit.flow.metric p.1) (G.limit.flow.connection p.1) q p.1 p.2 hp g D hg] at hs
  apply hs.congr'
  filter_upwards [hgd, hev] with z hz hz'
  exact (G.embedding z.1).dpg
    (G.ae9 z.1) q z.2 hz'.1 hz'.2 (gd z).1 (gd z).2 hz
theorem p3B (G : ahf S)
    (p : ℝ × G.limit.carrier.carrier) (ht : p.1 < 0) :
    Tendsto (fun z : ℕ × (ℝ × G.limit.carrier.carrier) =>
      ((S.rescaling (G.subsequence z.1)).flow.connection z.2.1).aF
        ((G.embedding z.1).toFun z.2).2)
      (atTop ×ˢ 𝓝 p) (𝓝 ((G.limit.flow.connection p.1).aF p.2)) := by
  let c := extChartAt (𝓡 n) p.2
  have hx : p.2 ∈ c.source := mem_extChartAt_source p.2
  have hc : ContinuousAt (fun z : ℝ × G.limit.carrier.carrier => (z.1, c z.2)) p :=
    continuousAt_fst.prodMk ((continuousAt_extChartAt p.2).comp continuousAt_snd)
  have hs := (G.yDa p.2
    (p.1, c p.2) ht (c.map_source hx)).comp (tendsto_id.prodMap hc.tendsto)
  change Tendsto (fun z : ℕ × (ℝ × G.limit.carrier.carrier) =>
      ((S.rescaling (G.subsequence z.1)).flow.connection z.2.1).aF
        ((G.embedding z.1).toFun (z.2.1, c.symm (c z.2.2))).2)
      (atTop ×ˢ 𝓝 p) (𝓝 ((G.limit.flow.connection p.1).aF (c.symm (c p.2)))) at hs
  rw [c.left_inv hx] at hs
  apply hs.congr'
  filter_upwards [tendsto_snd.eventually (continuousAt_snd.preimage_mem_nhds
    (extChartAt_source_mem_nhds (I := 𝓡 n) p.2))] with z hz
  rw [c.left_inv hz]
theorem yDc (G : ahf S)
    (p : ℝ × G.limit.carrier.carrier) (ht : p.1 < 0) {B : ℝ}
    (hB : (G.limit.flow.connection p.1).aF p.2 < B) :
    ∃ U ∈ 𝓝 p, ∀ᶠ k in atTop, ∀ z ∈ U,
      ((S.rescaling (G.subsequence k)).flow.connection z.1).aF
        ((G.embedding k).toFun z).2 < B := by
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.mp
    ((G.p3B p ht).eventually (Iio_mem_nhds hB))
  exact ⟨{z | Q z}, hQ, hP.mono (fun k hk z hz => hPQ hk hz)⟩
theorem yzB (G : ahf S)
    {A : Set (ℝ × G.limit.carrier.carrier)} (hA : Qd A)
    (ht : ∀ p ∈ A, p.1 < 0) {B : ℝ}
    (hB : ∀ p ∈ A, (G.limit.flow.connection p.1).aF p.2 < B) :
    ∀ᶠ k in atTop, ∀ p ∈ A,
      ((S.rescaling (G.subsequence k)).flow.connection p.1).aF
        ((G.embedding k).toFun p).2 < B := by
  classical
  choose U hU hb using fun p : A =>
    G.yDc p.val (ht p.val p.property) (hB p.val p.property)
  obtain ⟨s, hs⟩ := hA.elim_nhds_subcover' (fun p hp => U ⟨p, hp⟩)
    (fun p hp => hU ⟨p, hp⟩)
  filter_upwards [s.eventually_all.mpr (fun p _ => hb p)] with k hk p hp
  obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.mp (hs hp)
  exact hk q hq p hpq
end PoincareMT.ahf
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology NNReal
universe u
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space d5.measurableSpace d5.borelSpace
  d5.abd
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  [Qn M] [Qx M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qt M]
  {K : oz n M} {S : afq K}
namespace aUH
theorem yAN {s : ℝ} (R : aUH K s)
    (P : agf K) (p x : M) {τ : ℝ} (hτ : 0 < τ) :
    (R.flow.connection (-τ)).aF x ≤
      3 * aat K.flow 0 p x (s * τ) / τ := by
  have hscalar := R.dDt (-τ) (neg_neg_of_pos hτ) x
  rw [show s * -τ = 0 - s * τ by ring] at hscalar
  rw [hscalar]
  have h := mul_le_mul_of_nonneg_left
    (P.iCk p x (s * τ) (mul_pos R.ai5 hτ)) R.ai5.le
  convert! h using 1 <;> field_simp [R.ai5.ne', hτ.ne']
theorem yAO {s : ℝ} (R : aUH K s)
    (P : agf K) (x : M) {τ : ℝ} (hτ : 0 < τ) :
    0 ≤ (R.flow.connection (-τ)).aF x := by
  rw [R.dDt (-τ) (neg_neg_of_pos hτ)]
  exact mul_nonneg R.ai5.le
    (((Classical.choice P.structural).structural M K).ahx (s * -τ)
      (mul_nonpos_of_nonneg_of_nonpos R.ai5.le (neg_nonpos.mpr hτ.le)) x).le
end aUH
namespace ahf
theorem p34
    (G : ahf S) (q : G.limit.carrier.carrier)
    (x : Qa ℝ (Fin n)) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun k => ((S.rescaling (G.subsequence k)).flow.connection (-τ)).aF
      (G.aBJ k q x)) atTop
      (𝓝 ((G.limit.flow.connection (-τ)).aF
        ((chartAt (Qa ℝ (Fin n)) q).symm x))) := by
  let y := (chartAt (Qa ℝ (Fin n)) q).symm x
  apply (G.cRr (-τ) (neg_neg_of_pos hτ) y).congr'
  filter_upwards [bq5 (by norm_num : (-1 : ℝ) < 0),
    bq5 (neg_neg_of_pos hτ), G.f0E y]
    with k hk₀ hkt hky
  rw [G.eWH k q hk₀,
    G.fpn k (mem_of_mem_nhds hkt) hky]
theorem yAL
    (G : ahf S) (P : agf K)
    (q : G.limit.carrier.carrier) {a : Qa ℝ (Fin n)} {r τ : ℝ}
    (hr : 0 < r) (hτ : 0 < τ)
    (lC : Metric.closedBall a (2 * r) ⊆ (chartAt (Qa ℝ (Fin n)) q).target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, ∀ x ∈ Metric.closedBall a r,
      0 ≤ ((S.rescaling (G.subsequence k)).flow.connection (-τ)).aF
        (G.aBJ k q x) ∧
      ((S.rescaling (G.subsequence k)).flow.connection (-τ)).aF
        (G.aBJ k q x) ≤ C := by
  obtain ⟨L, C, hC, zO⟩ := G.eWF
    P q hr hτ (le_refl τ) lC
  refine ⟨3 * C / τ, by positivity, ?_⟩
  filter_upwards [zO, bq5 (by norm_num : (-1 : ℝ) < 0)]
    with k hk hk₀ x hx
  refine ⟨(S.rescaling (G.subsequence k)).yAO P _ hτ, ?_⟩
  have hb := (hk.2 (x, τ) ⟨hx, ⟨le_rfl, le_rfl⟩⟩).2
  have hfun := G.gK3 k q hk₀ τ
  rw [← congrFun hfun x] at hb
  exact ((S.rescaling (G.subsequence k)).yAN P S.reference _ hτ).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num)) hτ.le)
end ahf
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 12
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.ami
open aaI aaI.Bootstrap
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
local instance afom (C : d5.{0} 3) : Qt C.carrier :=
  connectedSpace_iff_univ.mpr C.connected
variable {κ : ℝ} (S : ami κ)
  (G : al3 (fun k => (S.term k).carrier)
    (fun k t => (S.term k).flow.flow.metric (t - 1)) (fun k => (S.term k).base) 1)
private theorem f0O
    (q : G.f9.carrier) {x : Qa ℝ (Fin 3)}
    (hx : x ∈ (extChartAt (𝓡 3) q).target) :
    Qu (𝓡 3) (𝓡 3) ∞ (extChartAt (𝓡 3) q).symm x := by
  let d : PartialDiffeomorph (𝓡 3) (𝓡 3) G.f9.carrier
      (Qa ℝ (Fin 3)) ∞ :=
    { toPartialEquiv := (chartAt (Qa ℝ (Fin 3)) q).toPartialEquiv
      open_source := (chartAt (EuclideanSpace ℝ (Fin 3)) q).open_source
      open_target := (chartAt (EuclideanSpace ℝ (Fin 3)) q).open_target
      contMDiffOn_toFun := contMDiffOn_chart
      contMDiffOn_invFun := contMDiffOn_chart_symm }
  have hxd : x ∈ d.symm.source := by
    change x ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) q).target
    simpa only [extChartAt_target, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, preimage_id, range_id, inter_univ] using hx
  exact d.symm.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ hxd
theorem p5T
    (P : auG)
    (hcomplete : G.f9.aio (G.m4.metric 0))
    {K : Set G.f9.carrier} (hK : Qd K) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ k : ℕ in atTop,
      G.embedding k '' K ⊆
        ((S.term (G.subsequence k)).flow.flow.metric 0).ball
          (S.term (G.subsequence k)).base R := by
  let F (k : ℕ) : bY 3 (S.term k).carrier.carrier
      ((fun t : ℝ => t - 1) ⁻¹' Iic 0) :=
    (S.term k).flow.flow.bd3 1
  have hsub (k : ℕ) : Ioo (-1 : ℝ) 1 ⊆
      (fun t : ℝ => t - 1) ⁻¹' Iic 0 := by
    intro t ht
    change t - 1 ≤ 0
    linarith [ht.2]
  let W := G.window F (by norm_num : (-1 : ℝ) < 1) le_rfl 0 hsub
  obtain ⟨R, hR, hbound⟩ := W.iCJ
    (by norm_num) (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1) hcomplete hK
  refine ⟨R, hR, ?_⟩
  filter_upwards [hbound] with k hk x hx
  have hx' : x ∈ ((S.term (G.subsequence k)).flow.flow.metric (0 - 1)).ball
      (S.term (G.subsequence k)).base R := by
    exact hk hx
  exact P.dp9 (S.term (G.subsequence k)).carrier.carrier
    (S.term (G.subsequence k)).flow (0 - 1) 0 (by norm_num) le_rfl
    (S.term (G.subsequence k)).base R hx'
theorem yF2
    (P : auG)
    (adh : bwv S)
    (hcomplete : G.f9.aio (G.m4.metric 0))
    {K : Set G.f9.carrier} (hK : Qd K) (m : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ k : ℕ in atTop, ∀ t : ℝ, t ≤ 0 → ∀ x ∈ K,
      ((S.term (G.subsequence k)).flow.flow.connection t).aah
        m (G.embedding k x) ≤ D := by
  obtain ⟨R, hR, himage⟩ :=
    S.p5T G P hcomplete hK
  obtain ⟨D, hD, hbound⟩ := S.p5D P adh R hR m
  exact ⟨D, hD, himage.mono fun k hk t ht x hx =>
    hbound (G.subsequence k) t ht _ (hk (mem_image_of_mem _ hx))⟩
theorem mdP
    (q : G.f9.carrier) {K : Set (Qa ℝ (Fin 3))}
    (hK : Qd K) (hKc : K ⊆ (extChartAt (𝓡 3) q).target) :
    ∀ᶠ k : ℕ in atTop, ∀ x ∈ K,
      Qu (𝓡 3) (𝓡 3) ∞
        (G.embedding k ∘ (extChartAt (𝓡 3) q).symm) x := by
  have hc : Qm (extChartAt (𝓡 3) q).symm K :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.mono hKc
  obtain ⟨j, hj⟩ := G.aoZ (hK.image_of_continuousOn hc)
  have hmono : Ja G.exhaustion :=
    monotone_nat_of_le_succ G.aM9
  filter_upwards [eventually_ge_atTop j] with k hk x hx
  have he := G.aRj k
    ⟨(extChartAt (𝓡 3) q).symm x, hmono hk (hj (mem_image_of_mem _ hx))⟩
  exact (S.f0O G q (hKc hx)).comp
    (𝓡 3) (S.term (G.subsequence k)).carrier.carrier he
theorem p5U
    (q : G.f9.carrier) (k : ℕ) (t : ℝ)
    (x : Qa ℝ (Fin 3))
    (hx : x ∈ (extChartAt (𝓡 3) q).target)
    (hxe : (extChartAt (𝓡 3) q).symm x ∈ G.exhaustion k) (a b : Fin 3) :
    G.f9.ahT q
      (fun s y v w => bX6 G.f9
        (S.term (G.subsequence k)).carrier
        ((S.term (G.subsequence k)).flow.flow.metric (s - 1)) (G.embedding k) y v w)
      a b (t, x) =
    ((S.term (G.subsequence k)).flow.flow.metric (t - 1)).c7
      (G.embedding k ∘ (extChartAt (𝓡 3) q).symm) x
      (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b) := by
  have hc := (contMDiffWithinAt_extChartAt_symm_target (n := ∞) q hx).contMDiffAt
    (extChartAt_target_mem_nhds' hx)
  have he := (G.aRj k ⟨_, hxe⟩).contMDiffAt
  have hd : mfderiv (𝓡 3) (𝓡 3) (G.embedding k ∘ (extChartAt (𝓡 3) q).symm) x =
      (mfderiv (𝓡 3) (𝓡 3) (G.embedding k) ((extChartAt (𝓡 3) q).symm x)).comp
        (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm x) :=
    mfderiv_comp x (he.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))
  change ((S.term (G.subsequence k)).flow.flow.metric (t - 1)).inner
      (G.embedding k ((extChartAt (𝓡 3) q).symm x))
      (mfderiv (𝓡 3) (𝓡 3) (G.embedding k) ((extChartAt (𝓡 3) q).symm x)
        (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm x
          (EuclideanSpace.basisFun (Fin 3) ℝ a)))
      (mfderiv (𝓡 3) (𝓡 3) (G.embedding k) ((extChartAt (𝓡 3) q).symm x)
        (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm x
          (EuclideanSpace.basisFun (Fin 3) ℝ b))) = _
  unfold RiemannianMetric.c7
  erw [hd]
  rfl
noncomputable def b2z (a b : Fin 3) :
    (Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin 3) ℝ b)).comp
    (ContinuousLinearMap.apply ℝ (Qa ℝ (Fin 3) →L[ℝ] ℝ)
      (EuclideanSpace.basisFun (Fin 3) ℝ a))
theorem mdQ
    (X : Type*) [Qk X] [Qw ℝ X] (m : ℕ) :
    ∃ D : ℝ, 0 < D ∧
      ∀ (Q : X [×m]→L[ℝ]
          (Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ))
        (B : ℝ), 0 ≤ B →
        (∀ a b, ‖(b2z a b).compContinuousMultilinearMap Q‖ ≤ B) →
        ‖Q‖ ≤ D * B := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  obtain ⟨D₁, hD₁, h₁⟩ := b.exists_opNorm_le
    (F := Qa ℝ (Fin 3) →L[ℝ] ℝ)
  obtain ⟨D₂, hD₂, h₂⟩ := b.exists_opNorm_le (F := ℝ)
  refine ⟨D₁ * D₂, mul_pos hD₁ hD₂, fun Q B hB hcoeff => ?_⟩
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  have hc (a c : Fin 3) : ‖Q v (b a) (b c)‖ ≤ B * ∏ i, ‖v i‖ :=
    ((b2z a c).compContinuousMultilinearMap Q).le_opNorm v |>.trans
      (mul_le_mul_of_nonneg_right (hcoeff a c) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  have hinner (a : Fin 3) : ‖Q v (b a)‖ ≤ D₂ * (B * ∏ i, ‖v i‖) :=
    h₂ (by positivity) (hc a)
  simpa only [mul_assoc] using h₁ (by positivity) hinner
theorem yF3
    (q : G.f9.carrier) {K : Set (Qa ℝ (Fin 3))}
    (hK : Qd K) (hKc : K ⊆ (extChartAt (𝓡 3) q).target) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k : ℕ in atTop, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ m
        (((S.term (G.subsequence k)).flow.flow.metric (-1)).c7
          (G.embedding k ∘ (extChartAt (𝓡 3) q).symm)) x‖ ≤ B := by
  let F (k : ℕ) : bY 3 (S.term k).carrier.carrier
      ((fun t : ℝ => t - 1) ⁻¹' Iic 0) :=
    (S.term k).flow.flow.bd3 1
  have hsub (k : ℕ) : Ioo (-1 : ℝ) 1 ⊆
      (fun t : ℝ => t - 1) ⁻¹' Iic 0 := by
    intro t ht
    change t - 1 ≤ 0
    linarith [ht.2]
  let W := G.window F (by norm_num : (-1 : ℝ) < 1) le_rfl 0 hsub
  let f := fun k a b (x : Qa ℝ (Fin 3)) =>
    G.f9.ahT q
      (fun s y v w => bX6 G.f9
        (S.term (G.subsequence k)).carrier
        ((S.term (G.subsequence k)).flow.flow.metric (s - 1)) (G.embedding k) y v w)
      a b (0, x)
  let g := fun a b (x : Qa ℝ (Fin 3)) =>
    G.f9.ahT q
      (fun s y v w => G.f9.aGK (G.m4.metric s) y v w) a b (0, x)
  have hconv (a b : Fin 3) : Qi
      (fun k => iteratedFDeriv ℝ m (f k a b)) (iteratedFDeriv ℝ m (g a b)) atTop K := by
    exact W.j0c q m a b 0
      (by norm_num) K hK hKc
  have hdiff (a b : Fin 3) (x : Qa ℝ (Fin 3)) (hx : x ∈ K) :
      Qo ℝ ∞ (g a b) x := by
    exact (W.m4.eyJ q a b (0, x)
      (by norm_num) (hKc hx)).comp x (contDiffAt_const.prodMk contDiffAt_id)
  have xO (a b : Fin 3) : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k : ℕ in atTop,
      ∀ x ∈ K, ‖iteratedFDeriv ℝ m (f k a b) x‖ ≤ B := by
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
      (fun x hx => ((hdiff a b x hx).continuousAt_iteratedFDeriv
        (by exact_mod_cast le_top : (m : ℕ∞ω) ≤ ∞)).continuousWithinAt)
    refine ⟨max (B + 1) 0, le_max_right _ _, ?_⟩
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hconv a b) 1 zero_lt_one]
      with k hk x hx
    apply le_trans _ (le_max_left (B + 1) 0)
    exact (norm_le_norm_add_norm_sub (iteratedFDeriv ℝ m (g a b) x)
      (iteratedFDeriv ℝ m (f k a b) x)).trans
        (add_le_add (hB x hx) (by
          have hdist := (hk x hx).le
          rw [dist_eq_norm] at hdist
          exact hdist))
  choose B hB hbound using xO
  let C := ∑ a : Fin 3, ∑ b : Fin 3, B a b
  have hC : 0 ≤ C := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hB a b
  have hBC (a b : Fin 3) : B a b ≤ C := by
    apply (Finset.single_le_sum (fun b _ => hB a b) (Finset.mem_univ b)).trans
    exact Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => hB a b)
      (Finset.mem_univ a)
  obtain ⟨D, hD, hnorm⟩ := mdQ
    (Qa ℝ (Fin 3)) m
  have hc : Qm (extChartAt (𝓡 3) q).symm K :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.mono hKc
  obtain ⟨j, hj⟩ := G.aoZ (hK.image_of_continuousOn hc)
  have hmono : Ja G.exhaustion := monotone_nat_of_le_succ G.aM9
  refine ⟨D * C, mul_nonneg hD.le hC, ?_⟩
  filter_upwards [Filter.eventually_all.mpr (fun a => Filter.eventually_all.mpr (hbound a)),
    eventually_ge_atTop j, S.mdP G q hK hKc]
    with k hk hjk hs x hx
  let A := ((S.term (G.subsequence k)).flow.flow.metric (-1)).c7
    (G.embedding k ∘ (extChartAt (𝓡 3) q).symm)
  have hA : Qo ℝ ∞ A x :=
    ((S.term (G.subsequence k)).flow.flow.metric (-1)).aii
      (hs x hx).contMDiffAt
  apply hnorm _ C hC
  intro a b
  have heq : f k a b =ᶠ[𝓝 x] (b2z a b ∘ A) := by
    have hcx := (contMDiffWithinAt_extChartAt_symm_target (n := ∞) q (hKc hx)).contMDiffAt
      (extChartAt_target_mem_nhds' (hKc hx))
    filter_upwards [extChartAt_target_mem_nhds' (hKc hx),
      hcx.continuousAt.preimage_mem_nhds
        ((G.ae9 k).mem_nhds (hmono hjk (hj (mem_image_of_mem _ hx))))]
      with y hy hye
    have h := S.p5U G q k 0 y hy hye a b
    simp only [zero_sub] at h
    convert! h using 1
  have hderiv := (heq.iteratedFDeriv ℝ m).self_of_nhds
  rw [(b2z a b).iteratedFDeriv_comp_left hA
    (by exact_mod_cast le_top : (m : ℕ∞ω) ≤ ∞)] at hderiv
  exact (hderiv ▸ hk a b x hx).trans (hBC a b)
theorem yF4
    (q : G.f9.carrier) {K : Set (Qa ℝ (Fin 3))}
    (hK : Qd K) (hKc : K ⊆ (extChartAt (𝓡 3) q).target) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ k : ℕ in atTop, ∀ x ∈ K, ∀ v,
      a * ‖v‖ ^ 2 ≤ ((S.term (G.subsequence k)).flow.flow.metric (-1)).c7
          (G.embedding k ∘ (extChartAt (𝓡 3) q).symm) x v v ∧
      ((S.term (G.subsequence k)).flow.flow.metric (-1)).c7
          (G.embedding k ∘ (extChartAt (𝓡 3) q).symm) x v v ≤ b * ‖v‖ ^ 2 := by
  let c := extChartAt (𝓡 3) q
  let B := (G.m4.metric 0).c7 c.symm
  have hB : Qm B K := fun x hx =>
    ((G.m4.metric 0).aii
      (S.f0O G q (hKc hx)).contMDiffAt).continuousAt.continuousWithinAt
  have hpos : ∀ x ∈ K, ∀ v : Qa ℝ (Fin 3), v ≠ 0 → 0 < B x v v := by
    intro x hx v hv
    apply (G.m4.metric 0).pos
    have hi : (mfderiv (𝓡 3) (𝓡 3) c.symm x).IsInvertible :=
      ⟨(S.f0O G q (hKc hx)).mfderivToContinuousLinearEquiv
        (by simp), rfl⟩
    intro hz
    apply hv
    apply hi.injective
    rw [map_zero]
    convert! hz using 1
  obtain ⟨α, hα, jG⟩ := b4G hK hB hpos
  obtain ⟨β, hβ⟩ := hK.exists_bound_of_continuousOn hB
  let F (k : ℕ) : bY 3 (S.term k).carrier.carrier
      ((fun t : ℝ => t - 1) ⁻¹' Iic 0) :=
    (S.term k).flow.flow.bd3 1
  have hsub (k : ℕ) : Ioo (-1 : ℝ) 1 ⊆
      (fun t : ℝ => t - 1) ⁻¹' Iic 0 := by
    intro t ht
    change t - 1 ≤ 0
    linarith [ht.2]
  let W := G.window F (by norm_num : (-1 : ℝ) < 1) le_rfl 0 hsub
  have hc : Qm c.symm K :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.mono hKc
  have himage := hK.image_of_continuousOn hc
  obtain ⟨j, hj⟩ := G.aoZ himage
  have hmono : Ja G.exhaustion := monotone_nat_of_le_succ G.aM9
  refine ⟨α / 2, 2 * max β 1, by positivity, mul_pos (by norm_num) (lt_max_of_lt_right zero_lt_one), ?_⟩
  filter_upwards [W.gK9 himage
      (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1) (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_ge_atTop j] with k hk hjk x hx v
  let w := mfderiv (𝓡 3) (𝓡 3) c.symm x v
  have mK := hk (c.symm x) (mem_image_of_mem _ hx) w
  have he := (G.aRj k ⟨_, hmono hjk (hj (mem_image_of_mem _ hx))⟩).contMDiffAt
  have hd : mfderiv (𝓡 3) (𝓡 3) (G.embedding k ∘ c.symm) x =
      (mfderiv (𝓡 3) (𝓡 3) (G.embedding k) (c.symm x)).comp
        (mfderiv (𝓡 3) (𝓡 3) c.symm x) :=
    mfderiv_comp x (he.mdifferentiableAt (by simp))
      ((S.f0O G q (hKc hx)).contMDiffAt.mdifferentiableAt (by simp))
  have heq : aL1 W.m4 _ (W.embedding k) 0 (c.symm x) w w =
      ((S.term (G.subsequence k)).flow.flow.metric (-1)).c7
        (G.embedding k ∘ c.symm) x v v := by
    change ((S.term (G.subsequence k)).flow.flow.metric (0 - 1)).inner
      (G.embedding k (c.symm x))
      (mfderiv (𝓡 3) (𝓡 3) (G.embedding k) (c.symm x) w)
      (mfderiv (𝓡 3) (𝓡 3) (G.embedding k) (c.symm x) w) = _
    unfold RiemannianMetric.c7
    erw [hd]
    rw [zero_sub]
    rfl
  have href : W.f9.aGK (W.m4.w9 0) (c.symm x) w w = B x v v := rfl
  rw [heq, href] at mK
  have j4 : B x v v ≤ max β 1 * ‖v‖ ^ 2 := by
    apply (le_abs_self _).trans
    calc
      |B x v v| ≤ ‖B x‖ * (‖v‖ * ‖v‖) := by
        simpa only [Real.norm_eq_abs, mul_assoc] using (B x).le_opNorm₂ v v
      _ ≤ max β 1 * ‖v‖ ^ 2 := by
        simpa only [pow_two] using
          mul_le_mul_of_nonneg_right (hβ x hx |>.trans (le_max_left β 1))
            (mul_nonneg (norm_nonneg v) (norm_nonneg v))
  have hnonneg : 0 ≤ B x v v := le_trans (by positivity) (jG x hx v)
  constructor
  · nlinarith [jG x hx v]
  · nlinarith
theorem mdR
    (P : auG)
    (adh : bwv S)
    (hcomplete : G.f9.aio (G.m4.metric 0))
    (q : G.f9.carrier) {K : Set (Qa ℝ (Fin 3))}
    (hK : Qd K) (hKc : K ⊆ (extChartAt (𝓡 3) q).target)
    {d : ℝ} (hd : 1 ≤ d) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ k : ℕ in atTop,
      ∀ t ∈ Icc (-d) 0, ∀ x ∈ K, ∀ v,
        a * ‖v‖ ^ 2 ≤ ((S.term (G.subsequence k)).flow.flow.metric t).c7
            (G.embedding k ∘ (extChartAt (𝓡 3) q).symm) x v v ∧
        ((S.term (G.subsequence k)).flow.flow.metric t).c7
            (G.embedding k ∘ (extChartAt (𝓡 3) q).symm) x v v ≤ b * ‖v‖ ^ 2 := by
  have hc : Qm (extChartAt (𝓡 3) q).symm K :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.mono hKc
  obtain ⟨R, hR, himage⟩ := S.p5T
    G P hcomplete (hK.image_of_continuousOn hc)
  obtain ⟨C, hC, kq⟩ := adh R hR
  obtain ⟨α, β, hα, hβ, href⟩ :=
    S.yF4 G q hK hKc
  let D : ℝ := (3 : ℝ) ^ 3 * C
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨Real.exp (-(2 * D) * d) * α, Real.exp (2 * D * d) * β,
    mul_pos (Real.exp_pos _) hα, mul_pos (Real.exp_pos _) hβ, ?_⟩
  filter_upwards [himage, href] with k hk aZq t ht x hx v
  let F := (S.term (G.subsequence k)).flow.flow
  let e := G.embedding k ∘ (extChartAt (𝓡 3) q).symm
  let w := mfderiv (𝓡 3) (𝓡 3) e x v
  have apn : e x ∈ (F.metric 0).ball (S.term (G.subsequence k)).base R :=
    hk (mem_image_of_mem _ (mem_image_of_mem _ hx))
  have hnonneg (u : ℝ) : 0 ≤ (F.metric u).inner (e x) w w := by
    by_cases hw : w = 0
    · simp [hw]
    · exact ((F.metric u).pos _ _ hw).le
  have m5 : ∀ u ∈ Icc (-d) 0,
      |(F.connection u).e4 (e x) w w| ≤ D * (F.metric u).inner (e x) w w := by
    intro u hu
    have h := (F.connection u).bxt (e x) w
    have hdim : Module.finrank ℝ (Ql (𝓡 3) (e x)) = 3 := finrank_euclideanSpace_fin
    simp only [Fintype.card_fin, hdim] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (kq (G.subsequence k) u hu.2 _ apn))
        (by positivity)) (hnonneg u))
  have hcomp := F.cHo (convex_Icc (-d) 0)
    (fun _ hu => hu.2) (e x) w D m5
    (show (-1 : ℝ) ∈ Icc (-d) 0 by constructor <;> linarith) ht
  have hdist : |t - (-1)| ≤ d := by
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2]
  have aZq := aZq x hx v
  change α * ‖v‖ ^ 2 ≤ (F.metric (-1)).inner (e x) w w ∧
    (F.metric (-1)).inner (e x) w w ≤ β * ‖v‖ ^ 2 at aZq
  constructor
  · calc
      (Real.exp (-(2 * D) * d) * α) * ‖v‖ ^ 2 =
          Real.exp (-(2 * D) * d) * (α * ‖v‖ ^ 2) := mul_assoc _ _ _
      _ ≤ Real.exp (-(2 * D) * d) * (F.metric (-1)).inner (e x) w w :=
        mul_le_mul_of_nonneg_left aZq.1 (Real.exp_nonneg _)
      _ ≤ Real.exp (-(2 * D) * |t - (-1)|) * (F.metric (-1)).inner (e x) w w :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left hdist (by linarith))) (hnonneg (-1))
      _ ≤ _ := hcomp.1
  · calc
      _ ≤ Real.exp (2 * D * |t - (-1)|) * (F.metric (-1)).inner (e x) w w := hcomp.2
      _ ≤ Real.exp (2 * D * d) * (F.metric (-1)).inner (e x) w w :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left hdist (by positivity))) (hnonneg (-1))
      _ ≤ Real.exp (2 * D * d) * (β * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left aZq.2 (Real.exp_nonneg _)
      _ = (Real.exp (2 * D * d) * β) * ‖v‖ ^ 2 := (mul_assoc _ _ _).symm
theorem yF5
    (P : auG)
    (adh : bwv S)
    (hcomplete : G.f9.aio (G.m4.metric 0))
    (q : G.f9.carrier) {K : Set (Qa ℝ (Fin 3))}
    (hK : Qd K) (hKc : K ⊆ (extChartAt (𝓡 3) q).target)
    {d : ℝ} (hd : 1 ≤ d) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k : ℕ in atTop,
      ∀ t ∈ Icc (-d) 0, ∀ x ∈ K, ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j
          (((S.term (G.subsequence k)).flow.flow.metric t).c7
            (G.embedding k ∘ (extChartAt (𝓡 3) q).symm)) x‖ ≤ B := by
  obtain ⟨α, β, hα, hβ, hell⟩ :=
    S.mdR G P adh hcomplete q hK hKc hd
  have hc : Qm (extChartAt (𝓡 3) q).symm K :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.mono hKc
  have himage := hK.image_of_continuousOn hc
  obtain ⟨j₀, hj₀⟩ := G.aoZ himage
  have hmono : Ja G.exhaustion := monotone_nat_of_le_succ G.aM9
  induction m with
  | zero =>
      refine ⟨β, hβ.le, hell.mono ?_⟩
      intro k hk t ht x hx j hj
      have hj0 : j = 0 := by omega
      subst j
      rw [norm_iteratedFDeriv_zero]
      apply atf.cyO _ hβ.le
      · exact fun v w => ((S.term (G.subsequence k)).flow.flow.metric t).symm _ _ _
      · intro v
        rw [abs_of_nonneg (le_trans (by positivity) (hk t ht x hx v).1)]
        exact (hk t ht x hx v).2
  | succ l ih =>
      obtain ⟨B, hB, b4o⟩ := ih
      let A : ℝ := max B 1
      have hA : 1 ≤ A := le_max_right _ _
      choose D hD kq using fun j =>
        S.yF2 G P adh hcomplete himage j
      obtain ⟨C, hC, aoC⟩ := aaI.c0V
        3 l D (fun j => (hD j).le) hα hβ.le A hA
      obtain ⟨Z, _, oC⟩ := S.yF3 G q hK hKc (l + 1)
      let E : ℝ := max Z 1 * Real.exp ((C + C) * d)
      have hE : 0 ≤ E := by dsimp [E]; positivity
      refine ⟨max B E, le_max_of_le_left hB, ?_⟩
      filter_upwards [b4o, oC, hell, eventually_ge_atTop j₀,
        (eventually_all_finite (Set.finite_Iic (l + 1))).mpr (fun j _ => kq j)]
        with k aeH href p5V agz yF6 t ht x hx j hj
      rcases Nat.eq_or_lt_of_le hj with rfl | hj
      · apply le_trans _ (le_max_right B E)
        let F := (S.term (G.subsequence k)).flow.flow
        let c := extChartAt (𝓡 3) q
        let e := G.embedding k ∘ c.symm
        let U := c.target ∩ c.symm ⁻¹' G.exhaustion k
        have hU : IsOpen U := (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.isOpen_inter_preimage
          (isOpen_extChartAt_target q) (G.ae9 k)
        have hKsub : K ⊆ U := fun y hy =>
          ⟨hKc hy, hmono agz (hj₀ (mem_image_of_mem _ hy))⟩
        have bZS (y : Qa ℝ (Fin 3)) (hy : y ∈ U) :
            Qu (𝓡 3) (𝓡 3) ∞ e y :=
          (S.f0O G q hy.1).comp
            (𝓡 3) (S.term (G.subsequence k)).carrier.carrier (G.aRj k ⟨_, hy.2⟩)
        have he : Qj (𝓡 3) (𝓡 3) ∞ e U :=
          fun y hy => (bZS y hy).contMDiffAt.contMDiffWithinAt
        have hi : ∀ y ∈ U, (mfderiv (𝓡 3) (𝓡 3) e y).IsInvertible :=
          fun y hy => ⟨(bZS y hy).mfderivToContinuousLinearEquiv (by simp), rfl⟩
        let cJl := Poincare.Geometry.bY.ad8.asr F
          (show Iio (0 : ℝ) ⊆ Iic 0 from fun s hs => show s ≤ 0 from le_of_lt hs)
          ordConnected_Iio (show (Iio (0 : ℝ)).Nontrivial from
            ⟨-2, by norm_num, -1, by norm_num, by norm_num⟩)
        have aox : Qp ℝ ∞
            (fun z : ℝ × Qa ℝ (Fin 3) =>
              iteratedFDeriv ℝ (l + 1) ((F.metric z.1).c7 e) z.2)
            (Iic 0 ×ˢ U) := cSA
          (F.bdY hU he) (uniqueDiffOn_Iic 0) hU (l + 1)
        have hcont : Qm
            (fun s => iteratedFDeriv ℝ (l + 1) ((F.metric s).c7 e) x)
            (Icc (-d) 0) := by
          have htime : Qc (fun u : ℝ => (u, x)) :=
            continuous_id.prodMk continuous_const
          exact aox.continuousOn.comp (f := fun u : ℝ => (u, x)) htime.continuousOn
            (show MapsTo (fun u : ℝ => (u, x)) (Icc (-d) 0) (Iic 0 ×ˢ U) from
              fun _ hs => ⟨hs.2, hKsub hx⟩)
        have hdiff : ∀ s ∈ Ioo (-d) 0, Qr ℝ
            (fun u => iteratedFDeriv ℝ (l + 1) ((F.metric u).c7 e) x) s := by
          intro s hs
          have hsm := aaI.cl0
            (cJl.cux isOpen_Iio hU he) isOpen_Iio hU (l + 1)
          exact ((hsm.contDiffAt (x := (s, x))
            ((isOpen_Iio.prod hU).mem_nhds ⟨hs.2, hKsub hx⟩)).comp s
            (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
        have hbound : ∀ s ∈ Ioo (-d) 0,
            ‖deriv (fun u => iteratedFDeriv ℝ (l + 1)
              ((F.metric u).c7 e) x) s‖ ≤
              C + C * ‖iteratedFDeriv ℝ (l + 1) ((F.metric s).c7 e) x‖ := by
          intro s hs
          have hsclosed : s ∈ Icc (-d) 0 := ⟨hs.1.le, hs.2.le⟩
          have h := aoC cJl isOpen_Iio hU he hi hs.2 (hKsub hx)
            (fun v => (p5V s hsclosed x hx v).1) (fun v => (p5V s hsclosed x hx v).2)
            (fun a ha => yF6 a ha s hs.2.le _ (mem_image_of_mem _ hx))
            (fun a ha hal => (aeH s hsclosed x hx a hal).trans
              ((le_max_left B 1).trans (by simpa only [pow_one] using pow_le_pow_right₀ hA ha)))
          change ‖deriv (fun u => iteratedFDeriv ℝ (l + 1)
            ((F.metric u).c7 e) x) s‖ ≤
              C * (1 + ‖iteratedFDeriv ℝ (l + 1) ((F.metric s).c7 e) x‖) at h
          simpa only [mul_add, mul_one] using h
        have a85 := aaI.yFK
          hcont hdiff hC hC (show (-1 : ℝ) ∈ Icc (-d) 0 by constructor <;> linarith)
          (href x hx) hbound ht
        apply a85.trans
        apply mul_le_mul_of_nonneg_left _ (le_trans (by norm_num) (le_max_right Z 1))
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_left _ (add_nonneg hC hC)
        rw [abs_le]
        constructor <;> linarith [ht.1, ht.2]
      · exact (aeH t ht x hx j (by omega)).trans (le_max_left B E)
theorem yF7
    (P : auG)
    (adh : bwv S)
    (hcomplete : G.f9.aio (G.m4.metric 0))
    (q : G.f9.carrier) {K : Set (Qa ℝ (Fin 3))}
    (hK : Qd K) (hKc : K ⊆ (extChartAt (𝓡 3) q).target)
    {d : ℝ} (hd : 1 ≤ d) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k : ℕ in atTop,
      ∀ t ∈ Ioo (-d) 0, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ m (fun z : ℝ × Qa ℝ (Fin 3) =>
          ((S.term (G.subsequence k)).flow.flow.metric z.1).c7
            (G.embedding k ∘ (extChartAt (𝓡 3) q).symm) z.2) (t, x)‖ ≤ B := by
  let E := Qa ℝ (Fin 3)
  let c := extChartAt (𝓡 3) q
  let e := fun k => G.embedding k ∘ c.symm
  let U := fun k => c.target ∩ c.symm ⁻¹' G.exhaustion k
  have hU (k : ℕ) : IsOpen (U k) :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.isOpen_inter_preimage
      (isOpen_extChartAt_target q) (G.ae9 k)
  have bZS (k : ℕ) (x : E) (hx : x ∈ U k) :
      Qu (𝓡 3) (𝓡 3) ∞ (e k) x :=
    (S.f0O G q hx.1).comp
      (𝓡 3) (S.term (G.subsequence k)).carrier.carrier (G.aRj k ⟨_, hx.2⟩)
  have he (k : ℕ) : Qj (𝓡 3) (𝓡 3) ∞ (e k) (U k) :=
    fun x hx => (bZS k x hx).contMDiffAt.contMDiffWithinAt
  have hi (k : ℕ) : ∀ x ∈ U k, (mfderiv (𝓡 3) (𝓡 3) (e k) x).IsInvertible :=
    fun x hx => ⟨(bZS k x hx).mfderivToContinuousLinearEquiv (by simp), rfl⟩
  let cJl (k : ℕ) := Poincare.Geometry.bY.ad8.asr
    (S.term (G.subsequence k)).flow.flow
    (show Iio (0 : ℝ) ⊆ Iic 0 from fun t ht => show t ≤ 0 from le_of_lt ht)
    ordConnected_Iio (show (Iio (0 : ℝ)).Nontrivial from
      ⟨-2, by norm_num, -1, by norm_num, by norm_num⟩)
  let f := fun k (z : ℝ × E) =>
    ((S.term (G.subsequence k)).flow.flow.metric z.1).c7 (e k) z.2
  let W := fun k => Ioo (-d) 0 ×ˢ (K ∩ U k)
  have hf (k : ℕ) : Qp ℝ ∞ (f k) (Iio 0 ×ˢ U k) :=
    (cJl k).cux isOpen_Iio (hU k) (he k)
  have hrange (k : ℕ) : MapsTo (ah6 2 (f k)) (Iio 0 ×ˢ U k) (boI 3) := by
    intro z hz
    change ((aEy 3 (ah6 2 (f k) z)).1).IsInvertible
    rw [aRi]
    exact ((S.term (G.subsequence k)).flow.flow.metric z.1).aVi
      (hi k z.2 hz.2).injective
  have aoC (k : ℕ) (z : ℝ × E) (hz : z ∈ Iio 0 ×ˢ U k) :
      deriv (fun t => f k (t, z.2)) z.1 = a0J 3 (ah6 2 (f k) z) := by
    rw [a0J, Function.comp_apply, aRi]
    exact dRe (cJl k)
      isOpen_Iio (hU k) (he k) (hi k) hz.1 hz.2
  have hall (r : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k : ℕ in atTop,
      ∀ z ∈ W k, ∀ j ≤ r, ‖iteratedFDeriv ℝ j (fun x => f k (z.1, x)) z.2‖ ≤ B := by
    obtain ⟨B, hB, hbound⟩ :=
      S.yF5 G P adh hcomplete q hK hKc hd r
    exact ⟨B, hB, hbound.mono fun k hk z hz j hj =>
      hk z.1 ⟨hz.1.1.le, hz.1.2.le⟩ z.2 hz.2.1 j hj⟩
  have ag1 (r : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k : ℕ in atTop,
      ∀ z ∈ W k, ‖iteratedFDeriv ℝ r (fun x => f k (z.1, x)) z.2‖ ≤ B := by
    obtain ⟨B, hB, hbound⟩ := hall r
    exact ⟨B, hB, hbound.mono fun k hk z hz => hk z hz r le_rfl⟩
  obtain ⟨a, b, ha, _, hell⟩ :=
    S.mdR G P adh hcomplete q hK hKc hd
  have hcompact (r : ℕ) : ∃ Q : Set (Jet E (aaT 3) (2 + r)),
      Qd Q ∧ Q ⊆ (aR2 2 r) ⁻¹' boI 3 ∧
        ∀ᶠ k : ℕ in atTop, MapsTo (ah6 (2 + r) (f k)) (W k) Q := by
    obtain ⟨B, hB, hbound⟩ := hall (2 + r)
    obtain ⟨Q, hQ, hQU, agg⟩ := da7 3 r ha B
    refine ⟨Q, hQ, hQU, ?_⟩
    filter_upwards [hbound, hell] with k hk heq z hz
    apply agg
    · exact (pi_norm_le_iff_of_nonneg hB).mpr (fun j => hk z hz j (by omega))
    · intro v
      exact (heq z.1 ⟨hz.1.1.le, hz.1.2.le⟩ z.2 hz.2.1 v).1
  obtain ⟨B, hB, hbound⟩ := eqP atTop
    (bAv 3) (bIO 3)
    f (fun _ => Iio 0) U W hf (fun _ => isOpen_Iio) hU
    (fun _ _ hz => ⟨hz.1.2, hz.2.2⟩) hrange aoC ag1 hcompact m
  have hc : Qm c.symm K :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.mono hKc
  obtain ⟨j, hj⟩ := G.aoZ (hK.image_of_continuousOn hc)
  have hmono : Ja G.exhaustion := monotone_nat_of_le_succ G.aM9
  refine ⟨B, hB, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop j] with k hk hjk t ht x hx
  exact hk (t, x) ⟨ht, hx, hKc hx, hmono hjk (hj (mem_image_of_mem _ hx))⟩
theorem j0k
    (q : G.f9.carrier) {x₀ : Qa ℝ (Fin 3)} {ρ : ℝ}
    (lC : Metric.closedBall x₀ ρ ⊆ (extChartAt (𝓡 3) q).target) :
    ∀ᶠ k : ℕ in atTop, Qp ℝ ∞
      (fun z : ℝ × Qa ℝ (Fin 3) =>
        ((S.term (G.subsequence k)).flow.flow.metric z.1).c7
          (G.embedding k ∘ (extChartAt (𝓡 3) q).symm) z.2)
      (Iic 0 ×ˢ Metric.closedBall x₀ ρ) := by
  let c := extChartAt (𝓡 3) q
  have hc : Qm c.symm (Metric.closedBall x₀ ρ) :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.mono lC
  obtain ⟨j, hj⟩ := G.aoZ
    ((isCompact_closedBall x₀ ρ).image_of_continuousOn hc)
  have hmono : Ja G.exhaustion := monotone_nat_of_le_succ G.aM9
  filter_upwards [eventually_ge_atTop j] with k hjk
  let U := c.target ∩ c.symm ⁻¹' G.exhaustion k
  have hU : IsOpen U := (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.isOpen_inter_preimage
    (isOpen_extChartAt_target q) (G.ae9 k)
  have he : Qj (𝓡 3) (𝓡 3) ∞ (G.embedding k ∘ c.symm) U := by
    intro x hx
    exact ((S.f0O G q hx.1).comp
      (𝓡 3) (S.term (G.subsequence k)).carrier.carrier
      (G.aRj k ⟨_, hx.2⟩)).contMDiffAt.contMDiffWithinAt
  exact ((S.term (G.subsequence k)).flow.flow.bdY hU he).mono
    (prod_mono subset_rfl fun x hx => ⟨lC hx, hmono hjk (hj (mem_image_of_mem _ hx))⟩)
theorem yF8
    (P : auG)
    (adh : bwv S)
    (hcomplete : G.f9.aio (G.m4.metric 0))
    (q : G.f9.carrier) {x₀ : Qa ℝ (Fin 3)} {ρ : ℝ} (hρ : 0 < ρ)
    (lC : Metric.closedBall x₀ ρ ⊆ (extChartAt (𝓡 3) q).target)
    {K : Set (ℝ × Qa ℝ (Fin 3))} (hK : Qd K)
    (hKΩ : K ⊆ Iic 0 ×ˢ Metric.closedBall x₀ ρ) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k : ℕ in atTop, ∀ z ∈ K,
      ‖iteratedFDerivWithin ℝ m (fun w : ℝ × Qa ℝ (Fin 3) =>
        ((S.term (G.subsequence k)).flow.flow.metric w.1).c7
          (G.embedding k ∘ (extChartAt (𝓡 3) q).symm) w.2)
        (Iic 0 ×ˢ Metric.closedBall x₀ ρ) z‖ ≤ B := by
  let E := Qa ℝ (Fin 3)
  let Ω : Set (ℝ × E) := Iic 0 ×ˢ Metric.closedBall x₀ ρ
  have hconvex : Convex ℝ Ω := (convex_Iic 0).prod (convex_closedBall x₀ ρ)
  have hne : (interior Ω).Nonempty := by
    rw [show Ω = Iic 0 ×ˢ Metric.closedBall x₀ ρ from rfl,
      interior_prod_eq, interior_Iic, interior_closedBall x₀ hρ.ne']
    exact ⟨(-1, x₀), by simp [hρ]⟩
  have hunique := uniqueDiffOn_convex hconvex hne
  obtain ⟨b, hb⟩ := hK.exists_bound_of_continuousOn
    (continuous_fst.continuousOn : Qm (fun z : ℝ × E => z.1) K)
  let d := max b 1 + 1
  have hd : 1 ≤ d := by dsimp [d]; linarith [le_max_right b 1]
  obtain ⟨B, hB, hbound⟩ := S.yF7
    G P adh hcomplete q (isCompact_closedBall x₀ ρ) lC hd m
  refine ⟨B, hB, ?_⟩
  filter_upwards [hbound, S.j0k G q lC]
    with k hk hf z hz
  let f : ℝ × E → aaT 3 := fun w =>
    ((S.term (G.subsequence k)).flow.flow.metric w.1).c7
      (G.embedding k ∘ (extChartAt (𝓡 3) q).symm) w.2
  let U : Set (ℝ × E) := Ioo (-d) 0 ×ˢ Metric.ball x₀ ρ
  have hUo : IsOpen U := isOpen_Ioo.prod Metric.isOpen_ball
  have hUΩ : U ⊆ Ω := prod_mono (fun _ ht => ht.2.le) Metric.ball_subset_closedBall
  have dDN : z ∈ closure U := by
    rw [show U = Ioo (-d) 0 ×ˢ Metric.ball x₀ ρ from rfl, closure_prod_eq,
      closure_Ioo (by linarith : -d ≠ 0), closure_ball x₀ hρ.ne']
    refine ⟨⟨?_, (hKΩ hz).1⟩, (hKΩ hz).2⟩
    have hbz : -b ≤ z.1 := (abs_le.mp (by simpa only [Real.norm_eq_abs] using hb z hz)).1
    dsimp [d]
    linarith [le_max_left b 1]
  have hm : (m : ℕ∞ω) ≤ (∞ : ℕ∞ω) := WithTop.coe_le_coe.mpr (le_top : (m : ℕ∞) ≤ ⊤)
  apply ContinuousWithinAt.closure_le dDN
    ((hf.continuousOn_iteratedFDerivWithin hm hunique z (hKΩ hz)).norm.mono hUΩ)
    continuousWithinAt_const
  intro y hy
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hunique
    ((hf.contDiffAt (mem_of_superset (hUo.mem_nhds hy) hUΩ)).of_le hm) (hUΩ hy)]
  exact hk y.1 hy.1 y.2 (Metric.ball_subset_closedBall hy.2)
end PoincareMT.ami
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.cck
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
local instance afoM (D : d5 3) : Qt D.carrier :=
  connectedSpace_iff_univ.mpr D.connected
variable (C : ℕ → d5.{0} 3)
  (K : ∀ k, oz 3 (C k).carrier) (p : ∀ k, (C k).carrier)
  (G : al3 C (fun k t => (K k).flow.metric (t - 1)) p 1)
theorem gLc :
    ∀ t : ℝ, t < 1 → ∀ x : G.f9.carrier,
      (G.m4.connection t).aaO x := by
  let F (k : ℕ) : bY 3 (C k).carrier ((fun t : ℝ => t - 1) ⁻¹' Iic 0) :=
    (K k).flow.bd3 1
  apply G.eSK F (by norm_num) ?_ ?_
  · intro a b hb
    exact Eventually.of_forall fun k t ht => by
      change t - 1 ≤ 0
      linarith [ht.2]
  · intro t ht
    change t < 1 at ht
    exact Eventually.of_forall fun k x =>
      (K k).au2 (t - 1) (by linarith) x
theorem iCG
    (P : auG)
    {κ : ℝ} (hκ : 0 < κ) (aaS : ∀ k, (K k).kappa = κ)
    (adh : ∀ r : ℝ, 0 < r → ∃ B : ℝ, 0 ≤ B ∧
      ∀ k t, t ≤ 0 → ∀ x ∈ ((K k).flow.metric 0).ball (p k) r,
        |((K k).flow.connection t).iQ x| ≤ B)
    (hcomplete : G.f9.aio (G.m4.metric 0)) :
    ∀ t : ℝ, t < 1 → G.f9.aio (G.m4.metric t) := by
  intro t ht
  obtain ⟨a, b, ha, hb, hb1, htw⟩ := cmY
    (by norm_num : (0 : ℝ) < 1) isCompact_singleton (singleton_subset_iff.mpr ht)
  let F (k : ℕ) : bY 3 (C k).carrier ((fun t : ℝ => t - 1) ⁻¹' Iic 0) :=
    (K k).flow.bd3 1
  have hsub (k : ℕ) : Ioo a b ⊆ (fun t : ℝ => t - 1) ⁻¹' Iic 0 := by
    intro u hu
    change u - 1 ≤ 0
    linarith [hu.2]
  have aeG : ∀ r : ℝ, 0 < r → ∃ B : ℝ, 0 ≤ B ∧
      ∀ k t, t ≤ 0 → ∀ x ∈ ((K (G.subsequence k)).flow.metric 0).ball (p (G.subsequence k)) r,
        |((K (G.subsequence k)).flow.connection t).iQ x| ≤ B := by
    intro r hr
    obtain ⟨B, hB, hbound⟩ := adh r hr
    exact ⟨B, hB, fun k => hbound (G.subsequence k)⟩
  let H := c3v (fun k => C (G.subsequence k))
    (fun k => K (G.subsequence k)) (fun k => p (G.subsequence k)) P
    hκ (fun k => aaS (G.subsequence k)) aeG ha hb hb1.le
  let W : adL H.sequence :=
    G.window F (ha.trans hb) hb1.le 0 hsub
  exact W.drp hcomplete t (htw (mem_singleton t))
theorem yFH
    (P : auG)
    {κ : ℝ} (hκ : 0 < κ) (aaS : ∀ k, (K k).kappa = κ)
    (adh : ∀ r : ℝ, 0 < r → ∃ B : ℝ, 0 ≤ B ∧
      ∀ k t, t ≤ 0 → ∀ x ∈ ((K k).flow.metric 0).ball (p k) r,
        |((K k).flow.connection t).iQ x| ≤ B) :
    ∃ G : al3 C (fun k t => (K k).flow.metric (t - 1)) p 1,
      (∀ t : ℝ, t < 1 → G.f9.aio (G.m4.metric t)) ∧
      ∀ t : ℝ, t < 1 → ∀ x : G.f9.carrier,
        (G.m4.connection t).aaO x := by
  obtain ⟨G, hG⟩ := gLb C K p P hκ aaS adh
  exact ⟨G, iCG C K p G P hκ aaS adh hG,
    gLc C K p G⟩
end PoincareMT.cck
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.cck
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
local instance yHL (D : d5 3) : Qt D.carrier :=
  connectedSpace_iff_univ.mpr D.connected
variable (C : ℕ → d5.{0} 3)
  (K : ∀ k, oz 3 (C k).carrier) (p : ∀ k, (C k).carrier)
theorem j0h
    (G : al3 C (fun k t => (K k).flow.metric (t - 1)) p 1)
    {κ : ℝ} (aaS : ∀ k, (K k).kappa = κ)
    (hcomplete : ∀ t : ℝ, t < 1 → G.f9.aio (G.m4.metric t))
    {t r : ℝ} (ht : t < 1) (q : G.f9.carrier) (hr : 0 < r)
    (kq : ∀ s ∈ Ioc (t - r ^ 2) t, ∀ x ∈ (G.m4.metric t).ball q r,
      |(G.m4.connection s).iQ x| ≤ r⁻¹ ^ 2) :
    ENNReal.ofReal (κ * r ^ 3) ≤ m7 (G.m4.metric t)
      ((G.m4.metric t).ball q r) := by
  let F (k : ℕ) : bY 3 (C k).carrier ((fun t : ℝ => t - 1) ⁻¹' Iic 0) :=
    (K k).flow.bd3 1
  obtain ⟨a, b, ha, hb, hb1, ko⟩ := cmY
    (by norm_num : (0 : ℝ) < 1) isCompact_Icc
    (show Icc (t - r ^ 2) t ⊆ Iio 1 from fun s hs => hs.2.trans_lt ht)
  have hsub : ∀ k : ℕ, Ioo a b ⊆ (fun u : ℝ => u - 1) ⁻¹' Iic 0 := by
    intro k u hu
    change u - 1 ≤ 0
    linarith [hu.2]
  let W := G.window F (ha.trans hb) hb1.le 0 hsub
  rw [auP]
  apply W.p5E
    ko (hcomplete t ht) q hr κ ?_ kq
  intro ρ hρ _
  refine Eventually.of_forall fun k hk => ?_
  have hnc := (K (G.subsequence (k + 0))).asd ρ hρ (t - 1) (by linarith)
    (G.embedding (k + 0) q) ρ hρ le_rfl (by
      intro s hs x hx
      have hs' : s + 1 ∈ Ioc (t - ρ ^ 2) t := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hbound := hk (s + 1) hs' x hx
      change |((K (G.subsequence (k + 0))).flow.connection (s + 1 - 1)).iQ x|
        ≤ ρ⁻¹ ^ 2 at hbound
      have hshift : s + 1 - 1 = s := by ring
      rw [hshift] at hbound
      exact hbound)
  rw [aaS, auP] at hnc
  exact hnc
end PoincareMT.cck
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space d5.t3Space
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
set_option synthInstance.maxHeartbeats 400000 in
theorem yLN
    (bFE : c3z.{0, 0, 0, 0, 0})
    {T τ : ℝ} (hτ : 0 < τ) (hτT : τ < T)
    {S : auw 3 (-T / 2) (T / 2)}
    (G : adL S)
    (axR : ∀ k, bY 3 (S.carrier k).carrier (Icc (-T) 0))
    (F : bY 3 G.f9.carrier (Icc (-τ) 0)) :
    let ψ := fun (k : ℕ) (x : G.f9.carrier) =>
      ((G.embedding k).toFun (0, x)).2
    let f := fun (q : G.f9.carrier) k
        (z : ℝ × EuclideanSpace ℝ (Fin 3)) =>
      ((axR (G.subsequence k)).metric z.1).c7
        (ψ k ∘ (extChartAt (𝓡 3) q).symm) z.2
    let g := fun (q : G.f9.carrier)
        (z : ℝ × EuclideanSpace ℝ (Fin 3)) =>
      (F.metric z.1).c7 (extChartAt (𝓡 3) q).symm z.2
    (∀ (q : G.f9.carrier) (m : ℕ)
        (K : Set (ℝ × EuclideanSpace ℝ (Fin 3))),
      IsCompact K → K ⊆ Icc (-τ) 0 ×ˢ (extChartAt (𝓡 3) q).target →
      TendstoUniformlyOn
        (fun k => iteratedFDerivWithin ℝ m (f q k)
          (Icc (-τ) 0 ×ˢ (extChartAt (𝓡 3) q).target))
        (iteratedFDerivWithin ℝ m (g q)
          (Icc (-τ) 0 ×ˢ (extChartAt (𝓡 3) q).target)) atTop K) →
    (∀ t ∈ Icc (-τ) 0, ∀ x : G.f9.carrier,
      Tendsto (fun k =>
        ((axR (G.subsequence k)).connection t).agn (ψ k x))
        atTop (𝓝 0)) →
    ∀ t ∈ Icc (-τ) 0, ∀ x : G.f9.carrier,
      Tendsto (fun k =>
        ((axR (G.subsequence k)).connection t).aF (ψ k x))
        atTop (𝓝 ((F.connection t).aF x)) ∧
      Tendsto (fun k =>
        ((axR (G.subsequence k)).connection t).iQ (ψ k x))
        atTop (𝓝 ((F.connection t).iQ x)) ∧
      (F.connection t).aaO x := by
  classical
  intro ψ f g qO aDz t ht x
  have ag1 := yLO bFE hτ hτT G axR F qO
  let c := extChartAt (𝓡 3) x
  let p := c x
  have hp : p ∈ c.target := mem_extChartAt_target x
  have hcx : c.symm p = x := c.left_inv (mem_extChartAt_source x)
  obtain ⟨h, Dh, V, hVo, hpV, hV, heq⟩ :=
    G.f9.bDa (F.metric t) x t p hp
  have hg : ∀ᶠ y in 𝓝 p, ∀ a b : Fin 3,
      h.jd y (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b) =
      G.f9.ahT x
        (fun _ y v w => G.f9.aGK (F.metric t) y v w) a b (t, y) :=
    Filter.Eventually.mono (hVo.mem_nhds hpV) heq
  have iC4 (r : ℕ) (_hr : r ≤ 2) (a b : Fin 3) :
      Tendsto (fun k => iteratedFDeriv ℝ r
        (fun y => ((axR (G.subsequence k)).metric t).c7
          (ψ k ∘ c.symm) y (EuclideanSpace.basisFun (Fin 3) ℝ a)
          (EuclideanSpace.basisFun (Fin 3) ℝ b)) p) atTop
        (𝓝 (iteratedFDeriv ℝ r
          (fun y => h.inner y (EuclideanSpace.basisFun (Fin 3) ℝ a)
            (EuclideanSpace.basisFun (Fin 3) ℝ b)) p)) := by
    rw [G.f9.bXw
      x _ t p h hg r a b]
    exact ag1 x p hp t ht r a b
  have hT : 0 < T := hτ.trans hτT
  have hzero : (0 : ℝ) ∈ Ioo (-T / 2) (T / 2) := ⟨by linarith, by linarith⟩
  have af9 : IsCompact ({x} : Set G.f9.carrier) := isCompact_singleton
  obtain ⟨N, hN⟩ := G.aoZ af9
  have jw : ∀ᶠ k : ℕ in atTop, ∀ᶠ y in 𝓝 p,
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ (ψ k ∘ c.symm) y ∧
        Function.Injective (mfderiv (𝓡 3) (𝓡 3) (ψ k ∘ c.symm) y) := by
    filter_upwards [eventually_ge_atTop N] with k hk
    let W := c.target ∩ c.symm ⁻¹' G.exhaustion k
    have hW : IsOpen W :=
      (contMDiffOn_extChartAt_symm (n := ∞) x).continuousOn.isOpen_inter_preimage
        (isOpen_extChartAt_target x) (G.ae9 k)
    have hpW : p ∈ W := by
      refine ⟨hp, ?_⟩
      change c.symm p ∈ G.exhaustion k
      rw [hcx]
      exact G.auQ hk (hN (mem_singleton x))
    filter_upwards [hW.mem_nhds hpW] with y hy
    have hc : ContMDiffAt (𝓡 3) (𝓡 3) ∞ c.symm y :=
      (contMDiffWithinAt_extChartAt_symm_target (n := ∞) x hy.1).contMDiffAt
        (extChartAt_target_mem_nhds' hy.1)
    have hf : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (ψ k) (c.symm y) :=
      (G.embedding k).aVQ (G.ae9 k) hzero hy.2
    refine ⟨hf.comp y hc, ?_⟩
    rw [mfderiv_comp y (hf.mdifferentiableAt (by simp))
      (hc.mdifferentiableAt (by simp))]
    have hi : (mfderiv (𝓡 3) (𝓡 3) c.symm y).IsInvertible := by
      simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
        isInvertible_mfderivWithin_extChartAt_symm hy.1
    exact ((G.embedding k).f0Z
      (G.ae9 k) hzero hy.2).comp hi.injective
  have hd : Tendsto (fun k =>
      ((axR (G.subsequence k)).connection t).agn
        ((ψ k ∘ c.symm) p)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, hcx] using aDz t ht x
  obtain ⟨hscalar, yZ⟩ :=
    p7J
      (fun k : ℕ => (axR (G.subsequence k)).connection t)
      (fun k => ψ k ∘ c.symm) Dh p jw iC4 hd
  have hnorm := aO.fYz
    (fun k : ℕ => (axR (G.subsequence k)).connection t)
    (fun k => ψ k ∘ c.symm) Dh (fun _ : ℕ => p) p jw iC4
  have d7 : ∀ y ∈ V, ∀ u v : TangentSpace (𝓡 3) y,
      h.inner y u v = (F.metric t).inner (c.symm y)
        (mfderiv (𝓡 3) (𝓡 3) c.symm y u)
        (mfderiv (𝓡 3) (𝓡 3) c.symm y v) := by
    intro y hy
    have hB : h.jd y = (F.metric t).c7 c.symm y := by
      apply ContinuousLinearMap.coe_injective
      apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
      intro a
      apply ContinuousLinearMap.coe_injective
      apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
      exact heq y hy a
    intro u v
    exact congrArg (fun B => B u v) hB
  have hsmooth : ContMDiffOn (𝓡 3) (𝓡 3) ∞ c.symm V :=
    (contMDiffOn_extChartAt_symm (n := ∞) x).mono hV
  have mfo : Dh.aF p = (F.connection t).aF x := by
    have hs := Dh.av9 (F.connection t)
      hVo hsmooth d7 hpV
    simpa only [hcx] using hs
  have mfp :
      Dh.aaO p ↔ (F.connection t).aaO x := by
    have hs := Dh.bOd (F.connection t)
      hVo hsmooth d7 hpV
    simpa only [hcx] using hs
  have icR : Dh.iQ p = (F.connection t).iQ x := by
    have hn := G.f9.exA
      (F.metric t) (F.connection t) x t p hp h Dh hg
    change Dh.iQ p = (F.connection t).iQ (c.symm p) at hn
    rw [hcx] at hn
    exact hn
  rw [mfo] at hscalar
  rw [icR] at hnorm
  refine ⟨?_, ?_, mfp.mp yZ⟩
  · simpa only [Function.comp_apply, hcx] using hscalar
  · simpa only [Function.comp_apply, hcx] using hnorm
end PoincareMT.M30
end
section
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space d5.t3Space
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
theorem yLq
    (bJI : cTX.{0})
    {n : ℕ} {T τ : ℝ} (hτ : 0 < τ) (hτT : τ < T)
    {S : auw n (-T / 2) (T / 2)}
    (G : adL S)
    (axR : ∀ k, bY n (S.carrier k).carrier (Icc (-T) 0))
    (d7 : ∀ k t, (axR k).metric t =
      (S.flow k).flow.metric (t + T / 2)) :
    let f := fun (q : G.f9.carrier) k
        (z : ℝ × EuclideanSpace ℝ (Fin n)) =>
      ((axR (G.subsequence k)).metric z.1).c7
        ((fun y => ((G.embedding k).toFun (0, y)).2) ∘
          (extChartAt (𝓡 n) q).symm) z.2
    (∀ (q : G.f9.carrier) (x₀ : EuclideanSpace ℝ (Fin n)),
      x₀ ∈ (extChartAt (𝓡 n) q).target →
      ∃ r : ℝ, 0 < r ∧
        Metric.closedBall x₀ r ⊆ (extChartAt (𝓡 n) q).target ∧
        ∃ α : ℝ, 0 < α ∧
          (∀ᶠ k : ℕ in atTop,
            ∀ z ∈ Icc (-τ) 0 ×ˢ Metric.closedBall x₀ r,
            ∀ v : EuclideanSpace ℝ (Fin n),
              α * ‖v‖ ^ 2 ≤ f q k z v v) ∧
          (∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop,
            ∀ z ∈ Icc (-τ) 0 ×ˢ Metric.closedBall x₀ r,
              ‖iteratedFDerivWithin ℝ m (f q k)
                (Icc (-τ) 0 ×ˢ Metric.closedBall x₀ r) z‖ ≤ C)) →
    ∃ F : bY n G.f9.carrier (Icc (-τ) 0),
      (∀ t ∈ Ico (-τ) 0,
        F.metric t = G.m4.flow.metric (t + T / 2)) ∧
      ∀ (q : G.f9.carrier) (m : ℕ)
        (K : Set (ℝ × EuclideanSpace ℝ (Fin n))),
        IsCompact K → K ⊆ Icc (-τ) 0 ×ˢ (extChartAt (𝓡 n) q).target →
        TendstoUniformlyOn
          (fun k => iteratedFDerivWithin ℝ m (f q k)
            (Icc (-τ) 0 ×ˢ (extChartAt (𝓡 n) q).target))
          (iteratedFDerivWithin ℝ m
            (fun z : ℝ × EuclideanSpace ℝ (Fin n) =>
              (F.metric z.1).c7 (extChartAt (𝓡 n) q).symm z.2)
            (Icc (-τ) 0 ×ˢ (extChartAt (𝓡 n) q).target)) atTop K := by
  classical
  intro f hlocal
  have htime : -τ < 0 := by linarith
  have hclosure : closure (Ioo (-τ) (0 : ℝ)) = Icc (-τ) 0 :=
    closure_Ioo htime.ne
  have aXZ : (fun t : ℝ => t + T / 2) '' Ico (-τ) 0 ⊆
      Ioo (-T / 2) (T / 2) := by
    rintro s ⟨t, ht, rfl⟩
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have yMI : (Ico (-τ) (0 : ℝ)).Nontrivial :=
    ⟨-τ, ⟨le_rfl, htime⟩, -τ / 2,
      ⟨by linarith, by linarith⟩, by linarith⟩
  have yMJ : (Ioo (-τ) (0 : ℝ)).Nontrivial :=
    ⟨-τ / 2, ⟨by linarith, by linarith⟩, -τ / 3,
      ⟨by linarith, by linarith⟩, by linarith⟩
  let gLy : bY n G.f9.carrier (Ico (-τ) 0) :=
    G.m4.flow.translate (T / 2) aXZ ordConnected_Ico yMI
  let Fint : bY n G.f9.carrier (Ioo (-τ) 0) :=
    Poincare.Geometry.bY.ad8.asr gLy
      (fun t ht => ⟨ht.1.le, ht.2⟩) ordConnected_Ioo yMJ
  have edU (t : ℝ) : gLy.metric t =
      G.m4.flow.metric (t + T / 2) := rfl
  have bzV (t : ℝ) : Fint.metric t =
      G.m4.flow.metric (t + T / 2) := rfl
  have hcenter (q : G.f9.carrier) :=
    hlocal q (extChartAt (𝓡 n) q q) (mem_extChartAt_target q)
  choose r hr hball α hα f0Y hbounds using hcenter
  let U (q : G.f9.carrier) : Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨Metric.ball (extChartAt (𝓡 n) q q) (r q), Metric.isOpen_ball⟩
  have yMK (q : G.f9.carrier) :=
    p7V bJI hτ hτT G axR d7
      q (extChartAt (𝓡 n) q q) (hr q) (hball q) (α q) (hα q)
      (f0Y q) (hbounds q)
  choose B aGh hB hBg hsymm jG cbN qO using yMK
  let c (q : G.f9.carrier) : PartialDiffeomorph (𝓡 n) (𝓡 n)
      G.f9.carrier (EuclideanSpace ℝ (Fin n)) ∞ := {
    toPartialEquiv := (chartAt (EuclideanSpace ℝ (Fin n)) q).toPartialEquiv
    open_source := (chartAt (EuclideanSpace ℝ (Fin n)) q).open_source
    open_target := (chartAt (EuclideanSpace ℝ (Fin n)) q).open_target
    contMDiffOn_toFun := contMDiffOn_chart
    contMDiffOn_invFun := contMDiffOn_chart_symm }
  have cxT (q : G.f9.carrier) :
      ((c q).symm : EuclideanSpace ℝ (Fin n) → G.f9.carrier) =
        (extChartAt (𝓡 n) q).symm := by
    rw [extChartAt_coe_symm]
    rfl
  have bmz (q : G.f9.carrier) :
      (c q).symm.source = (extChartAt (𝓡 n) q).target := by
    change (c q).target = _
    simp only [extChartAt_target, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, preimage_id, range_id, inter_univ]
    rfl
  have hU (q : G.f9.carrier) :
      (U q : Set (EuclideanSpace ℝ (Fin n))) ⊆ (c q).symm.source := by
    rw [bmz]
    exact Metric.ball_subset_closedBall.trans (hball q)
  let e (q : G.f9.carrier) : U q → G.f9.carrier :=
    fun x => (c q).symm x
  have he (q : G.f9.carrier) :
      IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (e q) := by
    intro x
    exact (Poincare.auM (𝓡 n) (U q) x).comp
      (𝓡 n) G.f9.carrier ⟨(c q).symm, hU q x.property, Set.eqOn_refl _ _⟩
  have hcover (y : G.f9.carrier) : ∃ q x, e q x = y := by
    refine ⟨y, ⟨extChartAt (𝓡 n) y y, Metric.mem_ball_self (hr y)⟩, ?_⟩
    change (c y).symm (extChartAt (𝓡 n) y y) = y
    rw [cxT]
    exact (extChartAt (𝓡 n) y).left_inv (mem_extChartAt_source y)
  have hinterior (t : ℝ) (ht : t ∈ Ioo (-τ) 0) (q : G.f9.carrier)
      (x : U q) (v w : TangentSpace (𝓡 n) x) :
      ((aGh q).metric t).inner x v w = (Fint.metric t).inner (e q x)
        (mfderiv (𝓡 n) (𝓡 n) (e q) x v)
        (mfderiv (𝓡 n) (𝓡 n) (e q) x w) := by
    have hpoint : (t, (x : EuclideanSpace ℝ (Fin n))) ∈
        interior (Icc (-τ) 0 ×ˢ Metric.closedBall (extChartAt (𝓡 n) q q) (r q)) := by
      rw [interior_prod_eq, interior_Icc, interior_closedBall _ (hr q).ne']
      exact ⟨ht, x.property⟩
    have hvalue : B q (t, (x : EuclideanSpace ℝ (Fin n))) =
        (G.m4.flow.metric (t + T / 2)).c7
          (extChartAt (𝓡 n) q).symm x := hBg q hpoint
    have hpull := Fint.jL8 (c q).symm (U q) (hU q) t x v w
    change (Fint.metric t).inner (e q x)
      (mfderiv (𝓡 n) (𝓡 n) (e q) x v)
      (mfderiv (𝓡 n) (𝓡 n) (e q) x w) =
        (Fint.metric t).c7 (c q).symm x v w at hpull
    rw [cxT q, bzV t] at hpull
    exact (cbN q t (Ioo_subset_Icc_self ht) x v w).trans
      ((congrArg (fun A => A v w) hvalue).trans hpull.symm)
  let : Nonempty G.f9.carrier := ⟨G.m4.base⟩
  obtain ⟨F, hF, _⟩ := p7T
    htime Fint aGh e he hcover hinterior
  have iDc (g₁ g₂ : RiemannianMetric n G.f9.carrier)
      (hinner : g₁.inner = g₂.inner) : g₁ = g₂ := by
    cases g₁
    cases g₂
    cases hinner
    rfl
  have aya (t : ℝ) (ht : t ∈ Ico (-τ) 0) : F.metric t = gLy.metric t := by
    apply iDc
    funext y
    ext v w
    have heq : EqOn (fun s => (F.metric s).inner y v w)
        (fun s => (gLy.metric s).inner y v w) (Ioo (-τ) 0) := by
      intro s hs
      dsimp only
      rw [hF s hs]
      rfl
    have hleft : ContinuousOn (fun s => (F.metric s).inner y v w) (Ico (-τ) 0) := by
      intro s hs
      exact ((F.equation s ⟨hs.1, hs.2.le⟩ y v w).continuousWithinAt).mono
        (fun u hu => ⟨hu.1, hu.2.le⟩)
    have hright : ContinuousOn (fun s => (gLy.metric s).inner y v w) (Ico (-τ) 0) :=
      fun s hs => (gLy.equation s hs y v w).continuousWithinAt
    exact heq.of_subset_closure hleft hright
      (fun s hs => ⟨hs.1.le, hs.2⟩)
      (by rw [hclosure]; exact fun s hs => ⟨hs.1, hs.2.le⟩) ht
  refine ⟨F, fun t ht => (aya t ht).trans (edU t), ?_⟩
  intro q m K hK cZN
  let D := Icc (-τ) 0 ×ˢ (extChartAt (𝓡 n) q).target
  let A := fun z : ℝ × EuclideanSpace ℝ (Fin n) =>
    (F.metric z.1).c7 (extChartAt (𝓡 n) q).symm z.2
  change TendstoUniformlyOn
    (fun k => iteratedFDerivWithin ℝ m (f q k) D)
    (iteratedFDerivWithin ℝ m A D) atTop K
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
  apply TendstoLocallyUniformlyOn.mono (s := D) _ cZN
  apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
  intro z hz
  obtain ⟨r, hr, hball, α, hα, f0Y, hbounds⟩ := hlocal q z.2 hz.2
  obtain ⟨B, _, hB, hBg, _, _, _, qO⟩ :=
    p7V bJI hτ hτT G axR d7
      q z.2 hr hball α hα f0Y hbounds
  let Ω := Icc (-τ) 0 ×ˢ Metric.closedBall z.2 r
  let Γ := Icc (-τ) 0 ×ˢ Metric.ball z.2 r
  let O := (univ : Set ℝ) ×ˢ Metric.ball z.2 r
  have hΓΩ : Γ ⊆ Ω := fun p hp => ⟨hp.1, Metric.ball_subset_closedBall hp.2⟩
  have hΓD : Γ ⊆ D := fun p hp =>
    ⟨hp.1, hball (Metric.ball_subset_closedBall hp.2)⟩
  have yMM : Γ = Ω ∩ O := by
    ext p
    constructor
    · intro hp
      exact ⟨hΓΩ hp, ⟨mem_univ _, hp.2⟩⟩
    · intro hp
      exact ⟨hp.1.1, hp.2.2⟩
  have p7X : Γ = D ∩ O := by
    ext p
    constructor
    · intro hp
      exact ⟨hΓD hp, ⟨mem_univ _, hp.2⟩⟩
    · intro hp
      exact ⟨hp.1.1, hp.2.2⟩
  have hO : IsOpen O := isOpen_univ.prod Metric.isOpen_ball
  have yMN : Γ ∈ 𝓝[D] z := by
    rw [p7X]
    exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (hO.mem_nhds ⟨mem_univ _, Metric.mem_ball_self hr⟩))
  have hBA : EqOn B A Γ := by
    intro p hp
    ext v w
    have ep0 : ContinuousOn (fun s => B (s, p.2)) (Icc (-τ) 0) :=
      hB.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun s hs => ⟨hs, Metric.ball_subset_closedBall hp.2⟩)
    have yMO : ContinuousOn (fun s => B (s, p.2) v w) (Icc (-τ) 0) :=
      (ep0.clm_apply continuousOn_const).clm_apply continuousOn_const
    have mb3 : ContinuousOn (fun s => A (s, p.2) v w) (Icc (-τ) 0) := by
      intro s hs
      exact (F.equation s hs ((extChartAt (𝓡 n) q).symm p.2)
        (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) q).symm p.2 v)
        (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) q).symm p.2 w)).continuousWithinAt
    have heq : EqOn (fun s => B (s, p.2) v w)
        (fun s => A (s, p.2) v w) (Ioo (-τ) 0) := by
      intro s hs
      have hpoint : (s, p.2) ∈
          interior (Icc (-τ) 0 ×ˢ Metric.closedBall z.2 r) := by
        rw [interior_prod_eq, interior_Icc, interior_closedBall _ hr.ne']
        exact ⟨hs, hp.2⟩
      have hvalue : B (s, p.2) =
          (G.m4.flow.metric (s + T / 2)).c7
            (extChartAt (𝓡 n) q).symm p.2 := hBg hpoint
      dsimp only [A]
      rw [hF s hs, bzV s]
      exact congrArg (fun C => C v w) hvalue
    exact heq.of_subset_closure yMO mb3 Ioo_subset_Icc_self
      (by rw [hclosure]) hp.1
  have p7Y (C : ℝ × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (p : ℝ × EuclideanSpace ℝ (Fin n)) (hp : p ∈ Γ) :
      iteratedFDerivWithin ℝ m C Γ p = iteratedFDerivWithin ℝ m C Ω p := by
    rw [yMM]
    exact iteratedFDerivWithin_inter_open hO ⟨mem_univ _, hp.2⟩
  have p7Z (C : ℝ × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (p : ℝ × EuclideanSpace ℝ (Fin n)) (hp : p ∈ Γ) :
      iteratedFDerivWithin ℝ m C Γ p = iteratedFDerivWithin ℝ m C D p := by
    rw [p7X]
    exact iteratedFDerivWithin_inter_open hO ⟨mem_univ _, hp.2⟩
  have hsource (k : ℕ) : EqOn
      (iteratedFDerivWithin ℝ m (f q k) Ω)
      (iteratedFDerivWithin ℝ m (f q k) D) Γ := by
    intro p hp
    exact (p7Y (f q k) p hp).symm.trans (p7Z (f q k) p hp)
  have htarget : EqOn (iteratedFDerivWithin ℝ m B Ω)
      (iteratedFDerivWithin ℝ m A D) Γ := by
    intro p hp
    exact (p7Y B p hp).symm.trans
      (((hBA.iteratedFDerivWithin m) hp).trans (p7Z A p hp))
  exact ⟨Γ, yMN, (((qO m).mono hΓΩ).congr
    (Eventually.of_forall hsource)).congr_right htarget⟩
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.oz
variable {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
  [Qn M] [Qx M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qt M]
theorem gC7
    (P : dS3.{u}) (K : oz 3 M)
    (hcompact : Qd (univ : Set M)) :
    ∀ t : ℝ, t ≤ 0 → bTx K t := by
  let : CompactSpace M := ⟨hcompact⟩
  rcases P.gCA K with hpos | ayf
  · exact hpos
  rcases ayf with oq | ayf
  · obtain ⟨C⟩ := oq
    let : CompactSpace (aZ × ℝ) := C.identification.symm.toHomeomorph.compactSpace
    exact (noncompact_univ (aZ × ℝ) isCompact_univ).elim
  rcases ayf with oq | oq
  · obtain ⟨C⟩ := oq
    let : CompactSpace (aSh × ℝ) := C.do8.compactSpace
    exact (noncompact_univ (aSh × ℝ) isCompact_univ).elim
  · obtain ⟨C⟩ := oq
    exact (C.fjR hcompact).elim
end PoincareMT.oz
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
private theorem pev
    {n : ℕ} {M : Type*} [Qb M]
    [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g)
    (φ : Qa ℝ (Fin n) → M) (x : Qa ℝ (Fin n))
    (hφ : ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡 n) (𝓡 n) ∞ φ y ∧
      Function.Injective (mfderiv (𝓡 n) (𝓡 n) φ y)) :
    ∃ gd : Σ h : RiemannianMetric n (Qa ℝ (Fin n)), aO h,
      (gd.1.jd =ᶠ[𝓝 0]
        fun y ↦ g.c7 φ (y + x)) ∧
      gd.2.aF 0 = D.aF (φ x) := by
  obtain ⟨V, hVφ, hVo, hxV⟩ := mem_nhds_iff.mp hφ
  let U := (fun y ↦ y + x) ⁻¹' V
  have hU : IsOpen U := hVo.preimage (continuous_id.add continuous_const)
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ U := by simpa only [U, mem_preimage, zero_add] using hxV
  have hshift : Qv (𝓡 n) (𝓡 n) ∞ (fun y : Qa ℝ (Fin n) ↦ y + x) :=
    (contDiff_id.add contDiff_const).contMDiff
  have hd (y) (hy : y ∈ U) :
      mfderiv (𝓡 n) (𝓡 n) (fun z ↦ φ (z + x)) y = mfderiv (𝓡 n) (𝓡 n) φ (y + x) := by
    have hh := mfderiv_comp y ((hVφ hy).1.mdifferentiableAt (by simp))
      (hshift.mdifferentiable (by simp) y)
    change mfderiv (𝓡 n) (𝓡 n) (φ ∘ (fun z ↦ z + x)) y = _
    rw [hh]
    ext v
    simp +instances [mfderiv_eq_fderiv, fderiv_add_const]
    rfl
  have hpos : ∀ y ∈ U, ∀ v, v ≠ 0 → 0 < g.c7 φ (y + x) v v := by
    intro y hy v hv
    apply g.pos (φ (y + x))
    intro hz
    apply hv
    apply (hVφ hy).2
    rw [map_zero]
    convert! hz using 1
  obtain ⟨h, Dh, W, hWo, h0W, hWU, heq⟩ := RiemannianMetric.aIZ hU h0
    (fun y ↦ g.c7 φ (y + x))
    (fun y hy ↦ ((g.aii (hVφ hy).1).comp y
      (contDiff_id.add contDiff_const).contDiffAt).contDiffWithinAt)
    (fun y _ v w ↦ g.symm _ _ _) hpos
  refine ⟨⟨h, Dh⟩, Filter.Eventually.mono (hWo.mem_nhds h0W) heq, ?_⟩
  have hh := Dh.av9 D (f := fun y ↦ φ (y + x)) hWo
    (fun y hy ↦ ((hVφ (hWU hy)).1.comp y hshift.contMDiffAt).contMDiffWithinAt)
    (fun y hy v w ↦ by
      change h.jd y v w = _
      rw [heq y hy]
      simp +instances only [hd y (hWU hy)]
      rfl) h0W
  simpa only [zero_add] using hh
theorem weq
    {α : Type*} {l : Filter α} [l.NeBot] {n : ℕ}
    {M : α → Type*} [∀ k, Qb (M k)]
    [∀ k, Qf (Qa ℝ (Fin n)) (M k)]
    [∀ k, Qh (𝓡 n) ∞ (M k)]
    {g : ∀ k, RiemannianMetric n (M k)} (D : ∀ k, aO (g k))
    (φ : ∀ k, Qa ℝ (Fin n) → M k)
    {h : RiemannianMetric n (Qa ℝ (Fin n))} (Dh : aO h)
    (x : α → Qa ℝ (Fin n)) (y : Qa ℝ (Fin n))
    (hφ : ∀ᶠ k in l, ∀ᶠ z in 𝓝 (x k), ContMDiffAt (𝓡 n) (𝓡 n) ∞ (φ k) z ∧
      Function.Injective (mfderiv (𝓡 n) (𝓡 n) (φ k) z))
    (qO : ∀ r : ℕ, r ≤ 2 → ∀ a b : Fin n,
      Tendsto (fun k ↦ iteratedFDeriv ℝ r (fun z ↦
        (g k).c7 (φ k) z (EuclideanSpace.basisFun (Fin n) ℝ a)
          (EuclideanSpace.basisFun (Fin n) ℝ b)) (x k)) l
        (𝓝 (iteratedFDeriv ℝ r (fun z ↦ h.inner z (EuclideanSpace.basisFun (Fin n) ℝ a)
          (EuclideanSpace.basisFun (Fin n) ℝ b)) y))) :
    Tendsto (fun k ↦ (D k).aF (φ k (x k))) l
      (𝓝 (Dh.aF y)) := by
  have hreal := hφ.mono fun k hk ↦ pev (D k) (φ k) (x k) hk
  obtain ⟨gd, hgd⟩ := hreal.choice
  obtain ⟨hd, hhd, hnorm⟩ := pev Dh id y (Eventually.of_forall (fun z ↦ by
    refine ⟨contMDiffAt_id, ?_⟩
    rw [mfderiv_id]
    exact Function.injective_id))
  have hid : h.c7 id = h.jd := by
    ext z v w
    simp +instances [RiemannianMetric.c7, mfderiv_id,
      RiemannianMetric.jd]
    rfl
  rw [hid] at hhd
  have hj (r : ℕ) (hr : r ≤ 2) (a b : Fin n) :
      Tendsto (fun k ↦ iteratedFDeriv ℝ r (fun z ↦ (gd k).1.jd z
        (EuclideanSpace.basisFun (Fin n) ℝ a) (EuclideanSpace.basisFun (Fin n) ℝ b)) 0) l
        (𝓝 (iteratedFDeriv ℝ r (fun z ↦ hd.1.jd z
          (EuclideanSpace.basisFun (Fin n) ℝ a) (EuclideanSpace.basisFun (Fin n) ℝ b)) 0)) := by
    have heq : (fun z ↦ hd.1.inner z (EuclideanSpace.basisFun (Fin n) ℝ a)
        (EuclideanSpace.basisFun (Fin n) ℝ b)) =ᶠ[𝓝 0]
        (fun z ↦ h.inner (z + y) (EuclideanSpace.basisFun (Fin n) ℝ a)
          (EuclideanSpace.basisFun (Fin n) ℝ b)) := hhd.mono (fun z hz ↦ congrArg
            (fun B ↦ B (EuclideanSpace.basisFun (Fin n) ℝ a) (EuclideanSpace.basisFun (Fin n) ℝ b)) hz)
    have heq' := (heq.iteratedFDeriv ℝ r).self_of_nhds
    change iteratedFDeriv ℝ r (fun z ↦ hd.1.jd z
        (EuclideanSpace.basisFun (Fin n) ℝ a) (EuclideanSpace.basisFun (Fin n) ℝ b)) 0 =
      iteratedFDeriv ℝ r ((fun z ↦ h.jd z
        (EuclideanSpace.basisFun (Fin n) ℝ a) (EuclideanSpace.basisFun (Fin n) ℝ b)) ∘
          (fun z ↦ z + y)) 0 at heq'
    have hs := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := fun z ↦ h.jd z
      (EuclideanSpace.basisFun (Fin n) ℝ a) (EuclideanSpace.basisFun (Fin n) ℝ b)) r y 0
    have heq'' := heq'.trans hs
    simp only [zero_add] at heq''
    rw [heq'']
    apply (qO r hr a b).congr'
    filter_upwards [hgd] with k hk
    have hk' : (fun z ↦ (gd k).1.inner z (EuclideanSpace.basisFun (Fin n) ℝ a)
        (EuclideanSpace.basisFun (Fin n) ℝ b)) =ᶠ[𝓝 0]
        (fun z ↦ (g k).c7 (φ k) (z + x k)
          (EuclideanSpace.basisFun (Fin n) ℝ a) (EuclideanSpace.basisFun (Fin n) ℝ b)) :=
      hk.1.mono (fun z hz ↦ congrArg
        (fun B ↦ B (EuclideanSpace.basisFun (Fin n) ℝ a) (EuclideanSpace.basisFun (Fin n) ℝ b)) hz)
    have hkj := (hk'.iteratedFDeriv ℝ r).self_of_nhds
    change iteratedFDeriv ℝ r (fun z ↦ (gd k).1.jd z
        (EuclideanSpace.basisFun (Fin n) ℝ a) (EuclideanSpace.basisFun (Fin n) ℝ b)) 0 =
      iteratedFDeriv ℝ r ((fun z ↦ (g k).c7 (φ k) z
        (EuclideanSpace.basisFun (Fin n) ℝ a) (EuclideanSpace.basisFun (Fin n) ℝ b)) ∘
          (fun z ↦ z + x k)) 0 at hkj
    have hks := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := fun z ↦ (g k).c7 (φ k) z
      (EuclideanSpace.basisFun (Fin n) ℝ a) (EuclideanSpace.basisFun (Fin n) ℝ b)) r (x k) 0
    simpa only [zero_add] using (hkj.trans hks).symm
  have ht := d3a (fun k ↦ (gd k).2) hd.2 0
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis hj
  rw [hnorm] at ht
  exact ht.congr' (hgd.mono fun _ hk ↦ hk.2)
end PoincareMT.aO
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 500000
open Set Filter
open scoped Manifold ContDiff Bundle Topology
open Poincare.Analysis.Calculus
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
local instance ae5c (C : d5.{0} 3) :
    Qt C.carrier := connectedSpace_iff_univ.mpr C.connected
namespace aqw
variable {kappa : ℝ} {S : ami kappa}
  {G : aFe S}
  {e : ∀ j, aGJ
    (source := S.term (G.subsequence j)) (target := G.limit) (Iic 0 ×ˢ G.exhaustion j)}
theorem v85
    (hconv : aqw G e)
    (nT : ∀ j (s t : ℝ) (x : G.limit.carrier.carrier),
      s ≤ 0 → t ≤ 0 → x ∈ G.exhaustion j →
        ((e j).toFun (s, x)).2 = ((e j).toFun (t, x)).2)
    {J : Set ℝ} (hJ : IsCompact J) (bCu : J ⊆ Iic 0)
    (τ : ℕ → ℝ) (hτ : ∀ k, τ k ∈ J)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin 3) → G.limit.carrier.carrier}
    (hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U) :
    let A := fun k y =>
      ((S.term (G.subsequence k)).flow.flow.metric (τ k)).c7
        (fun x => ((e k).toFun (0, f x)).2) y -
      (G.limit.flow.flow.metric (τ k)).c7 f y
    (∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (A k) W) ∧
    ∀ m K, IsCompact K → K ⊆ U → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m (A k)) (fun _ => 0) atTop K := by
  let A := fun k y =>
    ((S.term (G.subsequence k)).flow.flow.metric (τ k)).c7
      (fun x => ((e k).toFun (0, f x)).2) y -
    (G.limit.flow.flow.metric (τ k)).c7 f y
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨W, hW, hxW, _, hs⟩ := lDl
      (e := e) hU hf τ x hx
    exact ⟨W, hW, hxW, hs⟩
  · intro m K hK hKU
    apply (pbK (F₀ := fun _ => 0)
      hU ?_ m hK hKU).congr_right
      (fun _ _ => by simp)
    intro x hx
    let q := f x
    let c := extChartAt (𝓡 3) q
    let V := U ∩ f ⁻¹' c.source
    have hV : IsOpen V := hf.continuousOn.isOpen_inter_preimage hU
      (isOpen_extChartAt_source (I := 𝓡 3) q)
    have hxV : x ∈ V := ⟨hx, mem_extChartAt_source q⟩
    let α : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := c ∘ f
    have hα : ContDiffOn ℝ ∞ α V := by
      apply contMDiffOn_iff_contDiffOn.mp
      exact (contMDiffOn_extChartAt (n := ∞) (x := q)).comp (hf.mono inter_subset_left)
        (fun _ hy => by simpa only [c, extChartAt_source] using hy.2)
    have hαV : MapsTo α V c.target := fun y hy => c.map_source hy.2
    obtain ⟨bfK, bfW⟩ := hconv.v86
      nT hJ bCu τ hτ q
    have k6g : ∀ L, IsCompact L → L ⊆ V → ∀ r, ∃ C : ℝ,
        ∀ᶠ k : ℕ in atTop, ∀ y ∈ L, ‖iteratedFDeriv ℝ r α y‖ ≤ C := by
      intro L hL hLV r
      obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn
        (fun y hy => ((hα.contDiffAt (hV.mem_nhds (hLV hy))).continuousAt_iteratedFDeriv
          (by exact_mod_cast le_top)).continuousWithinAt)
      exact ⟨C, Eventually.of_forall fun _ => hC⟩
    obtain ⟨_, dDp⟩ := lDm hV bfK
      (fun y hy => ⟨V, hV, hy, Eventually.of_forall fun _ => hα⟩) bfW k6g
      (fun L hL hLV => ⟨α '' L, hL.image_of_continuousOn (hα.continuousOn.mono hLV),
        image_subset_iff.mpr (hαV.mono_left hLV),
        Eventually.of_forall fun _ => mapsTo_image α L⟩)
    obtain ⟨C, hC, hxC, hCV⟩ := exists_compact_between isCompact_singleton hV
      (singleton_subset_iff.mpr hxV)
    obtain ⟨j, hj⟩ := G.aoZ₉₉
      (hC.image_of_continuousOn (hf.continuousOn.mono (hCV.trans inter_subset_left)))
    refine ⟨interior C, isOpen_interior, hxC (mem_singleton _),
      interior_subset.trans (hCV.trans inter_subset_left), ?_⟩
    intro r L hL hLC
    apply ((dDp r L hL (hLC.trans (interior_subset.trans hCV))).congr ?_).congr_right
      (fun _ _ => by simp)
    filter_upwards [eventually_ge_atTop j] with k hjk y hy
    apply (baA isOpen_interior ?_ r) (hLC hy)
    intro z hz
    have hzV := hCV (interior_subset hz)
    have hfs : f z ∈ G.exhaustion k :=
      G.auQ hjk (hj (mem_image_of_mem f (interior_subset hz)))
    let ψ := fun w => ((e k).toFun (0, c.symm w)).2
    have hcs : c.symm (α z) = f z := c.left_inv hzV.2
    have hψ : MDifferentiableAt (𝓡 3) (𝓡 3) ψ (α z) := by
      have hh := ((e k).fj0 (t := 0) le_rfl).contMDiffAt
        ((G.ae9 k).mem_nhds hfs)
      rw [← hcs] at hh
      exact (hh.comp _ ((contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
        ((isOpen_extChartAt_target q).mem_nhds (hαV hzV)))).mdifferentiableAt (by simp)
    have bzH : ψ ∘ α =ᶠ[𝓝 z] (fun w => ((e k).toFun (0, f w)).2) := by
      filter_upwards [hV.mem_nhds hzV] with w hw
      dsimp only [ψ, α, Function.comp_apply]
      rw [c.left_inv hw.2]
    have v87 : c.symm ∘ α =ᶠ[𝓝 z] f := by
      filter_upwards [hV.mem_nhds hzV] with w hw
      exact c.left_inv hw.2
    have hsource := ((S.term (G.subsequence k)).flow.flow.metric (τ k)).c7r
      hψ ((hα.contDiffAt (hV.mem_nhds hzV)).differentiableAt (by simp)) bzH
    have abE := (G.limit.flow.flow.metric (τ k)).c7r
      (((contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
        ((isOpen_extChartAt_target q).mem_nhds (hαV hzV))).mdifferentiableAt (by simp))
      ((hα.contDiffAt (hV.mem_nhds hzV)).differentiableAt (by simp)) v87
    ext v w
    exact congrArg₂ (fun a b => a - b) (hsource v w) (abE v w)
private theorem inb
    {E E' : Type*} [Qk E] [Qw ℝ E]
    [Qk E'] [Qw ℝ E']
    {M : Type*} [Qb M] [Qf (Qa ℝ (Fin 3)) M]
    (d : E' ≃L[ℝ] E) (f : E → M) (x v : E') :
    mfderiv 𝓘(ℝ, E') (𝓡 3) (f ∘ d) x v =
      mfderiv 𝓘(ℝ, E) (𝓡 3) f (d x) (d v) := by
  by_cases hf : MDifferentiableAt 𝓘(ℝ, E) (𝓡 3) f (d x)
  · rw [mfderiv_comp x hf d.mdifferentiableAt, ContinuousLinearEquiv.mfderiv_eq]
    rfl
  · have hc : ¬ MDifferentiableAt 𝓘(ℝ, E') (𝓡 3) (f ∘ d) x := by
      intro hc
      have hc' : MDifferentiableAt 𝓘(ℝ, E') (𝓡 3) (f ∘ d) (d.symm (d x)) := by
        simpa only [ContinuousLinearEquiv.symm_apply_apply] using hc
      have wL := hc'.comp (d x) d.symm.mdifferentiableAt
      apply hf
      simpa only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using wL
    rw [mfderiv_zero_of_not_mdifferentiableAt hc, mfderiv_zero_of_not_mdifferentiableAt hf]
    rfl
theorem lDn
    (hconv : aqw G e)
    (nT : ∀ j (s t : ℝ) (x : G.limit.carrier.carrier),
      s ≤ 0 → t ≤ 0 → x ∈ G.exhaustion j →
        ((e j).toFun (s, x)).2 = ((e j).toFun (t, x)).2)
    {J : Set ℝ} (hJ : IsCompact J) (bCu : J ⊆ Iic 0)
    (τ : ℕ → ℝ) (hτ : ∀ k, τ k ∈ J)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (d : E ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
    {U : Set E} (hU : IsOpen U) {f : E → G.limit.carrier.carrier}
    (hf : ContMDiffOn 𝓘(ℝ, E) (𝓡 3) ∞ f U) :
    let A := fun k y =>
      ((S.term (G.subsequence k)).flow.flow.metric (τ k)).aiY
        (fun x => ((e k).toFun (0, f x)).2) y -
      (G.limit.flow.flow.metric (τ k)).aiY f y
    (∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (A k) W) ∧
    ∀ m K, IsCompact K → K ⊆ U → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m (A k)) (fun _ => 0) atTop K := by
  let V := d.symm ⁻¹' U
  have hV : IsOpen V := hU.preimage d.symm.continuous
  have u7 : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (f ∘ d.symm) V :=
    hf.comp d.symm.contDiff.contMDiff.contMDiffOn (fun _ hx => hx)
  let L : (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) →L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ) := (d.symm.arrowCongr
    (d.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))).toContinuousLinearMap
  obtain ⟨hloc, nQ⟩ := hconv.v85
    nT hJ bCu τ hτ hV u7
  obtain ⟨gCV, lDo⟩ := eSh
    (G := E →L[ℝ] E →L[ℝ] ℝ) L hV
    (contDiffOn_const (c := (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)))
    hloc (fun m K hK hKV => (nQ m K hK hKV).congr_right (fun _ _ => by simp))
  have wL := eSi d lDo
  have heq {C : d5 3} (g : RiemannianMetric 3 C.carrier)
      (F : E → C.carrier) (x : E) :
      L (g.c7 (F ∘ d.symm) (d x)) =
        g.aiY F x := by
    ext v w
    change g.c7 (F ∘ d.symm) (d x) (d v) (d w) =
      g.aiY F x v w
    rw [RiemannianMetric.cGz]
    simp only [RiemannianMetric.c7, ContinuousLinearMap.bilinearComp_apply]
    erw [inb, inb]
    simp only [ContinuousLinearEquiv.symm_apply_apply, Function.comp_apply]
    exact congrArg (fun z => g.inner (F z)
      (mfderiv 𝓘(ℝ, E) (𝓡 3) F z v) (mfderiv 𝓘(ℝ, E) (𝓡 3) F z w))
      (d.symm_apply_apply x)
  have hs (k : ℕ) :
      ((L ∘ (fun y => ((S.term (G.subsequence k)).flow.flow.metric (τ k)).c7
        (fun z => ((e k).toFun (0, (f ∘ d.symm) z)).2) y -
        (G.limit.flow.flow.metric (τ k)).c7 (f ∘ d.symm) y)) ∘ d) =
      (fun y => ((S.term (G.subsequence k)).flow.flow.metric (τ k)).aiY
        (fun z => ((e k).toFun (0, f z)).2) y -
        (G.limit.flow.flow.metric (τ k)).aiY f y) := by
    funext x
    dsimp only [Function.comp_apply]
    have dQJ (a b : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :
        L (a - b) = L a - L b := by ext v w; rfl
    rw [dQJ]
    exact congrArg₂ (fun a b => a - b)
      (heq ((S.term (G.subsequence k)).flow.flow.metric (τ k)) (fun z => ((e k).toFun (0, f z)).2) x)
      (heq (G.limit.flow.flow.metric (τ k)) f x)
  have fj1 : d ⁻¹' V = U := by ext x; simp [V]
  rw [fj1] at wL
  simp only [hs] at wL
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨W, hW, hxW, _, hs⟩ := lDl (e := e) hU hf τ x hx
    exact ⟨W, hW, hxW, hs⟩
  · intro m K hK hKU
    exact (wL m K hK hKU).congr_right (fun _ _ => by simp [Function.comp_def])
end aqw
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Bundle Topology
private theorem v9P
    {α X : Type*} [Qb X] {l : Filter α}
    {K : Set X} (hK : Qd K) (F : α → X → ℝ)
    (hlocal : ∀ x ∈ K, ∃ c > 0, ∀ᶠ z : α × X in l ×ˢ 𝓝 x, c < F z.1 z.2) :
    ∃ c > 0, ∀ᶠ i in l, ∀ x ∈ K, c < F i x := by
  classical
  have biR (x : X) (hx : x ∈ K) :
      ∃ c > 0, ∃ U ∈ 𝓝 x, ∀ᶠ i in l, ∀ y ∈ U, c < F i y := by
    obtain ⟨c, hc, he⟩ := hlocal x hx
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.mp he
    exact ⟨c, hc, {y | Q y}, hQ, hP.mono fun i hi y hy => hPQ hi hy⟩
  choose c hc U hU hbound using biR
  obtain ⟨s, hs⟩ := hK.elim_nhds_subcover' U hU
  by_cases hse : s.Nonempty
  · let d := s.inf' hse (fun x : K => c x x.2)
    have hd : 0 < d := by
      obtain ⟨x, hx, heq⟩ := Finset.exists_mem_eq_inf' hse (fun x : K => c x x.2)
      rw [show d = c x x.2 from heq]
      exact hc x x.2
    refine ⟨d, hd, ?_⟩
    filter_upwards [s.eventually_all.mpr (fun x _ => hbound x x.2)] with i hi x hx
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (hs hx)
    exact (Finset.inf'_le _ hp).trans_lt (hi p hp x hxp)
  · refine ⟨1, zero_lt_one, Eventually.of_forall ?_⟩
    intro i x hx
    obtain ⟨p, hp, _⟩ := mem_iUnion₂.mp (hs hx)
    exact (hse ⟨p, hp⟩).elim
private theorem v9Q
    {V : Type*} [Qk V] [InnerProductSpace ℝ V]
    {u v : V} (hu : inner ℝ u u = 1) (hv : inner ℝ v v = 1)
    (huv : inner ℝ u v = 0) : Qs ℝ ![u, v] := by
  apply linearIndependent_fin2.mpr
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨fun hz => by simp [hz] at hv, ?_⟩
  intro r hr
  have hh := congrArg (fun w => inner ℝ w v) hr
  rw [real_inner_smul_left, hv, huv, mul_one] at hh
  subst r
  simp only [zero_smul] at hr
  simp [← hr] at hu
private theorem v9R (n : ℕ) :
    Qd {z : Qa ℝ (Fin n) × Qa ℝ (Fin n) |
      inner ℝ z.1 z.1 = 1 ∧ inner ℝ z.2 z.2 = 1 ∧ inner ℝ z.1 z.2 = 0} := by
  have hclosed : IsClosed {z : Qa ℝ (Fin n) × Qa ℝ (Fin n) |
      inner ℝ z.1 z.1 = 1 ∧ inner ℝ z.2 z.2 = 1 ∧ inner ℝ z.1 z.2 = 0} :=
    (isClosed_eq (continuous_fst.inner continuous_fst) continuous_const).inter
      ((isClosed_eq (continuous_snd.inner continuous_snd) continuous_const).inter
        (isClosed_eq (continuous_fst.inner continuous_snd) continuous_const))
  apply ((isCompact_closedBall (0 : Qa ℝ (Fin n)) 1).prod
    (isCompact_closedBall (0 : Qa ℝ (Fin n)) 1)).of_isClosed_subset hclosed
  intro z hz
  have hu : ‖z.1‖ ^ 2 = 1 := (real_inner_self_eq_norm_sq z.1).symm.trans hz.1
  have hv : ‖z.2‖ ^ 2 = 1 := (real_inner_self_eq_norm_sq z.2).symm.trans hz.2.1
  simp only [mem_prod, Metric.mem_closedBall, dist_zero_right]
  constructor <;> nlinarith [norm_nonneg z.1, norm_nonneg z.2]
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
  awl.connectedSpace
  normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
namespace aqw
variable {kappa : ℝ} {S : ami kappa}
  {G : aFe S}
  {e : ∀ j, aGJ
    (source := S.term (G.subsequence j)) (target := G.limit) (Iic 0 ×ˢ G.exhaustion j)}
theorem v9S
    (hconv : aqw G e)
    (nT : ∀ k (t : ℝ), t ≤ 0 → ∀ x ∈ G.exhaustion k,
      ((e k).toFun (t, x)).2 = ((e k).toFun (0, x)).2)
    (q : G.limit.carrier.carrier) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ (extChartAt (𝓡 3) q).target)
    (hpos : ∀ u v : TangentSpace (𝓡 3) ((extChartAt (𝓡 3) q).symm p),
      LinearIndependent ℝ ![u, v] →
      0 < (G.limit.flow.flow.connection 0).oH
        ((extChartAt (𝓡 3) q).symm p) u v) :
    ∃ c > 0, ∀ᶠ z : ℕ × EuclideanSpace ℝ (Fin 3) in atTop ×ˢ 𝓝 p,
      ∀ u v : EuclideanSpace ℝ (Fin 3), LinearIndependent ℝ ![u, v] →
      let φ := fun y => ((e z.1).toFun (0, (extChartAt (𝓡 3) q).symm y)).2
      c < ((S.term (G.subsequence z.1)).flow.flow.connection 0).oH
        (φ z.2) (mfderiv (𝓡 3) (𝓡 3) φ z.2 u) (mfderiv (𝓡 3) (𝓡 3) φ z.2 v) := by
  let V := EuclideanSpace ℝ (Fin 3)
  let K : Set (V × V) := {z | inner ℝ z.1 z.1 = 1 ∧
    inner ℝ z.2 z.2 = 1 ∧ inner ℝ z.1 z.2 = 0}
  let φ := fun (i : ℕ) y => ((e i).toFun (0, (extChartAt (𝓡 3) q).symm y)).2
  let F := fun (z : ℕ × V) (w : V × V) =>
    ((S.term (G.subsequence z.1)).flow.flow.connection 0).oH
      (φ z.1 z.2) (mfderiv (𝓡 3) (𝓡 3) (φ z.1) z.2 w.1)
        (mfderiv (𝓡 3) (𝓡 3) (φ z.1) z.2 w.2)
  have hloc (w : V × V) (hw : w ∈ K) :
      ∃ c > 0, ∀ᶠ z : (ℕ × V) × (V × V) in
        (atTop ×ˢ 𝓝 p) ×ˢ 𝓝 w, c < F z.1 z.2 := by
    have pb3 := v9Q hw.1 hw.2.1 hw.2.2
    let dc := mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm p
    have hdc : dc.IsInvertible := by
      simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
        isInvertible_mfderivWithin_extChartAt_symm hp
    have himage : LinearIndependent ℝ ![dc w.1, dc w.2] := by
      convert! pb3.map' dc.toLinearMap (LinearMap.ker_eq_bot.mpr hdc.injective) using 1
      ext i
      fin_cases i <;> rfl
    have pb4 := hpos _ _ himage
    have ht := hconv.v9T nT
      (tendsto_fst.comp tendsto_fst) (tendsto_snd.comp tendsto_fst)
      ((continuous_fst.tendsto w).comp tendsto_snd)
      ((continuous_snd.tendsto w).comp tendsto_snd) pb3 q hp
    refine ⟨_, half_pos pb4, ?_⟩
    exact ht.eventually (Ioi_mem_nhds (half_lt_self pb4))
  obtain ⟨c, hc, he⟩ := v9P
    (v9R 3) F hloc
  refine ⟨c, hc, he.mono ?_⟩
  intro z hz u v huv
  obtain ⟨a, b, c', d, hdet, ha, hb, hab⟩ :=
    aO.dxl u v huv
  have aq1 := hz (a • u + b • v, c' • u + d • v) ⟨ha, hb, hab⟩
  dsimp only [F] at aq1
  simp only [map_add, map_smul] at aq1
  rw [aO.pb5 _ _ _ _ _ _ _ _ hdet] at aq1
  exact aq1
theorem v9U
    (hconv : aqw G e)
    (nT : ∀ k (t : ℝ), t ≤ 0 → ∀ x ∈ G.exhaustion k,
      ((e k).toFun (t, x)).2 = ((e k).toFun (0, x)).2)
    (p : G.limit.carrier.carrier)
    (hpos : ∀ u v : Ql (𝓡 3) p, Qs ℝ ![u, v] →
      0 < (G.limit.flow.flow.connection 0).oH p u v) :
    ∃ c > 0, ∀ᶠ z : ℕ × G.limit.carrier.carrier in atTop ×ˢ 𝓝 p,
      ∀ u v : Ql (𝓡 3) ((e z.1).toFun (0, z.2)).2,
        Qs ℝ ![u, v] →
        c < ((S.term (G.subsequence z.1)).flow.flow.connection 0).oH
          ((e z.1).toFun (0, z.2)).2 u v := by
  let c := extChartAt (𝓡 3) p
  have hp : p ∈ c.source := mem_extChartAt_source p
  have hcp : c.symm (c p) = p := c.left_inv hp
  have hpos' : ∀ u v : Ql (𝓡 3) (c.symm (c p)),
      Qs ℝ ![u, v] →
      0 < (G.limit.flow.flow.connection 0).oH (c.symm (c p)) u v := by
    rw [hcp]
    exact hpos
  obtain ⟨a, ha, he⟩ := hconv.v9S
    nT p (c.map_source hp) hpos'
  have he' : ∀ᶠ z : ℕ × Qa ℝ (Fin 3) in atTop ×ˢ 𝓝 (c p),
      ∀ u v : Ql (𝓡 3) ((e z.1).toFun (0, c.symm z.2)).2,
        Qs ℝ ![u, v] →
        a < ((S.term (G.subsequence z.1)).flow.flow.connection 0).oH
          ((e z.1).toFun (0, c.symm z.2)).2 u v := by
    filter_upwards [he, lDA (G := G) p (c.map_source hp)]
      with z hz hdom
    let φ := fun y => ((e z.1).toFun (0, c.symm y)).2
    let L := mfderiv (𝓡 3) (𝓡 3) φ z.2
    have hL := ((e z.1).jKy (G.ae9 z.1) p
      hdom.1 hdom.2).2
    let : FiniteDimensional ℝ (Ql (𝓡 3) (φ z.2)) :=
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.finiteDimensional_of_finite
    have hsurj : Function.Surjective L :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (show Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) =
          Module.finrank ℝ (Ql (𝓡 3) (φ z.2)) from rfl)).mp hL
    intro u v huv
    obtain ⟨u', hu⟩ := hsurj u
    obtain ⟨v', hv⟩ := hsurj v
    have huv' : Qs ℝ ![u', v'] := by
      apply LinearIndependent.of_comp L.toLinearMap
      convert! huv using 1
      ext i
      fin_cases i
      · exact hu
      · exact hv
    have aq1 := hz u' v' huv'
    change a < ((S.term (G.subsequence z.1)).flow.flow.connection 0).oH
      (φ z.2) (L u') (L v') at aq1
    rw [hu, hv] at aq1
    exact aq1
  have hmap := (tendsto_id.prodMap (continuousAt_extChartAt p).tendsto).eventually he'
  refine ⟨a, ha, ?_⟩
  filter_upwards [hmap, tendsto_snd.eventually (extChartAt_source_mem_nhds (I := 𝓡 3) p)]
    with z hz hzs
  change (∀ u v : TangentSpace (𝓡 3) ((e z.1).toFun (0, c.symm (c z.2))).2,
    Qs ℝ ![u, v] →
    a < ((S.term (G.subsequence z.1)).flow.flow.connection 0).oH
      ((e z.1).toFun (0, c.symm (c z.2))).2 u v) at hz
  rw [c.left_inv hzs] at hz
  exact hz
theorem v9V
    (hconv : aqw G e)
    (nT : ∀ k (t : ℝ), t ≤ 0 → ∀ x ∈ G.exhaustion k,
      ((e k).toFun (t, x)).2 = ((e k).toFun (0, x)).2)
    {A : Set G.limit.carrier.carrier} (hA : Qd A)
    (hpos : ∀ x ∈ A, ∀ u v : Ql (𝓡 3) x,
      (G.limit.flow.flow.metric 0).inner x u u = 1 →
      (G.limit.flow.flow.metric 0).inner x v v = 1 →
      (G.limit.flow.flow.metric 0).inner x u v = 0 →
      0 < (G.limit.flow.flow.connection 0).oH x u v) :
    ∃ c > 0, ∀ᶠ k in atTop, ∀ x ∈ A,
      ∀ u v : Ql (𝓡 3) ((e k).toFun (0, x)).2,
        Qs ℝ ![u, v] →
        c < ((S.term (G.subsequence k)).flow.flow.connection 0).oH
          ((e k).toFun (0, x)).2 u v := by
  classical
  have hlocal (x : G.limit.carrier.carrier) (hx : x ∈ A) :
      ∃ c > 0, ∃ U ∈ 𝓝 x, ∀ᶠ k in atTop, ∀ y ∈ U,
      ∀ u v : Ql (𝓡 3) ((e k).toFun (0, y)).2,
        Qs ℝ ![u, v] →
        c < ((S.term (G.subsequence k)).flow.flow.connection 0).oH
          ((e k).toFun (0, y)).2 u v := by
    obtain ⟨c, hc, he⟩ := hconv.v9U
      nT x (fun u v huv =>
        (G.limit.flow.flow.connection 0).v9W x (hpos x hx) huv)
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.mp he
    exact ⟨c, hc, {y | Q y}, hQ, hP.mono fun k hk y hy => hPQ hk hy⟩
  choose c hc U hU hbound using hlocal
  obtain ⟨s, hs⟩ := hA.elim_nhds_subcover' U hU
  by_cases hse : s.Nonempty
  · let d := s.inf' hse (fun x : A => c x x.2)
    have hd : 0 < d := by
      obtain ⟨x, _, heq⟩ := Finset.exists_mem_eq_inf' hse (fun x : A => c x x.2)
      rw [show d = c x x.2 from heq]
      exact hc x x.2
    refine ⟨d, hd, ?_⟩
    filter_upwards [s.eventually_all.mpr (fun x _ => hbound x x.2)] with k hk x hx
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (hs hx)
    intro u v huv
    exact (Finset.inf'_le _ hp).trans_lt (hk p hp x hxp u v huv)
  · refine ⟨1, zero_lt_one, Eventually.of_forall ?_⟩
    intro k x hx
    obtain ⟨p, hp, _⟩ := mem_iUnion₂.mp (hs hx)
    exact (hse ⟨p, hp⟩).elim
end aqw
theorem bdZ.pb6
    {kappa : ℝ} {S : ami kappa}
    {G : aFe S} (yP : bdZ G)
    (hpos : (G.limit.flow.flow.connection 0).bR0)
    {D : ℝ} (hD : 0 < D) :
    ∃ c > 0, ∀ᶠ k in atTop,
      ∀ x ∈ ((S.term (G.subsequence k)).flow.flow.metric 0).ball
        (S.term (G.subsequence k)).base D,
      ∀ u v : Ql (𝓡 3) x, Qs ℝ ![u, v] →
        c < ((S.term (G.subsequence k)).flow.flow.connection 0).oH x u v := by
  obtain ⟨e, lV, nT, hconv⟩ := yP.dTg
  have hcompact := (G.limit.flow.flow.metric 0).aLd
    (G.limit.flow.complete 0 le_rfl) G.limit.base (2 * D)
  obtain ⟨c, hc, hbound⟩ :=
    hconv.v9V
      (fun k t ht x hx => nT k t 0 x ht le_rfl hx) hcompact (fun x _ => hpos x)
  refine ⟨c, hc, ?_⟩
  filter_upwards [hbound, hconv.jKw
    (fun k => (lV k).2) hD (by norm_num : (1 : ℝ) < 2)] with k hk hcover
  intro x hx
  obtain ⟨y, hy, rfl⟩ := hcover hx
  exact hk y (subset_closure hy)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option maxSynthPendingDepth 12
open Set TopologicalSpace
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
open RiemannianMetric
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
  awl.connectedSpace
theorem oz.lDx
    (P : a6Q.{u})
    {M : Type u} [TopologicalSpace M] [T3Space M] [ConnectedSpace M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (K : oz 3 M) (γ : ℝ → M)
    (hγ : ∀ s t : ℝ, (K.flow.metric 0).edist (γ s) (γ t) = ENNReal.ofReal |s - t|) :
    ∃ C : d5.{u} 2,
      letI : ConnectedSpace C.carrier := connectedSpace_iff_univ.mpr C.connected
      ∃ A : oz 2 C.carrier,
        A.kappa = K.kappa / 2 ∧ Nonempty (bC7 A) ∧
        ∃ e : (C.carrier × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ M,
          (∀ t ≤ 0, ∀ (z : C.carrier × ℝ)
            (v w : TangentSpace ((𝓡 2).prod 𝓘(ℝ, ℝ)) z),
            (K.flow.metric t).inner (e z)
              (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z v)
              (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z w) =
                (A.flow.metric t).inner z.1 v.1 w.1 + v.2 * w.2) ∧
          (∀ t ≤ 0, ∀ x,
            (A.flow.connection t).iQ (e.symm x).1 =
              (K.flow.connection t).iQ x) := by
  obtain ⟨B, hB, hbound⟩ := K.a72 0 le_rfl
  have inp (t : ℝ) (ht : t ≤ 0) (x : M) :
      (K.flow.connection t).iQ x ≤ (3 : ℝ) ^ 2 * B :=
    (P.bmQ M K t 0 ht le_rfl x).trans
      ((le_abs_self _).trans
        (((K.flow.connection 0).bkD x).trans
          (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hbound x)) (sq_nonneg _))))
  obtain ⟨N⟩ := P.normalization M K (γ 0) 0 le_rfl
  have hscalar : 0 < (K.flow.connection 0).aF (γ 0) :=
    N.baS ▸ N.iO
  let f := (K.flow.metric 0).aiH γ
  obtain ⟨hf, hu, _, hconn, A, _, hconstant, e, _, d7, hnorm⟩ :=
    K.flow.jGM
      aXQ K.complete K.au2
      (mul_nonneg (sq_nonneg _) hB) inp K.aqS K.asd
      ⟨γ 0, hscalar⟩ γ hγ
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ahu hf (⊤ : Opens M)
    (fun x _ => awM hu x) 2 0
  let := alx hf (⊤ : Opens M)
    (fun x _ => awM hu x) 2 0
  let : ConnectedSpace (aty f) := hconn
  let C := d5.btL 2 (aty f)
  exact ⟨C, A, hconstant, P.cSm (aty f) A,
    e, d7, hnorm⟩
attribute [local instance] bY.aMS bY.aTa
  oz.cbE oz.dDq
theorem bdZ.lDx
    (P : a6Q.{u})
    {kappa : ℝ} {S : ami kappa}
    {G : aFe S} (_hterminal : bdZ G)
    (γ : ℝ → G.limit.carrier.carrier)
    (hγ : ∀ s t : ℝ, (G.limit.flow.flow.metric 0).edist (γ s) (γ t) =
      ENNReal.ofReal |s - t|) :
    ∃ C : d5.{u} 2,
      letI : ConnectedSpace C.carrier := connectedSpace_iff_univ.mpr C.connected
      ∃ A : oz 2 C.carrier,
        A.kappa = G.limit.flow.kappa / 2 ∧
        Nonempty (bC7 A) ∧
        ∃ e : (C.carrier × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯
            G.limit.carrier.carrier,
          ∀ t ≤ 0, ∀ (z : C.carrier × ℝ)
            (v w : TangentSpace ((𝓡 2).prod 𝓘(ℝ, ℝ)) z),
            (G.limit.flow.flow.metric t).inner (e z)
              (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z v)
              (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z w) =
                (A.flow.metric t).inner z.1 v.1 w.1 + v.2 * w.2 := by
  let K : oz 3 (ULift.{u} G.limit.carrier.carrier) := G.limit.flow.ulift
  have w8 (s t : ℝ) :
      (K.flow.metric 0).edist (ULift.up (γ s)) (ULift.up (γ t)) =
        ENNReal.ofReal |s - t| := by
    simpa only [K, oz.cHT] using hγ s t
  obtain ⟨C, A, hconstant, aeV, e, d7, _⟩ :=
    K.lDx P (fun s => ULift.up (γ s)) w8
  let d := Poincare.Manifold.bdh (𝓡 3) G.limit.carrier.carrier
  refine ⟨C, A, hconstant, aeV, e.trans d, ?_⟩
  intro t ht z v w
  have hd := d.mdifferentiable (by simp) (e z)
  have he := e.mdifferentiable (by simp) z
  change (G.limit.flow.flow.metric t).inner (d (e z))
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (d ∘ e) z v)
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (d ∘ e) z w) = _
  rw [mfderiv_comp z hd he]
  exact d7 t ht z v w
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin 3)) M]
  [Qh (𝓡 3) ∞ M] [Qn M] [Qx M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qt M]
  {K : oz 3 M}
theorem ais.v6a
    (C : ais K)
    {B : Type*} [Qb B] [CompactSpace B] [Nonempty B]
    (e : M ≃ₜ (B × ℝ)) : False := by
  classical
  obtain ⟨s, hs⟩ := C.a5J.hasRightInverse
  let height : M → ℝ := fun x => |(s x).2|
  have ju (p : aZ × ℝ) : height (C.cover p) = |p.2| := by
    rcases (C.bTA (s (C.cover p)) p).mp (hs (C.cover p)) with hp | hp
    · exact congrArg (fun q : aZ × ℝ => |q.2|) hp.symm
    · have h := congrArg (fun q : aZ × ℝ => |q.2|) hp
      simpa only [a0N, abs_neg] using h.symm
  have hquot := C.aY4.isOpenMap.isQuotientMap
    C.aY4.isLocalHomeomorph.continuous C.a5J
  have afe : Qc height := by
    apply hquot.continuous_iff.mpr
    rw [show height ∘ C.cover = fun p : aZ × ℝ => |p.2| from funext ju]
    exact continuous_snd.abs
  have agO : Qd (range (fun x : B => e.symm (x, (0 : ℝ)))) :=
    isCompact_range (e.symm.continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨r₀, hr₀⟩ := agO.bddAbove_image afe.continuousOn
  let r := max r₀ 0
  have hr : 0 ≤ r := le_max_right _ _
  have hzero (x : M) (hx : (e x).2 = 0) : x ∈ C.au5 r := by
    obtain ⟨p, rfl⟩ := C.a5J x
    rw [C.dco, ← ju]
    apply (hr₀ ?_).trans (le_max_left _ _)
    refine ⟨C.cover p, ⟨(e (C.cover p)).1, ?_⟩, rfl⟩
    simpa only [← hx] using e.symm_apply_apply (C.cover p)
  let f : M → ℝ := fun x => (e x).2
  have hf : Qc f := continuous_snd.comp e.continuous
  obtain ⟨a, ha, hbound⟩ := ((C.do9 r).image hf).isBounded.exists_pos_norm_lt
  let b : B := Classical.choice inferInstance
  have hout (z : ℝ) (hz : ‖z‖ = a) : e.symm (b, z) ∈ (C.au5 r)ᶜ := by
    intro hin
    have hlt := hbound (f (e.symm (b, z))) ⟨e.symm (b, z), hin, rfl⟩
    have heq : f (e.symm (b, z)) = z := by simp [f]
    rw [heq, hz] at hlt
    exact (lt_irrefl a) hlt
  let : SimplyConnectedSpace aZ := Poincare.Topology.dbA 0
  let : PreconnectedSpace (Ioi r) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioi
  have hext : IsPreconnected ((C.au5 r)ᶜ) := by
    rw [C.lCs hr]
    exact isPreconnected_range (C.aY4.contMDiff.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  obtain ⟨x, hx, hfx⟩ := hext.intermediate_value
    (hout (-a) (by simp [abs_of_pos ha])) (hout a (by simp [abs_of_pos ha]))
    hf.continuousOn (show (0 : ℝ) ∈ Icc (f (e.symm (b, -a))) (f (e.symm (b, a))) by
      simp [f, ha.le])
  exact hx (hzero x hfx)
theorem bfV.v6b
    (C : bfV K) (e : M ≃ₜ (aSh × ℝ)) : False := by
  let : SimplyConnectedSpace aZ := Poincare.Topology.dbA 0
  let : SimplyConnectedSpace (aZ × ℝ) :=
    Poincare.Topology.gCz
  let : SimplyConnectedSpace M := C.identification.symm.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨O⟩ := Poincare.Topology.lCt (M := M)
  have hno : aRm K := lCu M O
  exact hno.o9S e
theorem v6c
    (P : dS3.{u})
    (K : oz 3 M) (e : M ≃ₜ (aSh × ℝ)) :
    Nonempty (bvY K) := by
  rcases P.gCA K with hpos | oq
  · exact ((K.flow.metric 0).o9T
      e.symm (K.flow.connection 0) (K.complete 0 le_rfl) (hpos 0 le_rfl)).elim
  rcases oq with oq | oq
  · obtain ⟨C⟩ := oq
    exact (C.v6b e).elim
  rcases oq with bLX | oq
  · exact bLX
  · obtain ⟨C⟩ := oq
    exact (C.v6a e).elim
theorem aFS.v6d
    (P : dS3.{u})
    {p : M} {b : ℝ} (A : aFS K p b)
    (h : Nonempty (bvY A.target)) :
    Nonempty (bvY K) := by
  obtain ⟨C⟩ := h
  exact v6c P K C.do8
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
private theorem wjP {n : ℕ}
    {B B' : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ}
    (h : ∀ a b : Fin n, B (EuclideanSpace.basisFun (Fin n) ℝ a)
      (EuclideanSpace.basisFun (Fin n) ℝ b) =
        B' (EuclideanSpace.basisFun (Fin n) ℝ a) (EuclideanSpace.basisFun (Fin n) ℝ b)) :
    B = B' := by
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext
  intro a
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext
  exact h a
theorem aNa.dpg
    {n : ℕ} {T' T : ℝ} {C D : d5 n}
    {F : anZ n T' T C} {G : anZ n T' T D} {U : Set C.carrier}
    (e : aNa F G (Ioo T' T ×ˢ U)) (hU : IsOpen U)
    (q : C.carrier) (p : ℝ × Qa ℝ (Fin n)) (ht : p.1 ∈ Ioo T' T)
    (hp : p.2 ∈ (extChartAt (𝓡 n) q).target ∧ (extChartAt (𝓡 n) q).symm p.2 ∈ U)
    (gE : RiemannianMetric n (Qa ℝ (Fin n))) (DE : aO gE)
    (h : ∀ᶠ x in 𝓝 p.2, ∀ a b : Fin n,
      gE.jd x (EuclideanSpace.basisFun (Fin n) ℝ a)
        (EuclideanSpace.basisFun (Fin n) ℝ b) =
      C.ahT q (aL1 F G e) a b (p.1, x)) :
    DE.aF p.2 = (G.flow.connection p.1).aF
      ((e.toFun (p.1, (extChartAt (𝓡 n) q).symm p.2)).2) := by
  let c := extChartAt (𝓡 n) q
  let f : C.carrier → D.carrier := fun y => (e.toFun (p.1, y)).2
  let W := c.target ∩ c.symm ⁻¹' U
  have hW : IsOpen W :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.isOpen_inter_preimage
      (isOpen_extChartAt_target q) hU
  have hc (x : Qa ℝ (Fin n)) (hx : x ∈ W) :
      ContMDiffAt (𝓡 n) (𝓡 n) ∞ c.symm x :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) q hx.1).contMDiffAt
      (extChartAt_target_mem_nhds' hx.1)
  have hf (x : Qa ℝ (Fin n)) (hx : x ∈ W) :
      ContMDiffAt (𝓡 n) (𝓡 n) ∞ f (c.symm x) :=
    e.aVQ hU ht hx.2
  have hd (x : Qa ℝ (Fin n)) (hx : x ∈ W) :
      mfderiv (𝓡 n) (𝓡 n) (f ∘ c.symm) x =
        (mfderiv (𝓡 n) (𝓡 n) f (c.symm x)).comp
          (mfderiv (𝓡 n) (𝓡 n) c.symm x) :=
    mfderiv_comp x ((hf x hx).mdifferentiableAt (by simp))
      ((hc x hx).mdifferentiableAt (by simp))
  obtain ⟨V, hV, hVo, hpV⟩ := mem_nhds_iff.mp (inter_mem (hW.mem_nhds hp) h)
  apply DE.av9 (G.flow.connection p.1) hVo
    (fun x hx => ((hf x (hV hx).1).comp x (hc x (hV hx).1)).contMDiffWithinAt)
    (x := p.2) (hx := hpV)
  intro x hx
  have hB : gE.jd x =
      (G.w9 p.1).c7 (f ∘ c.symm) x := by
    apply wjP
    intro a b
    rw [(hV hx).2 a b]
    change _ = (G.w9 p.1).inner (f (c.symm x))
      (mfderiv (𝓡 n) (𝓡 n) (f ∘ c.symm) x (EuclideanSpace.basisFun (Fin n) ℝ a))
      (mfderiv (𝓡 n) (𝓡 n) (f ∘ c.symm) x (EuclideanSpace.basisFun (Fin n) ℝ b))
    rw [hd x (hV hx).1]
    rfl
  exact fun u v => congrArg (fun B => B u v) hB
namespace adL
theorem cRr
    {n : ℕ} {T' T : ℝ} {S : auw n T' T}
    (G : adL S) (t : ℝ) (ht : t ∈ Ioo T' T)
    (x : G.f9.carrier) :
    Tendsto (fun k : ℕ => ((S.flow (G.subsequence k)).flow.connection t).aF
      ((G.embedding k).toFun (t, x)).2) atTop
      (𝓝 ((G.m4.flow.connection t).aF x)) := by
  classical
  let c := extChartAt (𝓡 n) x
  let p := c x
  have hp : p ∈ c.target := c.map_source (mem_extChartAt_source x)
  have hcx : (extChartAt (𝓡 n) x).symm p = x := c.left_inv (mem_extChartAt_source x)
  obtain ⟨g, D, V, hVo, hpV, _, heq⟩ := G.f9.bDa
    (G.m4.w9 t) x t p hp
  have hg : ∀ᶠ y in 𝓝 p, ∀ a b : Fin n,
      g.jd y (EuclideanSpace.basisFun (Fin n) ℝ a)
        (EuclideanSpace.basisFun (Fin n) ℝ b) =
      G.f9.ahT x
        (fun _ y v w => G.f9.aGK (G.m4.w9 t) y v w)
        a b (t, y) := Filter.Eventually.mono (hVo.mem_nhds hpV) heq
  have hreal : ∀ᶠ k : ℕ in atTop,
      ∃ gd : Σ g : RiemannianMetric n (Qa ℝ (Fin n)), aO g,
        ∀ᶠ y in 𝓝 p, ∀ a b : Fin n,
          gd.1.jd y (EuclideanSpace.basisFun (Fin n) ℝ a)
            (EuclideanSpace.basisFun (Fin n) ℝ b) =
          G.f9.ahT x
            (aL1 G.m4 (S.flow (G.subsequence k)) (G.embedding k))
            a b (t, y) := by
    filter_upwards [G.jLA x (t, p) ht hp]
      with k hk
    obtain ⟨gk, Dk, Vk, dcz, eSE, heqk⟩ := hk
    exact ⟨⟨gk, Dk⟩, Filter.Eventually.mono (dcz.mem_nhds eSE) heqk⟩
  obtain ⟨gd, hgd⟩ := hreal.choice
  have hscalar := aO.d3a
    (l := atTop) (fun k => (gd k).2) D p (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (by
      intro r _ a b
      simp only [OrthonormalBasis.coe_toBasis]
      erw [G.f9.bXw
        x _ t p g hg r a b]
      apply (G.gDx x r a b (t, p) ht hp).congr'
      filter_upwards [hgd] with k hk
      exact (G.f9.bXw
        x _ t p (gd k).1 hk r a b).symm)
  have hlim : D.aF p = (G.m4.flow.connection t).aF x := by
    simpa only [hcx] using G.f9.dpg
      (G.m4.w9 t) (G.m4.flow.connection t) x t p hp g D hg
  rw [hlim] at hscalar
  apply hscalar.congr'
  obtain ⟨j, hj⟩ := G.aoZ (isCompact_singleton (x := x))
  filter_upwards [hgd, eventually_ge_atTop j] with k hk hjk
  simpa only [hcx] using (G.embedding k).dpg
    (G.ae9 k) x (t, p) ht
    ⟨hp, by rw [hcx]; exact G.auQ hjk (hj (mem_singleton x))⟩
    (gd k).1 (gd k).2 hk
theorem lF5
    {n : ℕ} {T' T : ℝ} {S : auw n T' T}
    (G : adL S) (hzero : T' < 0 ∧ 0 < T) :
    Tendsto (fun k : ℕ => ((S.flow (G.subsequence k)).flow.connection 0).aF
      (S.flow (G.subsequence k)).base) atTop
      (𝓝 ((G.m4.flow.connection 0).aF G.m4.base)) := by
  simpa only [G.ay7] using G.cRr 0 hzero G.m4.base
end adL
end PoincareMT
end
section
noncomputable section
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
private theorem pfQ
    {E F G : Type*} [Qk E] [Qw ℝ E]
    [Qk F] [Qw ℝ F] [Qk G] [Qw ℝ G]
    {B : G → E →L[ℝ] E →L[ℝ] ℝ} {x : G} (hB : Qo ℝ ∞ B x)
    (T : F →L[ℝ] E) : Qo ℝ ∞ (fun y => (B y).bilinearComp T T) x := by
  let L₁ : (F →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] F →L[ℝ] ℝ :=
    (ContinuousLinearMap.flipₗᵢ ℝ F E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  let L₂ : (F →L[ℝ] F →L[ℝ] ℝ) →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ :=
    (ContinuousLinearMap.flipₗᵢ ℝ F F ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have h₁ := hB.clm_comp (contDiffAt_const (c := T))
  have hf₁ : Qg ℝ ∞ L₁ := ContinuousLinearMap.contDiff
    (𝕜 := ℝ) (E := F →L[ℝ] E →L[ℝ] ℝ) (F := E →L[ℝ] F →L[ℝ] ℝ) L₁
  have hf₂ : Qg ℝ ∞ L₂ := ContinuousLinearMap.contDiff
    (𝕜 := ℝ) (E := F →L[ℝ] F →L[ℝ] ℝ) (F := F →L[ℝ] F →L[ℝ] ℝ) L₂
  exact hf₂.contDiffAt.comp x
    ((hf₁.contDiffAt.comp x h₁).clm_comp (contDiffAt_const (c := T)))
theorem ioe :
    Qg ℝ ∞ aYb := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact pfQ
    (fOg.contDiffAt.comp x
      (RiemannianMetric.alu 2).symm.contDiff.contDiffAt) _
theorem wiu
    (x v w : Qa ℝ (Fin 3)) :
    aYb x v w =
      aYb x w v := by
  simp only [aYb, ContinuousLinearMap.bilinearComp_apply,
    ctI]
  rw [real_inner_comm]
  ring
theorem wiv
    (x v : Qa ℝ (Fin 3)) (hv : v ≠ 0) :
    0 < aYb x v v := by
  let T := (RiemannianMetric.alu 2).symm
  have hvT : T v ≠ 0 := by
    intro hz
    apply hv
    apply T.injective
    simpa only [map_zero] using hz
  change 0 < bFQ (T x) (T v) (T v)
  rw [ctI, real_inner_self_eq_norm_sq]
  have xg : 0 < 2 * (16 / (‖(T x).1‖ ^ 2 + 4) ^ 2) := by positivity
  by_cases h₁ : (T v).1 = 0
  · have h₂ : (T v).2 ≠ 0 := by
      intro h₂
      exact hvT (Prod.ext h₁ h₂)
    simpa only [h₁, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_add,
      ← sq] using sq_pos_of_ne_zero h₂
  · exact add_pos_of_pos_of_nonneg
      (mul_pos xg (sq_pos_of_pos (norm_pos_iff.mpr h₁))) (mul_self_nonneg _)
def aPd : RiemannianMetric 3 (Qa ℝ (Fin 3)) :=
  RiemannianMetric.cyF aYb
    ioe wiu
    wiv
@[simp] theorem iop (x v w : EuclideanSpace ℝ (Fin 3)) :
    aPd.inner x v w =
      aYb x v w := rfl
namespace d9
variable {M : Type*} [Qb M]
  [Qf (Qa ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
  [Qn M] [Qx M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
omit [Qn M] [Qx M] [T2Space M] [T3Space M] in
theorem wiw (N : d9 g)
    (q : aZ) (s : ℝ) {x : Qa ℝ (Fin 3)}
    (hx : ((0, s) + (RiemannianMetric.alu 2).symm x).2 ∈
      Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    Qo ℝ ∞ (N.bv2 q s) x := by
  have jU : Qo ℝ ∞
      (fun y => (0, s) + (RiemannianMetric.alu 2).symm y) x :=
    contDiffAt_const.add (RiemannianMetric.alu 2).symm.contDiff.contDiffAt
  have hcoef : Qo ℝ ∞
      (fun y => N.bmK q
        ((0, s) + (RiemannianMetric.alu 2).symm y)) x :=
    ContDiffAt.comp (f := fun y => (0, s) + (RiemannianMetric.alu 2).symm y)
      (g := N.bmK q) x
      (N.fgR q hx) jU
  exact pfQ hcoef
    (RiemannianMetric.alu 2).symm.toContinuousLinearMap
omit [Qn M] [Qx M] [T2Space M] [T3Space M] in
theorem wix (N : d9 g)
    (q : aZ) (s : ℝ) (x v w : Qa ℝ (Fin 3)) :
    N.bv2 q s x v w =
      N.bv2 q s x w v := by
  change N.scale⁻¹ ^ 2 * g.inner _ _ _ = N.scale⁻¹ ^ 2 * g.inner _ _ _
  rw [g.symm]
theorem gDp
    (N : d9 g) (q : aZ) {s : ℝ}
    (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    ∃ (h : RiemannianMetric 3 (Qa ℝ (Fin 3))) (_D : aO h),
      h.jd =ᶠ[𝓝 0] N.bv2 q s := by
  let B := N.bv2 q s
  let e := RiemannianMetric.alu 2
  let U : Set (Qa ℝ (Fin 3)) :=
    {x | ((0, s) + e.symm x).2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹}
  have hU : IsOpen U := isOpen_Ioo.preimage
    (continuous_snd.comp (continuous_const.add e.symm.continuous))
  have h0U : 0 ∈ U := by simpa only [U, mem_ofPred_eq, map_zero, add_zero] using hs
  have hB : Qp ℝ ∞ B U :=
    fun x hx => (N.wiw q s hx).contDiffWithinAt
  let c : ℝ := (2 * (max 1 ‖e.toContinuousLinearMap‖) ^ 2)⁻¹
  have hc : 0 < c := by dsimp only [c]; positivity
  have nW (v : Qa ℝ (Fin 3)) : c * ‖v‖ ^ 2 ≤ B 0 v v := by
    have h := lFT e (N.bmK q (0, s))
      (r := 1) (fun w => ?_) v
    · simpa only [one_pow, mul_one, B, bv2, map_zero, add_zero]
        using h
    · have hl := N.ieF q hs w
      have hε := N.aiJ
      nlinarith [sq_nonneg ‖w‖]
  have lZ : ∀ᶠ x in 𝓝 (0 : Qa ℝ (Fin 3)), ‖B x - B 0‖ < c / 2 := by
    have h := ((hB.contDiffAt (hU.mem_nhds h0U)).continuousAt.sub
      (continuousAt_const (y := B 0))).norm
    exact h.eventually (Iio_mem_nhds (by
      simpa only [Pi.sub_apply, sub_self, norm_zero] using half_pos hc))
  obtain ⟨W, hW, hWo, h0W⟩ := mem_nhds_iff.mp (inter_mem (hU.mem_nhds h0U) lZ)
  have hWU : W ⊆ U := fun x hx => (hW hx).1
  have hpos : ∀ x ∈ W, ∀ v : Qa ℝ (Fin 3), v ≠ 0 → 0 < B x v v := by
    intro x hx v hv
    have he := ((B x - B 0) v).le_opNorm v
    have he' := (B x - B 0).le_opNorm v
    have habs : |B x v v - B 0 v v| ≤ ‖B x - B 0‖ * ‖v‖ ^ 2 := by
      simpa only [sub_apply, Real.norm_eq_abs, mul_assoc, ← sq] using
        he.trans (mul_le_mul_of_nonneg_right he' (norm_nonneg v))
    have hsq := sq_pos_of_pos (norm_pos_iff.mpr hv)
    have cQ := mul_lt_mul_of_pos_right (hW hx).2 hsq
    have hdiff := (abs_le.mp habs).1
    nlinarith [nW v]
  obtain ⟨h, D, V, hVo, h0V, hVW, heq⟩ := RiemannianMetric.aIZ
    hWo h0W B (hB.mono hWU) (fun x _ => N.wix q s x) hpos
  exact ⟨h, D, Filter.Eventually.mono (hVo.mem_nhds h0V) heq⟩
theorem wgH
    {α : ℝ} (hα : 0 < α) :
    let D₀ := aPd.a6k
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [TopologicalSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
        [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
        [T2Space M] [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (N : d9 g), N.epsilon ≤ ε₀ → ∀ (q : aZ) {s : ℝ},
      s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
      ∃ (h : RiemannianMetric 3 (EuclideanSpace ℝ (Fin 3))) (D : aO h),
        (h.jd =ᶠ[𝓝 0] N.bv2 q s) ∧
        |D.aF 0 - D₀.aF 0| < α ∧
        ∀ i j : Fin 3,
          |D.e4 0 (afE i) (afE j) -
            D₀.e4 0 (afE i) (afE j)| < α := by
  dsimp only
  let D₀ := aPd.a6k
  obtain ⟨δ, hδ, kq⟩ := D₀.nQc
    0 afE hα
  obtain ⟨C, hC, hbound⟩ :=
    wiq.{u}
  refine ⟨min (1 / 200) (δ / (2 * C)), lt_min (by norm_num) (by positivity),
    min_le_left _ _, ?_⟩
  intro M _ _ _ _ _ _ _ g N hε q s hs
  obtain ⟨h, D, heq⟩ := N.gDp q hs
  refine ⟨h, D, heq, kq h D ?_⟩
  intro r hr i j
  have nQ : (fun x => h.inner x (afE i)
      (afE j) -
        aPd.inner x (afE i)
          (afE j)) =ᶠ[𝓝 0]
      (fun x => N.bv2 q s x
          (afE i) (afE j) -
        aYb x
          (afE i) (afE j)) := by
    filter_upwards [heq] with x hx
    change h.jd x _ _ - _ = _
    rw [hx, iop]
  have hsmooth (h' : RiemannianMetric 3 (EuclideanSpace ℝ (Fin 3))) :
      ContDiffAt ℝ r (fun x => h'.inner x (afE i)
        (afE j)) 0 :=
    (((h'.afL 0).clm_apply contDiffAt_const).clm_apply
      contDiffAt_const).of_le (by norm_cast; exact le_top)
  rw [← iteratedFDeriv_sub_apply (hsmooth h) (hsmooth aPd)]
  simp only [Pi.sub_def]
  rw [(nQ.iteratedFDeriv ℝ r).self_of_nhds]
  have hε' := hε.trans (min_le_right (1 / 200) (δ / (2 * C)))
  have cQ : C * N.epsilon < δ := by
    have hh := (le_div_iff₀ (show 0 < 2 * C by positivity)).mp hε'
    nlinarith
  exact (hbound N q hs r hr i j).trans_lt cQ
end d9
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.d9
theorem oQe {α : ℝ} (hα : 0 < α) :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
      [Qf (Qa ℝ (Fin 3)) M]
      [Qh (𝓡 3) ∞ M] [Qn M] [Qx M] [T3Space M]
      {g : RiemannianMetric 3 M}, ∀ (N : d9 g), N.epsilon ≤ oB →
      ∀ (q : aZ) {s : ℝ}, s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
      ∀ (h : RiemannianMetric 3 (Qa ℝ (Fin 3))) (D : aO h),
      h.jd =ᶠ[𝓝 0] N.b51 q s →
      |D.aF 0 - dRm.aF 0| < α ∧
        ∀ i j : Fin 3,
        |D.e4 0 (baC i) (baC j) -
          dRm.e4 0
            (baC i) (baC j)| < α := by
  obtain ⟨C, hC, qO⟩ := vbH.{u}
  obtain ⟨delta, hdelta, aYI⟩ :=
    dRm.vaQ
      0 baC hα
  refine ⟨min (1 / 200) (delta / (2 * C)),
    lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
  intro M _ _ _ _ _ _ g N hepsilon q s hs h D heq
  have bSG : N.epsilon ≤ delta / (2 * C) :=
    hepsilon.trans (min_le_right _ _)
  have vbI : C * N.epsilon < delta := by
    have h := (le_div_iff₀ (show 0 < 2 * C by positivity)).mp bSG
    nlinarith
  apply aYI h D
  intro r hr i j
  exact (qO N q hs h heq r hr i j).trans_lt vbI
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.d9
theorem lr9 {α : ℝ} (hα : 0 < α) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qf (Qa ℝ (Fin 3)) M]
        [Qh (𝓡 3) ∞ M] [Qn M] [Qx M]
        [T2Space M] [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (N : d9 g) (D : aO g), N.epsilon ≤ ε₀ →
      ∀ x ∈ closure N.carrier,
        |N.scale ^ 2 * D.aF x - 1| ≤ α := by
  obtain ⟨ε₀, hpos, cQ, adh⟩ :=
    PoincareMT.nF.iG.fhs hα
  refine ⟨ε₀, hpos, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g N D hε x hx
  have hinterior (y : M) (hy : y ∈ N.carrier) :
      |N.scale ^ 2 * D.aF y - 1| ≤ α := by
    exact (adh M g D N hε y hy).le
  exact le_on_closure hinterior
    (((continuous_const.mul D.ayr).sub continuous_const).abs.continuousOn)
    continuous_const.continuousOn hx
theorem lqX :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qf (Qa ℝ (Fin 3)) M]
        [Qh (𝓡 3) ∞ M] [Qn M] [Qx M]
        [T2Space M] [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (N N' : d9 g), N.epsilon ≤ ε₀ → N'.epsilon ≤ ε₀ →
      (closure N.carrier ∩ closure N'.carrier).Nonempty →
        (0.99 : ℝ) * N.scale ≤ N'.scale ∧
          N'.scale ≤ (1.01 : ℝ) * N.scale := by
  obtain ⟨ε₀, hpos, cQ, adh⟩ :=
    lr9.{u}
      (α := 1 / 1000) (by norm_num)
  refine ⟨ε₀, hpos, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g N N' hN hN' ⟨x, hx, hx'⟩
  have hs := abs_le.mp (adh N N.connection hN x hx)
  have ht := abs_le.mp (adh N' N.connection hN' x hx')
  have hQ : 0 < N.connection.aF x := by
    by_contra h
    have hmul := mul_nonpos_of_nonneg_of_nonpos
      (sq_nonneg N.scale) (le_of_not_gt h)
    linarith
  have jg : (0.99 : ℝ) * N.scale ≤ N'.scale := by
    have hsq : (0.99 : ℝ) ^ 2 * N.scale ^ 2 ≤ N'.scale ^ 2 := by
      apply (mul_le_mul_iff_left₀ hQ).mp
      nlinarith [hs.2, ht.1]
    nlinarith [N.iO, N'.iO]
  have bvy : N'.scale ≤ (1.01 : ℝ) * N.scale := by
    have hsq : N'.scale ^ 2 ≤ (1.01 : ℝ) ^ 2 * N.scale ^ 2 := by
      apply (mul_le_mul_iff_left₀ hQ).mp
      nlinarith [hs.1, ht.2]
    nlinarith [N.iO, N'.iO]
  exact ⟨jg, bvy⟩
variable {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin 3)) M]
  [Qh (𝓡 3) ∞ M] [Qn M] [Qx M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem vr6 (N : d9 g)
    (hε : N.epsilon ≤ 1 / 1000) {x y : M}
    (hx : x ∈ N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹)
    (hy : y ∈ N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹) :
    g.edist x y ≤ ENNReal.ofReal ((0.51 : ℝ) * N.scale * N.epsilon⁻¹) := by
  let : Bundle.RiemannianBundle (Ql (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let z := N.dD x
  let w := N.dD y
  have hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    (N.aa3 x hx.1).2
  have hw : w.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    (N.aa3 y hy.1).2
  have hxy : g.edist x y ≤ ENNReal.ofReal
      (N.scale * Real.sqrt (1 + N.epsilon) * Real.sqrt 2 * Real.pi) +
      ENNReal.ofReal (N.scale * Real.sqrt (1 + N.epsilon) * |w.2 - z.2|) := by
    calc
      _ = g.edist (N.cO (z.1, z.2))
          (N.cO (w.1, w.2)) := by
        rw [Prod.eta, Prod.eta, N.aif hx.1,
          N.aif hy.1]
      _ ≤ g.edist (N.cO (z.1, z.2)) (N.cO (w.1, z.2)) +
          g.edist (N.cO (w.1, z.2)) (N.cO (w.1, w.2)) :=
        Manifold.riemannianEDist_triangle
      _ ≤ _ := add_le_add (N.eQk z.1 w.1 hz)
        (N.dCf w.1 hz hw)
  have mJ : |w.2 - z.2| ≤ N.epsilon⁻¹ / 2 := by
    apply abs_le.mpr
    dsimp [z, w]
    constructor <;> linarith [hx.2.1, hx.2.2, hy.2.1, hy.2.2]
  have hinv : (1000 : ℝ) ≤ N.epsilon⁻¹ := by
    have h := mul_le_mul_of_nonneg_right hε (inv_pos.mpr N.epsilon_pos).le
    rw [mul_inv_cancel₀ N.epsilon_pos.ne'] at h
    linarith
  have hroot : Real.sqrt (1 + N.epsilon) ≤ (1.001 : ℝ) := by
    have hs := Real.sq_sqrt (show 0 ≤ 1 + N.epsilon by linarith [N.epsilon_pos])
    nlinarith [Real.sqrt_nonneg (1 + N.epsilon)]
  have aaW : Real.sqrt (1 + N.epsilon) * Real.sqrt 2 ≤ 2 := by
    have hsq : (Real.sqrt (1 + N.epsilon) * Real.sqrt 2) ^ 2 =
        (1 + N.epsilon) * 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith [N.epsilon_pos]),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [N.aiJ, mul_nonneg (Real.sqrt_nonneg (1 + N.epsilon))
      (Real.sqrt_nonneg 2)]
  have hnum : Real.sqrt (1 + N.epsilon) * Real.sqrt 2 * Real.pi +
      Real.sqrt (1 + N.epsilon) * |w.2 - z.2| ≤ (0.51 : ℝ) * N.epsilon⁻¹ := by
    have h1 := mul_le_mul_of_nonneg_right aaW Real.pi_pos.le
    have h2 := mul_le_mul hroot mJ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1.001)
    nlinarith [Real.pi_le_four]
  apply hxy.trans
  have dlq := N.iO
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [mul_le_mul_of_nonneg_left hnum N.iO.le]
theorem vrH (N : d9 g)
    (hε : N.epsilon ≤ 1 / 1000) {x y : M}
    (hx : x ∈ N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹)
    (hy : y ∈ closure (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹)) :
    g.edist x y ≤ ENNReal.ofReal ((0.51 : ℝ) * N.scale * N.epsilon⁻¹) := by
  let : Bundle.RiemannianBundle (Ql (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qa ℝ (Fin 3))
      (Ql (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
  exact closure_minimal (fun z hz => N.vr6 hε hx hz)
    (isClosed_le (continuous_const.edist continuous_id) continuous_const) hy
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
private theorem oUY
    {X : Type*} [Qb X] {V : Set X} (hV : IsOpen V)
    {γ : ℝ → X} {a b : ℝ} (hab : a < b)
    (hγ : Qm γ (Icc a b)) (ha : γ a ∈ V)
    (hb : γ b ∉ closure V) :
    ∃ c ∈ Ioo a b, γ c ∈ frontier V ∧ MapsTo γ (Ico a c) V := by
  let K : Set ℝ := Icc a b ∩ γ ⁻¹' Vᶜ
  have hK : Qd K := isCompact_Icc.of_isClosed_subset
    (hγ.preimage_isClosed_of_isClosed isClosed_Icc hV.isClosed_compl) inter_subset_left
  have hbK : b ∈ K :=
    ⟨right_mem_Icc.mpr hab.le, fun h => hb (subset_closure h)⟩
  obtain ⟨c, hc, asM⟩ := hK.exists_isLeast ⟨b, hbK⟩
  have hac : a < c := by
    apply lt_of_le_of_ne hc.1.1
    rintro rfl
    exact hc.2 ha
  have hprefix : MapsTo γ (Ico a c) V := by
    intro s hs
    by_contra hout
    have hcs : c ≤ s := asM ⟨⟨hs.1, hs.2.le.trans hc.1.2⟩, hout⟩
    exact (not_lt_of_ge hcs) hs.2
  have hclosed : MapsTo γ (Icc a c) (closure V) := by
    have hcont : Qm γ (closure (Ico a c)) := by
      rw [closure_Ico hac.ne]
      exact hγ.mono (Icc_subset_Icc le_rfl hc.1.2)
    simpa only [closure_Ico hac.ne] using hprefix.closure_of_continuousOn hcont
  have cW : γ c ∈ frontier V := by
    rw [frontier, hV.interior_eq]
    exact ⟨hclosed (right_mem_Icc.mpr hac.le), hc.2⟩
  have hcb : c < b := by
    by_contra h
    have heq : c = b := le_antisymm hc.1.2 (le_of_not_gt h)
    apply hb
    simpa only [heq] using hclosed (right_mem_Icc.mpr hac.le)
  exact ⟨c, ⟨hac, hcb⟩, cW, hprefix⟩
theorem vnx (P : kD.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 1000 : ℝ) ∧
      ∀ {epsilon C A D₀ D : ℝ} (E : amR.{u} epsilon C A D₀ D)
        (S : a70 E),
        0 < E.flow.scalar ⟨E.time, E.basepoint⟩ → epsilon ≤ l8 →
        ∀ N ∈ S.cover.vP, ∀ t ∈ Icc S.lower S.upper, S.path t = N.center →
          ∃ u v : ℝ, 0 < u ∧ u < t ∧ t < v ∧ v < 1 ∧
            S.path u ∈ frontier N.carrier ∧ S.path v ∈ frontier N.carrier ∧
            MapsTo S.path (Ioc u t) N.carrier ∧ MapsTo S.path (Ico t v) N.carrier ∧
            ∀ w : ℝ, w = u ∨ w = v →
              ∃ J : zS E.flow E.time epsilon,
                J.center = S.path w ∧
                let W := bPt J S.aiJ
                W.carrier ⊆ S.aGk.cover.X ∧
                  S.path 0 ∉ W.carrier ∧ S.path 1 ∉ W.carrier ∧
                  ∀ p ∈ W.carrier,
                    9 * (max C 2) ^ 2 * E.flow.scalar ⟨E.time, E.basepoint⟩ ≤
                      E.flow.scalar ⟨E.time, p⟩ ∧
                    E.flow.scalar ⟨E.time, p⟩ ≤
                      (25 / 16 : ℝ) * E.flow.scalar ⟨E.time, S.path S.upper⟩ := by
  obtain ⟨l8, hpos, cQ, aHH⟩ := vny P
  refine ⟨l8, hpos, cQ, ?_⟩
  intro epsilon C A D₀ D E S hQ hε N hN t ht hcenter
  obtain ⟨hzero, hone, dRI⟩ := aHH E S hQ hε N hN
  have ht0 : 0 < t := S.cRH.trans_le ht.1
  have ht1 : t < 1 := ht.2.trans_lt S.cRI
  have htN : S.path t ∈ N.carrier := by
    rw [hcenter]
    exact N.abQ N.aay
  obtain ⟨v, hv, etM, hright⟩ := oUY N.rO
    ht1 (S.byp.continuousOn.mono (Icc_subset_Icc ht0.le le_rfl)) htN hone
  let η : ℝ → (E.flow.slice E.time).carrier := fun s => S.path (t - s)
  have hη : ContinuousOn η (Icc (0 : ℝ) t) := by
    apply S.byp.continuousOn.comp
      (continuous_const.sub continuous_id).continuousOn
    intro s hs
    change 0 ≤ t - s ∧ t - s ≤ 1
    exact ⟨by linarith only [hs.2], by linarith only [hs.1, ht1]⟩
  have hη0 : η 0 ∈ N.carrier := by simpa only [η, sub_zero] using htN
  have hηt : η t ∉ closure N.carrier := by simpa only [η, sub_self] using hzero
  obtain ⟨r, hr, bx9, hleft⟩ :=
    oUY N.rO ht0 hη hη0 hηt
  let u := t - r
  have hu0 : 0 < u := sub_pos.mpr hr.2
  have hut : u < t := by dsimp only [u]; linarith only [hr.1]
  have etN : S.path u ∈ frontier N.carrier := bx9
  have bxs : MapsTo S.path (Ioc u t) N.carrier := by
    intro s hs
    have hsr : t - s < r := by
      have h := hs.1
      change t - r < s at h
      linarith only [h]
    have h := hleft ⟨sub_nonneg.mpr hs.2, hsr⟩
    simpa only [η, sub_sub_cancel] using h
  refine ⟨u, v, hu0, hut, hv.1, hv.2, etN, etM, bxs, hright, ?_⟩
  intro w hw
  rcases hw with hwu | hwv
  · rw [hwu]
    exact dRI u ⟨hu0.le, (hut.trans ht1).le⟩ (frontier_subset_closure etN)
  · rw [hwv]
    exact dRI v ⟨(ht0.trans hv.1).le, hv.2.le⟩ (frontier_subset_closure etM)
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF.adv
variable {epsilon C A : ℝ}
  {E : ∀ n : ℕ, amR.{u} epsilon C A
    ((n : ℝ) + 1) ((n : ℝ) + 1)}
theorem fhq (H : adv E) (k : ℕ)
    (N : d9 ((E (k + H.shift)).flow.metric (E (k + H.shift)).time))
    (hcenter : N.center = (H.segment k).path (H.segment k).lower) :
    Real.sqrt ((E (k + H.shift)).flow.scalar
      ⟨(E (k + H.shift)).time, (E (k + H.shift)).basepoint⟩) * N.scale =
        (4 * max C 2)⁻¹ := by
  let Q := (E (k + H.shift)).flow.scalar
    ⟨(E (k + H.shift)).time, (E (k + H.shift)).basepoint⟩
  have hQ : 0 < Q := H.aez k
  have hB : 0 < max C 2 := lt_of_lt_of_le (by norm_num) (le_max_right C 2)
  have jg := iG.c0X N
    ((E (k + H.shift)).flow.connection (E (k + H.shift)).time)
  change N.scale ^ 2 * (E (k + H.shift)).flow.scalar
    ⟨(E (k + H.shift)).time, N.center⟩ = 1 at jg
  rw [hcenter, (H.segment k).ctV] at jg
  change N.scale ^ 2 * (16 * (max C 2) ^ 2 * Q) = 1 at jg
  have aek : (Real.sqrt Q * N.scale * (4 * max C 2)) ^ 2 = 1 := by
    calc
      _ = N.scale ^ 2 * (16 * (max C 2) ^ 2 * Q) := by
        simp only [mul_pow, Real.sq_sqrt hQ.le]
        ring
      _ = 1 := jg
  have ad7 : Real.sqrt Q * N.scale * (4 * max C 2) = 1 := by
    have mo : 0 < Real.sqrt Q * N.scale * (4 * max C 2) :=
      mul_pos (mul_pos (Real.sqrt_pos.mpr hQ) N.iO) (by positivity)
    nlinarith
  change Real.sqrt Q * N.scale = (4 * max C 2)⁻¹
  rw [inv_eq_one_div]
  exact (eq_div_iff (by positivity : (4 * max C 2 : ℝ) ≠ 0)).mpr ad7
theorem oUO (H : adv E) (k : ℕ)
    (N : d9 ((E (k + H.shift)).flow.metric (E (k + H.shift)).time))
    (hepsilon : N.epsilon = epsilon)
    (hcenter : N.center = (H.segment k).path (H.segment k).lower) :
    (H.aBk k).ball N.center ((4 * max C 2)⁻¹ * epsilon⁻¹ / 8) =
      ((E (k + H.shift)).flow.metric (E (k + H.shift)).time).ball N.center
        (N.scale * N.epsilon⁻¹ / 8) := by
  let Q := (E (k + H.shift)).flow.scalar
    ⟨(E (k + H.shift)).time, (E (k + H.shift)).basepoint⟩
  have hQ : 0 < Q := H.aez k
  have aao : Real.sqrt Q * (N.scale * N.epsilon⁻¹ / 8) =
      (4 * max C 2)⁻¹ * epsilon⁻¹ / 8 := by
    calc
      _ = (Real.sqrt Q * N.scale) * epsilon⁻¹ / 8 := by rw [hepsilon]; ring
      _ = _ := by rw [H.fhq k N hcenter]
  have hball := M13.homothety_ball_image
    ((E (k + H.shift)).flow.metric (E (k + H.shift)).time)
    (H.aBk k) (Diffeomorph.refl (𝓡 3) _ ∞) Q hQ
    (M13.aNS _ Q hQ) N.center (N.scale * N.epsilon⁻¹ / 8)
  rw [aao] at hball
  simpa using hball.symm
theorem vjZ (H : adv E) (k : ℕ)
    (N : d9 ((E (k + H.shift)).flow.metric (E (k + H.shift)).time))
    (hepsilon : N.epsilon = epsilon)
    (hcenter : N.center = (H.segment k).path (H.segment k).lower)
    (V : TopologicalSpace.Opens
      ((E (k + H.shift)).flow.slice (E (k + H.shift)).time).carrier)
    (hNV : N.carrier ⊆ (V : Set _)) :
    (⟨N.center, hNV (N.abQ N.aay)⟩ : V) ∈
      baB (ag0 (H.aBk k) V)
        ((4 * max C 2)⁻¹ * epsilon⁻¹ / 8) := by
  let p : V := ⟨N.center, hNV (N.abQ N.aay)⟩
  let r₀ := (4 * max C 2)⁻¹ * epsilon⁻¹ / 8
  have hcompact := N.gyr N.aay
  rw [← H.oUO k N hepsilon hcenter] at hcompact
  have hclosure : closure ((H.aBk k).ball (p : _) r₀) ⊆
      (V : Set _) := hcompact.2.trans hNV
  have hball : (H.aBk k).ball (p : _) r₀ ⊆ (V : Set _) :=
    subset_closure.trans hclosure
  have eHp : Qd
      (closure ((ag0 (H.aBk k) V).ball p r₀)) := by
    rw [gxM _ V p hball]
    apply Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hcompact.1
    intro x hx
    exact ⟨⟨x, hclosure hx⟩, rfl⟩
  intro r hr
  apply eHp.of_isClosed_subset isClosed_closure
  apply closure_mono
  intro x hx
  exact hx.trans_le (ENNReal.ofReal_le_ofReal hr.le)
end adv
theorem vj2 :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∀ {epsilon C A : ℝ}
        {E : ∀ n : ℕ, amR.{u} epsilon C A
          ((n : ℝ) + 1) ((n : ℝ) + 1)} (H : adv E),
        epsilon ≤ l8 →
        let r₀ := (4 * max C 2)⁻¹ * epsilon⁻¹ / 8
        0 < r₀ ∧ ∀ k : ℕ,
          ∃ N : d9 ((E (k + H.shift)).flow.metric (E (k + H.shift)).time),
            N ∈ (H.segment k).cover.vP ∧
            N.center = (H.segment k).path (H.segment k).lower ∧
            IsCompact (closure ((H.aBk k).ball N.center r₀)) ∧
            closure ((H.aBk k).ball N.center r₀) ⊆ N.carrier ∧
            ∀ x ∈ closure ((H.aBk k).ball N.center r₀),
              (H.bCQ k).aF x ≤ 32 * (max C 2) ^ 2 := by
  obtain ⟨l8, hpos, cQ, hratio⟩ :=
    iG.cIg.{u}
  refine ⟨l8, hpos, cQ, ?_⟩
  intro epsilon C A E H hbound
  dsimp only
  have hepsilon : 0 < epsilon := by
    rw [← (H.segment 0).byi]
    exact (H.segment 0).cover.epsilon_pos
  have hB : 0 < max C 2 := lt_of_lt_of_le (by norm_num) (le_max_right C 2)
  refine ⟨by positivity, ?_⟩
  intro k
  have hp : (H.segment k).path (H.segment k).lower ∈ (H.segment k).cover.X := by
    rw [(H.segment k).cgA]
    exact mem_image_of_mem _ (left_mem_Icc.mpr (H.segment k).lower_lt_upper.le)
  obtain ⟨N, hN, hcenter⟩ := (H.segment k).cover.bCK _ hp
  have oQ : N.epsilon = epsilon :=
    ((H.segment k).cover.aR8 N hN).trans (H.segment k).byi
  have hcompact := N.gyr N.aay
  rw [← H.oUO k N oQ hcenter] at hcompact
  refine ⟨N, hN, hcenter, hcompact.1, hcompact.2, ?_⟩
  intro x hx
  have h := hratio ((E (k + H.shift)).flow.slice (E (k + H.shift)).time).carrier
    ((E (k + H.shift)).flow.metric (E (k + H.shift)).time)
    ((E (k + H.shift)).flow.connection (E (k + H.shift)).time) N
    (oQ.trans_le hbound) x (hcompact.2 hx) N.center
    (N.abQ N.aay)
  change (E (k + H.shift)).flow.scalar ⟨(E (k + H.shift)).time, x⟩ ≤
    2 * (E (k + H.shift)).flow.scalar ⟨(E (k + H.shift)).time, N.center⟩ at h
  rw [hcenter, (H.segment k).ctV] at h
  rw [H.b57]
  apply (div_le_iff₀ (H.aez k)).mpr
  nlinarith only [h]
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {E : Type*} [Qk E] [Qw ℝ E]
set_option maxHeartbeats 1000000 in
theorem vG0
    (jo : kD.{0}) (j5 : aaM.{u} n)
    {T : ℝ} {x : G.Point} (hbase : G.e9.rW x = T)
    (ζ : E → G.Horizontal x) (z₀ : E) {S : ℝ} (hS : 0 < S)
    (akt : (ζ z₀, S) ∈ aXj G T x)
    (hstart : ∃ r : ℝ, 0 < r ∧ ∃ U : Set E, IsOpen U ∧ z₀ ∈ U ∧
      (∀ z ∈ U, (ζ z, r) ∈ aXj G T x) ∧
      Qj ((𝓘(ℝ, E)).prod (𝓘(ℝ, ℝ))) (gI n) ∞
        (fun z => aNV G T x (ζ z.1) z.2) (U ×ˢ Icc 0 r)) :
    ∃ U : Set E, IsOpen U ∧ z₀ ∈ U ∧
      (∀ z ∈ U, (ζ z, S) ∈ aXj G T x) ∧
      Qj ((𝓘(ℝ, E)).prod (𝓘(ℝ, ℝ))) (gI n) ∞
        (fun z => aNV G T x (ζ z.1) z.2) (U ×ˢ Icc 0 S) := by
  let good : ℝ → Prop := fun s => ∃ U : Set E, IsOpen U ∧ z₀ ∈ U ∧
    (∀ z ∈ U, (ζ z, s) ∈ aXj G T x) ∧
    Qj ((𝓘(ℝ, E)).prod (𝓘(ℝ, ℝ))) (gI n) ∞
      (fun z => aNV G T x (ζ z.1) z.2) (U ×ˢ Icc 0 s)
  have hmono {r s : ℝ} (hr : good r) (hs : s ∈ Icc 0 r) : good s := by
    obtain ⟨U, hU, hzU, lwY, hγU⟩ := hr
    exact ⟨U, hU, hzU, fun z hz => fiy (lwY z hz) hs.1 hs.2,
      hγU.mono (prod_mono (Subset.refl _) (Icc_subset_Icc le_rfl hs.2))⟩
  have oC : ∃ r ∈ Ioc 0 S, good r := by
    obtain ⟨r, hr, adX⟩ := hstart
    exact ⟨min r S, ⟨lt_min hr hS, min_le_right _ _⟩,
      hmono adX ⟨(lt_min hr hS).le, min_le_left _ _⟩⟩
  apply vEz good hmono oC
  intro t ht
  let γ := aNV G T x (ζ z₀)
  have hγ : Qj (𝓘(ℝ, ℝ)) (gI n) ∞ γ (Icc 0 S) :=
    (vGP jo j5 hbase (ζ z₀)).mono
      (fun _ hs => fiy akt hs.1 hs.2)
  obtain ⟨b, N, lift, hN, htN, hlift, hrec, lB⟩ := cbj G (γ t)
  have hpre : γ ⁻¹' N ∈ 𝓝[Icc 0 S] t :=
    (hγ.continuousOn t ⟨ht.1.le, ht.2⟩).preimage_mem_nhdsWithin (hN.mem_nhds htN)
  obtain ⟨a, c, ha, hat, htc, hcS, hmap, ko⟩ :=
    ija ht.1 ht.2 hpre
  let β := lift ∘ γ
  have hsub : Icc a c ⊆ Icc 0 S := Icc_subset_Icc ha.le hcS
  have hβ : Qj (𝓘(ℝ, ℝ)) (gI n) ∞ β (Icc a c) :=
    hlift.comp (hγ.mono hsub) hmap
  have cbh (s : ℝ) (hs : s ∈ Icc a c) : (β s).1.val = T - s ^ 2 :=
    (lB (γ s) (hmap hs)).trans (gAp hbase
      (fiy akt (hsub hs).1 (hsub hs).2))
  have htime (s : ℝ) (hs : s ∈ Icc a c) :
      T - s ^ 2 ∈ (G.jN.interval b).domain := cbh s hs ▸ (β s).1.property
  let t₀ := (β t).1
  let x₀ := (β t).2
  have v8 := j5.bjb X time I G.e9 G.slices
    G.oZ G.jN G.wC
  have hscalar := ((j5.a1E X time I G.e9 G.slices
    G.oZ G.jN).2 G.wC).bdO
  obtain ⟨W⟩ := cmy b v8
  obtain ⟨y, ⟨P⟩⟩ := (doE hS).mp akt
  have hC : nU 0 (S ^ 2) = Icc 0 S := by
    rw [nU, Real.sqrt_zero, Real.sqrt_sq hS.le]
  have bPB : Icc a c ⊆ nU 0 (S ^ 2) := hC ▸ hsub
  have dCy (s : ℝ) (hs : s ∈ Icc a c) :
      (G.jN.cylinder b).tol9 (β s) = P.adZ.curve s :=
    (hrec (γ s) (hmap hs)).trans (doD jo j5 P (bPB hs))
  let q := fun s => (β s).2.val
  let ψ := fun s => (q s, M08.aPc
    (M08.ac9 W.flow T x₀ (s, q s)) (derivWithin q (Icc a c) s))
  have hac : a < c := hat.trans_le htc
  have zW : ∀ s ∈ Icc a c, HasDerivWithinAt ψ
      (M08.aSd W.flow T x₀ (Icc a c) s (ψ s)) (Icc a c) s :=
    jFm P.adZ b v8 hscalar W jo x₀ hac bPB
      hβ dCy cbh P.extension (fun s hs => P.euler s (bPB hs))
  have hsrc : (ψ t).1 ∈ (extChartAt (𝓡 n) x₀).target := by
    have heq : extChartAt (𝓡 n) x₀ x₀ = x₀.val := by rw [extChartAt_coe]; rfl
    change x₀.val ∈ (extChartAt (𝓡 n) x₀).target
    rw [← heq]
    exact mem_extChartAt_target x₀
  obtain ⟨l, d, t₁, hld, hal, hdc, hi, iJ, hrest⟩ :=
    vFO W.flow jo T x₀ hac htime
      ⟨t, hat.le, htc⟩ ψ zW hsrc
  have htd : t ≤ d := calc
    t = t₁.val := hi.symm
    _ ≤ d := t₁.property.2
  have hlt : l < t := lu5 hat htc iJ
  have h0l : 0 < l := ha.trans_le hal
  have dCw : Icc l d ∈ 𝓝[Icc 0 S] t := nhdsWithin_le_of_mem ko iJ
  obtain ⟨a', c', jF9, g5Y, d9g, _, bql, _⟩ :=
    ija hlt htd hrest
  refine ⟨a', d, (h0l.trans jF9).le, g5Y, htd, hdc.trans hcS,
    fun hts => lv8 ht.1.le hts dCw, ?_⟩
  intro r hr adX
  obtain ⟨U, hU, hzU, lwY, hγU⟩ := adX
  obtain ⟨A, hA, hψA, Ψ, hΨ, z4⟩ := bql ⟨hr.1.le, hr.2.le.trans d9g⟩
  have hlr : l < r := jF9.trans hr.1
  have hrd : r < d := hr.2.trans_le htd
  have hsub' : Icc l d ⊆ Icc a c := Icc_subset_Icc hal hdc
  have hq := dou b hβ
  have hdq := derivWithin_subset hsub' (uniqueDiffOn_Icc hld r ⟨hlr.le, hrd.le⟩)
    ((hq r (hsub' ⟨hlr.le, hrd.le⟩)).differentiableWithinAt (by simp))
  have hcenter : (q r, M08.aPc
      (M08.ac9 W.flow T x₀ (r, q r)) (derivWithin q (Icc l d) r)) ∈ A := by
    rw [hdq]
    exact hψA
  obtain ⟨V, hV, hzV, _, lwU, hγV⟩ := vFT
    jo j5 b W t₀ x₀ h0l.le hlr hrd ζ hU hzU hγU lwY hN
    (hmap (hsub' ⟨hlr.le, hrd.le⟩)) lift hlift hrec (hβ.mono hsub')
    (fun s hs => htime s (hsub' hs)) hA hcenter Ψ hΨ z4
  exact ⟨V, hV, hzV, fun z hz => lwU (z, d) ⟨hz, h0l.le.trans hld.le, le_rfl⟩, hγV⟩
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle BigOperators intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T a b : ℝ} {x y : G.Point} {p : zH G T a b x y}
theorem vyj
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (hp : ajV p) (R : agU G p)
    (U : Set G.Point) (hU : IsOpen U) (hy : y ∈ U)
    (hf : Qj (gI n) (𝓘(ℝ, ℝ)) ∞
      (azw G T a x) U)
    (hq : G.e9.rW (R.curve (Real.sqrt b)) = T - b) :
    ct6 (τ₁ := a) G x ⟨R.curve (Real.sqrt b), hq⟩ ≤
      (n : ℝ) / (2 * Real.sqrt b * (Real.sqrt b - Real.sqrt a)) -
        afA G.wC (R.curve (Real.sqrt b)) -
        (∫ t in a..b, Real.sqrt t * (Real.sqrt t - Real.sqrt a) ^ 2 *
          ct5 G p
            (fun r => aQB G (afA G.wC)
              (p.curve r)) t) /
          (2 * Real.sqrt b * (Real.sqrt b - Real.sqrt a) ^ 2) := by
  classical
  let q : (G.slices (T - b)).Point := ⟨R.curve (Real.sqrt b), hq⟩
  have hab := Real.sqrt_lt_sqrt p.akW p.ad4
  have hb : 0 < b := p.akW.trans_lt p.ad4
  have hs : Real.sqrt b ∈ nU a b := ⟨hab.le, le_rfl⟩
  have hpoint : R.curve (Real.sqrt b) = y := by
    rw [R.agrees _ hs, Real.sq_sqrt hb.le, p.aQy]
  have hRU : R.curve (Real.sqrt b) ∈ U := by rwa [hpoint]
  have hsmooth : ContMDiffAt (𝓡 n) (𝓘(ℝ, ℝ)) ∞
      (fun r : (G.slices (T - b)).Point => azw G T a x r.val) q := by
    have hi : Qv (𝓡 n) (gI n) ∞
        (fun r : (G.slices (T - b)).Point => r.val) := (G.slices (T - b)).aBh
    exact ((hf _ hRU).contMDiffAt (hU.mem_nhds hRU)).comp q hi.contMDiffAt
  obtain ⟨P, hP, horth, lue⟩ := jEJ R jo j5
  let EP := fun i => Classical.choose (hP i).equation
  obtain ⟨B, hB⟩ := lue (Real.sqrt b) hs
  let Y := fun i => cA1 (Real.sqrt a) (Real.sqrt b) (P i)
  have vyk (i : Fin n) : Y i (Real.sqrt a) = 0 :=
    (gzE hab).1
  have vyl (i : Fin n) : Y i (Real.sqrt b) = B i :=
    (gzE hab).2.trans (hB i).symm
  have htrace := jEK x q hsmooth B (by
    intro i j
    simpa only [hB i, hB j] using horth (Real.sqrt b) hs i j)
  have hbound (i : Fin n) := vym v8 jo j5
    hp U hU hy hf hq (bmN (EP i)) (vyk i)
  obtain ⟨E⟩ := dCl R
  have hK := luf j5 R E (by
    intro r hr W
    exact dR0 v8 j5 hp E
      (Ioo_subset_Icc_self hr) W)
  have hsum := jEL R jo j5 P hP EP horth hK
  rw [htrace]
  calc
    _ = ∑ i, baM G q (azw G T a x)
        (Y i (Real.sqrt b)) (Y i (Real.sqrt b)) := by simp only [vyl]
    _ ≤ ∑ i, (∫ r in Real.sqrt a..Real.sqrt b, aIn R
        (bmN (EP i)) (bmN (EP i)) r) /
          (2 * Real.sqrt b) := Finset.sum_le_sum (fun i _ => hbound i)
    _ = (∑ i, ∫ r in Real.sqrt a..Real.sqrt b, aIn R
        (bmN (EP i)) (bmN (EP i)) r) /
          (2 * Real.sqrt b) := (Finset.sum_div _ _ _).symm
    _ = _ := by
      rw [hsum]
      field_simp [(Real.sqrt_pos.mpr hb).ne', sub_ne_zero.mpr hab.ne']
end PoincareMT.k6
end
section
noncomputable section
open Set Filter Metric
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace Poincare.air.alU
private theorem wrD
    {E : Type*} [Qk E] [Qw ℝ E] [FiniteDimensional ℝ E]
    (r : ℝ) (u : ℕ → E → ℝ) (C : ℝ≥0)
    (zO : ∀ k, LipschitzOnWith C (u k) (closedBall 0 r))
    (B : ℝ) (hbound : ∀ k x, x ∈ closedBall 0 r → |u k x| ≤ B) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∃ f : E → ℝ,
      LipschitzOnWith C f (closedBall 0 r) ∧
      Qi (fun k => u (τ k)) f atTop (closedBall 0 r) := by
  classical
  let X := closedBall (0 : E) r
  let : CompactSpace X := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E) r)
  let v : ℕ → C(X, ℝ) := fun k =>
    ⟨fun x => u k x, continuousOn_iff_continuous_domRestrict.mp (zO k).continuousOn⟩
  have hLi (k : ℕ) : LipschitzWith C (fun x : X => v k x) :=
    fun x y => zO k x.property y.property
  have hc : Qd (closure (range v)) := by
    apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (F := fun w : C(X, ℝ) => (w : X → ℝ))
      (𝔖 := {K | Qd K}) (fun _ h => h)
      (show Topology.IsClosedEmbedding (ContinuousMap.toUniformOnFunIsCompact :
        C(X, ℝ) → UniformOnFun X ℝ {K | Qd K}) from
        ⟨ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isEmbedding, by
          rw [ContinuousMap.range_toUniformOnFunIsCompact]
          exact UniformOnFun.isClosed_setOfPred_continuous CompactlyCoherentSpace.isCoherentWith⟩)
    · intro K hK
      have heq : Equicontinuous (fun w : range v => (w.val : X → ℝ)) := by
        apply (LipschitzWith.uniformEquicontinuous _ C _).equicontinuous
        rintro ⟨w, k, rfl⟩
        exact hLi k
      exact heq.equicontinuousOn K
    · intro K hK x hx
      refine ⟨closedBall (0 : ℝ) B, isCompact_closedBall _ _, ?_⟩
      rintro w ⟨k, rfl⟩
      simpa only [mem_closedBall, Real.dist_eq, sub_zero, v, ContinuousMap.coe_mk] using
        hbound k x x.property
  obtain ⟨a, _, τ, hτ, hlim⟩ := hc.tendsto_subseq
    (fun k => subset_closure (mem_range_self k))
  have hu := ContinuousMap.tendsto_iff_tendstoUniformly.mp hlim
  let f : E → ℝ := fun x => if hx : x ∈ closedBall 0 r then a ⟨x, hx⟩ else 0
  have hf (x : X) : f x = a x := by
    exact dif_pos (show (x : E) ∈ closedBall 0 r from x.property)
  have hpoint (x : E) (hx : x ∈ closedBall 0 r) :
      Tendsto (fun k => u (τ k) x) atTop (𝓝 (f x)) := by
    simpa only [Function.comp_apply, v, ContinuousMap.coe_mk, ← hf] using
      hu.tendsto_at (⟨x, hx⟩ : X)
  refine ⟨τ, hτ, f, ?_, ?_⟩
  · apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    exact le_of_tendsto ((hpoint x hx).dist (hpoint y hy))
      (Eventually.of_forall (fun k => (zO (τ k)).dist_le_mul x hx y hy))
  · rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    have heq : f ∘ Subtype.val = (a : X → ℝ) := funext hf
    rw [heq]
    exact hu
end Poincare.air.alU
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M] [PreconnectedSpace M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
private theorem wrE
    (g : RiemannianMetric n M) (p q : M)
    (Φ : PartialDiffeomorph (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞)
    {r R S D b : ℝ} (hr : 0 ≤ r) (hrR : r < R) (hRS : R ≤ S)
    (hD : 0 ≤ D) (hb : 0 ≤ b) (hsource : Φ.source = Metric.ball 0 S)
    (hcenter : (g.edist p q).toReal ≤ D)
    (ads : ∀ x ∈ Metric.ball 0 S, g.edist q (Φ x) = ENNReal.ofReal ‖x‖)
    (j4 : ∀ x ∈ Metric.ball 0 R, ∀ v : Qa ℝ (Fin n),
      g.c7 Φ x v v ≤ b * ‖v‖ ^ 2) :
    LipschitzOnWith ⟨(D + r) * Real.sqrt b, by positivity⟩
      (fun x => (g.edist p (Φ x)).toReal ^ 2 / 2) (closedBall 0 r) ∧
      ∀ x ∈ closedBall 0 r, |(g.edist p (Φ x)).toReal ^ 2 / 2| ≤ (D + r) ^ 2 / 2 := by
  let := g.toMetricSpace
  have hsub : closedBall (0 : Qa ℝ (Fin n)) r ⊆ Metric.ball 0 R :=
    closedBall_subset_ball hrR
  have hs : Metric.ball (0 : Qa ℝ (Fin n)) R ⊆ Metric.ball 0 S :=
    Metric.ball_subset_ball hRS
  have hdist {x y : Qa ℝ (Fin n)}
      (hx : x ∈ closedBall 0 r) (hy : y ∈ closedBall 0 r) :
      dist (Φ x) (Φ y) ≤ Real.sqrt b * dist x y :=
    g.toReal_edist_le_of_pullback_upper isOpen_ball (convex_ball _ _)
      (Φ.contMDiffOn.mono (by rw [hsource]; exact hs)) hb j4 (hsub hx) (hsub hy)
  have hrad (x : Qa ℝ (Fin n)) (hx : x ∈ closedBall 0 r) :
      dist p (Φ x) ≤ D + r := by
    have hqx : dist q (Φ x) = ‖x‖ := by
      change (g.edist q (Φ x)).toReal = ‖x‖
      rw [ads x (hs (hsub hx)), ENNReal.toReal_ofReal (norm_nonneg x)]
    have hnorm : ‖x‖ ≤ r := by simpa only [mem_closedBall, dist_zero_right] using hx
    exact (dist_triangle p q (Φ x)).trans (by
      change dist p q ≤ D at hcenter
      rw [hqx]
      linarith)
  constructor
  · apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    change |dist p (Φ x) ^ 2 / 2 - dist p (Φ y) ^ 2 / 2| ≤ _
    have hdiff : |dist p (Φ x) - dist p (Φ y)| ≤ Real.sqrt b * dist x y := by
      have hh : |dist p (Φ x) - dist p (Φ y)| ≤ dist (Φ x) (Φ y) := by
        simpa only [dist_comm] using abs_dist_sub_le (Φ x) (Φ y) p
      exact hh.trans (hdist hx hy)
    have hsum : dist p (Φ x) + dist p (Φ y) ≤ 2 * (D + r) := by
      linarith [hrad x hx, hrad y hy]
    calc
      |dist p (Φ x) ^ 2 / 2 - dist p (Φ y) ^ 2 / 2| =
          |dist p (Φ x) - dist p (Φ y)| * (dist p (Φ x) + dist p (Φ y)) / 2 := by
        rw [show dist p (Φ x) ^ 2 / 2 - dist p (Φ y) ^ 2 / 2 =
          (dist p (Φ x) - dist p (Φ y)) * (dist p (Φ x) + dist p (Φ y)) / 2 by ring,
          abs_div, abs_mul, abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
        norm_num
      _ ≤ (Real.sqrt b * dist x y) * (2 * (D + r)) / 2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul hdiff hsum (add_nonneg dist_nonneg dist_nonneg) (by positivity)) (by norm_num)
      _ = ((⟨(D + r) * Real.sqrt b, by positivity⟩ : ℝ≥0) : ℝ) * dist x y := by
        ring
  · intro x hx
    change |dist p (Φ x) ^ 2 / 2| ≤ _
    rw [abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ dist_nonneg (hrad x hx) 2) (by norm_num)
theorem pjn
    (g : ℕ → RiemannianMetric n M) (p : M) (q : ℕ → M)
    (Φ : ℕ → PartialDiffeomorph (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞)
    {R S d : ℝ} (hR : 0 < R) (hRS : R ≤ S)
    (hsource : ∀ k, (Φ k).source = Metric.ball 0 S)
    (hzero : ∀ k, Φ k 0 = q k)
    (ads : ∀ k x, x ∈ Metric.ball 0 S →
      (g k).edist (q k) (Φ k x) = ENNReal.ofReal ‖x‖)
    (hcenter : Tendsto (fun k => ((g k).edist p (q k)).toReal) atTop (𝓝 d))
    (B : Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hB : Qm B (closedBall 0 R))
    (hcoeff : Qi (fun k => (g k).c7 (Φ k))
      B atTop (closedBall 0 R)) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∃ C : ℝ≥0, ∃ f : Qa ℝ (Fin n) → ℝ,
      LipschitzOnWith C f (closedBall 0 (R / 2)) ∧
      Qi
        (fun k x => ((g (τ k)).edist p (Φ (τ k) x)).toReal ^ 2 / 2)
        f atTop (closedBall 0 (R / 2)) ∧
      f 0 = d ^ 2 / 2 ∧ (∀ x ∈ closedBall 0 (R / 2), 0 ≤ f x) ∧
      Qi (fun k => (g (τ k)).c7 (Φ (τ k)))
        B atTop (closedBall 0 R) := by
  obtain ⟨b₀, hb₀⟩ :=
    (isCompact_closedBall (0 : Qa ℝ (Fin n)) R).exists_bound_of_continuousOn
      (f := B) hB
  let b := max b₀ 0 + 1
  have hb : 0 ≤ b := by dsimp [b]; positivity
  let D := |d| + 1
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have lH3 : ∀ᶠ k in atTop, ∀ x ∈ closedBall 0 R,
      ‖(g k).c7 (Φ k) x‖ ≤ b := by
    filter_upwards [(Metric.tendstoUniformlyOn_iff (f := B)).mp hcoeff 1 zero_lt_one]
      with k hk x hx
    have hdist : ‖(g k).c7 (Φ k) x - B x‖ < 1 := by
      calc
        ‖(g k).c7 (Φ k) x - B x‖ =
            ‖B x - (g k).c7 (Φ k) x‖ :=
          norm_sub_rev ((g k).c7 (Φ k) x) (B x)
        _ = dist (B x) ((g k).c7 (Φ k) x) :=
          (dist_eq_norm (B x) ((g k).c7 (Φ k) x)).symm
        _ < 1 := hk x hx
    calc
      ‖(g k).c7 (Φ k) x‖ ≤
          ‖(g k).c7 (Φ k) x - B x‖ + ‖B x‖ := by
        exact norm_le_norm_sub_add ((g k).c7 (Φ k) x) (B x)
      _ ≤ b := by have := hb₀ x hx; dsimp [b]; linarith [le_max_left b₀ 0]
  have igb : ∀ᶠ k in atTop, ((g k).edist p (q k)).toReal ≤ D := by
    filter_upwards [hcenter.eventually_lt_const (show d < |d| + 1 by linarith [le_abs_self d])]
      with k hk
    exact hk.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp (lH3.and igb)
  let C : ℝ≥0 := ⟨(D + R / 2) * Real.sqrt b, by positivity⟩
  let u : ℕ → Qa ℝ (Fin n) → ℝ :=
    fun k x => ((g (k + N)).edist p (Φ (k + N) x)).toReal ^ 2 / 2
  have adX (k : ℕ) :
      LipschitzOnWith C (u k) (closedBall 0 (R / 2)) ∧
      ∀ x ∈ closedBall 0 (R / 2), |u k x| ≤ (D + R / 2) ^ 2 / 2 := by
    apply wrE (g (k + N)) p (q (k + N))
      (Φ (k + N)) (by positivity) (by linarith) hRS hD hb
      (hsource (k + N)) (hN (k + N) (by omega)).2 (ads (k + N))
    intro x hx v
    let T := (g (k + N)).c7 (Φ (k + N)) x
    have hT : ‖T‖ ≤ b := (hN (k + N) (by omega)).1 x (ball_subset_closedBall hx)
    calc
      T v v ≤ ‖T v v‖ := le_abs_self _
      _ ≤ ‖T v‖ * ‖v‖ := (T v).le_opNorm v
      _ ≤ (‖T‖ * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right (T.le_opNorm v) (norm_nonneg v)
      _ ≤ b * ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖v‖]
  obtain ⟨τ, hτ, f, zO, hlim⟩ :=
    Poincare.air.alU.wrD
      (R / 2) u C (fun k => (adX k).1) ((D + R / 2) ^ 2 / 2)
      (fun k => (adX k).2)
  let σ : ℕ → ℕ := fun k => τ k + N
  have hσ : StrictMono σ := fun i j hij => Nat.add_lt_add_right (hτ hij) N
  have hlim' : Qi
      (fun k x => ((g (σ k)).edist p (Φ (σ k) x)).toReal ^ 2 / 2)
      f atTop (closedBall 0 (R / 2)) := hlim
  refine ⟨σ, hσ, C, f, zO, hlim', ?_, ?_, ?_⟩
  · have bmh : Tendsto
        (fun k => ((g (σ k)).edist p (Φ (σ k) 0)).toReal ^ 2 / 2)
        atTop (𝓝 (d ^ 2 / 2)) := by
      simpa only [hzero, Function.comp_apply] using
        ((hcenter.comp hσ.tendsto_atTop).pow 2).div_const 2
    exact tendsto_nhds_unique (hlim'.tendsto_at (mem_closedBall_self (by positivity))) bmh
  · intro x hx
    exact ge_of_tendsto (hlim'.tendsto_at hx) (Eventually.of_forall (fun k => by positivity))
  · intro V hV
    exact hσ.tendsto_atTop.eventually (hcoeff V hV)
end PoincareMT.RiemannianMetric
namespace PoincareMT.bY
theorem wpV
    {n : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M] [PreconnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (F : bY n M (Iic 0)) (t₀ : ℝ) (ht₀ : t₀ ≤ 0) (p : M) (q : ℕ → M)
    (hQ : ∀ i, 0 < (F.connection t₀).aF (q i))
    {A : ℝ} (hA : 0 < A)
    (hratio : Tendsto (fun i => (F.connection t₀).aF (q i) *
      ((F.metric t₀).edist p (q i)).toReal ^ 2) atTop (𝓝 A))
    (σ : ℕ → ℕ) (hσ : StrictMono σ) {ρ S : ℝ} (hρ : 0 < ρ) (hρS : ρ ≤ S)
    (Φ : ℕ → PartialDiffeomorph (𝓡 n) (𝓡 n) (EuclideanSpace ℝ (Fin n)) M ∞)
    (hsource : ∀ k, (Φ k).source = ball 0 S) (hzero : ∀ k, Φ k 0 = q (σ k))
    (B : ℝ × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (hB : ContDiffOn ℝ ∞ B (Iic 0 ×ˢ closedBall 0 ρ)) :
    let G := fun k => F.aCg
      ((F.connection t₀).aF (q (σ k))) (hQ (σ k)) t₀ ht₀
    (∀ k x, x ∈ ball 0 S → ((G k).metric 0).edist (q (σ k)) (Φ k x) =
      ENNReal.ofReal ‖x‖) →
    (∀ m E, IsCompact E → E ⊆ Iic 0 ×ˢ closedBall 0 ρ → TendstoUniformlyOn
      (fun k => iteratedFDerivWithin ℝ m
        (fun z : ℝ × EuclideanSpace ℝ (Fin n) =>
          ((G k).metric z.1).c7 (Φ k) z.2)
        (Iic 0 ×ˢ closedBall 0 ρ))
      (iteratedFDerivWithin ℝ m B (Iic 0 ×ˢ closedBall 0 ρ)) atTop E) →
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∃ C : ℝ≥0, ∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
      LipschitzOnWith C f (closedBall 0 (ρ / 2)) ∧
      TendstoUniformlyOn
        (fun k x => (((G (τ k)).metric 0).edist p (Φ (τ k) x)).toReal ^ 2 / 2)
        f atTop (closedBall 0 (ρ / 2)) ∧
      f 0 = A / 2 ∧ 0 < f 0 ∧ (∀ x ∈ closedBall 0 (ρ / 2), 0 ≤ f x) ∧
      (∀ m E, IsCompact E → E ⊆ Iic 0 ×ˢ closedBall 0 ρ → TendstoUniformlyOn
        (fun k => iteratedFDerivWithin ℝ m
          (fun z : ℝ × EuclideanSpace ℝ (Fin n) =>
            ((G (τ k)).metric z.1).c7 (Φ (τ k)) z.2)
          (Iic 0 ×ˢ closedBall 0 ρ))
        (iteratedFDerivWithin ℝ m B (Iic 0 ×ˢ closedBall 0 ρ)) atTop E) := by
  dsimp only
  let G := fun k => F.aCg
    ((F.connection t₀).aF (q (σ k))) (hQ (σ k)) t₀ ht₀
  intro ads qO
  have hcenter : Tendsto (fun k => (((G k).metric 0).edist p (q (σ k))).toReal)
      atTop (𝓝 (Real.sqrt A)) :=
    (F.lHC t₀ ht₀ p q hQ hratio).comp
      hσ.tendsto_atTop
  have sO : ContinuousOn (fun x => B (0, x)) (closedBall 0 ρ) :=
    (hB.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x hx => ⟨by simp, hx⟩)).continuousOn
  have hcoeff : TendstoUniformlyOn (fun k => ((G k).metric 0).c7 (Φ k))
      (fun x => B (0, x)) atTop (closedBall 0 ρ) := by
    have lHM := qO 0 ({0} ×ˢ closedBall 0 ρ)
      (isCompact_singleton.prod (isCompact_closedBall _ _))
      (fun z hz => ⟨le_of_eq (mem_singleton_iff.mp hz.1), hz.2⟩)
    have hvalue := (ContinuousMultilinearMap.uniformContinuous_eval_const
      (0 : Fin 0 → ℝ × EuclideanSpace ℝ (Fin n))).comp_tendstoUniformlyOn lHM
    have hcomp := (hvalue.comp (fun x : EuclideanSpace ℝ (Fin n) => (0, x))).mono
      (show closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ ⊆
        (fun x => (0, x)) ⁻¹' ({0} ×ˢ closedBall 0 ρ) from fun _ hx => ⟨rfl, hx⟩)
    simpa only [Function.comp_def, iteratedFDerivWithin_zero_apply] using hcomp
  obtain ⟨τ, hτ, C, f, zO, hlim, hf0, bZQ, _⟩ :=
    RiemannianMetric.pjn
      (fun k => (G k).metric 0) p (fun k => q (σ k)) Φ hρ hρS hsource hzero ads
      hcenter (fun x => B (0, x)) sO hcoeff
  have hvalue : f 0 = A / 2 := by simpa only [Real.sq_sqrt hA.le] using hf0
  refine ⟨τ, hτ, C, f, zO, hlim, hvalue, by rw [hvalue]; positivity, bZQ, ?_⟩
  intro m E hE hsub V hV
  exact hτ.tendsto_atTop.eventually (qO m E hE hsub V hV)
end PoincareMT.bY
end
end
section
noncomputable section
open Set Filter Metric TopologicalSpace
open scoped Manifold ContDiff Topology
namespace PoincareMT.bY
theorem wpW
    {n : ℕ} {M : Type*} [Qb M]
    [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
    (aeN : ℕ → bY n M (Iic 0))
    (Φ : ℕ → PartialDiffeomorph (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞)
    {ρ : ℝ} (U : Opens (Qa ℝ (Fin n))) (aO7 : 0 ∈ U)
    (hU : (U : Set (Qa ℝ (Fin n))) ⊆ ball 0 ρ)
    (F : bY n U (Iic 0))
    (B : ℝ × Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hB : Qp ℝ ∞ B (Iic 0 ×ˢ closedBall 0 ρ))
    (hcoeff : ∀ (x : U) (v w : Qa ℝ (Fin n)),
      (F.metric 0).inner x v w = B (0, x) v w)
    (nQ : ∀ r K, Qd K → K ⊆ Iic 0 ×ˢ closedBall (0 : Qa ℝ (Fin n)) ρ →
      Qi
        (fun k => iteratedFDerivWithin ℝ r
          (fun z : ℝ × Qa ℝ (Fin n) =>
            ((aeN k).metric z.1).c7 (Φ k) z.2)
          (Iic 0 ×ˢ closedBall 0 ρ))
        (iteratedFDerivWithin ℝ r B (Iic 0 ×ˢ closedBall 0 ρ)) atTop K) :
    ∃ (g : RiemannianMetric n (Qa ℝ (Fin n)))
      (_D : aO g) (V : Opens (Qa ℝ (Fin n))),
      0 ∈ V ∧ V ≤ U ∧
      (∀ x ∈ V, g.jd x = B (0, x)) ∧
      (∀ (x : U), (x : Qa ℝ (Fin n)) ∈ V → ∀ v w,
        (F.metric 0).inner x v w = g.inner (x : Qa ℝ (Fin n)) v w) ∧
      ∀ K, Qd K → K ⊆ V →
        Qi (fun k => ((aeN k).metric 0).c7 (Φ k))
          g.jd atTop K := by
  have sO : Qp ℝ ∞ (fun x => B (0, x)) U := by
    apply hB.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    exact fun x hx => ⟨by simp, ball_subset_closedBall (hU hx)⟩
  obtain ⟨g, D, V, hVo, aNU, hVU, heq⟩ :=
    RiemannianMetric.aIZ U.isOpen aO7 (fun x => B (0, x))
      sO (fun x hx v w => by
        rw [← hcoeff ⟨x, hx⟩ v w, ← hcoeff ⟨x, hx⟩ w v]
        exact (F.metric 0).symm _ _ _)
      (fun x hx v hv => by
        rw [← hcoeff ⟨x, hx⟩ v v]
        exact (F.metric 0).pos _ v hv)
  refine ⟨g, D, ⟨V, hVo⟩, aNU, hVU, heq, ?_, ?_⟩
  · intro x hx v w
    rw [hcoeff]
    exact (congrArg (fun T => T v w) (heq x hx)).symm
  · intro K hK hKV
    let e : Qa ℝ (Fin n) → ℝ × Qa ℝ (Fin n) := fun x => (0, x)
    have hKe : Qd (e '' K) := hK.image (continuous_const.prodMk continuous_id)
    have hsubset : e '' K ⊆ Iic 0 ×ˢ closedBall 0 ρ := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨by simp [e], ball_subset_closedBall (hU (hVU (hKV hx)))⟩
    have hh := (ContinuousMultilinearMap.uniformContinuous_eval_const
      (0 : Fin 0 → ℝ × Qa ℝ (Fin n))).comp_tendstoUniformlyOn
        (nQ 0 (e '' K) hKe hsubset)
    have hp := (hh.comp e).mono (subset_preimage_image e K)
    simp only [Function.comp_def, iteratedFDerivWithin_zero_apply, e] at hp
    exact hp.congr_right (fun x hx => (heq x (hKV hx)).symm)
end PoincareMT.bY
end
end
section
noncomputable section
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
open Set Filter
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT.bY
theorem wul
    {n : ℕ} {M : Type u} [TopologicalSpace M] [T3Space M]
    [SecondCountableTopology M] [ConnectedSpace M] [NoncompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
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
    (hn : 1 ≤ n) (t₀ : ℝ) (ht₀ : t₀ ≤ 0) (p : M)
    (hzero : ∀ C : ℝ, 0 < C → ∃ L : ℝ, ∀ x : M,
      L ≤ ((F.metric t₀).edist p x).toReal →
      (F.connection t₀).aF x * ((F.metric t₀).edist p x).toReal ^ 2 ≤ C)
    (Q : ℕ → ℝ) (hQ : ∀ i, 0 < Q i) (hQzero : Tendsto Q atTop (𝓝 0))
    (q : ℕ → ℕ → M)
    (hcenter : ∀ j k, 3 / 4 ≤
      (((F.aCg (Q k) (hQ k) t₀ ht₀).metric 0).edist p (q j k)).toReal) :
    ∃ S : ℝ, 0 < S ∧ S < 1 / 8 ∧
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ L₀ : ℕ → ℕ → EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      ∃ Φ : ℕ → ℕ → PartialDiffeomorph (𝓡 n) (𝓡 n) (EuclideanSpace ℝ (Fin n)) M ∞,
      let G := fun k => F.aCg (Q (σ k)) (hQ (σ k)) t₀ ht₀
      (∀ k j s, s ≤ 0 → ∀ x ∈ ((G k).metric 0).ball (q j (σ k)) (2 * S),
        ((G k).connection s).iQ x ≤ 5) ∧
      (∀ k j, (Φ k j).source = Metric.ball 0 S ∧
        (Φ k j).target = ((G k).metric 0).ball (q j (σ k)) S ∧
        Φ k j 0 = q j (σ k) ∧
        (∀ v w, ((G k).metric 0).c7
          (extChartAt (𝓡 n) (q j (σ k))).symm
          (extChartAt (𝓡 n) (q j (σ k)) (q j (σ k)))
            (L₀ k j v) (L₀ k j w) = inner ℝ v w) ∧
        HasFDerivAt (fun w => extChartAt (𝓡 n) (q j (σ k)) (Φ k j w))
          (L₀ k j).toContinuousLinearMap 0 ∧
        (∀ w ∈ Metric.ball 0 S, ((G k).metric 0).og
          (fun t => Φ k j (t • w)) {t : ℝ | t • w ∈ Metric.ball 0 S}) ∧
        ∀ w ∈ Metric.ball 0 S,
          ((G k).metric 0).edist (q j (σ k)) (Φ k j w) = ENNReal.ofReal ‖w‖) ∧
      ∃ (g : ℕ → RiemannianMetric n (EuclideanSpace ℝ (Fin n)))
        (D : ∀ j, aO (g j)) (r : ℝ),
        0 < r ∧ 2 * r < S / 4 ∧
        (∀ k j, ∀ x ∈ Metric.closedBall 0 (2 * r), ∀ v,
          (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ ((G k).metric 0).c7 (Φ k j) x v v ∧
          ((G k).metric 0).c7 (Φ k j) x v v ≤ (9 / 4 : ℝ) * ‖v‖ ^ 2) ∧
        (∀ j v w, (g j).inner 0 v w = inner ℝ v w) ∧
        (∀ j (x v : EuclideanSpace ℝ (Fin n)), ‖v‖ / 2 ≤ (g j).cV x v ∧
          (g j).cV x v ≤ 3 * ‖v‖ / 2) ∧
        (∀ j x v, (g j).inner x x v = inner ℝ x v) ∧
        (∀ j x, 2 * r ≤ ‖x‖ → (g j).jd x = innerSL ℝ) ∧
        (∀ j m C, IsCompact C → C ⊆ Metric.closedBall 0 r → TendstoUniformlyOn
          (fun k => iteratedFDeriv ℝ m (((G k).metric 0).c7 (Φ k j)))
          (iteratedFDeriv ℝ m (g j).jd) atTop C) ∧
        ∀ j x, x ∈ Metric.closedBall 0 r → (D j).iQ x = 0 := by
  obtain ⟨S, hS, hSr, σ, hσ, L₀, Φ, kq, abp, B, hB, qO, hnorm,
    r, hr, hrS, fEJ, wum⟩ :=
      F.wun hC hcomplete yZ hK hbound
        hκ ark hn t₀ ht₀ p hzero Q hQ hQzero q hcenter
  let G := fun k => F.aCg (Q (σ k)) (hQ (σ k)) t₀ ht₀
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r) ⊆
      Metric.ball 0 (S / 4) := Metric.ball_subset_ball hrS.le
  have csd : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (S / 4) ⊆
      Metric.ball 0 S := Metric.ball_subset_ball (by linarith)
  have hclosed : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r ⊆
      Metric.ball 0 (S / 4) := Metric.closedBall_subset_ball (by linarith)
  have hconv (j : ℕ) (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Metric.ball 0 (S / 4)) :
      Tendsto (fun k => ((G k).metric 0).c7 (Φ k j) x) atTop (𝓝 (B j x)) := by
    have nQ := qO j 0 {x} isCompact_singleton (singleton_subset_iff.mpr hx)
    have hvalue := (ContinuousMultilinearMap.uniformContinuous_eval_const
      (0 : Fin 0 → EuclideanSpace ℝ (Fin n))).comp_tendstoUniformlyOn nQ
    simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using hvalue.tendsto_at (mem_singleton x)
  have heval (j : ℕ) (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Metric.ball 0 (S / 4))
      (v w : EuclideanSpace ℝ (Fin n)) :
      Tendsto (fun k => ((G k).metric 0).c7 (Φ k j) x v w) atTop
        (𝓝 (B j x v w)) :=
    ((ContinuousLinearMap.apply ℝ ℝ w).continuous.tendsto (B j x v)).comp
      (((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) v).continuous.tendsto
        (B j x)).comp (hconv j x hx))
  have hsymm (j : ℕ) (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Metric.ball 0 (S / 4))
      (v w : EuclideanSpace ℝ (Fin n)) : B j x v w = B j x w v :=
    tendsto_nhds_unique (heval j x hx v w)
      ((heval j x hx w v).congr (fun k => ((G k).metric 0).symm (Φ k j x) _ _))
  have wuo (k j : ℕ) (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Metric.ball 0 S)
      (v : EuclideanSpace ℝ (Fin n)) :
      ((G k).metric 0).c7 (Φ k j) x x v = inner ℝ x v := by
    obtain ⟨hsource, _, dcE, horth, hderiv, ow, _⟩ := abp k j
    have he : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (Φ k j) (Metric.ball 0 S) := by
      simpa only [hsource] using (Φ k j).contMDiffOn
    have aiA := ((G k).metric 0).bZM (q j (σ k))
      (he.contMDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hS)))
      dcE hderiv horth
    exact ((G k).metric 0).djP ((G k).connection 0) he aiA ow x hx v
  have afr (j : ℕ) (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Metric.ball 0 (S / 4))
      (v : EuclideanSpace ℝ (Fin n)) : B j x x v = inner ℝ x v :=
    tendsto_nhds_unique (heval j x hx x v)
      (tendsto_const_nhds.congr (fun k => (wuo k j x (csd hx) v).symm))
  have bLA (j : ℕ) : ∃ g : RiemannianMetric n (EuclideanSpace ℝ (Fin n)),
      (∀ x ∈ Metric.closedBall 0 r, g.jd =ᶠ[𝓝 x] B j) ∧
      (∀ x v : EuclideanSpace ℝ (Fin n),
        ‖v‖ / 2 ≤ g.cV x v ∧ g.cV x v ≤ 3 * ‖v‖ / 2) ∧
      (∀ x v, g.inner x x v = inner ℝ x v) ∧
      ∀ x, 2 * r ≤ ‖x‖ → g.jd x = innerSL ℝ := by
    apply RiemannianMetric.oaA hr (by linarith) (B j)
      ((hB j).mono hsub) (fun x hx => hsymm j x (hsub hx))
    · intro x hx v
      have hb := wum j x (Metric.ball_subset_closedBall hx) v
      constructor <;> linarith [hb.1, hb.2]
    · intro x hx
      exact afr j x (hsub hx)
  choose g hagree d7U wup gDW using bLA
  let D := fun j => (g j).a6k
  have pkx (j m : ℕ) (C : Set (EuclideanSpace ℝ (Fin n))) (a1D : IsCompact C)
      (bqH : C ⊆ Metric.closedBall 0 r) : TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m (((G k).metric 0).c7 (Φ k j)))
      (iteratedFDeriv ℝ m (g j).jd) atTop C := by
    apply (qO j m C a1D (bqH.trans hclosed)).congr_right
    intro x hx
    exact ((hagree j x (bqH hx)).iteratedFDeriv ℝ m).self_of_nhds.symm
  refine ⟨S, hS, hSr, σ, hσ, L₀, Φ, kq, abp, g, D, r, hr, hrS,
    fEJ, ?_, d7U, wup, gDW, pkx, ?_⟩
  · intro j v w
    have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ Metric.closedBall 0 r := Metric.mem_closedBall_self hr.le
    exact (congrArg (fun A => A v w) (hagree j 0 h0).self_of_nhds).trans (hnorm j v w)
  · intro j x hx
    have hxS := csd (hclosed hx)
    have abE := (D j).pky
      (fun k => (G k).metric 0) (fun k => (G k).connection 0) (fun k => Φ k j) x
      (fun k => by rw [(abp k j).1]; exact hxS)
      (fun m _ => (pkx j m {x} isCompact_singleton (singleton_subset_iff.mpr hx)).tendsto_at
        (mem_singleton x))
    have d7l : Tendsto (fun k => ((G k).connection 0).iQ (Φ k j x))
        atTop (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      have cQ := (F.lHy
        hC hcomplete yZ hK hbound t₀ ht₀ p hzero Q hQ hQzero
        (by norm_num : (0 : ℝ) < 1 / 2) hε).filter_mono hσ.tendsto_atTop
      filter_upwards [cQ] with k hk
      have hball : Φ k j x ∈ ((G k).metric 0).ball (q j (σ k)) (2 * S) := by
        have hm := (Φ k j).map_source (by rw [(abp k j).1]; exact hxS)
        rw [(abp k j).2.1] at hm
        exact (fun y (hy : ((G k).metric 0).edist (q j (σ k)) y < ENNReal.ofReal S) =>
          hy.trans_le (ENNReal.ofReal_le_ofReal (by linarith : S ≤ 2 * S))) _ hm
      have aby : 1 / 2 + 2 * S ≤ (((G k).metric 0).edist p (q j (σ k))).toReal := by
        have hh := hcenter j (σ k)
        change 3 / 4 ≤ (((G k).metric 0).edist p (q j (σ k))).toReal at hh
        linarith
      have o9 := ((G k).metric 0).fkD p (q j (σ k))
        aby (Φ k j x) hball
      have hb := hk 0 le_rfl (Φ k j x) o9.le
      simpa only [Real.dist_eq, sub_zero,
        abs_of_nonneg (show 0 ≤ ((G k).connection 0).iQ (Φ k j x) from
          Real.sqrt_nonneg _)] using hb
    exact tendsto_nhds_unique abE d7l
end PoincareMT.bY
end
end
section
noncomputable section
set_option maxSynthPendingDepth 8
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 600000
open Set Filter
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT.bY
theorem wuD
    {n : ℕ} {M : Type u} [TopologicalSpace M] [T3Space M]
    [SecondCountableTopology M] [ConnectedSpace M] [NoncompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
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
    (hn : 1 ≤ n) (t₀ : ℝ) (ht₀ : t₀ ≤ 0) (p : M)
    (hzero : ∀ C : ℝ, 0 < C → ∃ L : ℝ, ∀ x : M,
      L ≤ ((F.metric t₀).edist p x).toReal →
      (F.connection t₀).aF x * ((F.metric t₀).edist p x).toReal ^ 2 ≤ C)
    (Q : ℕ → ℝ) (hQ : ∀ i, 0 < Q i) (hQzero : Tendsto Q atTop (𝓝 0))
    (q : ℕ → M)
    (hcenter : Tendsto (fun i => Real.sqrt (Q i) * ((F.metric t₀).edist p (q i)).toReal)
      atTop (𝓝 1)) :
    ∃ S : ℝ, 0 < S ∧ S < 1 / 8 ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ L₀ : ℕ → EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      ∃ Φ : ℕ → PartialDiffeomorph (𝓡 n) (𝓡 n) (EuclideanSpace ℝ (Fin n)) M ∞,
      let G := fun k => F.aCg (Q (σ k)) (hQ (σ k)) t₀ ht₀
      (∀ k, 3 / 4 ≤ (((G k).metric 0).edist p (q (σ k))).toReal) ∧
      (∀ k s, s ≤ 0 → ∀ x ∈ ((G k).metric 0).ball (q (σ k)) (2 * S),
        ((G k).connection s).iQ x ≤ 5) ∧
      (∀ k, (Φ k).source = Metric.ball 0 S ∧
        (Φ k).target = ((G k).metric 0).ball (q (σ k)) S ∧ Φ k 0 = q (σ k) ∧
        (∀ v w, ((G k).metric 0).c7
          (extChartAt (𝓡 n) (q (σ k))).symm (extChartAt (𝓡 n) (q (σ k)) (q (σ k)))
            (L₀ k v) (L₀ k w) = inner ℝ v w) ∧
        HasFDerivAt (fun w => extChartAt (𝓡 n) (q (σ k)) (Φ k w))
          (L₀ k).toContinuousLinearMap 0 ∧
        (∀ w ∈ Metric.ball 0 S, ((G k).metric 0).og
          (fun t => Φ k (t • w)) {t : ℝ | t • w ∈ Metric.ball 0 S}) ∧
        ∀ w ∈ Metric.ball 0 S,
          ((G k).metric 0).edist (q (σ k)) (Φ k w) = ENNReal.ofReal ‖w‖) ∧
      ∃ (g : RiemannianMetric n (EuclideanSpace ℝ (Fin n)))
        (D : aO g) (V : Set (EuclideanSpace ℝ (Fin n))),
        IsOpen V ∧ 0 ∈ V ∧ V ⊆ Metric.ball 0 (S / 4) ∧
        (∀ v w, g.inner 0 v w = inner ℝ v w) ∧
        (∀ m E, IsCompact E → E ⊆ V → TendstoUniformlyOn
          (fun k => iteratedFDeriv ℝ m (((G k).metric 0).c7 (Φ k)))
          (iteratedFDeriv ℝ m g.jd) atTop E) ∧
        ∀ x ∈ V, D.iQ x = 0 := by
  obtain ⟨S, hS, hSr, ae3⟩ := F.wuA
    hC hcomplete yZ hK hbound hκ ark hn t₀ ht₀ p hzero Q hQ hQzero q hcenter
  obtain ⟨N, hN⟩ := eventually_atTop.mp ae3
  let H := fun k => F.aCg (Q (k + N)) (hQ (k + N)) t₀ ht₀
  have adX (k : ℕ) := hN (k + N) (by omega)
  choose L₀ Φ hsource htarget dcE horth hderiv ow hdist using
    (fun k => (adX k).2.2)
  have cBz : ∀ k t, t ≤ 0 → mC ((H k).metric t) := by
    intro k t ht
    apply F.dDO
    exact hcomplete _ ((add_le_of_nonpos_right
      (div_nonpos_of_nonpos_of_nonneg ht (hQ (k + N)).le)).trans ht₀)
  have cuG : ∀ k t, t ≤ 0 → ∀ x,
      ((H k).connection t).aaO x := by
    intro k t ht x
    apply F.cJk
    exact yZ _ ((add_le_of_nonpos_right
      (div_nonpos_of_nonpos_of_nonneg ht (hQ (k + N)).le)).trans ht₀) x
  have ioY : ∀ k t, t ≤ 0 → ∀ x ∈ ((H k).metric 0).ball (q (k + N)) (2 * S),
      ((H k).connection t).iQ x ≤ 5 := fun k => (adX k).2.1
  obtain ⟨τ, hτ, g, D, V, hVo, aNU, hVS, hnorm, qO⟩ :=
    pi0 hC (by norm_num : (0 : ℝ) < 5) hS
      (by positivity : 0 < S / 4) (by linarith : S / 4 < S / 2)
      H cBz cuG (fun k => q (k + N)) ioY
      L₀ Φ hsource dcE horth hderiv ow hdist
  let σ : ℕ → ℕ := fun k => τ k + N
  have hσ : StrictMono σ := fun i j hij => Nat.add_lt_add_right (hτ hij) N
  refine ⟨S, hS, hSr, σ, hσ, fun k => L₀ (τ k), fun k => Φ (τ k),
    (fun k => (adX (τ k)).1), (fun k => ioY (τ k)),
    (fun k => ⟨hsource (τ k), htarget (τ k), dcE (τ k), horth (τ k),
      hderiv (τ k), ow (τ k), hdist (τ k)⟩),
    g, D, V, hVo, aNU, hVS, hnorm, qO, ?_⟩
  intro x hx
  have hxS : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) S :=
    (Metric.ball_subset_ball (by linarith : S / 4 ≤ S)) (hVS hx)
  have abE := D.pky
    (fun k => (H (τ k)).metric 0) (fun k => (H (τ k)).connection 0)
    (fun k => Φ (τ k)) x (fun k => by rw [hsource]; exact hxS)
    (fun r _ => (qO r {x} isCompact_singleton (singleton_subset_iff.mpr hx)).tendsto_at
      (mem_singleton x))
  have d7l : Tendsto (fun k => ((H (τ k)).connection 0).iQ (Φ (τ k) x))
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have cQ := (F.lHy
      hC hcomplete yZ hK hbound t₀ ht₀ p hzero Q hQ hQzero
      (by norm_num : (0 : ℝ) < 1 / 2) hε).filter_mono hσ.tendsto_atTop
    filter_upwards [cQ] with k hk
    have hball : Φ (τ k) x ∈ ((H (τ k)).metric 0).ball (q (σ k)) (2 * S) := by
      have hm := (Φ (τ k)).map_source (by rw [hsource]; exact hxS)
      rw [htarget] at hm
      exact (fun z (hz : ((H (τ k)).metric 0).edist (q (σ k)) z < ENNReal.ofReal S) =>
        hz.trans_le (ENNReal.ofReal_le_ofReal (by linarith : S ≤ 2 * S))) _ hm
    have aby : 1 / 2 + 2 * S ≤ (((H (τ k)).metric 0).edist p (q (σ k))).toReal := by
      have hh := (adX (τ k)).1
      change 3 / 4 ≤ (((H (τ k)).metric 0).edist p (q (σ k))).toReal at hh
      linarith
    have o9 := ((H (τ k)).metric 0).fkD p (q (σ k))
      aby (Φ (τ k) x) hball
    have hb := hk 0 le_rfl (Φ (τ k) x) o9.le
    simpa only [Real.dist_eq, sub_zero,
      abs_of_nonneg (show 0 ≤ ((H (τ k)).connection 0).iQ (Φ (τ k) x) from
        Real.sqrt_nonneg _)] using hb
  exact tendsto_nhds_unique abE d7l
end PoincareMT.bY
end
end
section
noncomputable section
set_option maxHeartbeats 800000
set_option maxSynthPendingDepth 8
open Set Filter Manifold Poincare.Gluing
open scoped Manifold ContDiff Topology
namespace PoincareMT.aO
private theorem pla
    {n : ℕ} {M : Type*} [Qb M]
    [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g)
    (φ : Qa ℝ (Fin n) → M) (x : Qa ℝ (Fin n))
    (hφ : Qu (𝓡 n) (𝓡 n) ∞ φ x) :
    ∃ gd : Σ h : RiemannianMetric n (Qa ℝ (Fin n)), aO h,
      (gd.1.jd =ᶠ[𝓝 0]
        fun y => g.c7 φ (y + x)) ∧
      gd.2.iQ 0 = D.iQ (φ x) := by
  obtain ⟨Φ, hx, hEq⟩ := hφ
  have hd (y) (hy : y ∈ Φ.source) :
      Qu (𝓡 n) (𝓡 n) ∞ φ y := ⟨Φ, hy, hEq⟩
  let U := (fun y => y + x) ⁻¹' Φ.source
  have hU : IsOpen U := Φ.open_source.preimage (continuous_id.add continuous_const)
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ U := by simpa [U] using hx
  have hshift : Qv (𝓡 n) (𝓡 n) ∞ (fun y : Qa ℝ (Fin n) => y + x) :=
    (contDiff_id.add contDiff_const).contMDiff
  have hderiv (y : Qa ℝ (Fin n)) (hy : y ∈ U) :
      mfderiv (𝓡 n) (𝓡 n) (fun z => φ (z + x)) y =
        mfderiv (𝓡 n) (𝓡 n) φ (y + x) := by
    have hh := mfderiv_comp y ((hd (y + x) hy).mdifferentiableAt (by simp))
      (hshift.mdifferentiable (by simp) y)
    change mfderiv (𝓡 n) (𝓡 n) (φ ∘ (fun z => z + x)) y = _
    rw [hh]
    ext v
    simp +instances [mfderiv_eq_fderiv, fderiv_add_const]
    rfl
  obtain ⟨h, Dh, V, hV, h0V, hVU, heq⟩ :=
    RiemannianMetric.aIZ hU h0
      (fun y => g.c7 φ (y + x))
      (fun y hy => ((g.aii (hd _ hy).contMDiffAt).comp y
        (contDiff_id.add contDiff_const).contDiffAt).contDiffWithinAt)
      (fun y _ v w => g.symm _ _ _)
      (by
        intro y hy v hv
        apply g.pos (φ (y + x))
        intro hz
        apply hv
        apply ((hd _ hy).mfderivToContinuousLinearEquiv (by simp)).injective
        change mfderiv (𝓡 n) (𝓡 n) φ (y + x) v =
          mfderiv (𝓡 n) (𝓡 n) φ (y + x) 0
        rw [map_zero]
        convert! hz using 1)
  refine ⟨⟨h, Dh⟩, Filter.Eventually.mono (hV.mem_nhds h0V) heq, ?_⟩
  have hh := Dh.bj7 D
    (f := fun y => φ (y + x)) hV
    (fun y hy => (((hd _ (hVU hy)).contMDiffAt).comp y hshift.contMDiffAt).contMDiffWithinAt)
    (fun y hy v w => by
      change h.jd y v w = _
      rw [heq y hy]
      simp +instances only [hderiv y (hVU hy)]
      rfl) h0V
  simpa only [zero_add] using hh
theorem wwE
    {α : Type*} {l : Filter α} [l.NeBot] {n : ℕ}
    {M : α → Type*} [∀ k, Qb (M k)]
    [∀ k, Qf (Qa ℝ (Fin n)) (M k)]
    [∀ k, Qh (𝓡 n) ∞ (M k)]
    {g : ∀ k, RiemannianMetric n (M k)} (D : ∀ k, aO (g k))
    (φ : ∀ k, Qa ℝ (Fin n) → M k)
    {h : RiemannianMetric n (Qa ℝ (Fin n))} (Dh : aO h)
    (x : α → Qa ℝ (Fin n)) (y : Qa ℝ (Fin n))
    (hφ : ∀ᶠ k in l, Qu (𝓡 n) (𝓡 n) ∞ (φ k) (x k))
    (qO : ∀ r : ℕ, r ≤ 2 →
      Tendsto (fun k => iteratedFDeriv ℝ r ((g k).c7 (φ k)) (x k))
        l (𝓝 (iteratedFDeriv ℝ r h.jd y))) :
    Tendsto (fun k => (D k).iQ (φ k (x k))) l
      (𝓝 (Dh.iQ y)) := by
  have hreal := hφ.mono fun k hk => pla (D k) (φ k) (x k) hk
  obtain ⟨gd, hgd⟩ := hreal.choice
  obtain ⟨hd, hhd, hnorm⟩ := pla Dh id y
    ((Diffeomorph.refl (𝓡 n) (Qa ℝ (Fin n)) ∞).isLocalDiffeomorph y)
  have hid : h.c7 id = h.jd := by
    ext z v w
    simp +instances [RiemannianMetric.c7, mfderiv_id,
      RiemannianMetric.jd]
    rfl
  rw [hid] at hhd
  have hj (r : ℕ) (hr : r ≤ 2) :
      Tendsto (fun k => iteratedFDeriv ℝ r (gd k).1.jd 0) l
        (𝓝 (iteratedFDeriv ℝ r hd.1.jd 0)) := by
    have heq := (hhd.iteratedFDeriv ℝ r).self_of_nhds
    simp only [iteratedFDeriv_comp_add_right, zero_add] at heq
    rw [heq]
    apply (qO r hr).congr'
    filter_upwards [hgd] with k hk
    simpa only [iteratedFDeriv_comp_add_right, zero_add] using
      (hk.1.iteratedFDeriv ℝ r).self_of_nhds.symm
  let E := Qa ℝ (Fin n)
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hs (r : ℕ) (hr : r ≤ 2) (a c : Fin n) :
      Tendsto (fun k => iteratedFDeriv ℝ r (fun z => (gd k).1.inner z (b a) (b c)) 0)
        l (𝓝 (iteratedFDeriv ℝ r (fun z => hd.1.inner z (b a) (b c)) 0)) := by
    let L : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ (b c)).comp
        (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (b a))
    have heval (g' : RiemannianMetric n E) :
        iteratedFDeriv ℝ r (fun z => g'.inner z (b a) (b c)) 0 =
          L.compContinuousMultilinearMap (iteratedFDeriv ℝ r g'.jd 0) := by
      ext v
      exact g'.eJF 0 (b a) (b c) r v
    have ht := ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ
      (fun _ : Fin r => E) (E →L[ℝ] E →L[ℝ] ℝ) ℝ L).continuous.tendsto _).comp (hj r hr)
    change Tendsto (fun k => L.compContinuousMultilinearMap
      (iteratedFDeriv ℝ r (gd k).1.jd 0)) l
      (𝓝 (L.compContinuousMultilinearMap (iteratedFDeriv ℝ r hd.1.jd 0))) at ht
    rw [← heval hd.1] at ht
    exact ht.congr (fun k => (heval (gd k).1).symm)
  have ht := e9j (fun k => (gd k).2) hd.2 0 b hs
  rw [hnorm] at ht
  exact ht.congr' (hgd.mono fun _ hk => hk.2)
theorem wwF
    {n : ℕ} {M : ℕ → Type*} [∀ k, Qb (M k)]
    [∀ k, Qf (Qa ℝ (Fin n)) (M k)]
    [∀ k, Qh (𝓡 n) ∞ (M k)]
    {g : ∀ k, RiemannianMetric n (M k)} (D : ∀ k, aO (g k))
    (φ : ∀ k, Qa ℝ (Fin n) → M k)
    {h : RiemannianMetric n (Qa ℝ (Fin n))} (Dh : aO h)
    {Ω : Set (Qa ℝ (Fin n))} (hΩ : IsOpen Ω)
    (hφ : ∀ᶠ k in atTop, IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ (φ k) Ω)
    (qO : ∀ r : ℕ, r ≤ 2 → ∀ C, Qd C → C ⊆ Ω → Qi
      (fun k => iteratedFDeriv ℝ r ((g k).c7 (φ k)))
      (iteratedFDeriv ℝ r h.jd) atTop C)
    {x : Qa ℝ (Fin n)} (hx : x ∈ Ω)
    (hflat : Dh.iQ x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ Ω ∧
      ∀ᶠ k in atTop, ∀ y ∈ W, (D k).iQ (φ k y) < ε := by
  obtain ⟨C, hC, hxC, hCΩ⟩ := exists_compact_between isCompact_singleton hΩ
    (singleton_subset_iff.mpr hx)
  have hCn : C ∈ 𝓝 x := mem_of_superset
    (isOpen_interior.mem_nhds (hxC (mem_singleton x))) interior_subset
  have hj (r : ℕ) (hr : r ≤ 2) :
      Tendsto (fun z : ℕ × Qa ℝ (Fin n) =>
        iteratedFDeriv ℝ r ((g z.1).c7 (φ z.1)) z.2)
        (atTop ×ˢ 𝓝 x) (𝓝 (iteratedFDeriv ℝ r h.jd x)) := by
    have hunif : Qi
        (fun z : ℕ × Qa ℝ (Fin n) =>
          iteratedFDeriv ℝ r ((g z.1).c7 (φ z.1)))
        (iteratedFDeriv ℝ r h.jd) (atTop ×ˢ 𝓝 x) C :=
      fun u hu => tendsto_fst.eventually (qO r hr C hC hCΩ u hu)
    apply hunif.tendsto_comp
      ((ContDiff.continuous_iteratedFDeriv (by exact_mod_cast le_top : (r : WithTop ℕ∞) ≤ ∞)
        (contDiff_iff_contDiffAt.mpr h.afL)).continuousWithinAt)
    rw [nhdsWithin_eq_nhds.mpr hCn]
    exact tendsto_snd
  have hd : ∀ᶠ z : ℕ × Qa ℝ (Fin n) in atTop ×ˢ 𝓝 x,
      Qu (𝓡 n) (𝓡 n) ∞ (φ z.1) z.2 := by
    filter_upwards [hφ.prod_mk (hΩ.mem_nhds hx)] with z hz
    exact hz.1 ⟨z.2, hz.2⟩
  have ht := wwE
    (fun z : ℕ × Qa ℝ (Fin n) => D z.1)
    (fun z => φ z.1) Dh Prod.snd x hd hj
  rw [hflat] at ht
  obtain ⟨P, hP, W, hW, hbound⟩ := eventually_prod_iff.mp (ht.eventually (gt_mem_nhds hε))
  obtain ⟨W', hW'W, wwG, hxW'⟩ := mem_nhds_iff.mp (inter_mem hW (hΩ.mem_nhds hx))
  refine ⟨W', wwG, hxW', fun y hy => (hW'W hy).2, ?_⟩
  exact hP.mono fun k hk y hy => hbound hk (hW'W hy).1
end PoincareMT.aO
namespace PoincareMT.adN
private theorem wwH
    {ι : Type*} {n : ℕ}
    (U : ι → Set (EuclideanSpace ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)] (O : avO (fun i => Piece U i))
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (A : Quotient O.setoid → M) (i : ι) (x : Piece U i) :
    letI := atE U hU O
    IsManifold (𝓡 n) ∞ (Quotient O.setoid) →
    IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ A (O.include i x) →
    IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞
      (aeT U hU (A ∘ O.include i)) (x : EuclideanSpace ℝ (Fin n)) := by
  let := atE U hU O
  intro hQ hA
  let := hQ
  let c := a9K U hU O i
  have hc : c ∈ IsManifold.maximalAtlas (𝓡 n) ∞ (Quotient O.setoid) :=
    IsManifold.subset_maximalAtlas ⟨i, rfl⟩
  let d : PartialDiffeomorph (𝓡 n) (𝓡 n) (Quotient O.setoid)
      (EuclideanSpace ℝ (Fin n)) ∞ :=
    { toPartialEquiv := c.toPartialEquiv
      open_source := c.open_source
      open_target := c.open_target
      contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas hc
      contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas hc }
  have hx : (x : EuclideanSpace ℝ (Fin n)) ∈ d.symm.source := by
    simp [d, c, dju]
  have hdA : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ A (d.symm x) := by
    simpa [d, c, d2p U hU O i x.property] using hA
  have hds : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ d.symm
      (x : EuclideanSpace ℝ (Fin n)) := ⟨d.symm, hx, Set.eqOn_refl _ _⟩
  apply (hds.comp (𝓡 n) M hdA).congr_of_eventuallyEq
  filter_upwards [(hU i).mem_nhds x.property] with y hy
  change aeT U hU (A ∘ O.include i) y = A (c.symm y)
  rw [show y = (⟨y, hy⟩ : Piece U i).val from rfl,
    a6H, d2p U hU O i hy]
  rfl
theorem wvC
    {ι : Type*} {n : ℕ}
    (U : ι → Set (EuclideanSpace ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)] (O : avO (fun i => Piece U i))
    {M : ℕ → Type*} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)]
    {g : ∀ k, RiemannianMetric n (M k)} (D : ∀ k, aO (g k))
    (h : ι → RiemannianMetric n (EuclideanSpace ℝ (Fin n)))
    (Dh : ∀ i, aO (h i))
    (hflat : ∀ i x, x ∈ U i → (Dh i).iQ x = 0)
    (A : ∀ k, Quotient O.setoid → M k) {V : Set (Quotient O.setoid)}
    (qO : ∀ q ∈ V, ∃ i, ∃ W : Set (Piece U i), IsOpen W ∧
      q ∈ O.include i '' W ∧ O.include i '' W ⊆ V ∧
      ∀ m C, IsCompact C → C ⊆ Subtype.val '' W → TendstoUniformlyOn
        (fun k => iteratedFDeriv ℝ m ((g k).c7
          (aeT U hU (A k ∘ O.include i))))
        (iteratedFDeriv ℝ m (h i).jd) atTop C)
    {K : Set (Quotient O.setoid)} (hK : IsCompact K) (hKV : K ⊆ V) :
    letI := atE U hU O
    IsManifold (𝓡 n) ∞ (Quotient O.setoid) →
    (∀ᶠ k in atTop, IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ (A k) V) →
    ∀ ε > 0, ∀ᶠ k in atTop, ∀ q ∈ K, (D k).iQ (A k q) < ε := by
  let := atE U hU O
  intro hQ hA ε hε
  let := hQ
  refine hK.induction_on (p := fun S => ∀ᶠ k in atTop,
    ∀ q ∈ S, (D k).iQ (A k q) < ε) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall (by simp)
  · intro S T hST hT
    exact hT.mono fun _ hk q hq => hk q (hST hq)
  · intro S T hS hT
    filter_upwards [hS, hT] with k hkS hkT q hq
    exact hq.elim (hkS q) (hkT q)
  · intro q hqK
    obtain ⟨i, W, hW, ⟨x, hxW, rfl⟩, hWV, hj⟩ := qO q (hKV hqK)
    have hΩ : IsOpen (Subtype.val '' W) :=
      (hU i).isOpenEmbedding_subtypeVal.isOpenMap _ hW
    have hlocal : ∀ᶠ k in atTop, IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞
        (aeT U hU (A k ∘ O.include i)) (Subtype.val '' W) := by
      filter_upwards [hA] with k hk z
      obtain ⟨y, hyW, hyz⟩ := z.property
      rw [← hyz]
      exact wwH U hU O (A k) i y hQ
        (hk ⟨O.include i y, hWV ⟨y, hyW, rfl⟩⟩)
    obtain ⟨B, hB, hxB, hBΩ, hb⟩ :=
      aO.wwF D
        (fun k => aeT U hU (A k ∘ O.include i)) (Dh i) hΩ
        hlocal (fun m _ C hC hCΩ => hj m C hC hCΩ) ⟨x, hxW, rfl⟩
        (hflat i x x.property) hε
    let W' : Set (Piece U i) := Subtype.val ⁻¹' B
    have hW' : IsOpen W' := hB.preimage continuous_subtype_val
    refine ⟨O.include i '' W', mem_nhdsWithin_of_mem_nhds
      (((O.buM i).isOpenMap _ hW').mem_nhds ⟨x, hxB, rfl⟩), ?_⟩
    filter_upwards [hb] with k hk z hz
    obtain ⟨y, hy, rfl⟩ := hz
    simpa only [a6H, Function.comp_apply] using hk y hy
end PoincareMT.adN
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.al3
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
def wx1 {n : ℕ} {C : ℕ → d5.{0} n}
    {g : ∀ k, ℝ → (C k).metric} {p : ∀ k, (C k).carrier} {T : ℝ}
    (G : al3 C g p T)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    al3 (fun k => C (G.subsequence (σ k)))
      (fun k => g (G.subsequence (σ k))) (fun k => p (G.subsequence (σ k))) T := by
  have hmono : Ja G.exhaustion :=
    monotone_nat_of_le_succ G.aM9
  refine {
    f9 := G.f9
    m4 := G.m4
    base := G.base
    subsequence := id
    ahP := strictMono_id
    exhaustion := G.exhaustion
    ae9 := G.ae9
    bhm := G.bhm
    aWt := G.aWt
    aM9 := G.aM9
    aR6 := G.aR6
    embedding := fun k => G.embedding (σ k)
    bCJ := fun k => (G.bCJ (σ k)).comp
      (Topology.IsOpenEmbedding.inclusion (hmono (hσ.id_le k))
        ((G.ae9 k).preimage continuous_subtype_val))
    aRj := fun k x =>
      G.aRj (σ k) ⟨x, hmono (hσ.id_le k) x.property⟩
    a1H := G.a1H
    ay7 := fun k => G.ay7 (σ k)
    b12 := ?_
    aWC := ?_ }
  · intro j K I hK hKE hI hIT ε hε
    obtain ⟨N, hjN, hN⟩ := G.b12 j K I hK hKE hI hIT ε hε
    exact ⟨N, hjN, fun k hk => hN (σ k) (hk.trans (hσ.id_le k))⟩
  · intro q j r K hK hKE ε hε
    obtain ⟨N, hjN, hN⟩ := G.aWC q j r K hK hKE ε hε
    exact ⟨N, hjN, fun k hk => hN (σ k) (hk.trans (hσ.id_le k))⟩
theorem wx2
    {n : ℕ} {C : ℕ → d5.{0} n} {J : ℕ → Set ℝ}
    (F : ∀ k, bY n (C k).carrier (J k)) {p : ∀ k, (C k).carrier} {T : ℝ}
    (G : al3 C (fun k => (F k).metric) p T)
    (hT : 0 < T)
    (htime : ∀ a b : ℝ, b < T → ∀ᶠ k in atTop, Icc a b ⊆ J k)
    (hcomplete : G.f9.aio (G.m4.metric 0))
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (arc : ∀ k, ℝ → (C (G.subsequence (σ k))).carrier)
    (hbase : ∀ k, arc k 0 = p (G.subsequence (σ k)))
    (hdist : ∀ s t : ℝ, Tendsto (fun k =>
      (((F (G.subsequence (σ k))).metric 0).edist (arc k s) (arc k t)).toReal)
        atTop (𝓝 |s - t|)) :
    letI := G.f9.aTE (G.m4.metric 0)
    ∃ gamma : ℝ → G.f9.carrier, Isometry gamma ∧ gamma 0 = G.base := by
  exact (G.wx1 σ hσ).lJd
    (fun k => F (G.subsequence (σ k))) hT
    (fun a b hb => (G.ahP.comp hσ).tendsto_atTop.eventually
      (htime a b hb)) hcomplete arc hbase hdist
theorem lI7
    {n : ℕ} {C : ℕ → d5.{0} n} {J : ℕ → Set ℝ}
    (F : ∀ k, bY n (C k).carrier (J k)) {p : ∀ k, (C k).carrier} {T : ℝ}
    (G : al3 C (fun k => (F k).metric) p T)
    (hT : 0 < T)
    (htime : ∀ a b : ℝ, b < T → ∀ᶠ k in atTop, Icc a b ⊆ J k)
    (hcomplete : G.f9.aio (G.m4.metric 0))
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (minus plus : ∀ k, ℝ → (C (G.subsequence (σ k))).carrier)
    (cqO : ∀ k, minus k 0 = p (G.subsequence (σ k)))
    (cx8 : ∀ k, plus k 0 = p (G.subsequence (σ k)))
    {a b : ℕ → ℝ} (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop)
    (aec : ∀ k, ∀ s ∈ Icc (0 : ℝ) (a k), ∀ t ∈ Icc (0 : ℝ) (a k),
      (((F (G.subsequence (σ k))).metric 0).edist (minus k s) (minus k t)).toReal = |s - t|)
    (aeB : ∀ k, ∀ s ∈ Icc (0 : ℝ) (b k), ∀ t ∈ Icc (0 : ℝ) (b k),
      (((F (G.subsequence (σ k))).metric 0).edist (plus k s) (plus k t)).toReal = |s - t|)
    (hangle : Tendsto (fun k =>
      (a k ^ 2 + b k ^ 2 - (((F (G.subsequence (σ k))).metric 0).edist
        (minus k (a k)) (plus k (b k))).toReal ^ 2) / (2 * a k * b k)) atTop (𝓝 (-1)))
    (mK : ∀ k, ∀ s ∈ Icc (0 : ℝ) (a k), ∀ t ∈ Icc (0 : ℝ) (b k),
      s ^ 2 + t ^ 2 - 2 * s * t *
        ((a k ^ 2 + b k ^ 2 - (((F (G.subsequence (σ k))).metric 0).edist
          (minus k (a k)) (plus k (b k))).toReal ^ 2) / (2 * a k * b k)) ≤
        (((F (G.subsequence (σ k))).metric 0).edist (minus k s) (plus k t)).toReal ^ 2) :
    letI := G.f9.aTE (G.m4.metric 0)
    ∃ gamma : ℝ → G.f9.carrier, Isometry gamma ∧ gamma 0 = G.base := by
  let : ∀ k, MetricSpace (C (G.subsequence (σ k))).carrier :=
    fun k => (C (G.subsequence (σ k))).aTE
      ((F (G.subsequence (σ k))).metric 0)
  obtain ⟨arc, hbase, _, _, hdist⟩ :=
    Poincare.air.Splitting.wxH
      (fun k => p (G.subsequence (σ k))) minus plus cqO cx8
      aec aeB ha hb hangle mK
  exact G.wx2 F hT htime hcomplete
    σ hσ arc hbase hdist
end PoincareMT.al3
namespace PoincareMT.bY
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
end PoincareMT.bY
end
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.bY
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
attribute [local instance] aK7 aK8 aK9
theorem piE
    {m : ℕ} (hC : ai0.{u}) (hm : 0 < m)
    (C : ℕ → d5.{u} (m + 1)) (J : ℕ → Set ℝ)
    (F : ∀ k, bY (m + 1) (C k).carrier (J k))
    (p : ∀ k, (C k).carrier) (A L : ℕ → ℝ)
    (hA : Tendsto A atTop atTop) (hL : Tendsto L atTop atTop)
    (hJ : ∀ k, Icc (-A k) 0 ⊆ interior (J k))
    (hcomplete : ∀ k, ∀ t ∈ Icc (-A k) 0, mC ((F k).metric t))
    (yZ : ∀ k, ∀ t ∈ Icc (-A k) 0, ∀ x : (C k).carrier,
      ((F k).connection t).aaO x)
    (hscalar : ∀ k, ∀ t ∈ Icc (-A k) 0,
      ∀ x ∈ ((F k).metric 0).ball (p k) (L k),
        ((F k).connection t).aF x ≤ 4)
    (aC5 : ∀ k, ((F k).connection 0).aF (p k) = 1)
    {ν : ℝ} (hν : 0 < ν)
    (z9 : ∀ᶠ k in atTop, ENNReal.ofReal ν ≤
      ((F k).metric 0).e6 (((F k).metric 0).ball (p k) 1)) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∃ G : al3 (fun k => (C k).shrink)
        (fun k t => (F k).shrink.metric (t - δ))
        (fun k => equivShrink (C k).carrier (p k)) δ,
        (∀ t ∈ Iio δ, G.f9.aio (G.m4.metric t)) ∧
        (0 < (G.m4.connection 0).iQ G.base ∧
         (∀ t ∈ Iio δ, ∀ x : G.f9.carrier,
           (G.m4.connection t).iQ x ≤
             ((m + 1 : ℕ) : ℝ) ^ 2 * 4) ∧
         (∀ t ∈ Iio δ, ∀ x : G.f9.carrier,
           (G.m4.connection t).aaO x)) := by
  obtain ⟨δ, hδ, aBe, adr⟩ := wpf
    hC hm C J F p A L hA hL hJ hcomplete yZ hscalar aC5
  obtain ⟨G, hzero⟩ := piC
    hC hm C J F p A L hA hL hJ hcomplete yZ hscalar hν z9 hδ aBe
  obtain ⟨azO, buS, dTv⟩ :=
    piD
      hC C J F p A L hA hL hJ yZ hscalar hδ G hzero
  have lHp : ∀ᶠ k in atTop,
      (1 : ℝ) / 2 ≤ (((F k).shrink.bd3 δ).connection 0).aF
        (equivShrink (C k).carrier (p k)) := by
    filter_upwards [adr] with k hk
    simpa only [wpg, dw6,
      Equiv.symm_apply_apply] using hk
  have bBU := al3.jLX
    (C := fun k => (C k).shrink)
    (fun k => (F k).shrink.bd3 δ) G hδ
    (fTp J A hA hJ δ) lHp
  refine ⟨δ, hδ, aBe, G, azO, ?_, buS, dTv⟩
  by_contra h
  have atw := mul_nonpos_of_nonneg_of_nonpos
    (sq_nonneg (((m + 1 : ℕ) : ℝ))) (le_of_not_gt h)
  linarith
end PoincareMT.bY
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
namespace awI
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
  bY.aMS bY.aTa
  bY.aK7 bY.aK8 bY.aK9
  bY.bZx bY.bZy bY.bsl
  cbE ezf
local instance yE1 {n : ℕ} (C : d5 n) : Qt C.carrier :=
  connectedSpace_iff_univ.mpr C.connected
variable {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
  [Qn M] [Qx M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qt M]
  {K : oz 3 M} {S : afq K}
theorem zgS
    (hC : kD.{u}) (L : awI S)
    {t₀ : ℝ} (ht₀ : t₀ < 0) :
    ∀ (q : ℕ → L.convergence.limit.carrier.carrier) (Q : ℕ → ℝ)
      (hQ : ∀ i, 0 < Q i) {δ : ℝ}, 0 < δ →
      let F := L.convergence.limit.flow
      let H := fun i =>
        (F.ulift : bY 3 (ULift.{u} L.convergence.limit.carrier.carrier) (Iio 0)).cCS
          (Q i) (hQ i) t₀
      ∀ G : al3
        (fun _ => (d5.btL 3
          (ULift.{u} L.convergence.limit.carrier.carrier)).shrink)
        (fun i t => (H i).shrink.metric (t - δ))
        (fun i => equivShrink (ULift.{u} L.convergence.limit.carrier.carrier)
          (ULift.up (q i))) δ,
        (∀ t ∈ Iio δ, G.f9.aio (G.m4.metric t)) →
        ∀ t ∈ Iio δ, a9p
          (G.m4.metric t) (G.m4.connection t) (K.kappa / 729) := by
  let : ConnectedSpace L.convergence.limit.carrier.carrier :=
    connectedSpace_iff_univ.mpr L.convergence.limit.carrier.connected
  intro q Q hQ δ hδ
  let F := L.convergence.limit.flow
  let V : bY 3 (ULift.{u} L.convergence.limit.carrier.carrier) (Iio 0) := F.ulift
  let H := fun i => V.cCS (Q i) (hQ i) t₀
  dsimp only
  intro G hcomplete
  let : ConnectedSpace G.f9.carrier :=
    connectedSpace_iff_univ.mpr G.f9.connected
  let aeN := fun i => (H i).shrink.bd3 δ
  have htime (a b : ℝ) (hb : b < δ) :
      ∀ᶠ i in atTop, Icc a b ⊆ (fun t : ℝ => t - δ) ⁻¹' Iio (-t₀ * Q i) := by
    exact Eventually.of_forall fun i s hs =>
      (sub_neg.mpr (hs.2.trans_lt hb)).trans (mul_pos (neg_pos.mpr ht₀) (hQ i))
  have hκH (i : ℕ) (t : ℝ) (ht : t < δ) :
      a9p ((H i).metric (t - δ)) ((H i).connection (t - δ))
        (K.kappa / 729) := by
    have hs : t₀ + (t - δ) / Q i < 0 :=
      (add_neg_of_neg_of_nonpos ht₀ (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.le)
        (hQ i).le))
    have hκ := L.convergence.limit.j3F
      hC K.aqS L.dFW L.dFX hs
    change a9p
      (ac3 (V.metric (t₀ + (t - δ) / Q i)) (Q i) (hQ i))
      (asA (V.metric (t₀ + (t - δ) / Q i))
        (V.connection (t₀ + (t - δ) / Q i)) (Q i) (hQ i)) (K.kappa / 729)
    exact
      (F.iFX (t₀ + (t - δ) / Q i) hκ :
        a9p (V.metric (t₀ + (t - δ) / Q i))
          (V.connection (t₀ + (t - δ) / Q i)) (K.kappa / 729)).ac3 (Q i) (hQ i)
  have z9 := al3.mdD
    (C := fun _ => (d5.btL 3
      (ULift.{u} L.convergence.limit.carrier.carrier)).shrink) aeN G hδ htime hcomplete
    (K.kappa / 729) (by
      intro t ht
      refine Eventually.of_forall fun i x r hr kq => ?_
      change ENNReal.ofReal ((K.kappa / 729) * r ^ 3) ≤
        ((H i).shrink.metric (t - δ)).e6 (((H i).shrink.metric (t - δ)).ball x r)
      rw [bY.eOf]
      have hv := (hκH i t ht).2
        ((equivShrink (ULift.{u} L.convergence.limit.carrier.carrier)).symm x) r hr (by
          intro y hy
          have hmem : equivShrink (ULift.{u} L.convergence.limit.carrier.carrier) y ∈
              ((H i).shrink.metric (t - δ)).ball x r := by
            simpa only [RiemannianMetric.ball, mem_ofPred_eq, bY.cj6,
              Equiv.symm_apply_apply] using hy
          have hb := kq (equivShrink (ULift.{u} L.convergence.limit.carrier.carrier) y) hmem
          change |((H i).shrink.connection (t - δ)).iQ
            (equivShrink (ULift.{u} L.convergence.limit.carrier.carrier) y)| ≤ r⁻¹ ^ 2 at hb
          rw [(H i).cQ5] at hb
          simpa only [Equiv.symm_apply_apply] using hb)
      simpa only [auP] using hv)
  intro t ht
  refine ⟨div_pos K.aqS (by norm_num), ?_⟩
  intro x r hr kq
  rw [auP]
  exact z9 t ht x r hr kq
end awI
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
universe u
namespace PoincareMT.bY
open Set
open scoped Manifold ContDiff Bundle ENNReal _root_.Topology
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
theorem iyQ
    {M : Type u} [TopologicalSpace M] [T3Space M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (P : byO.{u})
    (F : bY 3 M (Iic 0))
    (hc : ∀ t ≤ 0, mC (F.metric t))
    (hop : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ B)
    {κ : ℝ} (hκ : 0 < κ) (hnc : aBl F κ)
    (hscalar : ∃ p, 0 < (F.connection 0).aF p)
    (γ : ℝ → M)
    (hγ : ∀ s t : ℝ, (F.metric 0).edist (γ s) (γ t) = ENNReal.ofReal |s - t|) :
    ∃ C : d5.{u} 2,
      letI : ConnectedSpace C.carrier := connectedSpace_iff_univ.mpr C.connected
      ∃ A : oz 2 C.carrier,
        A.kappa = κ / 2 ∧ Nonempty (bC7 A) ∧
        ∃ e : (C.carrier × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ M,
          (∀ t ≤ 0, ∀ (z : C.carrier × ℝ)
            (v w : TangentSpace ((𝓡 2).prod 𝓘(ℝ, ℝ)) z),
            (F.metric t).inner (e z)
              (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z v)
              (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z w) =
                (A.flow.metric t).inner z.1 v.1 w.1 + v.2 * w.2) ∧
          (∀ t ≤ 0, ∀ x,
            (A.flow.connection t).iQ (e.symm x).1 =
              (F.connection t).iQ x)
 := by
  let : SecondCountableTopology M := (F.metric 0).secondCountableTopology
  let f := (F.metric 0).aiH γ
  obtain ⟨hf, hu, hz, hconn, A, an1, hconstant, e, _, d7, hnorm⟩ :=
    F.jGM
      P.curvature hc hop hB hbound hκ hnc hscalar γ hγ
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := Poincare.Geometry.Manifold.ahV.ahu hf
    (⊤ : TopologicalSpace.Opens M)
    (fun x _ => RiemannianMetric.awM hu x) 2 0
  let := Poincare.Geometry.Manifold.ahV.alx hf
    (⊤ : TopologicalSpace.Opens M)
    (fun x _ => RiemannianMetric.awM hu x) 2 0
  let : ConnectedSpace (RiemannianMetric.aty f) := hconn
  let C := d5.btL 2
    (RiemannianMetric.aty f)
  refine ⟨C, A, hconstant, P.jQc.eT6 A, e, d7, hnorm⟩
end PoincareMT.bY
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.ahf
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t3Space d5.abd
variable {M : Type*} [Qb M]
  [Qf (Qa ℝ (Fin 2)) M] [Qh (𝓡 2) ∞ M]
  [Qn M] [Qx M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qt M]
  {K : oz 2 M} {S : afq K}
theorem zk3
    (G : ahf S)
    (q : G.limit.carrier.carrier) (j : ℕ)
    {A : Set (Qa ℝ (Fin 2))} (hA : Qd A)
    (hsub : A ⊆ {y | y ∈ (extChartAt (𝓡 2) q).target ∧
      (extChartAt (𝓡 2) q).symm y ∈ G.exhaustion j})
    {p : Qa ℝ (Fin 2)} (hpA : A ∈ 𝓝 p)
    {α : Type*} {l : Filter α} [l.NeBot] (k : α → ℕ) (hk : Tendsto k l atTop)
    (y : α → Qa ℝ (Fin 2)) (hy : Tendsto y l (𝓝 p)) :
    Tendsto (fun i => ((S.rescaling (G.subsequence (k i))).flow.connection (-1)).aF
      ((G.embedding (k i)).toFun (-1, (extChartAt (𝓡 2) q).symm (y i))).2) l
      (𝓝 ((G.limit.flow.connection (-1)).aF ((extChartAt (𝓡 2) q).symm p))) := by
  classical
  have hp := hsub (mem_of_mem_nhds hpA)
  obtain ⟨g, D, V, hVo, hpV, _, heq⟩ := G.limit.carrier.bDa
    (G.limit.flow.metric (-1)) q (-1) p hp.1
  have hg : ∀ᶠ z in 𝓝 p, ∀ a b : Fin 2,
      g.jd z (EuclideanSpace.basisFun (Fin 2) ℝ a)
        (EuclideanSpace.basisFun (Fin 2) ℝ b) =
      G.limit.carrier.ahT q
        (fun _ x v w => (G.limit.flow.metric (-1)).inner x v w) a b (-1, z) :=
    Filter.Eventually.mono (hVo.mem_nhds hpV) heq
  have hev : ∀ᶠ i in l, a9r (k i) ∈ 𝓝 (-1 : ℝ) ∧
      y i ∈ (extChartAt (𝓡 2) q).target ∧
      (extChartAt (𝓡 2) q).symm (y i) ∈ G.exhaustion (k i) := by
    filter_upwards [hk.eventually (eventually_ge_atTop (max j 1)), hy.eventually hpA]
      with i hki hyi
    exact ⟨qj0 ((le_max_right _ _).trans hki),
      (hsub hyi).1, G.auQ ((le_max_left _ _).trans hki) (hsub hyi).2⟩
  have hreal : ∀ᶠ i in l,
      ∃ gd : Σ g : RiemannianMetric 2 (Qa ℝ (Fin 2)), aO g,
        ∀ᶠ z in 𝓝 (y i), ∀ a b : Fin 2,
          gd.1.jd z (EuclideanSpace.basisFun (Fin 2) ℝ a)
            (EuclideanSpace.basisFun (Fin 2) ℝ b) =
          bUk (G.embedding (k i)) q a b (-1, z) := by
    filter_upwards [hev] with i hi
    obtain ⟨gi, Di, hi'⟩ := (G.embedding (k i)).bDa
      (G.ae9 (k i)) q (-1, y i) hi.1 hi.2
    exact ⟨⟨gi, Di⟩, hi'⟩
  obtain ⟨gd, hgd⟩ := hreal.choice
  have hscalar := aO.zk1
    (fun i => (gd i).2) D y p (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (by
      intro r _ a b
      simp only [OrthonormalBasis.coe_toBasis]
      erw [G.limit.carrier.bXw
        q _ (-1) p g hg r a b]
      have hunif := G.zk2 q j r a b hA hsub
      have f0J : Qi
          (fun i => iteratedFDeriv ℝ r (fun z =>
            bUk (G.embedding (k i)) q a b (-1, z)))
          (iteratedFDeriv ℝ r (fun z => G.limit.carrier.ahT q
            (fun t x v w => (G.limit.flow.metric t).inner x v w) a b (-1, z))) l A :=
        fun u hu => hk.eventually (hunif u hu)
      have hcont : Qo ℝ ∞ (fun z => G.limit.carrier.ahT q
          (fun t x v w => (G.limit.flow.metric t).inner x v w) a b (-1, z)) p :=
        (G.iCx q a b (-1, p) (by norm_num) hp.1).comp p
          (contDiffAt_const.prodMk contDiffAt_id)
      have hr : (r : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by
        change (↑(r : ℕ∞) : ℕ∞ω) ≤ (↑(⊤ : ℕ∞) : ℕ∞ω)
        exact WithTop.coe_le_coe.mpr le_top
      have ht := f0J.tendsto_comp
        (hcont.continuousAt_iteratedFDeriv hr).continuousWithinAt
        (tendsto_nhdsWithin_iff.mpr ⟨hy, hy.eventually hpA⟩)
      apply ht.congr'
      filter_upwards [hgd] with i hi
      exact (G.limit.carrier.bXw
        q (dFS (G.embedding (k i))) (-1) (y i) (gd i).1 hi r a b).symm)
  rw [G.limit.carrier.dpg
    (G.limit.flow.metric (-1)) (G.limit.flow.connection (-1)) q (-1) p hp.1 g D hg] at hscalar
  apply hscalar.congr'
  filter_upwards [hgd, hev] with i hi hi'
  exact (G.embedding (k i)).dpg
    (G.ae9 (k i)) q (-1, y i) hi'.1 hi'.2 (gd i).1 (gd i).2 hi
theorem zk4
    (G : ahf S) (hcompact : CompactSpace G.limit.carrier.carrier)
    {α : Type*} {l : Filter α} [l.NeBot] (k : α → ℕ) (hk : Tendsto k l atTop)
    (x : α → G.limit.carrier.carrier) {p : G.limit.carrier.carrier}
    (hx : Tendsto x l (𝓝 p)) :
    Tendsto (fun i => ((S.rescaling (G.subsequence (k i))).flow.connection (-1)).aF
      ((G.embedding (k i)).toFun (-1, x i)).2) l
      (𝓝 ((G.limit.flow.connection (-1)).aF p)) := by
  obtain ⟨j, hj⟩ := (G.jLc hcompact).exists
  let c := extChartAt (𝓡 2) p
  have hp : c p ∈ c.target := c.map_source (mem_extChartAt_source p)
  obtain ⟨A, hA, hpA, hsub⟩ := exists_compact_subset (isOpen_extChartAt_target p) hp
  have hsub' : A ⊆ {y | y ∈ c.target ∧ c.symm y ∈ G.exhaustion j} := by
    intro y hy
    exact ⟨hsub hy, hj ▸ mem_univ _⟩
  have hc : Tendsto (fun i => c (x i)) l (𝓝 (c p)) :=
    (continuousAt_extChartAt p).tendsto.comp hx
  have h := G.zk3 p j hA hsub'
    (mem_interior_iff_mem_nhds.mp hpA) k hk (fun i => c (x i)) hc
  have hcp : c.symm (c p) = p := c.left_inv (mem_extChartAt_source p)
  rw [hcp] at h
  apply h.congr'
  filter_upwards [hx.eventually ((isOpen_extChartAt_source p).mem_nhds
    (mem_extChartAt_source (I := 𝓡 2) p))] with i hi
  rw [c.left_inv hi]
theorem zk5
    (G : ahf S) (hcompact : CompactSpace G.limit.carrier.carrier)
    {c : ℝ} (aeV : ∀ x, (G.limit.flow.connection (-1)).aF x = c) :
    TendstoUniformly
      (fun k x => ((S.rescaling (G.subsequence k)).flow.connection (-1)).aF
        ((G.embedding k).toFun (-1, x)).2) (fun _ => c) atTop := by
  let : CompactSpace G.limit.carrier.carrier := hcompact
  apply tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace.mp
  apply tendstoLocallyUniformly_iff_forall_tendsto.mpr
  intro x
  apply Uniform.tendsto_nhds_right.mp
  simpa only [aeV] using G.zk4 hcompact
    (l := (atTop : Filter ℕ) ×ˢ 𝓝 x) Prod.fst tendsto_fst Prod.snd tendsto_snd
theorem zko
    (G : ahf S) (hcompact : CompactSpace G.limit.carrier.carrier)
    {c : ℝ} (aeV : ∀ x, (G.limit.flow.connection (-1)).aF x = c) :
    TendstoUniformly
      (fun k x => ((S.rescaling (G.subsequence k)).flow.connection (-1)).aF x)
      (fun _ => c) atTop := by
  have h := G.zk5 hcompact aeV
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp h ε hε,
    G.p3C hcompact] with k hk hφ x
  obtain ⟨φ, hφ⟩ := hφ
  obtain ⟨y, rfl⟩ := φ.surjective x
  change dist c (((S.rescaling (G.subsequence k)).flow.connection (-1)).aF
    (φ y)) < ε
  rw [hφ y]
  exact hk y
end PoincareMT.ahf
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.je
local notation "I" => Fin 3
local notation "V" => EuclideanSpace ℝ I
local notation "Idx" => Fin 4 → I
theorem xBl
    {g0 g1 : RiemannianMetric 3 V} (D0 : aO g0) (D1 : aO g1)
    (e : V ≃L[ℝ] V) (x : V)
    (hzero : ∀ u v : V, D0.aeZ u v x = 0) :
    let b := EuclideanSpace.basisFun I ℝ
    let H : r6 3 V 2 :=
      fun y z => g1.inner y (z 0) (z 1) - g0.inner y (z 0) (z 1)
    let A0 := M04.aXd g0 x e.toContinuousLinearMap
    let A := M04.aXd g1 x e.toContinuousLinearMap
    let P := fun i j k => D0.j7 H x ![e (b i), e (b j), e (b k)]
    let Z := fun i j k l => D0.j7 (D0.j7 H) x
      ![e (b i), e (b j), e (b k), e (b l)]
    let a := ‖(M04.aSO g1 x e.toContinuousLinearMap).inverse‖
    |D1.aF x - D0.aF x| ≤
      ‖(WithLp.toLp 2 (fun p : I × I => A p.1 p.2 - A0 p.1 p.2) :
        EuclideanSpace ℝ (I × I))‖ *
        ‖(WithLp.toLp 2 (fun p : I × I => D0.e4 x (e (b p.1)) (e (b p.2))) :
          EuclideanSpace ℝ (I × I))‖ +
      ‖cnH (WithLp.toLp 2 (fun p : I × I => A p.1 p.2))‖ *
        ‖(WithLp.toLp 2 (fun v : Idx => Z (v 0) (v 1) (v 2) (v 3)) :
          EuclideanSpace ℝ Idx)‖ +
      18 * a ^ 3 * ‖aSV P‖ ^ 2 := by
  let b := EuclideanSpace.basisFun I ℝ
  let H : r6 3 V 2 :=
    fun y z => g1.inner y (z 0) (z 1) - g0.inner y (z 0) (z 1)
  let A0 := M04.aXd g0 x e.toContinuousLinearMap
  let A := M04.aXd g1 x e.toContinuousLinearMap
  let P := fun i j k => D0.j7 H x ![e (b i), e (b j), e (b k)]
  let S := fun k i j => P i j k + P j i k - P k i j
  let Z := fun i j k l => D0.j7 (D0.j7 H) x
    ![e (b i), e (b j), e (b k), e (b l)]
  let U := fun i j k => fderiv ℝ
    (fun y => M04.aXd g1 y e.toContinuousLinearMap j k) x (e (b i))
  let B := fun k i j => inner ℝ (b k) (e.symm
    (D1.aeZ (e (b i)) (e (b j)) x -
      D0.aeZ (e (b i)) (e (b j)) x))
  let Ai := (M04.aSO g1 x e.toContinuousLinearMap).inverse
  let a := ‖Ai‖
  let q0 := ∑ i, ∑ j, (A i j - A0 i j) * D0.e4 x (e (b i)) (e (b j))
  let qH := ∑ i, ∑ j, ∑ k, ∑ l, (A i j * A k l / 2) *
    (Z k i j l + Z k j i l - Z k l i j - Z i k j l - Z i j k l + Z i l k j)
  let qQ := (1 / 2 : ℝ) *
    ((∑ i, ∑ j, ∑ k, ∑ l, A i j * U k k l * S l i j) -
      (∑ i, ∑ j, ∑ k, ∑ l, A i j * U i k l * S l k j)) +
    ((∑ i, ∑ j, ∑ k, ∑ l, A i j * B k k l * B l i j) -
      (∑ i, ∑ j, ∑ k, ∑ l, A i j * B k i l * B l k j))
  have hq0 : |q0| ≤
      ‖(WithLp.toLp 2 (fun p : I × I => A p.1 p.2 - A0 p.1 p.2) :
        EuclideanSpace ℝ (I × I))‖ *
      ‖(WithLp.toLp 2 (fun p : I × I => D0.e4 x (e (b p.1)) (e (b p.2))) :
        EuclideanSpace ℝ (I × I))‖ := by
    simpa only [Fintype.sum_prod_type] using jTY
      (fun p : I × I => A p.1 p.2 - A0 p.1 p.2)
      (fun p : I × I => D0.e4 x (e (b p.1)) (e (b p.2)))
  have xBm (i j : I) : A i j = A j i := xBn g1 x e i j
  have xBo (i j k l : I) : Z i j l k = Z i j k l :=
    xBp D0 x hzero (e (b i)) (e (b j))
      (e (b l)) (e (b k))
  have hqH : |qH| ≤
      ‖cnH (WithLp.toLp 2 (fun p : I × I => A p.1 p.2))‖ *
        ‖(WithLp.toLp 2 (fun v : Idx => Z (v 0) (v 1) (v 2) (v 3)) :
          EuclideanSpace ℝ Idx)‖ := xzc A xBm Z xBo
  have hA : ‖(WithLp.toLp 2 (fun p : I × I => A p.1 p.2) :
      EuclideanSpace ℝ (I × I))‖ ≤ Real.sqrt 3 * a := pIy Ai
  have hU : ‖aSV U‖ ≤ a ^ 2 * ‖aSV P‖ :=
    xBq D0 e x hzero (norm_nonneg Ai) le_rfl
  have hS : ‖aSV S‖ ≤ 3 * ‖aSV P‖ :=
    pJI P
  have hB : ‖aSV B‖ ≤ (3 / 2 : ℝ) * a * ‖aSV P‖ :=
    xBr D0 D1 e x
  have hqQ : |qQ| ≤ 18 * a ^ 3 * ‖aSV P‖ ^ 2 :=
    xBs A U S B (norm_nonneg Ai) (norm_nonneg _)
      hA hU hS hB
  have aJE : D1.aF x - D0.aF x = q0 + qH + qQ :=
    xBt D0 D1 e x hzero
  rw [aJE]
  exact ((abs_add_le (q0 + qH) qQ).trans
    (add_le_add (abs_add_le q0 qH) le_rfl)).trans (add_le_add (add_le_add hq0 hqH) hqQ)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
open Proofs.je
theorem xFN
    {F : kW.{u}} {t : ℝ} {hT : t ∈ F.lG}
    [Nonempty (F.slice t).carrier] {i : Fin (F.event t hT).w6} {A : ℝ}
    {S : anL F.n5} {eta : ℝ}
    {J : Set ℝ} {U : Set (F.slice t).carrier}
    (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J U)
    (initial : asT F t hT i A)
    (comparison : atT F S A eta e initial.chart)
    (hh : 0 < F.parameters.h t) {g : RiemannianMetric 3 cZ}
    (N : d9 g) (hsource : N.carrier ⊆ F.n5.metric.ball 0 A)
    (s : ℝ) (hs : s ∈ J)
    (hQ : 0 < (F.connection (t + s / ((F.parameters.h t)⁻¹ ^ 2))).aF
      (aXu e initial comparison s hs N.center))
    (lB : MapsTo
      (fun u : ℝ => s + u / ((F.parameters.h t) ^ 2 *
        (F.connection (t + s / ((F.parameters.h t)⁻¹ ^ 2))).aF
          (aXu e initial comparison s hs N.center)))
      (Icc (-1 : ℝ) 0) J)
    (acg : aiP N.epsilon (Icc (-1 : ℝ) 0)
      (cJ2 e initial comparison hh N
        (fun u : ℝ => s + u / ((F.parameters.h t) ^ 2 *
          (F.connection (t + s / ((F.parameters.h t)⁻¹ ^ 2))).aF
            (aXu e initial comparison s hs N.center))) lB
        ((F.parameters.h t) ^ 2 *
          (F.connection (t + s / ((F.parameters.h t)⁻¹ ^ 2))).aF
            (aXu e initial comparison s hs N.center)) 1 0)) :
    ∃ N' : bfY F (t + s / ((F.parameters.h t)⁻¹ ^ 2)) N.epsilon,
      N'.b9.center = aXu e initial comparison s hs N.center := by
  let b := t + s / ((F.parameters.h t)⁻¹ ^ 2)
  let phi := aXu e initial comparison s hs
  let Q := (F.connection b).aF (phi N.center)
  let rho := (F.parameters.h t) ^ 2 * Q
  let sigma := fun u : ℝ => s + u / rho
  let B := cJ2 e initial comparison hh N sigma lB rho 1 0
  have hzero : (0 : ℝ) ∈ Icc (-1 : ℝ) 0 := by constructor <;> norm_num
  have hunit (T : abl) : awJ 1 0 T = T := by
    have hA (p : e8) : ayO 1 0 p = p := by
      ext <;> simp [ayO]
    have hL (a : n6) : bDr 1 a = a := by
      ext <;> simp [bDr]
    funext p a b
    simp only [awJ, hL]
    exact congrArg (fun y : e8 => T y a b) (hA p)
  have eLH : acF N.epsilon 0 (B 0) :=
    ⟨acg.1 0 hzero, acg.2.choose, acg.2.choose_spec.1,
      acg.2.choose_spec.2 0 hzero⟩
  have lZ : acF N.epsilon 0 (fun z v w =>
      Q * oP (F.metric b) (phi ∘ N.cO) z v w) := by
    apply eLH.congr_cylinder
    intro z _ v w
    have yA (s' : ℝ) (hs' : s' ∈ J) (heq : s' = s) :
        rho * oP
          (aEY (F.metric (t + s' / ((F.parameters.h t)⁻¹ ^ 2)))
            ((F.parameters.h t)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hh)))
          (aXu e initial comparison s' hs' ∘ N.cO) z v w =
        Q * oP (F.metric b) (phi ∘ N.cO) z v w := by
      subst s'
      change ((F.parameters.h t) ^ 2 * Q) *
        (((F.parameters.h t)⁻¹ ^ 2) *
          oP (F.metric b) (phi ∘ N.cO) z v w) = _
      field_simp [hh.ne']
    dsimp only [B, cJ2]
    simp only [dif_pos hzero, hunit]
    exact yA (sigma 0) (lB hzero) (by simp only [sigma, zero_div, add_zero])
  have xFO : N.carrier ⊆ phi.source := by
    rw [ddz]
    exact hsource
  obtain ⟨E, hepsilon, hcenter, aeS, o7, _hsphere, apV, _hinverse,
      _hregions⟩ := lXv
    N (F.connection b) phi xFO hQ lZ
  have jg : E.scale⁻¹ ^ 2 = Q := by
    rw [E.aye, aeS, hcenter, inv_pow,
      ← Real.rpow_mul_natCast hQ.le (-1 / 2) 2]
    norm_num [Real.rpow_neg_one]
    rfl
  have fcW : 0 < E.scale⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr E.iO)
  have jUp : MapsTo (fun u : ℝ => s + u / ((F.parameters.h t) ^ 2 *
      (E.scale⁻¹ ^ 2))) (Icc (-1 : ℝ) 0) J := by
    rw [jg]
    exact lB
  let raw := jUn e initial comparison hh N hsource
    s hs (E.scale⁻¹ ^ 2) fcW jUp
  have pK2 : E.carrier ⊆ phi '' N.carrier := o7.subset
  let d := raw.restrict (Subset.refl _) ordConnected_Ioc pK2
  have mK : aiP N.epsilon (Ioc (-1 : ℝ) 0)
      (azP d E.cO) := by
    have cQ : aiP N.epsilon (Ioc (-1 : ℝ) 0) B :=
      ⟨fun u hu => acg.1 u (Ioc_subset_Icc_self hu),
        acg.2.choose, acg.2.choose_spec.1,
        fun u hu => acg.2.choose_spec.2 u (Ioc_subset_Icc_self hu)⟩
    apply cQ.congr_cylinder
    intro u hu z hz v w
    rw [apV]
    have h := xFI e initial comparison hh N hsource
      s hs (E.scale⁻¹ ^ 2) fcW jUp u hu hz v w
    have hB : cJ2 e initial comparison hh N
        (fun u : ℝ => s + u / ((F.parameters.h t) ^ 2 * (E.scale⁻¹ ^ 2))) jUp
        ((F.parameters.h t) ^ 2 * (E.scale⁻¹ ^ 2)) 1 0 u z v w = B u z v w := by
      simp only [jg]
      rfl
    exact hB.symm.trans h.symm
  refine ⟨{
    b9 := E
    aaX := hepsilon
    a9U := aeS
    cylinder := d
    dpx := fun h x hx => xFH
      e initial comparison hh N hsource s hs (E.scale⁻¹ ^ 2) fcW jUp
      h x (pK2 hx)
    aj0 := mK }, hcenter⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
open Proofs.je
private theorem xCS
    {F : kW.{u}} {S : anL F.n5}
    {T A a eta : ℝ} {hT : T ∈ F.lG}
    [Nonempty (F.slice T).carrier] {i : Fin (F.event T hT).w6}
    {J : Set ℝ} {U : Set (F.slice T).carrier}
    (e : rJ F (F.slice T) T ((F.parameters.h T)⁻¹ ^ 2) J U)
    (initial : asT F T hT i A)
    (comparison : atT F S A eta e initial.chart)
    (ha : 0 < a) (haa : a ≤ A)
    (himage : initial.chart '' F.n5.metric.ball 0 a ⊆ U) :
    ∃ small : asT F T hT i a,
      small.chart = initial.chart ∧ atT F S a eta
        (e.restrict Subset.rfl e.aJd himage) small.chart := by
  have hball : F.n5.metric.ball 0 a ⊆ F.n5.metric.ball 0 A := by
    intro x hx
    exact hx.trans_le (ENNReal.ofReal_le_ofReal haa)
  let small : asT F T hT i a := {
    A_pos := ha
    chart := initial.chart
    inverse := initial.inverse
    a4n := initial.a4n.mono hball
    yF := initial.yF
    tA := initial.tA.mono hball
    z7 := initial.z7
    dEb := initial.dEb
    fk7 := by
      obtain ⟨kappa, aaS, Q, hdelta, aor, hmap⟩ := initial.fk7
      exact ⟨kappa, aaS, Q, hdelta, hball.trans aor,
        fun x hx => hmap x (hball hx)⟩ }
  obtain ⟨bound, hbound, bMt, ahM, _himage, nQ⟩ := comparison
  exact ⟨small, rfl, bound, hbound, bMt, ahM, rfl,
    fun s hs x hx => nQ s hs x (hball hx)⟩
theorem pJr
    {g0 : k5} (standard : agj g0)
    {theta A0 v gamma : ℝ} (lX : theta < 1) (hA0 : 0 < A0)
    (hv : v ∈ Icc 0 theta) {z : cZ}
    (N : a6W standard.atlas standard.flow v gamma z
      (Icc (-v * (standard.flow.connection v).aF z) 0))
    (b59 : (3 / 4 : ℝ) < (standard.flow.connection v).aF z)
    (b1x : (standard.flow.connection v).aF z < (5 / 2 : ℝ))
    (E : d9 (standard.flow.metric v)) (oQ : E.epsilon = 2 * gamma)
    (hmap : E.cO = N.patch.coordinate) (hcenter : E.center = z)
    (hsource : E.carrier ⊆ g0.metric.ball 0 A0) :
    ∃ adu delta : ℝ, ∃ V : Set cZ,
      0 < adu ∧ 0 < delta ∧ IsOpen V ∧ z ∈ V ∧ V ⊆ E.carrier ∧
      (∀ x ∈ V, |(E.dD x).2| < 1) ∧
      ∀ A : ℝ, A0 ≤ A →
      ∀ (F : kW.{u}) (_hinitial : F.n5 = g0)
        (S : anL F.n5), HEq S standard.flow →
      ∀ (T : ℝ) (hT : T ∈ F.lG) (_hn : Nonempty (F.slice T).carrier)
        (i : Fin (F.event T hT).w6) (J : Set ℝ) (U : Set (F.slice T).carrier)
        (e : rJ F (F.slice T) T ((F.parameters.h T)⁻¹ ^ 2) J U)
        (initial : asT F T hT i A)
        (eta : ℝ), 0 < eta → eta ≤ adu →
      ∀ (comparison : atT F S A eta e initial.chart)
        (hh : 0 < F.parameters.h T) (s : ℝ) (hs : s ∈ J), s ∈ Icc 0 theta →
      Icc 0 s ⊆ J → |s - v| < delta → ∀ x ∈ V,
      let Q := (F.connection (T + s / ((F.parameters.h T)⁻¹ ^ 2))).aF
        (e.forward s hs (initial.chart x))
      let H := Q / ((F.parameters.h T)⁻¹ ^ 2)
      (1 / 2 : ℝ) < H ∧ H < 3 ∧
        ∃ lB : MapsTo (fun u : ℝ => s + u / H) (Icc (-H * s) 0) J,
          aiP (3 * gamma) (Icc (-H * s) 0)
            (dUO e initial comparison hh E s H
              (E.dD x).2 lB) := by
  let R := (standard.flow.connection v).aF z
  obtain ⟨gHK, exi, ivZ, eVd, family⟩ :=
    xCT standard lX hA0 hv.2 N E oQ hmap hsource
  let nu := min exi (1 / 4)
  have hnu : 0 < nu := lt_min eVd (by norm_num)
  have xCU : nu ≤ exi := min_le_left _ _
  have pKb : nu ≤ 1 / 4 := min_le_right _ _
  obtain ⟨gHE, b0r, c2P, b0s, analytic⟩ :=
    jTB standard lX hA0 (half_pos hnu)
  let radius := min exi 1
  have aao : 0 < radius := lt_min eVd zero_lt_one
  let V := E.region (-radius) radius ∩
    {x | |(standard.flow.connection v).aF x - R| < nu / 2}
  have hV : IsOpen V := (E.cuS _ _).inter
    (isOpen_lt (((nD.atH
      (standard.flow.connection v)).continuous.sub continuous_const).abs) continuous_const)
  have hzE : z ∈ E.carrier := hcenter ▸ E.abQ E.aay
  have hzV : z ∈ V := by
    refine ⟨⟨hzE, ?_⟩, ?_⟩
    · have hz0 : (E.dD z).2 = 0 :=
        (E.ewd hzE).mp (hcenter ▸ E.aay)
      rw [hz0]
      exact ⟨neg_neg_of_pos aao, aao⟩
    · simpa only [mem_ofPred_eq, R, sub_self, abs_zero] using half_pos hnu
  refine ⟨min gHK gHE, min exi b0r, V, lt_min ivZ c2P,
    lt_min eVd b0s, hV, hzV, fun x hx => hx.1.1,
    fun x hx => (abs_lt.mpr hx.1.2).trans_le (min_le_right _ _), ?_⟩
  intro A hA F z5 S hS T hT hn i J U e initial eta jh auU comparison hh
    s hs hst hJ iJ x hx Q H
  have hball : F.n5.metric.ball 0 A0 ⊆ F.n5.metric.ball 0 A := by
    intro y hy
    exact hy.trans_le (ENNReal.ofReal_le_ofReal hA)
  have himage : initial.chart '' F.n5.metric.ball 0 A0 ⊆ U := by
    rw [← (comparison.choose_spec.2.2.2.1 :
      initial.chart '' F.n5.metric.ball 0 A = U)]
    exact image_mono hball
  obtain ⟨small, lC, cQ⟩ := xCS e initial comparison hA0 hA himage
  let c2U := e.restrict Subset.rfl e.aJd himage
  have c2x : x ∈ F.n5.metric.ball 0 A0 := z5.symm ▸ hsource hx.1.1
  have aWX := analytic F z5 S hS T hT hn i J _ c2U small eta jh
    (auU.trans (min_le_right _ _)) cQ hh s hs hst.2 v hv
      (iJ.trans_le (min_le_right _ _)) x c2x
  have aar : |H - (standard.flow.connection v).aF x| ≤ nu / 2 := by
    have fO := (norm_fst_le _).trans aWX
    simp only [Prod.fst_sub, Real.norm_eq_abs, lC] at fO
    have jg : Q / ((F.parameters.h T)⁻¹ ^ 2) = (F.parameters.h T) ^ 2 * Q := by
      field_simp
    change |H - (standard.flow.connection v).aF x| ≤ nu / 2
    rw [show H = (F.parameters.h T) ^ 2 * Q from jg]
    cases z5
    cases hS
    exact fO
  have oq : |(standard.flow.connection v).aF x - R| < nu / 2 := hx.2
  have hHR : |H - R| < nu :=
    (abs_sub_le H ((standard.flow.connection v).aF x) R).trans_lt
      (by linarith only [aar, oq])
  have iwx : (1 / 2 : ℝ) < H := by
    have hh := (abs_lt.mp hHR).1
    change (3 / 4 : ℝ) < R at b59
    linarith only [hh, b59, pKb]
  have lZd : H < 3 := by
    have hh := (abs_lt.mp hHR).2
    change R < (5 / 2 : ℝ) at b1x
    linarith only [hh, b1x, pKb]
  have hc : |(E.dD x).2| < exi :=
    (abs_lt.mpr hx.1.2).trans_le (min_le_left _ _)
  obtain ⟨_hH, lB, acg⟩ := family F z5 S hS T hT hn i J _ c2U small eta jh
    (auU.trans (min_le_left _ _)) cQ hh s H (E.dD x).2 hst hJ
      (iJ.trans_le (min_le_left _ _)) (hHR.trans_le xCU) hc
  refine ⟨iwx, lZd, lB, ?_⟩
  apply acg.congr_cylinder
  intro u hu p _hp a b
  have jw : (aXu c2U small cQ (s + u / H) (lB hu) :
      cZ → (F.slice (T + (s + u / H) / ((F.parameters.h T)⁻¹ ^ 2))).carrier) =
      aXu e initial comparison (s + u / H) (lB hu) := by
    funext y
    simp only [iwp, lC]
    rfl
  simp only [dUO, dif_pos hu, jw]
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.je
open PoincareMT.je
theorem xvh {g0 : k5}
    (P : bTO.{u} g0) {theta gamma C R : ℝ}
    (aWv : 0 ≤ theta) (lX : theta < 1) (hC : 0 < C) (hR : 0 ≤ R)
    {K : Set (ℝ × cZ)} (hK : IsCompact K)
    (hKsub : K ⊆ Icc 0 theta ×ˢ {x | g0.metric.edist 0 x ≤ ENNReal.ofReal R})
    (adJ : ∀ p ∈ K, ∃ N : nJ (P.agW.flow.metric p.1),
      N.epsilon = gamma ∧ N.aan ≤ C ∧
      N.connection = P.agW.flow.connection p.1 ∧ p.2 ∈ N.core) :
    ∃ A0 : ℝ, 0 < A0 ∧ R < A0 ∧ ∀ A : ℝ, A0 ≤ A →
      ∃ adu : ℝ, 0 < adu ∧
      ∀ (F : kW.{u}) (_hinitial : F.n5 = g0)
        (S : anL F.n5), HEq S P.agW.flow →
      ∀ (t : ℝ) (hT : t ∈ F.lG) (_hn : Nonempty (F.slice t).carrier)
        (i : Fin (F.event t hT).w6) (J : Set ℝ) (U : Set (F.slice t).carrier)
        (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J U)
        (initial : asT F t hT i A)
        (eta : ℝ), 0 < eta → eta ≤ adu →
      ∀ (comparison : atT F S A eta e initial.chart)
        (_hh : 0 < F.parameters.h t) (s : ℝ) (hs : s ∈ J)
        (x : cZ), (s, x) ∈ K →
      let q := aXu e initial comparison s hs
      let Q := (F.parameters.h t)⁻¹ ^ 2
      ∃ H : nJ (F.metric (t + s / Q)),
        H.epsilon = gamma ∧ H.aan ≤ C ∧
        H.connection = F.connection (t + s / Q) ∧ q x ∈ H.core := by
  classical
  obtain ⟨A0, hA0, eUU, aor⟩ :=
    pHc P aWv lX hC hR
  refine ⟨A0, hA0, eUU, ?_⟩
  intro A bna
  have hA : 0 < A := hA0.trans_le bna
  choose N hNe hNC hND hNx using fun p : K => adJ p.val p.property
  have hsource (p : K) : (N p).carrier ⊆ g0.metric.ball 0 A := by
    intro x hx
    have h := (aor p.val.1 (hKsub p.property).1 (N p)
      (hND p) (hNC p) p.val.2 (hNx p) (hKsub p.property).2).2 (subset_closure hx)
    exact h.trans_le (ENNReal.ofReal_le_ofReal bna)
  choose eta delta jh hdelta transfer using fun p : K =>
    pHm P.agW lX hA
      (hKsub p.property).1 (N p) (hND p) (hsource p)
  let V (p : K) : Set (ℝ × cZ) :=
    {s | |s - p.val.1| < delta p} ×ˢ (N p).core
  have hV (p : K) : IsOpen (V p) := by
    apply IsOpen.prod (isOpen_lt (continuous_id.sub continuous_const).abs continuous_const)
    rw [(N p).ar6]
    exact isOpen_interior
  have hcover : K ⊆ ⋃ p : K, V p := by
    intro p hp
    refine mem_iUnion.mpr ⟨⟨p, hp⟩, ?_, hNx ⟨p, hp⟩⟩
    simpa only [mem_ofPred_eq, sub_self, abs_zero] using hdelta ⟨p, hp⟩
  obtain ⟨T, bdn⟩ := hK.elim_finite_subcover V hV hcover
  have hmin (T : Finset K) : ∃ adu : ℝ, 0 < adu ∧ ∀ p ∈ T, adu ≤ eta p := by
    induction T using Finset.induction with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert p T _ ih =>
        obtain ⟨adu, aqQ, cQ⟩ := ih
        refine ⟨min (eta p) adu, lt_min (jh p) aqQ, ?_⟩
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (cQ q hq)
  obtain ⟨adu, aqQ, cQ⟩ := hmin T
  refine ⟨adu, aqQ, ?_⟩
  intro F z5 S hS t hT hn i J U e initial fmX fKF ivL comparison hh s hs x hx
  obtain ⟨p, hpT, hpV⟩ := mem_iUnion₂.mp (bdn hx)
  obtain ⟨H, hHe, hHC, hHD, bk8, _⟩ :=
    transfer p F z5 S hS t hT hn i J U e initial fmX fKF
      (ivL.trans (cQ p hpT)) comparison hh s hs (hKsub hx).1.2 hpV.1
  refine ⟨H, hHe.trans (hNe p), hHC.le.trans (hNC p), hHD, ?_⟩
  rw [bk8]
  exact mem_image_of_mem _ hpV.2
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.Proofs.je
open PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
private theorem pIi (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)
theorem pIj {g0 g1 : RiemannianMetric 3 E}
    (D0 : aO g0) (D1 : aO g1) (x : E) (e : E ≃L[ℝ] E)
    (he : ∀ v w : E, g0.inner x (e v) (e w) = inner ℝ v w)
    (hzero : ∀ u v : E, D0.aeZ u v x = 0)
    {gamma : ℝ} (kN : 0 ≤ gamma) (cQ : gamma ≤ 1 / 2)
    (aYE : g0.acp (fun y (v : Fin 2 → Ql (𝓡 3) y) =>
      g1.inner y (v 0) (v 1) - g0.inner y (v 0) (v 1)) x ≤ gamma)
    (bIo : g0.acp (D0.j7
      (fun y (v : Fin 2 → Ql (𝓡 3) y) =>
        g1.inner y (v 0) (v 1) - g0.inner y (v 0) (v 1))) x ≤ gamma)
    (dUG : g0.acp (D0.j7 (D0.j7
      (fun y (v : Fin 2 → Ql (𝓡 3) y) =>
        g1.inner y (v 0) (v 1) - g0.inner y (v 0) (v 1)))) x ≤ gamma)
    (i : Fin 3) :
    |D1.e4 x (e (EuclideanSpace.basisFun (Fin 3) ℝ i))
        (e (EuclideanSpace.basisFun (Fin 3) ℝ i)) -
      D0.e4 x (e (EuclideanSpace.basisFun (Fin 3) ℝ i))
        (e (EuclideanSpace.basisFun (Fin 3) ℝ i))| ≤ 54 * gamma + 2430 * gamma ^ 2 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let Delta := fun u v y => D1.aeZ u v y - D0.aeZ u v y
  let B := fun k i j => inner ℝ (b k) (e.symm (Delta (e (b i)) (e (b j)) x))
  let dB := fun l k i j =>
    inner ℝ (b k) (e.symm (fderiv ℝ (Delta (e (b i)) (e (b j))) x (e (b l))))
  let D := 9 * gamma + 162 * gamma ^ 2
  have hB (a c d : Fin 3) : |B a c d| ≤ 9 * gamma :=
    pFy D0 D1 x e he kN cQ aYE bIo a c d
  have hdB (a c d f : Fin 3) : |dB a c d f| ≤ D :=
    pFz D0 D1 x e he hzero kN cQ
      aYE bIo dUG c d f a
  have ad7 (a c d f h j : Fin 3) :
      |B a c d * B f h j| ≤ (9 * gamma) ^ 2 := by
    rw [abs_mul, pow_two]
    exact mul_le_mul (hB a c d) (hB f h j) (abs_nonneg _) (by positivity)
  have afR (k l : Fin 3) :
      |B k k l * B l i i - B k i l * B l k i| ≤ 2 * (9 * gamma) ^ 2 := by
    apply (pIi _ _).trans
    linarith only [ad7 k k l l i i, ad7 k i l l k i]
  have hsum (k : Fin 3) :
      |∑ l : Fin 3, (B k k l * B l i i - B k i l * B l k i)| ≤
        3 * (2 * (9 * gamma) ^ 2) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _l : Fin 3, 2 * (9 * gamma) ^ 2 :=
        Finset.sum_le_sum fun l _ => afR k l
      _ = _ := by simp
  have hrow (k : Fin 3) :
      |(dB k k i i - dB i k k i) +
        ∑ l : Fin 3, (B k k l * B l i i - B k i l * B l k i)| ≤
          2 * D + 3 * (2 * (9 * gamma) ^ 2) := by
    apply (abs_add_le _ _).trans
    have aYO := (pIi (dB k k i i) (dB i k k i)).trans
      (add_le_add (hdB k k i i) (hdB i k k i))
    linarith only [aYO, hsum k]
  rw [pIk D0 D1 e x hzero i i]
  change |∑ k : Fin 3, ((dB k k i i - dB i k k i) +
    ∑ l : Fin 3, (B k k l * B l i i - B k i l * B l k i))| ≤ _
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _k : Fin 3, (2 * D + 3 * (2 * (9 * gamma) ^ 2)) :=
      Finset.sum_le_sum fun k _ => hrow k
    _ = _ := by simp [D]; ring
theorem pHS {g0 g1 : RiemannianMetric 3 E}
    (D0 : aO g0) (D1 : aO g1) (x : E) (e : E ≃L[ℝ] E)
    (he : ∀ v w : E, g0.inner x (e v) (e w) = inner ℝ v w)
    (hzero : ∀ u v : E, D0.aeZ u v x = 0)
    {gamma : ℝ} (kN : 0 ≤ gamma) (cQ : gamma ≤ 1 / 1200)
    (aYE : g0.acp (fun y (v : Fin 2 → Ql (𝓡 3) y) =>
      g1.inner y (v 0) (v 1) - g0.inner y (v 0) (v 1)) x ≤ gamma)
    (bIo : g0.acp (D0.j7
      (fun y (v : Fin 2 → Ql (𝓡 3) y) =>
        g1.inner y (v 0) (v 1) - g0.inner y (v 0) (v 1))) x ≤ gamma)
    (dUG : g0.acp (D0.j7 (D0.j7
      (fun y (v : Fin 2 → Ql (𝓡 3) y) =>
        g1.inner y (v 0) (v 1) - g0.inner y (v 0) (v 1)))) x ≤ gamma)
    (i : Fin 3) :
    |D1.e4 x (e (EuclideanSpace.basisFun (Fin 3) ℝ i))
        (e (EuclideanSpace.basisFun (Fin 3) ℝ i)) -
      D0.e4 x (e (EuclideanSpace.basisFun (Fin 3) ℝ i))
        (e (EuclideanSpace.basisFun (Fin 3) ℝ i))| ≤ 1 / 20 := by
  have h := pIj D0 D1 x e he hzero kN
    (show gamma ≤ 1 / 2 by linarith) aYE bIo dUG i
  have aek := pow_le_pow_left₀ kN cQ 2
  nlinarith only [h, cQ, aek]
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
private theorem xPP {F : kW.{u}}
    {C : l5.{u}} {origin Q : ℝ} {I : Set ℝ} {U : Set C.carrier}
    (e : rJ F C origin Q I U) {s t : ℝ}
    (hs : s ∈ I) (ht : t ∈ I) (hst : s = t) (x : C.carrier) :
    HEq (e.forward s hs x) (e.forward t ht x) := by
  cases hst
  rfl
private theorem xPQ {F : kW.{u}} {s t : ℝ}
    {x : (F.slice s).carrier} {y : (F.slice t).carrier} (hst : s = t) (hxy : HEq x y) :
    (F.connection s).aF x = (F.connection t).aF y ∧
      (F.connection s).iQ x = (F.connection t).iQ y ∧
      (F.connection s).agn x = (F.connection t).agn y := by
  cases hst
  cases hxy
  exact ⟨rfl, rfl, rfl⟩
theorem lY9
    (S : afB.{u})
    (B : aG5.{u} S.setup.C)
    (p : afC S.constants)
    {F : kW.{u}} (O : adG F)
    (awR : F.n5 = S.setup.n5)
    (aPY : F.aj5 = S.constants) (hC : F.parameters.C = S.setup.C)
    {base Q T r shift c d L eta : ℝ} (hBase : base ∈ Ico (wO p.i) O.H)
    (hT : 0 ≤ T) (aN1 : 64 * (T + 1) ≤ Q)
    (aAE : B.bo6 ≤ Q) (aCi : r⁻¹ ^ 2 ≤ Q)
    (awX : ai7 F)
    (auz : apl F (abg O ∩ Iio base) r)
    (aGp : ∀ t ∈ abg O ∩
        Ico (wO (p.i - 1)) O.H,
      F.parameters.delta t ≤ B.delta S.setup.n5 S.constants)
    (P : aBn.{u}) {C : l5.{u}} {U : Set C.carrier}
    (e0 : rJ F C (base + shift / Q) Q (Icc c 0) U)
    (hshift : shift ≤ 0) (hc : c ≤ 0) (hd : 0 < d)
    (adr : -T ≤ shift + c - 2 * d) (hL : 1 ≤ L)
    (bCI : 64 * aTJ S B * L * (2 * d) ≤ 1)
    (hU : IsOpen U) (hne : U.Nonempty)
    (bGm : ∀ x ∈ U,
      (F.connection ((base + shift / Q) + c / Q)).aF
        (e0.forward c ⟨le_rfl, hc⟩ x) ≤ L * Q)
    (jh : 0 < eta) (bT5 : bP8 (4 * L) eta ≤ Q) :
    ∃ (b : ℝ) (hb : b ∈ Icc (c - 2 * d) c),
      ∃ E : rJ F C (base + shift / Q) Q (Icc b 0) U,
        (∀ s (hs : s ∈ Icc c 0) (hs' : s ∈ Icc b 0) x,
          E.forward s hs' x = e0.forward s hs x) ∧
        (∀ s (hs : s ∈ Icc b c), ∀ x ∈ U,
          (F.connection ((base + shift / Q) + s / Q)).aF
            (E.forward s ⟨hs.1, hs.2.trans hc⟩ x) ≤ 4 * L * Q ∧
          |(F.connection ((base + shift / Q) + s / Q)).iQ
            (E.forward s ⟨hs.1, hs.2.trans hc⟩ x)| ≤ (13 * max (4 * L) 1) * Q ∧
          (F.connection ((base + shift / Q) + s / Q)).agn
            (E.forward s ⟨hs.1, hs.2.trans hc⟩ x) ≤ eta * Q) ∧
        (b < c - d ∨ b ∈ Icc (c - d) c ∧
          ∃ aAm : (base + shift / Q) + b / Q ∈ F.lG,
            ∀ [Nonempty (F.slice ((base + shift / Q) + b / Q)).carrier],
              ∃ i : Fin (F.event ((base + shift / Q) + b / Q) aAm).w6,
                (E.forward b ⟨le_rfl, hb.2.trans hc⟩ '' U ∩
                  ((F.event ((base + shift / Q) + b / Q) aAm).caps i).carrier).Nonempty) := by
  have hQ := e0.iO
  have ko : Icc ((base + shift / Q) + (c - 2 * d) / Q)
      ((base + shift / Q) + c / Q) ⊆ F.vO := by
    apply Subset.trans _ (lW4 p O hBase hT aN1)
    have jG := div_le_div_of_nonneg_right adr hQ.le
    rw [neg_div, sub_div, add_div] at jG
    have xPR := div_nonpos_of_nonpos_of_nonneg hshift hQ.le
    have hcQ := div_nonpos_of_nonpos_of_nonneg hc hQ.le
    intro s hs
    rw [sub_div] at hs
    constructor <;> linarith only [jG, xPR, hcQ, hs.1, hs.2]
  obtain ⟨b, hb, E, aMu, hstop⟩ := xOZ e0 hc
    (by linarith only [hd] : c - 2 * d ≤ c) ko hU hne
  have hbc : b - c ≤ 0 := sub_nonpos.mpr hb.2
  have hmem : ∀ u ∈ Icc (b - c) 0, c + u ∈ Icc b 0 := by
    intro u hu
    constructor <;> linarith only [hu.1, hu.2, hc]
  have hmono : StrictMonoOn (fun u : ℝ => c + u) (Icc (b - c) 0) := by
    intro u _ v _ huv
    simpa only [add_comm] using add_lt_add_left huv c
  have lB (u : ℝ) (_hu : u ∈ Icc (b - c) 0) :
      (base + (shift + c) / Q) + u / Q = (base + shift / Q) + (c + u) / Q := by
    ring
  let f : rJ F C (base + (shift + c) / Q) Q (Icc (b - c) 0) U :=
    Proofs.je.bm9 E hQ ordConnected_Icc
      (fun u => c + u) hmem hmono lB
  have yA (u : ℝ) (hu : u ∈ Icc (b - c) 0)
      (s : ℝ) (hs : s ∈ Icc b 0) (u7 : c + u = s) (x : C.carrier) :=
    xPQ
      ((lB u hu).trans (congrArg (fun z => (base + shift / Q) + z / Q) u7))
      ((Proofs.je.bo7 E hQ ordConnected_Icc
        (fun u => c + u) hmem hmono lB u hu x).trans
        (xPP E _ hs u7 x))
  have aR9 (x : C.carrier) (hx : x ∈ U) :
      (F.connection ((base + (shift + c) / Q) + 0 / Q)).aF
        (f.forward 0 ⟨hbc, le_rfl⟩ x) ≤ L * Q := by
    rw [(yA 0 ⟨hbc, le_rfl⟩ c ⟨hb.2, hc⟩ (add_zero c) x).1]
    rw [aMu c ⟨le_rfl, hc⟩ _ x]
    exact bGm x hx
  have c7m : -T ≤ (shift + c) + (b - c) := by linarith [hb.1]
  have tO : 64 * aTJ S B * L * (-(b - c)) ≤ 1 := by
    apply le_trans _ bCI
    apply mul_le_mul_of_nonneg_left (by linarith [hb.1])
    have := dqy S B
    positivity
  have cZy : shift + c ≤ 0 := add_nonpos hshift hc
  refine ⟨b, hb, E, aMu, ?_, ?_⟩
  · intro s hs x hx
    have hs' : s - c ∈ Icc (b - c) 0 :=
      ⟨sub_le_sub_right hs.1 c, sub_nonpos.mpr hs.2⟩
    have hscalar := pNP S B p O
      awR aPY hC hBase hT aN1 aAE aCi awX auz aGp
      ⟨P.m04, P.m13.a4h⟩ f cZy hbc c7m hx hL (aR9 x hx) tO
      (s - c) hs'
    have acn := xMU S B p O
      awR aPY hC hBase hT aN1 aAE aCi awX auz aGp
      P f cZy hbc c7m hx hL (aR9 x hx) tO jh bT5
      (s - c) hs'
    have aro : c + (s - c) = s := by ring
    have gII := yA (s - c) hs' s ⟨hs.1, hs.2.trans hc⟩ aro x
    rw [gII.1] at hscalar
    rw [gII.2.1, gII.2.2] at acn
    exact ⟨hscalar, acn⟩
  · by_cases atN : b < c - d
    · exact Or.inl atN
    · refine Or.inr ⟨⟨le_of_not_gt atN, hb.2⟩, hstop.resolve_left ?_⟩
      intro heq
      exact atN (by rw [heq]; linarith only [hd])
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem wAY :
    aqZ.{u} :=
  {
    curvature := aXQ
    a4h := (cIH 3).a4h
  }
theorem wAZ :
    fM1.{u} :=
  wA0 wAY
end PoincareMT
end
