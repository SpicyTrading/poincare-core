/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Sequences
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.InnerProductSpace.PiL2
import PoincareCore.Part333
import PoincareCore.Part331
import PoincareCore.Part332
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => Continuous
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => ContMDiffOn
local notation:max "Qf" => TangentSpace
local notation:max "Qg" => IsManifold
local notation:max "Qh" => ContinuousOn
local notation:max "Qi" => TangentBundle
local notation:max "Qj" => ContDiff
local notation:max "Ql" => MDifferentiableAt
local notation:max "Qm" => DifferentiableAt
local notation:max "Qo" => NormedAddCommGroup
local notation:max "Qp" => ContMDiff
local notation:max "Qq" => HasDerivAt
local notation:max "Qr" => AbsolutelyContinuousOnInterval
local notation:max "Qs" => IsCompact
local notation:max "Qt" => ContDiffOn
local notation:max "Qu" => IntervalIntegrable
local notation:max "Qv" => LipschitzOnWith
local notation:max "Qw" => NormedSpace
local notation:max "Qx" => ContMDiffAt
local notation:max "Qy" => IsContinuousRiemannianBundle
local notation:max "Qz" => ContDiffAt
local notation:max "Ja" => LipschitzWith
local notation:max "Jb" => MeasurableSpace
local notation:max "Jc" => HasCompactSupport
local notation:max "Jd" => OpenPartialHomeomorph
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle Topology
theorem PoincareMT.aO.nNM
    {M : Type*} [Qb M] [T3Space M]
    [Jb M] [BorelSpace M]
    [Qd (Qa ℝ (Fin 2)) M] [Qg (𝓡 2) ∞ M]
    [CompactSpace M] [ConnectedSpace M]
    {g : PoincareMT.RiemannianMetric 2 M} (D : PoincareMT.aO g)
    {K : M → ℝ} (hKc : Qc K) (hK : ∀ x, 0 ≤ K x)
    (hsec : ∀ x (v w : Qf (𝓡 2) x),
      -K x ≤ D.oH x v w) :
    (∫ x, max 0 (D.aF x) ∂g.e6) ≤
      8 * Real.pi + 2 * ∫ x, K x ∂g.e6 := by
  have hR : Integrable D.aF g.e6 :=
    D.ayr.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hKi : Integrable K g.e6 :=
    hKc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hP : Integrable (fun x => max 0 (D.aF x)) g.e6 := by
    simpa only [max_comm] using hR.pos_part
  have hb := integral_mono hP (hR.add (hKi.const_mul 2)) (fun x => by
    have hs := D.g6o
      x (K x) (hsec x)
    norm_num at hs
    dsimp only [Pi.add_apply]
    exact max_le (by linarith) (by linarith [hK x]))
  simp only [Pi.add_apply] at hb
  rw [integral_add hR (hKi.const_mul 2), integral_const_mul] at hb
  exact hb.trans (add_le_add D.jeT le_rfl)
theorem PoincareMT.aO.suN
    {M : Type*} [Qb M] [T3Space M]
    [Jb M] [BorelSpace M]
    [Qd (Qa ℝ (Fin 2)) M] [Qg (𝓡 2) ∞ M]
    [CompactSpace M]
    {g : PoincareMT.RiemannianMetric 2 M} (D : PoincareMT.aO g)
    {K : M → ℝ} (hKc : Qc K) (hK : ∀ x, 0 ≤ K x)
    (hsec : ∀ x (v w : Qf (𝓡 2) x),
      -K x ≤ D.oH x v w) :
    (∫ x, max 0 (D.aF x) ∂g.e6) ≤
      8 * Real.pi * (Nat.card (ConnectedComponents M) : ℝ) +
        2 * ∫ x, K x ∂g.e6 := by
  classical
  have hKi : Integrable K g.e6 :=
    hKc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hb := g.nMM
    D K hKi (show 0 ≤ 4 * Real.pi by positivity) (show (0:ℝ) ≤ 2 by norm_num)
    (Nat.card (ConnectedComponents M)) le_rfl (fun p => by
      let U := Poincare.atD (Qa ℝ (Fin 2)) p
      let gU := g.aFF p
      have hUc : Qs (U : Set M) := isClosed_connectedComponent.isCompact
      let : CompactSpace U := isCompact_iff_compactSpace.mp hUc
      have fCA (x : U) (v w : Qf (𝓡 2) x) :
          -K x ≤ gU.abj.oH x v w := by
        rw [g.gkH D p x v w]
        exact hsec x _ _
      have h := gU.abj.nNM
        (hKc.comp continuous_subtype_val) (fun x => hK x) fCA
      dsimp only [Function.comp_def, gU] at h
      convert h using 1; ring)
  convert hb using 1; ring
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {c0 c1 : ℝ → M}
private theorem oA5 (A : agw g c0 c1) (p : aW) :
    A.map (g8 c9 0 + p) = A.map p := by
  have hp : g8 (p 0) (p 1) = p := by
    ext i
    fin_cases i <;> rfl
  have hshift : g8 c9 0 + p =
      g8 (p 0 + c9) (p 1) := by
    ext i
    fin_cases i <;> simp [g8, add_comm]
  rw [hshift, A.periodic, hp]
theorem uuW (A : agw g c0 c1) (p : aW) :
    mfderiv (𝓡 2) (𝓡 n) A.map (g8 c9 0 + p) =
      mfderiv (𝓡 2) (𝓡 n) A.map p := by
  let T : aW := g8 c9 0
  have hfun : (A.map ∘ fun q : aW => T + q) = A.map := funext (oA5 A)
  have hshift : HasFDerivAt (fun q : aW => T + q)
      (ContinuousLinearMap.id ℝ aW) p := (hasFDerivAt_id p).const_add T
  by_cases hp : Ql (𝓡 2) (𝓡 n) A.map (T + p)
  · have hd := mfderiv_comp (I := 𝓡 2) (I' := 𝓡 2) (I'' := 𝓡 n) p hp
      hshift.differentiableAt.mdifferentiableAt
    have hT : mfderiv (𝓡 2) (𝓡 2) (fun q : aW => T + q) p =
        ContinuousLinearMap.id ℝ aW := by
      rw [mfderiv_eq_fderiv]
      exact hshift.fderiv
    rw [hfun, hT] at hd
    symm
    simpa only [ContinuousLinearMap.comp_id] using! hd
  · have hnot : ¬Ql (𝓡 2) (𝓡 n) A.map p := by
      intro h
      have hinv : (A.map ∘ fun q : aW => -T + q) = A.map := by
        funext q
        have heq := oA5 A (-T + q)
        simpa only [T, Function.comp_apply, add_neg_cancel_left] using heq.symm
      have aec : Ql (𝓡 2) (𝓡 2)
          (fun q : aW => -T + q) (T + p) :=
        ((hasFDerivAt_id (T + p)).const_add (-T)).differentiableAt.mdifferentiableAt
      have hh := h.comp_of_eq (T + p) aec (by simp)
      rw [hinv] at hh
      exact hp hh
    rw [mfderiv_zero_of_not_mdifferentiableAt hp,
      mfderiv_zero_of_not_mdifferentiableAt hnot]
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
theorem otT
    (P : oY.ac5 F circumference) (t : ℝ)
    {f : aW → P.charts.Point} {L : aW → ℝ} {p : aW}
    (hf : Ql (𝓡 2) (𝓡 (n + 1)) f p)
    (hL : Qm ℝ L p)
    (hquot : P.circle.quotient ∘ L =ᶠ[𝓝 p] Prod.snd ∘ f) (i : Fin 2) :
    fderiv ℝ L p (EuclideanSpace.single i 1) = eML P t f i p := by
  let := P.charts.chartedSpace
  let := P.circle.chartedSpace
  let v : aW := EuclideanSpace.single i 1
  let W := mfderiv (𝓡 2) (𝓡 (n + 1)) f p v
  have hsnd : MDifferentiable (𝓡 (n + 1)) (𝓡 1)
      (Prod.snd : P.charts.Point → P.circle.Point) :=
    (contMDiff_snd.comp P.charts.aI7).mdifferentiable (by simp)
  have hpr := mfderiv_comp_apply (f := f)
    (g := (Prod.snd : P.charts.Point → P.circle.Point)) p (hsnd (f p)) hf v
  have hl := mfderiv_comp_apply (f := L) (g := P.circle.quotient) p
    (P.circle.cr3.mdifferentiableAt (by simp))
    hL.hasFDerivAt.hasMFDerivAt.mdifferentiableAt v
  rw [hquot.mfderiv_eq, mfderiv_eq_fderiv] at hl
  have hv : (P.charts.split (f p) W).2 =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 1) P.circle.quotient (L p) (fderiv ℝ L p v) := by
    rw [P.charts.cG2]
    exact hpr.symm.trans hl
  have hpoint : P.circle.quotient (L p) = (f p).2 := hquot.eq_of_nhds
  have hsplit : P.charts.split (f p) (P.charts.aWi (f p)) =
      (0, P.circle.frame (f p).2) := (P.charts.split (f p)).apply_symm_apply _
  change fderiv ℝ L p v = (P.flow.metric t).inner (f p) W (P.charts.aWi (f p))
  rw [P.ahN, hsplit]
  simp only [map_zero, zero_add]
  rw [hv, ← hpoint]
  simp only [oY.a37.quotient, P.circle.fcD]
  simpa +instances only [oY.a37.quotient, oY.a37.abN,
    mul_one] using! (P.circle.epV (L p) (fderiv ℝ L p v) 1).symm
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory Bundle
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
private theorem uc7 : ay3 ⊆ pJ := by
  intro p hp
  simp only [ay3, mem_preimage, Set.mem_pi, mem_univ, mem_Ioo] at hp
  have h0 := hp 0 trivial
  have h1 := hp 1 trivial
  exact ⟨h0.1.le, h0.2.le, h1.1.le, h1.2.le⟩
theorem k6P : UniqueDiffOn ℝ pJ := by
  apply uniqueDiffOn_convex gtY
  refine ⟨g8 (c9 / 2) (1 / 2), ?_⟩
  apply (interior_maximal uc7 a8W)
  simp only [ay3, mem_preimage, Set.mem_pi, mem_univ, mem_Ioo]
  intro i _
  fin_cases i <;> norm_num [g8, c9, Real.pi_pos]
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter Bundle
open scoped Manifold ContDiff Topology
namespace PoincareMT
variable {E : Type*} [Qo E] [Qw ℝ E]
  {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem jv1
    {dQ : ℝ × E → M} {O : Set (ℝ × E)} (hO : IsOpen O)
    (aaV : Qe 𝓘(ℝ, ℝ × E) (𝓡 n) ∞ dQ O)
    {q : ℝ × E} (hq : q ∈ O) :
    Qx 𝓘(ℝ, ℝ × E) ((𝓡 n).prod (𝓡 n)) ∞
      (fun w : ℝ × E => (⟨dQ w, jV (fun s => dQ (s, w.2)) w.1⟩ :
        Qi (𝓡 n) M)) q := by
  have cfr := aaV.contMDiffAt (hO.mem_nhds hq)
  have hvec : Qx 𝓘(ℝ, ℝ × E)
      ((𝓘(ℝ, ℝ × E)).prod 𝓘(ℝ, ℝ × E)) ∞
      (fun w : ℝ × E => (⟨w, (1, 0)⟩ : Qi 𝓘(ℝ, ℝ × E) (ℝ × E))) q := by
    rw [contMDiffAt_totalSpace]
    exact ⟨contMDiffAt_id, by simpa using contMDiffAt_const (c := ((1 : ℝ), (0 : E)))⟩
  have hpush := (cfr.mfderiv_const (m := ∞) (by simp)).clm_apply_of_inCoordinates
    hvec cfr
  apply hpush.congr_of_eventuallyEq
  filter_upwards [hO.mem_nhds hq] with w hw
  have w8 := hasFDerivAt_prodMk_left (𝕜 := ℝ) w.1 w.2
  have hchain := mfderiv_comp_apply w.1
    ((aaV.contMDiffAt (hO.mem_nhds hw)).mdifferentiableAt (by simp))
    w8.differentiableAt.mdifferentiableAt (1 : ℝ)
  rw [mfderiv_eq_fderiv, w8.fderiv] at hchain
  exact congrArg (fun v : Qf (𝓡 n) (dQ w) =>
    (⟨dQ w, v⟩ : Qi (𝓡 n) M)) hchain
omit [Qg (𝓡 n) ∞ M] in
theorem oAO
    {dQ : ℝ × E → M} {h : ℝ → E} {t x : ℝ}
    (aaV : Ql 𝓘(ℝ, ℝ × E) (𝓡 n) dQ (t, h x))
    (hh : Qm ℝ h x) :
    jV (n := n) (fun y => dQ (t, h y)) x =
      mfderiv 𝓘(ℝ, ℝ × E) (𝓡 n) dQ (t, h x) (0, deriv h x) := by
  have harg := (hasDerivAt_const x t).prodMk hh.hasDerivAt
  have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × E) (fun y => (t, h y)) x 1 =
      (0, deriv h x) := by
    rw [mfderiv_eq_fderiv, harg.hasFDerivAt.fderiv]
    exact ContinuousLinearMap.toSpanSingleton_apply_one ℝ _
  have hc := mfderiv_comp_apply x aaV harg.differentiableAt.mdifferentiableAt (1 : ℝ)
  rw [hd] at hc
  exact hc
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter Bundle
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ}
theorem oul
    (F : bY n M (Icc a b)) {v : ℝ × aW → M}
    {q : ℝ × (ℝ × aW)} (ht : q.1 ∈ Ioo a b)
    (hv : Qx 𝓘(ℝ, ℝ × aW) (𝓡 n) ∞ v q.2)
    (i j : Fin 2) :
    Qz ℝ ∞ (fun w : ℝ × (ℝ × aW) =>
      xZ (F.metric w.1) (fun z => v (w.2.1, z)) w.2.2 i j) q := by
  let u (k : Fin 2) (w : ℝ × aW) :=
    mfderiv 𝓘(ℝ, ℝ × aW) (𝓡 n) v w
      (0, EuclideanSpace.basisFun (Fin 2) ℝ k)
  have hpush (k : Fin 2) :
      Qx 𝓘(ℝ, ℝ × aW) ((𝓡 n).prod (𝓡 n)) ∞
        (fun w => (⟨v w, u k w⟩ : Qi (𝓡 n) M)) q.2 := by
    have hd : Qx 𝓘(ℝ, ℝ × aW)
        ((𝓘(ℝ, ℝ × aW)).prod 𝓘(ℝ, ℝ × aW)) ∞
        (fun w : ℝ × aW =>
          (⟨w, (0, EuclideanSpace.basisFun (Fin 2) ℝ k)⟩ :
            Qi 𝓘(ℝ, ℝ × aW) (ℝ × aW))) q.2 := by
      rw [contMDiffAt_totalSpace]
      refine ⟨contMDiffAt_id, ?_⟩
      simpa using contMDiffAt_const
        (c := ((0 : ℝ), EuclideanSpace.basisFun (Fin 2) ℝ k))
    exact (hv.mfderiv_const (m := ∞) (by simp)).clm_apply_of_inCoordinates hd hv
  have hdomain : Icc a b ×ˢ (univ : Set M) ∈ 𝓝 (q.1, v q.2) :=
    prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) univ_mem
  have d7 := (F.smooth.contMDiffAt hdomain).comp q
    (contDiffAt_fst.contMDiffAt.prodMk (hv.comp q contDiffAt_snd.contMDiffAt))
  have h := d7.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ)
    ((hpush i).comp q contDiffAt_snd.contMDiffAt)
    ((hpush j).comp q contDiffAt_snd.contMDiffAt)
  have hscalar : Qz ℝ ∞
      (fun w : ℝ × (ℝ × aW) =>
        (F.metric w.1).inner (v w.2) (u i w.2) (u j w.2)) q :=
    contMDiffAt_iff_contDiffAt.mp (Bundle.contMDiffAt_totalSpace.mp h).2
  apply hscalar.congr_of_eventuallyEq
  have iJ : ∀ᶠ w in 𝓝 q.2,
      Qx 𝓘(ℝ, ℝ × aW) (𝓡 n) 1 v w :=
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp (hv.of_le (by simp))
  filter_upwards [(continuous_snd.tendsto q).eventually iJ] with w hw
  have hmd := hw.mdifferentiableAt one_ne_zero
  simp only [xZ, udb hmd, u]
theorem ud3
    (F : bY n M (Icc a b)) (r : ℝ) {v : ℝ × aW → M}
    {q : ℝ × (ℝ × aW)} (ht : q.1 ∈ Ioo a b)
    (hv : Qx 𝓘(ℝ, ℝ × aW) (𝓡 n) ∞ v q.2) :
    Qz ℝ ∞ (fun w : ℝ × (ℝ × aW) =>
      aE9 (F.metric w.1) r
        (fun z => v (w.2.1, z)) w.2.2) q := by
  exact ((contDiffAt_const.mul (oul F ht hv 0 0)).add
    (contDiffAt_const.mul (oul F ht hv 1 1))).div_const 2
theorem ud4
    (F : bY n M (Icc a b)) (r : ℝ) {v : ℝ × aW → M}
    {t : ℝ} (ht : t ∈ Ioo a b) (p : aW)
    (hv : ContMDiffAt 𝓘(ℝ, ℝ × aW) (𝓡 n) ∞ v (0, p)) :
    let d := mfderiv (𝓡 2) (𝓡 n) (fun z => v (0, z)) p
    HasDerivAt (fun s => aE9 (F.metric (t + s)) r
        (fun z => v (s, z)) p)
      (deriv (fun s => aE9 (F.metric t) r
          (fun z => v (s, z)) p) 0 -
        r * (F.connection t).e4 (v (0, p))
          (d (EuclideanSpace.basisFun (Fin 2) ℝ 0))
          (d (EuclideanSpace.basisFun (Fin 2) ℝ 0)) -
        r⁻¹ * (F.connection t).e4 (v (0, p))
          (d (EuclideanSpace.basisFun (Fin 2) ℝ 1))
          (d (EuclideanSpace.basisFun (Fin 2) ℝ 1))) 0 := by
  let E := fun q : ℝ × (ℝ × aW) =>
    aE9 (F.metric q.1) r (fun z => v (q.2.1, z)) q.2.2
  let d := mfderiv (𝓡 2) (𝓡 n) (fun z => v (0, z)) p
  let u := fun i : Fin 2 => d (EuclideanSpace.basisFun (Fin 2) ℝ i)
  let R := fun i : Fin 2 => (F.connection t).e4 (v (0, p)) (u i) (u i)
  have hE := (ud3 F r
    (q := (t, (0, p))) ht hv).differentiableAt (by simp)
  have d7 := hE.hasFDerivAt.comp_hasDerivAt (l := E)
    (f := fun s : ℝ => (s, ((0 : ℝ), p))) t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t ((0 : ℝ), p)))
  have hmap := hE.hasFDerivAt.comp_hasDerivAt (l := E)
    (f := fun s : ℝ => (t, (s, p))) 0
    ((hasDerivAt_const 0 t).prodMk ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 p)))
  have hE0 : HasFDerivAt E (fderiv ℝ E (t, (0, p))) (t + 0, (0, p)) := by
    simpa only [add_zero] using hE.hasFDerivAt
  have hdiag := hE0.comp_hasDerivAt (l := E)
    (f := fun s : ℝ => (t + s, (s, p))) 0
    (((hasDerivAt_id 0).const_add t).prodMk
      ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 p)))
  have awc (i : Fin 2) : HasDerivAt
      (fun s => (F.metric s).inner (v (0, p)) (u i) (u i)) (-2 * R i) t :=
    (F.equation t (Ioo_subset_Icc_self ht) (v (0, p)) (u i) (u i)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  have aMg : HasDerivAt (fun s => E (s, (0, p)))
      (-r * R 0 - r⁻¹ * R 1) t := by
    have h := (((awc 0).const_mul r).add ((awc 1).const_mul r⁻¹)).div_const 2
    convert! h using 1
    ring
  have ud5 : fderiv ℝ E (t, (0, p)) (1, (0, 0)) =
      -r * R 0 - r⁻¹ * R 1 := d7.unique aMg
  have ud6 : fderiv ℝ E (t, (0, p)) (0, (1, 0)) =
      deriv (fun s => aE9 (F.metric t) r
        (fun z => v (s, z)) p) 0 := hmap.deriv.symm
  change HasDerivAt (fun s => E (t + s, (s, p)))
    (deriv (fun s => aE9 (F.metric t) r
      (fun z => v (s, z)) p) 0 - r * R 0 - r⁻¹ * R 1) 0
  apply hdiag.congr_deriv
  rw [show ((1 : ℝ), ((1 : ℝ), (0 : aW))) =
    (1, (0, 0)) + (0, (1, 0)) by simp, map_add, ud5, ud6]
  ring
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace PoincareMT
open Proofs.lT Poincare.Analysis.Sobolev.Weak
variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => ball (0 : aW) 1
local notation "K" => closedBall (0 : aW) 1
local notation "mu" => volume.restrict S
theorem uoP
    (u : aW → E) (V : Fin 2 → aW → E)
    (hu : MemLp u 2 mu) (hV : ∀ i, MemLp (V i) 2 mu)
    (hw : ∀ i b, aaK i (fun p => V i p b) (fun p => u p b) S)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∃ r ∈ Ioo t 1, ∀ (phi : aW → ℝ), Qj ℝ 1 phi → ∀ i : Fin 2,
      (∫ p in ball (0 : aW) r, phi p • V i p) +
        (∫ p in ball (0 : aW) r,
          fderiv ℝ phi p (EuclideanSpace.single i 1) • u p) =
        r • ∫ x in Icc (-Real.pi) Real.pi,
          lO x i • (phi (r • lO x) • u (r • lO x)) := by
  let rho := (t + 1) / 2
  have jD : 0 < rho := by dsimp only [rho]; linarith
  have uoQ : t < rho := by dsimp only [rho]; linarith
  have bK3 : rho < 1 := by dsimp only [rho]; linarith
  have hKO : closedBall (0 : aW) rho ⊆ S :=
    closedBall_subset_ball bK3
  have hg := h7E isOpen_ball 0 jD hKO u V hu hV hw
  let delta := (rho - t) / (2 * rho)
  have hd : 0 < delta := div_pos (sub_pos.mpr uoQ) (by positivity)
  have hd1 : delta ≤ 1 := (div_le_one (by positivity : 0 < 2 * rho)).mpr (by linarith)
  have hsub : Ioo (0 : ℝ) delta ⊆ Icc (0 : ℝ) 1 :=
    fun _ hs => ⟨hs.1.le, hs.2.le.trans hd1⟩
  obtain ⟨s, hs, alh⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (show volume (Ioo (0 : ℝ) delta) ≠ 0 by
      rw [Real.volume_Ioo, sub_zero]
      exact (ENNReal.ofReal_pos.mpr hd).ne')
    (ae_restrict_of_ae_restrict_of_subset hsub hg)
  let r := rho * Real.exp (-s)
  have hrs : t < r := by
    have hsd : 2 * rho * s < rho - t := by
      have hh := (lt_div_iff₀ (show 0 < 2 * rho by positivity)).mp hs.2
      nlinarith
    have hexp := Real.add_one_le_exp (-s)
    dsimp only [r]
    nlinarith
  have hr1 : r < 1 := (mul_le_of_le_one_right jD.le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.1.le))).trans_lt bK3
  refine ⟨r, ⟨hrs, hr1⟩, ?_⟩
  intro phi jw i
  have h := alh phi jw i
  change (∫ p in closedBall (0 : aW) r, phi p • V i p) +
    (∫ p in closedBall (0 : aW) r,
      fderiv ℝ phi p (EuclideanSpace.single i 1) • u p) =
      r • ∫ x in Icc (0 : ℝ) c9,
        lO (x - Real.pi) i •
          (phi (0 + r • lO (x - Real.pi)) • u (0 + r • lO (x - Real.pi))) at h
  simp only [zero_add] at h
  rw [← jvl (fun x => lO x i •
    (phi (r • lO x) • u (r • lO x)))] at h
  rw [setIntegral_congr_set (q6.cYd volume (0 : aW) r),
    setIntegral_congr_set (q6.cYd volume (0 : aW) r)]
  exact h
theorem oyB
    {r : ℕ → ℝ} (hr : ∀ j, r j ≤ 1) (hlim : Tendsto r atTop (𝓝 1))
    {f : aW → E} (hf : IntegrableOn f S volume) :
    Tendsto (fun j => ∫ p in ball (0 : aW) (r j), f p) atTop (𝓝 (∫ p in S, f p)) := by
  have hcover : AECover mu atTop (fun j => ball (0 : aW) (r j)) := {
    ae_eventually_mem := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with p hp
      exact hlim.eventually (eventually_gt_nhds hp)
    measurableSet := fun _ => measurableSet_ball }
  have h := hcover.integral_tendsto_of_countably_generated hf
  have arT (j : ℕ) : (mu).restrict (ball (0 : aW) (r j)) =
      volume.restrict (ball (0 : aW) (r j)) :=
    Measure.restrict_restrict_of_subset (ball_subset_ball (hr j))
  simpa only [arT] using h
theorem uoR
    {r : ℕ → ℝ} (hlim : Tendsto r atTop (𝓝 1)) :
    TendstoUniformly (fun j t => r j • lO t) lO atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro epsilon hepsilon
  filter_upwards [hlim.eventually (Metric.ball_mem_nhds (1 : ℝ) hepsilon)] with j hj
  intro t
  have heq : dist (lO t) (r j • lO t) = dist (r j) 1 := by
    have hs : lO t - r j • lO t = (1 - r j) • lO t := by
      rw [sub_smul, one_smul]
    rw [dist_eq_norm, hs, norm_smul,
      amC, mul_one, Real.norm_eq_abs, Real.dist_eq, abs_sub_comm]
  exact heq.trans_lt hj
set_option maxHeartbeats 800000 in
theorem uoS
    (u : aW → E) (V : Fin 2 → aW → E)
    (hu : MemLp u 2 mu) (hV : ∀ i, MemLp (V i) 2 mu)
    (hw : ∀ i b, aaK i (fun p => V i p b) (fun p => u p b) S)
    (hc : Qh u K) (phi : aW → ℝ) (jw : Qj ℝ 1 phi) (i : Fin 2) :
    (∫ p in S, phi p • V i p) +
      (∫ p in S, fderiv ℝ phi p (EuclideanSpace.single i 1) • u p) =
      ∫ t in Icc (-Real.pi) Real.pi,
        lO t i • (phi (lO t) • u (lO t)) := by
  have oyC (j : ℕ) : 0 ≤ 1 - (1 / 2 : ℝ) ^ j :=
    sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  have uoT (j : ℕ) : 1 - (1 / 2 : ℝ) ^ j < 1 :=
    sub_lt_self _ (pow_pos (by norm_num) _)
  choose r hr alh using fun j =>
    uoP u V hu hV hw (oyC j) (uoT j)
  have hr0 (j : ℕ) : 0 ≤ r j := (oyC j).trans (hr j).1.le
  have hr1 (j : ℕ) : r j ≤ 1 := (hr j).2.le
  have ap3 : Tendsto (fun j : ℕ => 1 - (1 / 2 : ℝ) ^ j) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  have bOW : Tendsto r atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le ap3 tendsto_const_nhds
      (fun j => (hr j).1.le) hr1
  let azE := fun p => fderiv ℝ phi p (EuclideanSpace.single i 1)
  have hdc : Continuous azE := (jw.continuous_fderiv (by simp)).clm_apply continuous_const
  have hp : MemLp phi 2 mu := by
    apply (memLp_two_iff_integrable_sq_norm jw.continuous.aestronglyMeasurable).mpr
    exact (jw.continuous.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : aW) 1) |>.mono_set ball_subset_closedBall
  have hdp : MemLp azE 2 mu := by
    apply (memLp_two_iff_integrable_sq_norm hdc.aestronglyMeasurable).mpr
    exact (hdc.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : aW) 1) |>.mono_set ball_subset_closedBall
  have hInt {f : aW → ℝ} {v : aW → E} (hf : MemLp f 2 mu) (hv : MemLp v 2 mu) :
      Integrable (fun p => f p • v p) mu := by
    apply (hf.norm.integrable_mul hv.norm).mono'
      (hf.aestronglyMeasurable.smul hv.aestronglyMeasurable)
    exact Eventually.of_forall (fun p => (norm_smul (f p) (v p)).le)
  have hleft := (oyB hr1 bOW (hInt hp (hV i))).add
    (oyB hr1 bOW (hInt hdp hu))
  let G := fun p => phi p • u p
  have hGc : Qh G K := jw.continuous.continuousOn.smul hc
  have uoU := (isCompact_closedBall (0 : aW) 1).uniformContinuousOn_of_continuous hGc
  have hmap (j : ℕ) (t : ℝ) : r j • lO t ∈ K := by
    rw [mem_closedBall, dist_zero_right, norm_smul, amC, mul_one,
      Real.norm_of_nonneg (hr0 j)]
    exact hr1 j
  have hangle (t : ℝ) : lO t ∈ K := by
    simp only [mem_closedBall, dist_zero_right, amC, le_refl]
  have jpk : TendstoUniformlyOn (fun j t => G (r j • lO t))
      (fun t => G (lO t)) atTop (Icc (-Real.pi) Real.pi) :=
    uoU.comp_tendstoUniformlyOn_eventually
      (Eventually.of_forall fun j t _ => hmap j t) (fun t _ => hangle t)
      (uoR bOW).tendstoUniformlyOn
  have uoV (j : ℕ) : Qh (fun t => G (r j • lO t))
      (Icc (-Real.pi) Real.pi) :=
    hGc.comp (aDi.continuous.const_smul (r j)).continuousOn
      (fun t _ => hmap j t)
  have aiL : Qc (fun t : ℝ => lO t i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp aDi.continuous
  have hright := bOW.smul (k8R
    (neg_le_self Real.pi_pos.le) uoV jpk (fun t => lO t i) aiL.continuousOn)
  simp only [one_smul] at hright
  exact tendsto_nhds_unique hleft
    (hright.congr' (Eventually.of_forall fun j => (alh j phi jw i).symm))
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PoincareMT
local notation "S" => interior pJ
theorem aZJ (p : aW) :
    p ∈ S ↔ 0 < p 0 ∧ p 0 < c9 ∧ 0 < p 1 ∧ p 1 < 1 := by
  let h : aW ≃ₜ ℝ × ℝ :=
    (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).trans (Homeomorph.finTwoArrow (X := ℝ))
  have hdom : pJ = h ⁻¹' (Icc (0 : ℝ) c9 ×ˢ Icc (0 : ℝ) 1) := by
    ext q
    change (0 ≤ q 0 ∧ q 0 ≤ c9 ∧ 0 ≤ q 1 ∧ q 1 ≤ 1) ↔
      (0 ≤ q 0 ∧ q 0 ≤ c9) ∧ (0 ≤ q 1 ∧ q 1 ≤ 1)
    tauto
  rw [hdom, ← h.preimage_interior, interior_prod_eq, interior_Icc, interior_Icc]
  change ((0 < p 0 ∧ p 0 < c9) ∧ (0 < p 1 ∧ p 1 < 1)) ↔ _
  tauto
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set MeasureTheory Topology
open scoped Topology ENNReal
namespace PoincareMT.amP
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  {e : M → Qa ℝ (Fin m)} {c0 c1 : ℝ → M}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
theorem fKq
    (A : amP (n := n) e c0 c1)
    (Q : M → E →L[ℝ] E →L[ℝ] ℝ) (hQ : Qc Q)
    (hei : IsEmbedding e) {K : ℝ} (hb : ∀ q, ‖Q q‖ ≤ K) (i j : Fin 2) :
    IntegrableOn (fun p => Q (A.map p) (A.column i p) (A.column j p)) S volume := by
  have hcoef := hQ.comp_aestronglyMeasurable (A.h7G hei)
  have heval : Qc (fun q : ((E →L[ℝ] E →L[ℝ] ℝ) × E) × E =>
      q.1.1 q.1.2 q.2) :=
    (continuous_fst.fst.clm_apply continuous_fst.snd).clm_apply continuous_snd
  have hm := heval.comp_aestronglyMeasurable
    ((hcoef.prodMk (Lp.aestronglyMeasurable (A.column i))).prodMk
      (Lp.aestronglyMeasurable (A.column j)))
  have hprod : Integrable (fun p => ‖A.column i p‖ * ‖A.column j p‖) mu := by
    apply memLp_one_iff_integrable.mp
    convert! (show MemLp ((fun p => ‖A.column i p‖) * fun p => ‖A.column j p‖) 1 mu from
      (Lp.memLp (A.column j)).norm.mul (Lp.memLp (A.column i)).norm) using 1
  apply (hprod.const_mul K).mono' hm
  filter_upwards [] with p
  calc
    ‖Q (A.map p) (A.column i p) (A.column j p)‖ ≤
        ‖Q (A.map p)‖ * ‖A.column i p‖ * ‖A.column j p‖ :=
      (Q (A.map p)).le_opNorm₂ _ _
    _ ≤ K * (‖A.column i p‖ * ‖A.column j p‖) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (hb _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
end PoincareMT.amP
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace PoincareMT
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
local notation "e0" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e1" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
theorem usI
    (u : aW → ℝ) (V : Fin 2 → aW → ℝ) (b : ℝ → ℝ)
    (eNc : ∀ phi : aW → ℝ, Qj ℝ 1 phi →
      (∀ s : ℝ, phi (g8 0 s) = 0) →
      (∀ s : ℝ, phi (g8 c9 s) = 0) →
      (∫ p in S, phi p * V 0 p) + (∫ p in S, fderiv ℝ phi p e0 * u p) = 0)
    (csY : ∀ phi : aW → ℝ, Qj ℝ 1 phi →
      (∀ x : ℝ, phi (g8 x 1) = 0) →
      (∫ p in S, phi p * V 1 p) + (∫ p in S, fderiv ℝ phi p e1 * u p) =
        -(∫ x in Icc (0 : ℝ) c9, phi (g8 x 0) * b x))
    (eta : aW → ℝ) (jh : Qj ℝ ∞ eta)
    (hleft : ∀ s : ℝ, fderiv ℝ eta (g8 0 s) e1 = 0)
    (hright : ∀ s : ℝ, fderiv ℝ eta (g8 c9 s) e1 = 0)
    (htop : ∀ x : ℝ, fderiv ℝ eta (g8 x 1) e0 = 0) :
    (∫ x in Icc (0 : ℝ) c9, fderiv ℝ eta (g8 x 0) e0 * b x) =
      (∫ p in S, fderiv ℝ eta p e1 * V 0 p) -
        ∫ p in S, fderiv ℝ eta p e0 * V 1 p := by
  let d : Fin 2 → aW → ℝ := fun i p =>
    fderiv ℝ eta p (EuclideanSpace.single i 1)
  have hd (i : Fin 2) : Qj ℝ 1 (d i) :=
    (jh.fderiv_right (m := 1) (by norm_cast : (1 : ℕ∞ω) + 1 ≤ ∞)).clm_apply
      contDiff_const
  have hfd (p : aW) : Qm ℝ (fderiv ℝ eta) p :=
    ((jh.contDiffAt).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hswap (p : aW) : fderiv ℝ (d 1) p e0 = fderiv ℝ (d 0) p e1 := by
    have hsymm := (jh.contDiffAt (x := p)).isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.mpr le_top) e0 e1
    change fderiv ℝ (fderiv ℝ eta) p e0 e1 =
      fderiv ℝ (fderiv ℝ eta) p e1 e0 at hsymm
    dsimp only [d]
    rw [fderiv_clm_apply (hfd p) (differentiableAt_const e1),
      fderiv_clm_apply (hfd p) (differentiableAt_const e0)]
    simpa using hsymm
  have h0 := eNc (d 1) (hd 1) hleft hright
  have h1 := csY (d 0) (hd 0) htop
  simp only [hswap] at h0
  change (∫ x in Icc (0 : ℝ) c9, d 0 (g8 x 0) * b x) =
    (∫ p in S, d 1 p * V 0 p) - ∫ p in S, d 0 p * V 1 p
  linarith
theorem usJ
    (u : aW → ℝ) (V : Fin 2 → aW → ℝ) (b : ℝ → ℝ)
    (hV : ∀ i, MemLp (V i) 2 mu)
    (eNc : ∀ phi : aW → ℝ, Qj ℝ 1 phi →
      (∀ s : ℝ, phi (g8 0 s) = 0) →
      (∀ s : ℝ, phi (g8 c9 s) = 0) →
      (∫ p in S, phi p * V 0 p) + (∫ p in S, fderiv ℝ phi p e0 * u p) = 0)
    (csY : ∀ phi : aW → ℝ, Qj ℝ 1 phi →
      (∀ x : ℝ, phi (g8 x 1) = 0) →
      (∫ p in S, phi p * V 1 p) + (∫ p in S, fderiv ℝ phi p e1 * u p) =
        -(∫ x in Icc (0 : ℝ) c9, phi (g8 x 0) * b x))
    (eta : aW → ℝ) (jh : Qj ℝ ∞ eta)
    (hleft : ∀ s : ℝ, fderiv ℝ eta (g8 0 s) e1 = 0)
    (hright : ∀ s : ℝ, fderiv ℝ eta (g8 c9 s) e1 = 0)
    (htop : ∀ x : ℝ, fderiv ℝ eta (g8 x 1) e0 = 0) :
    (∫ x in Icc (0 : ℝ) c9, fderiv ℝ eta (g8 x 0) e0 * b x) ^ 2 ≤
      2 * ((∫ p in S, (fderiv ℝ eta p e0) ^ 2) +
        ∫ p in S, (fderiv ℝ eta p e1) ^ 2) *
        ((∫ p in S, (V 0 p) ^ 2) + ∫ p in S, (V 1 p) ^ 2) := by
  have hd (i : Fin 2) : MemLp (fun p =>
      fderiv ℝ eta p (EuclideanSpace.single i 1)) 2 mu := by
    have hc : Qc (fun p => fderiv ℝ eta p (EuclideanSpace.single i 1)) :=
      (jh.continuous_fderiv (by simp)).clm_apply continuous_const
    apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
    exact (hc.pow 2).continuousOn.integrableOn_compact
      aR3 |>.mono_set interior_subset
  rw [usI u V b eNc csY eta jh hleft hright htop]
  have h0 := agK.dPO (hd 1) (hV 0)
  have h1 := agK.dPO (hd 0) (hV 1)
  have hn (f : aW → ℝ) : 0 ≤ ∫ p in S, f p ^ 2 :=
    integral_nonneg (fun p => sq_nonneg _)
  nlinarith [sq_nonneg ((∫ p in S, fderiv ℝ eta p e1 * V 0 p) +
    ∫ p in S, fderiv ℝ eta p e0 * V 1 p),
    mul_nonneg (hn (fun p => fderiv ℝ eta p e0)) (hn (V 0)),
    mul_nonneg (hn (fun p => fderiv ℝ eta p e1)) (hn (V 1))]
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PoincareMT.M64
theorem ozw
    (f : ℕ → ℝ → ℝ) (hmono : ∀ j, Monotone (f j))
    (hbounded : ∀ x : ℝ, ∃ lo hi : ℝ, ∀ j, f j x ∈ Icc lo hi) :
    ∃ (k : ℕ → ℕ) (L : ℝ → ℝ), StrictMono k ∧ Monotone L ∧
      (∀ x, L x = liminf (fun j => f (k j) x) atTop) ∧
      (∀ x, ContinuousAt L x → Tendsto (fun j => f (k j) x) atTop (𝓝 (L x))) ∧
      ∀ᵐ x ∂volume, Tendsto (fun j => f (k j) x) atTop (𝓝 (L x)) := by
  classical
  choose lo hi hb using hbounded
  let X := (q : ℚ) → Icc (lo q) (hi q)
  let v : ℕ → X := fun j q => ⟨f j q, hb q j⟩
  obtain ⟨w, k, hk, hw⟩ := CompactSpace.tendsto_subseq v
  let L : ℝ → ℝ := fun x => liminf (fun j => f (k j) x) atTop
  have hbelow (x : ℝ) : IsBoundedUnder (· ≥ ·) atTop (fun j => f (k j) x) :=
    isBoundedUnder_of ⟨lo x, fun j => (hb x (k j)).1⟩
  have habove (x : ℝ) : IsBoundedUnder (· ≤ ·) atTop (fun j => f (k j) x) :=
    isBoundedUnder_of ⟨hi x, fun j => (hb x (k j)).2⟩
  have hL : Monotone L := by
    intro x y hxy
    exact liminf_le_liminf (Eventually.of_forall fun j => hmono (k j) hxy)
      (hbelow x) (habove y).isCobounded_ge
  have d5D (q : ℚ) : Tendsto (fun j => f (k j) q) atTop (𝓝 (L q)) := by
    have hq : Tendsto (fun j => f (k j) q) atTop (𝓝 ((w q : Icc (lo q) (hi q)) : ℝ)) :=
      (continuous_subtype_val.tendsto (w q)).comp ((tendsto_pi_nhds.mp hw) q)
    have hlim : L q = (w q : ℝ) := hq.liminf_eq
    rwa [hlim]
  have djy (x : ℝ) (hc : ContinuousAt L x) :
      Tendsto (fun j => f (k j) x) atTop (𝓝 (L x)) := by
    apply tendsto_order.mpr
    constructor
    · intro y hy
      obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ :=
        mem_nhds_iff_exists_Ioo_subset.mp (hc (Ioi_mem_nhds hy))
      obtain ⟨q, hlq, hqx⟩ := exists_rat_btwn hl
      have hyq : y < L q := hsub ⟨hlq, hqx.trans hu⟩
      filter_upwards [(d5D q) (Ioi_mem_nhds hyq)] with j hj
      exact hj.trans_le (hmono (k j) hqx.le)
    · intro y hy
      obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ :=
        mem_nhds_iff_exists_Ioo_subset.mp (hc (Iio_mem_nhds hy))
      obtain ⟨q, hxq, hqu⟩ := exists_rat_btwn hu
      have hqy : L q < y := hsub ⟨hl.trans hxq, hqu⟩
      filter_upwards [(d5D q) (Iio_mem_nhds hqy)] with j hj
      exact (hmono (k j) hxq.le).trans_lt hj
  refine ⟨k, L, hk, hL, fun _ => rfl, djy, ?_⟩
  have afe : ∀ᵐ x ∂volume, ContinuousAt L x := by
    rw [ae_iff]
    exact hL.countable_not_continuousAt.measure_zero volume
  filter_upwards [afe] with x hx
  exact djy x hx
end PoincareMT.M64
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT.M64
open Poincare.Analysis.Sobolev.bgM
theorem k9F
    {H F : Type*} [Qo H] [Qw ℝ H]
    [Qo F] [Qw ℝ F]
    {u v : ℕ → H} {U V : H} (hu : aLL u U) (hv : aLL v V)
    (A B : H →L[ℝ] F) {c : ℕ → F} {c0 : F} (hc : Tendsto c atTop (𝓝 c0))
    (hseq : ∀ j, A (v j) + B (u j) = c j) : A V + B U = c0 := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
  intro L
  have hleft := (hv (L.comp A)).add (hu (L.comp B))
  have hright := (L.continuous.tendsto c0).comp hc
  have heq (j : ℕ) : L (A (v j)) + L (B (u j)) = L (c j) := by
    rw [← map_add, hseq]
  have bN6 : Tendsto (fun j => L (A (v j)) + L (B (u j))) atTop (𝓝 (L c0)) := by
    simpa only [heq, Function.comp_def] using hright
  simpa only [ContinuousLinearMap.comp_apply, map_add] using
    tendsto_nhds_unique hleft bN6
variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
local notation "nu" => volume.restrict (Icc (0 : ℝ) c9)
theorem urA
    {u v : ℕ → Lp E 2 mu} {U V : Lp E 2 mu}
    (hu : aLL u U) (hv : aLL v V) (i : Fin 2)
    (phi : aW → ℝ) (jw : Qj ℝ 1 phi)
    {c : ℕ → E} {c0 : E} (hc : Tendsto c atTop (𝓝 c0))
    (hseq : ∀ j, (∫ p in S, phi p • v j p) +
      (∫ p in S, fderiv ℝ phi p (EuclideanSpace.single i 1) • u j p) = c j) :
    (∫ p in S, phi p • V p) +
      (∫ p in S, fderiv ℝ phi p (EuclideanSpace.single i 1) • U p) = c0 := by
  let azE : aW → ℝ := fun p => fderiv ℝ phi p (EuclideanSpace.single i 1)
  have hp : MemLp phi 2 mu := by
    apply (memLp_two_iff_integrable_sq jw.continuous.aestronglyMeasurable).mpr
    exact (jw.continuous.pow 2).continuousOn.integrableOn_compact
      aR3 |>.mono_set interior_subset
  have hdc : Continuous azE := (jw.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdp : MemLp azE 2 mu := by
    apply (memLp_two_iff_integrable_sq hdc.aestronglyMeasurable).mpr
    exact (hdc.pow 2).continuousOn.integrableOn_compact
      aR3 |>.mono_set interior_subset
  simpa only [dmu] using k9F hu hv
    (bqv phi hp) (bqv azE hdp) hc
    (fun j => by simpa only [dmu] using hseq j)
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT
open Poincare.Analysis.Sobolev.Weak Proofs.lT
theorem uqm
    {O : Set aW} (hO : IsOpen O)
    {u : aW → ℝ} {V : Fin 2 → aW → ℝ}
    (hu : MemLp u 2 (volume.restrict O))
    (hV : ∀ i, MemLp (V i) 2 (volume.restrict O))
    (hw : ∀ i, aaK i (V i) u O)
    (q : aW → aW) (Z : Fin 2 → aW → aW)
    (hZ : ∀ i, MemLp (Z i) 2 (volume.restrict O))
    (hq : ∀ i j, aaK i (fun p => Z i p j) (fun p => q p j) O)
    (k : ℝ) (zW : q =ᵐ[volume.restrict O] fun p => lO (k * u p)) :
    ∀ i, ∀ᵐ p ∂volume.restrict O,
      M64.jvC (q p) (Z i p) = k * V i p := by
  let C := fun x : ℝ => Real.cos (k * x)
  let S := fun x : ℝ => Real.sin (k * x)
  have hC : Qj ℝ 1 C := Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hS : Qj ℝ 1 S := Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hdC (x : ℝ) : deriv C x = -Real.sin (k * x) * k := by
    simpa only [C, mul_one, id_eq] using ((hasDerivAt_id x).const_mul k).cos.deriv
  have hdS (x : ℝ) : deriv S x = Real.cos (k * x) * k := by
    simpa only [S, mul_one, id_eq] using ((hasDerivAt_id x).const_mul k).sin.deriv
  have hK : 0 < |k| + 1 := by positivity
  have hbC (x : ℝ) : |deriv C x| ≤ |k| + 1 := by
    rw [hdC, abs_mul, abs_neg]
    have h := mul_le_mul_of_nonneg_right (Real.abs_sin_le_one (k * x)) (abs_nonneg k)
    linarith
  have hbS (x : ℝ) : |deriv S x| ≤ |k| + 1 := by
    rw [hdS, abs_mul]
    have h := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one (k * x)) (abs_nonneg k)
    linarith
  have hqC : (fun p => q p 0) =ᵐ[volume.restrict O] fun p => C (u p) := by
    filter_upwards [zW] with p hp
    rw [hp]
    rfl
  have hqS : (fun p => q p 1) =ᵐ[volume.restrict O] fun p => S (u p) := by
    filter_upwards [zW] with p hp
    rw [hp]
    rfl
  intro i
  have k9m := jvD hO hu hV hw hC hK hbC
    ((hZ i).eval_piLp 0) (bWv hqC EventuallyEq.rfl (hq i 0))
  have k9n := jvD hO hu hV hw hS hK hbS
    ((hZ i).eval_piLp 1) (bWv hqS EventuallyEq.rfl (hq i 1))
  filter_upwards [k9m, k9n, zW] with p hpC hpS hp
  unfold M64.jvC
  rw [hpC, hpS, hdC, hdS, hp]
  simp only [lO, Matrix.cons_val_zero, Matrix.cons_val_one]
  calc
    _ = k * V i p * (Real.sin (k * u p) ^ 2 + Real.cos (k * u p) ^ 2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal ContDiff
namespace PoincareMT
variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
theorem oyr {f : aW → E} {phi : aW → ℝ}
    {K : ℝ≥0} (hf : Qv K f pJ)
    (hdiff : ∀ᵐ p ∂mu, Qm ℝ f p) (jw : Qj ℝ 1 phi) (i : Fin 2) :
    IntegrableOn (fun p => phi p • fderiv ℝ f p (EuclideanSpace.single i 1)) S volume ∧
      IntegrableOn (fun p => fderiv ℝ phi p (EuclideanSpace.single i 1) • f p) S volume := by
  constructor
  · apply Integrable.of_eval_piLp
    intro b
    have hh := (jvs (guu hf b) jw i).1
    apply hh.congr
    filter_upwards [h7J hdiff i b] with p hp
    simpa only [PiLp.smul_apply, smul_eq_mul] using congrArg (fun t : ℝ => phi p * t) hp
  · apply Integrable.of_eval_piLp
    intro b
    simpa only [IntegrableOn, PiLp.smul_apply, smul_eq_mul] using
      (jvs (guu hf b) jw i).2
theorem unv
    {f : aW → E} {phi : aW → ℝ} {K : ℝ≥0}
    (hf : Qv K f pJ)
    (hdiff : ∀ᵐ p ∂mu, Qm ℝ f p) (jw : Qj ℝ 1 phi) :
    (∫ p in S, phi p • fderiv ℝ f p (EuclideanSpace.single (1 : Fin 2) 1)) +
      (∫ p in S, fderiv ℝ phi p (EuclideanSpace.single (1 : Fin 2) 1) • f p) =
      ∫ x in Icc (0 : ℝ) c9,
        phi (g8 x 1) • f (g8 x 1) -
          phi (g8 x 0) • f (g8 x 0) := by
  obtain ⟨hleft, hright⟩ := oyr hf hdiff jw 1
  have htrace (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      Qh (fun x => f (g8 x s)) (Icc (0 : ℝ) c9) :=
    hf.continuousOn.comp (k8W s).continuous.continuousOn
      (fun x hx => ⟨hx.1, hx.2, hs.1, hs.2⟩)
  have hp (s : ℝ) : Qc (fun x => phi (g8 x s)) :=
    jw.continuous.comp (k8W s).continuous
  have hb : IntegrableOn (fun x => phi (g8 x 1) • f (g8 x 1) -
      phi (g8 x 0) • f (g8 x 0)) (Icc (0 : ℝ) c9) volume :=
    (((hp 1).continuousOn.smul (htrace 1 (by norm_num))).sub
      ((hp 0).continuousOn.smul (htrace 0 (by norm_num)))).integrableOn_compact isCompact_Icc
  apply PiLp.ext
  intro b
  rw [PiLp.add_apply, eval_integral_piLp hleft.eval_piLp b,
    eval_integral_piLp hright.eval_piLp b, eval_integral_piLp hb.eval_piLp b]
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  have hc : (∫ p in S, phi p *
      fderiv ℝ (fun q => f q b) p (EuclideanSpace.single (1 : Fin 2) 1)) =
      ∫ p in S, phi p * (fderiv ℝ f p (EuclideanSpace.single (1 : Fin 2) 1)) b :=
    integral_congr_ae ((h7J hdiff 1 b).mono
      fun p hp => congrArg (fun t : ℝ => phi p * t) hp)
  rw [← hc]
  exact oys (guu hf b) jw
theorem uot
    {f : aW → E} {phi : aW → ℝ} {K : ℝ≥0}
    (hf : Qv K f pJ)
    (hdiff : ∀ᵐ p ∂mu, Qm ℝ f p) (jw : Qj ℝ 1 phi) :
    (∫ p in S, phi p • fderiv ℝ f p (EuclideanSpace.single (0 : Fin 2) 1)) +
      (∫ p in S, fderiv ℝ phi p (EuclideanSpace.single (0 : Fin 2) 1) • f p) =
      ∫ s in Icc (0 : ℝ) 1,
        phi (g8 c9 s) • f (g8 c9 s) -
          phi (g8 0 s) • f (g8 0 s) := by
  obtain ⟨hleft, hright⟩ := oyr hf hdiff jw 0
  have htrace (x : ℝ) (hx : x ∈ Icc (0 : ℝ) c9) :
      Qh (fun s => f (g8 x s)) (Icc (0 : ℝ) 1) :=
    hf.continuousOn.comp (k8V x).continuous.continuousOn
      (fun s hs => ⟨hx.1, hx.2, hs.1, hs.2⟩)
  have hp (x : ℝ) : Qc (fun s => phi (g8 x s)) :=
    jw.continuous.comp (k8V x).continuous
  have hP : 0 ≤ c9 := by unfold c9; positivity
  have hb : IntegrableOn (fun s => phi (g8 c9 s) •
      f (g8 c9 s) - phi (g8 0 s) • f (g8 0 s))
      (Icc (0 : ℝ) 1) volume :=
    (((hp c9).continuousOn.smul (htrace c9 ⟨hP, le_rfl⟩)).sub
      ((hp 0).continuousOn.smul (htrace 0 ⟨le_rfl, hP⟩))).integrableOn_compact isCompact_Icc
  apply PiLp.ext
  intro b
  rw [PiLp.add_apply, eval_integral_piLp hleft.eval_piLp b,
    eval_integral_piLp hright.eval_piLp b, eval_integral_piLp hb.eval_piLp b]
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  have hc : (∫ p in S, phi p *
      fderiv ℝ (fun q => f q b) p (EuclideanSpace.single (0 : Fin 2) 1)) =
      ∫ p in S, phi p * (fderiv ℝ f p (EuclideanSpace.single (0 : Fin 2) 1)) b :=
    integral_congr_ae ((h7J hdiff 0 b).mono
      fun p hp => congrArg (fun t : ℝ => phi p * t) hp)
  rw [← hc]
  exact oyt (guu hf b) jw
theorem unw
    {f : aW → E} {phi : aW → ℝ} {K : ℝ≥0}
    (hf : Qv K f pJ)
    (hdiff : ∀ᵐ p ∂mu, Qm ℝ f p) (jw : Qj ℝ 1 phi)
    (uou : ∀ s ∈ Icc (0 : ℝ) 1, f (g8 c9 s) = f (g8 0 s))
    (uov : ∀ s ∈ Icc (0 : ℝ) 1,
      phi (g8 c9 s) = phi (g8 0 s)) :
    (∫ p in S, phi p • fderiv ℝ f p (EuclideanSpace.single (0 : Fin 2) 1)) +
      (∫ p in S, fderiv ℝ phi p (EuclideanSpace.single (0 : Fin 2) 1) • f p) = 0 := by
  rw [uot hf hdiff jw]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [uou s hs, uov s hs, sub_self]
  rfl
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Bundle
open scoped Manifold ContDiff Topology Bundle ENNReal
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem uhL
    (g : RiemannianMetric n M) (hcompact : Qs (univ : Set M)) :
    ∃ r : ℝ, 0 < r ∧ ∃ B : ℝ, 0 ≤ B ∧ ∃ H : ℝ × (M × M) → M,
      Qe (𝓘(ℝ, ℝ).prod ((𝓡 n).prod (𝓡 n))) (𝓡 n) ∞ H
        (Ioo (-1 : ℝ) 2 ×ˢ {pq : M × M | g.edist pq.1 pq.2 < ENNReal.ofReal r}) ∧
      (∀ p q, g.edist p q ≤ ENNReal.ofReal (r / 2) →
        H (0, p, q) = p ∧ H (1, p, q) = q ∧
        (∀ t ∈ Icc (0 : ℝ) 1,
          g.cV (H (t, p, q))
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s => H (s, p, q)) t 1) =
              (g.edist p q).toReal) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ w : Qf (𝓡 n) q,
          g.cV (H (t, p, q))
            (mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 n).prod (𝓡 n))) (𝓡 n) H
              (t, p, q) (0, 0, w)) ≤ B * g.cV q w)) ∧
      (∀ p t, H (t, p, p) = p) := by
  let : Bundle.RiemannianBundle (Qf (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨r, hr, H, hH, ad5, hdiag, _⟩ :=
    u9.gq1 g hcompact
  obtain ⟨B, hB, hbound⟩ :=
    juo g hcompact hr H hH 1
  refine ⟨r, hr, B, hB, H, hH, ?_, hdiag⟩
  intro p q hpq
  have tO : g.edist p q < ENNReal.ofReal r :=
    hpq.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr (by linarith))
  obtain ⟨h0, h1, _, oM, _⟩ := ad5 p q tO
  refine ⟨h0, h1, ?_, ?_⟩
  · intro t ht
    exact oM t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · intro t ht w
    let L := mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 n).prod (𝓡 n))) (𝓡 n) H (t, p, q)
    change ‖L (0, 0, w)‖ ≤ B * ‖w‖
    by_cases hw : w = 0
    · subst w
      change ‖L 0‖ ≤ B * ‖(0 : TangentSpace (𝓡 n) q)‖
      simp
    have ar3 : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hunit : g.cV q (‖w‖⁻¹ • w) ≤ 1 := by
      change ‖‖w‖⁻¹ • w‖ ≤ 1
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ ar3.ne']
    have hb := hbound t ht p q hpq 0 (by change ‖(0 : TangentSpace (𝓡 n) p)‖ ≤ 1; simp)
      (‖w‖⁻¹ • w) hunit
    have hin : ((0 : ℝ), (0 : Qf (𝓡 n) p), ‖w‖⁻¹ • w) =
        ‖w‖⁻¹ • ((0 : ℝ), (0 : TangentSpace (𝓡 n) p), w) := by simp
    change ‖L (0, 0, ‖w‖⁻¹ • w)‖ ≤ B at hb
    rw [hin, map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm] at hb
    have hm := mul_le_mul_of_nonneg_left hb ar3.le
    rw [← mul_assoc, mul_inv_cancel₀ ar3.ne', one_mul] at hm
    simpa only [mul_comm] using hm
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology Manifold ContDiff ENNReal
namespace PoincareMT
open Poincare.Analysis.Sobolev.Weak Poincare.Analysis.Sobolev.bgM
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  [CompactSpace M] [T2Space M]
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => ball (0 : aW) 1
local notation "mu" => volume.restrict S
theorem uik
    (g : RiemannianMetric n M) (e : M → E) (he : ContMDiff (𝓡 n) (𝓡 m) 1 e)
    (yA : q6.aKE (n := n) e) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ (f : ℕ → aW → M),
      (∀ j, ContMDiff (𝓡 2) (𝓡 n) 1 (f j)) → ∀ F : aW → M,
        Continuous F → (∀ p, Tendsto (fun j => f j p) atTop (𝓝 (F p))) →
        ∀ (b : ℕ → ℝ) (B : ℝ), Tendsto b atTop (𝓝 B) →
          (∀ j, (∫ p in n7, agl g (f j) p) ≤ b j) →
          let u := fun j => e ∘ f j
          let D := fun j i p => fderiv ℝ (u j) p (EuclideanSpace.single i 1)
          ∃ (hu : ∀ j, MemLp (u j) 2 mu) (hF : MemLp (e ∘ F) 2 mu)
            (hD : ∀ j i, MemLp (D j i) 2 mu) (k : ℕ → ℕ) (W : Fin 2 → Lp E 2 mu),
            StrictMono k ∧
            Tendsto (fun j => (hu (k j)).toLp (u (k j))) atTop (𝓝 (hF.toLp (e ∘ F))) ∧
            (∀ i, aLL (fun j => (hD (k j) i).toLp (D (k j) i)) (W i)) ∧
            (∀ i, ∀ᵐ p ∂mu, W i p ∈ range (mfderiv (𝓡 n) (𝓡 m) e (F p))) ∧
            (∀ i a, aaK i (fun p => W i p a) (fun p => e (F p) a) S) ∧
            ∀ i, ‖W i‖ ^ 2 ≤ Q * B := by
  obtain ⟨Q, hQ, aPw⟩ := q6.gmM g e he
  refine ⟨Q, hQ, ?_⟩
  intro f hf F hFc hpoint b B hb zQ u D
  let : IsFiniteMeasure mu := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono ball_subset_closedBall)
      (isCompact_closedBall (0 : aW) 1).measure_lt_top⟩
  have huc (j : ℕ) : ContDiff ℝ 1 (u j) := contMDiff_iff_contDiff.mp (he.comp (hf j))
  have hDc (j : ℕ) (i : Fin 2) : Continuous (D j i) :=
    ((huc j).continuous_fderiv (by simp)).clm_apply continuous_const
  have hu (j : ℕ) : MemLp (u j) 2 mu := by
    apply (memLp_two_iff_integrable_sq_norm (huc j).continuous.aestronglyMeasurable).mpr
    exact ((huc j).continuous.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : aW) 1) |>.mono_set ball_subset_closedBall
  have hF : MemLp (e ∘ F) 2 mu := by
    apply (memLp_two_iff_integrable_sq_norm
      (he.continuous.comp hFc).aestronglyMeasurable).mpr
    exact ((he.continuous.comp hFc).norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : aW) 1) |>.mono_set ball_subset_closedBall
  have hD (j : ℕ) (i : Fin 2) : MemLp (D j i) 2 mu := by
    apply (memLp_two_iff_integrable_sq_norm (hDc j i).aestronglyMeasurable).mpr
    exact ((hDc j i).norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : aW) 1) |>.mono_set ball_subset_closedBall
  have hDi (j : ℕ) (i : Fin 2) : IntegrableOn (fun p => ‖D j i p‖ ^ 2) S volume :=
    (memLp_two_iff_integrable_sq_norm (hDc j i).aestronglyMeasurable).mp (hD j i)
  have fer (j : ℕ) (i : Fin 2) : (∫ p in S, ‖D j i p‖ ^ 2) ≤ Q * b j := by
    have hEi : IntegrableOn (agl g (f j)) n7 volume :=
      (gmx g (hf j)).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : aW) 1)
    calc
      _ ≤ ∫ p in S, Q * agl g (f j) p := by
        apply integral_mono (hDi j i) ((hEi.mono_set ball_subset_closedBall).const_mul Q)
        intro p
        simpa only [D, u, EuclideanSpace.basisFun_apply] using aPw (f j) (hf j) p i
      _ = Q * ∫ p in S, agl g (f j) p := integral_const_mul _ _
      _ ≤ Q * ∫ p in n7, agl g (f j) p :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_set hEi
          (Eventually.of_forall (ckr g (f j)))
          (Eventually.of_forall fun p hp => ball_subset_closedBall hp)) hQ
      _ ≤ Q * b j := mul_le_mul_of_nonneg_left (zQ j) hQ
  obtain ⟨R, hR⟩ := hb.cauchySeq.isBounded_range.exists_norm_le
  have hbR (j : ℕ) : b j ≤ max R 0 :=
    (le_abs_self _).trans ((hR _ (mem_range_self j)).trans (le_max_left _ _))
  obtain ⟨k, W, hk, aaj⟩ := uh0 D hD
    (fun j i => (fer j i).trans (mul_le_mul_of_nonneg_left (hbR j) hQ))
  obtain ⟨A, hA⟩ := (isCompact_range he.continuous).isBounded.exists_norm_le
  have uip (j : ℕ) (p : aW) : ‖u j p‖ ≤ max A 0 :=
    (hA _ (mem_range_self (f j p))).trans (le_max_left _ _)
  have awx := uhY u (e ∘ F) hu hF
    (le_max_right A 0) uip (Eventually.of_forall fun p =>
      (he.continuous.tendsto (F p)).comp (hpoint p))
  have ov0 := awx.comp hk.tendsto_atTop
  have uiq : aLL (fun j => (hu (k j)).toLp (u (k j))) (hF.toLp (e ∘ F)) :=
    fun L => (L.continuous.tendsto _).comp ov0
  have azZ (j : ℕ) (i : Fin 2) (p : aW) :
      D j i p ∈ range (mfderiv (𝓡 n) (𝓡 m) e (f j p)) := by
    refine ⟨mfderiv (𝓡 2) (𝓡 n) (f j) p (EuclideanSpace.single i 1), ?_⟩
    have hc := mfderiv_comp p (he.mdifferentiable (by simp) _)
      ((hf j).mdifferentiable (by simp) _)
    have hd := congrArg (fun L => L (EuclideanSpace.single i 1)) hc
    rw [mfderiv_eq_fderiv] at hd
    exact hd.symm
  refine ⟨hu, hF, hD, k, W, hk, ov0, aaj, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨P, K, hP, hK, c8f, hfix, hrange⟩ :=
      ov1 e he yA
    let Rj := fun j p => ContinuousLinearMap.id ℝ E - P (f (k j) p)
    let R0 := fun p => ContinuousLinearMap.id ℝ E - P (F p)
    have hRj (j : ℕ) : AEStronglyMeasurable (Rj j) mu :=
      (continuous_const.sub (hP.comp (hf (k j)).continuous)).aestronglyMeasurable
    have hRb (j : ℕ) : ∀ᵐ p ∂mu, ‖Rj j p‖ ≤ 1 + K := Eventually.of_forall fun p =>
      (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le (c8f _))
    have dPm : ∀ᵐ p ∂mu, Tendsto (fun j => Rj j p) atTop (𝓝 (R0 p)) :=
      Eventually.of_forall fun p => tendsto_const_nhds.sub
        ((hP.tendsto (F p)).comp ((hpoint p).comp hk.tendsto_atTop))
    have hz (j : ℕ) : ∀ᵐ p ∂mu, Rj j p ((hD (k j) i).toLp (D (k j) i) p) = 0 := by
      filter_upwards [(hD (k j) i).coeFn_toLp] with p hp
      rw [hp]
      obtain ⟨v, hv⟩ := azZ (k j) i p
      change D (k j) i p - P (f (k j) p) (D (k j) i p) = 0
      rw [← hv, hfix, sub_self]
    have g6G := ouZ Rj R0 hRj (by positivity : 0 ≤ 1 + K)
      hRb dPm (aaj i) hz
    filter_upwards [g6G] with p hp
    change W i p - P (F p) (W i p) = 0 at hp
    have nT : P (F p) (W i p) = W i p := (sub_eq_zero.mp hp).symm
    simpa only [nT] using hrange (F p) (W i p)
  · intro i a
    have hseq (j : ℕ) : aaK i
        (fun p => (hD (k j) i).toLp (D (k j) i) p a)
        (fun p => (hu (k j)).toLp (u (k j)) p a) S :=
      bWv
        ((hu (k j)).coeFn_toLp.symm.mono fun p hp => congrArg (fun v : E => v a) hp)
        ((hD (k j) i).coeFn_toLp.symm.mono fun p hp => congrArg (fun v : E => v a) hp)
        (uh2 isOpen_ball (huc (k j)) i a)
    exact bWv
      (hF.coeFn_toLp.mono fun p hp => congrArg (fun v : E => v a) hp)
      EventuallyEq.rfl (uh1 uiq (aaj i) i a hseq)
  · intro i
    apply uhZ (aaj i) ((hb.comp hk.tendsto_atTop).const_mul Q)
    intro j
    calc
      _ = ∫ p in S, ‖D (k j) i p‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        simp only [real_inner_self_eq_norm_sq]
        exact integral_congr_ae ((hD (k j) i).coeFn_toLp.mono fun p hp =>
          congrArg (fun v : E => ‖v‖ ^ 2) hp)
      _ ≤ Q * b (k j) := fer (k j) i
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set MeasureTheory
open scoped Topology Manifold ContDiff ENNReal NNReal Bundle
namespace PoincareMT
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem umR [CompactSpace M]
    (g : RiemannianMetric n M) (e : M → Qa ℝ (Fin m))
    (he : Qp (𝓡 n) (𝓡 m) 1 e) :
    ∃ C : ℝ≥0, ∀ x y, edist (e x) (e y) ≤ C * g.edist x y := by
  let : Bundle.RiemannianBundle (Qf (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨B, hB, hbound⟩ := q6.jiq g e he
  let C : ℝ≥0 := ⟨B + 1, by positivity⟩
  refine ⟨C, fun x y => ?_⟩
  have hnorm (q : M) (v : Qf (𝓡 n) q) :
      (RiemannianMetric.aFI m).cV (e q)
        (mfderiv (𝓡 n) (𝓡 m) e q v) ≤ (B + 1) * g.cV q v := by
    rw [RiemannianMetric.dMG,
      ← norm_tangentSpace_vectorSpace (x := e q)]
    change ‖mfderiv (𝓡 n) (𝓡 m) e q v‖ ≤ (B + 1) * ‖v‖
    exact ((mfderiv (𝓡 n) (𝓡 m) e q).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right ((hbound q).trans (by linarith)) (norm_nonneg v))
  have hd := RiemannianMetric.d36
    g (RiemannianMetric.aFI m) he (by positivity : 0 < B + 1) hnorm x y
  rw [ENNReal.coe_nnreal_eq]
  change edist (e x) (e y) ≤ ENNReal.ofReal (B + 1) * g.edist x y
  simpa only [RiemannianMetric.epf] using hd
theorem umS [CompactSpace M]
    {g : RiemannianMetric n M} {c0 c1 : ℝ → M} (A : agw g c0 c1)
    (e : M → Qa ℝ (Fin m)) (he : Qp (𝓡 n) (𝓡 m) 1 e) :
    ∃ K : ℝ≥0, Qv K (e ∘ A.map) pJ := by
  obtain ⟨C, hC⟩ := umR g e he
  let L : ℝ≥0 := ⟨A.axD, A.aLK⟩
  refine ⟨C * L, fun x hx y hy => ?_⟩
  calc
    edist (e (A.map x)) (e (A.map y)) ≤ C * g.edist (A.map x) (A.map y) := hC _ _
    _ ≤ C * (ENNReal.ofReal A.axD * ENNReal.ofReal ‖x - y‖) := by
      gcongr
      exact A.dme ⟨x, hx⟩ ⟨y, hy⟩
    _ = (C * L : ℝ≥0) * edist x y := by
      rw [ENNReal.coe_mul, ENNReal.coe_nnreal_eq L, edist_dist, dist_eq_norm]
      exact (mul_assoc _ _ _).symm
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory Topology
open scoped Manifold
namespace PoincareMT.amP
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  {e : M → Qa ℝ (Fin m)} {c0 c1 : ℝ → M}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
theorem ug0 (A : amP (n := n) e c0 c1)
    (B : M → E →L[ℝ] E →L[ℝ] ℝ) (hB : Qc B) (hei : IsEmbedding e)
    {bound C : ℝ} (hb : ∀ q, ‖B q‖ ≤ bound)
    (atg : ∀ (q : M) (v : E), v ∈ range (mfderiv (𝓡 n) (𝓡 m) e q) →
      ‖v‖ ^ 2 ≤ C * B q v v) {K : Set aW} (hK : K ⊆ S) :
    (∫ p in K, ∑ i : Fin 2, ‖A.column i p‖ ^ 2) ≤
      2 * C * ∫ p in K,
        (B (A.map p) (A.column 0 p) (A.column 0 p) +
          B (A.map p) (A.column 1 p) (A.column 1 p)) / 2 := by
  have hcol : IntegrableOn (fun p => ∑ i : Fin 2, ‖A.column i p‖ ^ 2) S :=
    integrable_finsetSum _ (fun i _ => (Lp.memLp (A.column i)).norm.integrable_sq)
  have hEi := (A.boa B hB hei hb).mono_set hK
  rw [← integral_const_mul]
  apply integral_mono_ae (hcol.mono_set hK) (hEi.const_mul _)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hK (A.tangent 0),
    ae_restrict_of_ae_restrict_of_subset hK (A.tangent 1)] with p h0 h1
  have hsum := add_le_add (atg (A.map p) (A.column 0 p) h0)
    (atg (A.map p) (A.column 1 p) h1)
  simp only [Fin.sum_univ_two]
  nlinarith
end PoincareMT.amP
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PoincareMT
open Proofs.lT
theorem ufN
    {E : Type*} [Qo E] [Qw ℝ E]
    (a : aW) (rho : ℝ) (V : Fin 2 → aW → E) (p : aW) :
    ‖cfN a rho V p‖ ^ 2 ≤
      2 * (rho * Real.exp (-p 1)) ^ 2 *
        (‖V 0 (aWn a rho p)‖ ^ 2 +
          ‖V 1 (aWn a rho p)‖ ^ 2) := by
  let r := rho * Real.exp (-p 1)
  let t := p 0 - Real.pi
  let W := fun i => V i (aWn a rho p)
  let U := fun i => (r * aoc t i) • W i
  have hunit : ‖aoc t‖ = 1 := by
    simp [aoc, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sin_sq_add_cos_sq]
  have hcomp (i : Fin 2) : |aoc t i| ≤ 1 := by
    simpa only [Real.norm_eq_abs, hunit] using PiLp.norm_apply_le (aoc t) i
  have hnorm (i : Fin 2) : ‖U i‖ ≤ |r| * ‖W i‖ := by
    dsimp only [U]
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (abs_nonneg r) (hcomp i)) (norm_nonneg _)
  have hs (i : Fin 2) : ‖U i‖ ^ 2 ≤ r ^ 2 * ‖W i‖ ^ 2 := by
    simpa only [mul_pow, sq_abs] using
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg r) (norm_nonneg _))).mpr (hnorm i)
  have hpoint : g8 (p 0) (p 1) = p := by ext i; fin_cases i <;> rfl
  have hZ := k7F a rho V (p 0) (p 1)
  rw [hpoint] at hZ
  change cfN a rho V p = U 0 + U 1 at hZ
  rw [hZ]
  have hsum := (sq_le_sq₀ (norm_nonneg (U 0 + U 1))
    (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr (norm_add_le (U 0) (U 1))
  change ‖U 0 + U 1‖ ^ 2 ≤ 2 * r ^ 2 * (‖W 0‖ ^ 2 + ‖W 1‖ ^ 2)
  nlinarith [hs 0, hs 1, sq_nonneg (‖U 0‖ - ‖U 1‖)]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ContDiff
namespace PoincareMT
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
local notation "nu" => volume.restrict (Icc (0 : ℝ) c9)
local notation "sigma" => volume.restrict (Icc (0 : ℝ) 1)
local instance : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr
  ((measure_mono interior_subset).trans_lt aR3.measure_lt_top).ne
variable {E : Type*} [Qo E] [Qw ℝ E] [CompleteSpace E]
omit [CompleteSpace E] in
theorem gt8 {f : aW → E}
    {c : aW → ℝ} (hf : Integrable f mu) (hc : Qc c) :
    Integrable (fun p => c p • f p) mu := by
  obtain ⟨C, hC⟩ := aR3.exists_bound_of_continuousOn hc.continuousOn
  exact hf.bdd_smul C hc.aestronglyMeasurable (by
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with p hp
    exact hC p (interior_subset hp))
theorem ue3 {f : aW → E}
    {theta : ℝ → ℝ} (hf : Integrable f mu) (lX : Qc theta) :
    (∫ x in Icc (0 : ℝ) c9,
      theta x • ∫ s in Icc (0 : ℝ) 1, f (g8 x s)) =
        ∫ p in S, theta (p 0) • f p := by
  have hc : Qc (fun p : aW => theta (p 0)) :=
    lX.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  rw [fej _
    (gt8 hf hc)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => (integral_smul (theta x) _).symm
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  {e : M → Qa ℝ (Fin m)} {c0 c1 : ℝ → M}
theorem amP.ouN
    (A : amP (n := n) e c0 c1)
    (h0 : Integrable (e ∘ c0) nu) (h1 : Integrable (e ∘ c1) nu) (a b : ℝ) :
    ∀ᵐ x ∂nu, (∫ s in Icc (0 : ℝ) 1,
      b • e (A.map (g8 x s)) +
        (a + b * s) • A.column 1 (g8 x s)) =
          (a + b) • e (c1 x) - a • e (c0 x) := by
  let f := fun p : aW => b • e (A.map p) + (a + b * p 1) • A.column 1 p
  have hu : Integrable (fun p => e (A.map p)) mu := A.a5r.integrable (by norm_num)
  have hv : Integrable (A.column 1 : aW → Qa ℝ (Fin m)) mu :=
    (Lp.memLp (A.column 1)).integrable (by norm_num)
  have hc : Continuous (fun p : aW => a + b * p 1) := by fun_prop
  have hf : Integrable f mu := (hu.smul b).add (gt8 hv hc)
  have hfi := bO0.integrable_comp_of_integrable hf
  apply ae_eq_of_integral_contDiff_smul_eq hfi.integral_prod_left.locallyIntegrable
    ((h1.smul (a + b)).sub (h0.smul a)).locallyIntegrable
  intro theta lX _
  let phi := fun p : aW => theta (p 0) * (a + b * p 1)
  have a4a : ContDiff ℝ 1 theta := lX.of_le (by simp)
  have jw : Qj ℝ 1 phi :=
    (a4a.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).mul
      (contDiff_const.add (contDiff_const.mul
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff))
  have hd (p : aW) :
      fderiv ℝ phi p (EuclideanSpace.single (1 : Fin 2) 1) = theta (p 0) * b := by
    have hpoint : g8 (p 0) (p 1) = p := by ext i; fin_cases i <;> rfl
    have hcomp := (jw.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (p 1)
      (cZT (p 0) (p 1))
    rw [hpoint] at hcomp
    have aJ9 := (((hasDerivAt_id (p 1)).const_mul b).const_add a).const_mul (theta (p 0))
    exact hcomp.unique (by simpa [phi, Function.comp_def, g8] using aJ9)
  have alh := A.boundary phi jw
  simp only [hd] at alh
  change (∫ x in Icc (0 : ℝ) c9,
    theta x • ∫ s in Icc (0 : ℝ) 1, f (g8 x s)) =
      ∫ x in Icc (0 : ℝ) c9, theta x • ((a + b) • e (c1 x) - a • e (c0 x))
  rw [ue3 hf lX.continuous]
  have ue4 : Continuous (fun p : aW => theta (p 0) * b) := by fun_prop
  have hleft := gt8 hv jw.continuous
  have hright := gt8 hu ue4
  calc
    _ = (∫ p in S, phi p • A.column 1 p) +
        ∫ p in S, (theta (p 0) * b) • e (A.map p) := by
      rw [← integral_add hleft hright]
      apply integral_congr_ae
      exact Eventually.of_forall fun p => by simp only [f, phi, smul_add, mul_smul]; abel
    _ = _ := by
      rw [alh]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        simp [phi, g8, smul_sub, mul_smul]
theorem amP.ue5
    (A : amP (n := n) e c0 c1)
    (h0 : Integrable (e ∘ c0) nu) (h1 : Integrable (e ∘ c1) nu) :
    ∀ᵐ x ∂nu,
      (∫ s in Icc (0 : ℝ) 1, e (A.map (g8 x s)) +
        (s - 1) • A.column 1 (g8 x s)) = e (c0 x) ∧
      (∫ s in Icc (0 : ℝ) 1, e (A.map (g8 x s)) +
        s • A.column 1 (g8 x s)) = e (c1 x) := by
  filter_upwards [A.ouN h0 h1 (-1) 1,
    A.ouN h0 h1 0 1] with x nW apz
  constructor
  · simpa only [one_smul, one_mul, neg_add_cancel, zero_smul, neg_smul,
      sub_neg_eq_add, zero_add, show ∀ s : ℝ, -1 + s = s - 1 from fun s => by ring,
      sub_self] using nW
  · simpa only [one_smul, one_mul, zero_add, zero_smul, sub_zero] using apz
end PoincareMT
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {g : RiemannianMetric 2 Plane} (D : aO g)
theorem k76 {H : Plane → ℝ}
    (hHc : Qc H)
    (hHs : Qe (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (ab7 : ∀ x ∈ aaP, D.laplacian H x = 0)
    (hE : IntegrableOn (fun x => ‖fderiv ℝ H x‖ ^ 2) aaP)
    (hinner : ∀ x : Plane, ‖x‖ = 1 → H x = 0)
    (o9 : ∀ x : Plane, ‖x‖ = 2 → H x = 1)
    {epsilon delta : ℝ} (hepsilon : 0 < epsilon) (hdelta : 0 < delta) :
    (∃ r ∈ Ioo (1 : ℝ) 2, r - 1 < delta ∧
      |bSC D H r| < epsilon) ∧
    (∃ r ∈ Ioo (1 : ℝ) 2, 2 - r < delta ∧
      |bmD D H r - bSC D H r| < epsilon) := by
  obtain ⟨C, -, hbound⟩ := ui5 D hHc hHs ab7 hE hinner o9
  let K := C ^ 2 * gui H
  have hK : 0 ≤ K := mul_nonneg (sq_nonneg _) (integral_nonneg (fun _ => sq_nonneg _))
  have hK1 : 0 < K + 1 := by linarith
  have jh : 0 < epsilon ^ 2 / (K + 1) := div_pos (sq_pos_of_pos hepsilon) hK1
  obtain ⟨⟨r, hr, hrd, hre⟩, ⟨s, hs, hsd, hse⟩⟩ :=
    ui9 hHs hE jh hdelta
  have hEn (a : ℝ) : 0 ≤ dAr H a :=
    integral_nonneg (fun _ => sq_nonneg _)
  constructor
  · refine ⟨r, hr, hrd, ?_⟩
    have hnon : 0 ≤ (r - 1) * dAr H r :=
      mul_nonneg (sub_pos.mpr hr.1).le (hEn r)
    have cQ : ((r - 1) * dAr H r) * (K + 1) <
        epsilon ^ 2 := (lt_div_iff₀ hK1).mp hre
    have hsq : bSC D H r ^ 2 < epsilon ^ 2 := by
      have hb := (hbound r hr).1
      change bSC D H r ^ 2 ≤
        K * ((r - 1) * dAr H r) at hb
      nlinarith
    exact (sq_lt_sq₀ (abs_nonneg _) hepsilon.le).mp (by simpa only [sq_abs] using hsq)
  · refine ⟨s, hs, hsd, ?_⟩
    have hnon : 0 ≤ (2 - s) * dAr H s :=
      mul_nonneg (sub_pos.mpr hs.2).le (hEn s)
    have cQ : ((2 - s) * dAr H s) * (K + 1) <
        epsilon ^ 2 := (lt_div_iff₀ hK1).mp hse
    have hsq : (bmD D H s - bSC D H s) ^ 2 <
        epsilon ^ 2 := by
      have hb := (hbound s hs).2
      change (bmD D H s - bSC D H s) ^ 2 ≤
        K * ((2 - s) * dAr H s) at hb
      nlinarith
    exact (sq_lt_sq₀ (abs_nonneg _) hepsilon.le).mp (by simpa only [sq_abs] using hsq)
theorem owh {H : Plane → ℝ} (hHc : Qc H)
    (hHs : Qe (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (ab7 : ∀ x ∈ aaP, D.laplacian H x = 0)
    (hE : IntegrableOn (fun x => ‖fderiv ℝ H x‖ ^ 2) aaP)
    (hinner : ∀ x : Plane, ‖x‖ = 1 → H x = 0)
    (o9 : ∀ x : Plane, ‖x‖ = 2 → H x = 1)
    {r : ℝ} (hr : r ∈ Ioo (1 : ℝ) 2) :
    0 ≤ bSC D H r ∧
      bSC D H r ≤ bmD D H r := by
  constructor
  · by_contra h
    have hneg : bSC D H r < 0 := lt_of_not_ge h
    obtain ⟨⟨s, hs, hsd, hse⟩, -⟩ := k76
      D hHc hHs ab7 hE hinner o9
      (show 0 < -bSC D H r / 2 by linarith)
      (sub_pos.mpr hr.1)
    have hsr : s ≤ r := by linarith
    have hm := owi D hHs ab7 hs hr hsr
    have ha := (abs_lt.mp hse).1
    linarith
  · by_contra h
    have hpos : bmD D H r < bSC D H r := lt_of_not_ge h
    obtain ⟨-, ⟨s, hs, hsd, hse⟩⟩ := k76
      D hHc hHs ab7 hE hinner o9
      (show 0 < (bSC D H r - bmD D H r) / 2 by linarith)
      (sub_pos.mpr hr.2)
    have hrs : r ≤ s := by linarith
    have hm := owi D hHs ab7 hr hs hrs
    rw [k78 D hHs ab7 hs hr] at hse
    have ha := (abs_lt.mp hse).1
    linarith
end PoincareMT.agK
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology ContDiff Convolution NNReal
namespace PoincareMT.agK
open Poincare.Analysis.Sobolev
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
theorem uiC {rho : Plane → ℝ} {u v : Plane → E}
    {x : Plane} (jD : Qm ℝ rho x)
    (hu : Qm ℝ u x) (hv : Qm ℝ v x) (e : Plane) :
    fderiv ℝ (M40.aVn rho u v) x e = fderiv ℝ u x e +
      (fderiv ℝ rho x e) • (v x - u x) +
      rho x • (fderiv ℝ v x e - fderiv ℝ u x e) := by
  have heq : M40.aVn rho u v = fun y => u y + rho y • (v y - u y) := by
    funext y
    dsimp [M40.aVn]
    module
  rw [heq]
  change fderiv ℝ (u + rho • (v - u)) x e = _
  rw [(hu.hasFDerivAt.add (jD.hasFDerivAt.smul
    (hv.hasFDerivAt.sub hu.hasFDerivAt))).fderiv]
  simp only [add_apply, sub_apply, smul_apply, smulRight_apply, Pi.sub_apply]
  module
theorem uiD
    {u : Plane → E} {L A : ℝ≥0} (hu : Ja L u)
    {rho : Plane → ℝ} (jD : Ja A rho) (hrange : ∀ x, rho x ∈ Icc 0 1)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    Ja (L + A * L)
      (M40.aVn rho u (azq hr ⋆[lsmul ℝ ℝ, volume] u)) := by
  apply lipschitzOnWith_univ.mp
  apply M40.k7W jD.lipschitzOnWith
    (fun x _ => hrange x) hu.lipschitzOnWith
    (uiE hu (bxz hr)).lipschitzOnWith
  intro x _
  exact (juU hu hr x).trans
    (mul_le_of_le_one_right L.coe_nonneg hr1)
theorem uiF
    {u : Plane → E} {L : ℝ≥0} (hu : Ja L u)
    {rho : Plane → ℝ} (hrange : ∀ x, rho x ∈ Icc 0 1)
    {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) (hz : Tendsto r atTop (𝓝 0)) :
    TendstoUniformly (fun j => M40.aVn rho u
      (azq (hr j) ⋆[lsmul ℝ ℝ, volume] u)) u atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro eps oQ
  have hbound : Tendsto (fun j => (L : ℝ) * r j) atTop (𝓝 0) := by
    simpa only [mul_zero] using hz.const_mul (L : ℝ)
  filter_upwards [hbound.eventually (gt_mem_nhds oQ)] with j hj x
  rw [dist_comm]
  exact (M40.faA (hrange x) (juU hu (hr j) x)).trans_lt hj
theorem uiG
    {u : Plane → E} {L : ℝ≥0} (hu : Ja L u)
    {rho : Plane → ℝ} (jD : Qj ℝ ∞ rho)
    {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) (hz : Tendsto r atTop (𝓝 0)) :
    ∀ᵐ x ∂volume, ∀ i : Fin 2,
      Tendsto (fun j => fderiv ℝ (M40.aVn rho u
        (azq (hr j) ⋆[lsmul ℝ ℝ, volume] u)) x (EuclideanSpace.single i 1))
        atTop (𝓝 (fderiv ℝ u x (EuclideanSpace.single i 1))) := by
  filter_upwards [hu.ae_differentiableAt (μ := volume),
    uiH hu hr hz] with x hx hcol
  intro i
  simp_rw [uiC (jD.differentiable (by simp) x) hx
    ((k7X hu _).differentiable (by simp) x)]
  have hv := (uiI hu hr hz).tendsto_at x
  have h7i := (hv.sub_const (u x)).const_smul (fderiv ℝ rho x (EuclideanSpace.single i 1))
  have k7Y := ((hcol i).sub_const
    (fderiv ℝ u x (EuclideanSpace.single i 1))).const_smul (rho x)
  simpa only [sub_self, smul_zero, add_zero] using
    (tendsto_const_nhds.add h7i).add k7Y
theorem uiJ
    {u : Plane → E} {L : ℝ≥0} (hu : Ja L u)
    {rho : Plane → ℝ} (jD : Qj ℝ ∞ rho)
    {r : ℝ} (hr : 0 < r) {x : Plane} (hx : Qz ℝ 1 u x) :
    Qz ℝ 1 (M40.aVn rho u
      (azq hr ⋆[lsmul ℝ ℝ, volume] u)) x := by
  exact ((jD.contDiffAt.of_le (by simp)).smul
    ((k7X hu hr).contDiffAt.of_le (by simp))).add
    ((contDiffAt_const.sub (jD.contDiffAt.of_le (by simp))).smul hx)
theorem uiK
    {u : Plane → E} {L : ℝ≥0} (hu : Ja L u)
    {rho : Plane → ℝ} {r : ℝ} (hr : 0 < r) {x : Plane}
    (hx : rho =ᶠ[𝓝 x] 1) :
    Qz ℝ ∞ (M40.aVn rho u
      (azq hr ⋆[lsmul ℝ ℝ, volume] u)) x := by
  apply (k7X hu hr).contDiffAt.congr_of_eventuallyEq
  filter_upwards [hx] with y hy
  exact M40.ov8 hy
theorem uiL
    (u : Plane → E) (rho : Plane → ℝ) {r : ℝ} (hr : 0 < r) {x : Plane}
    (hx : x ∉ tsupport rho) :
    M40.aVn rho u (azq hr ⋆[lsmul ℝ ℝ, volume] u) =ᶠ[𝓝 x] u := by
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
  exact M40.ov9 hy
end PoincareMT.agK
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Topology Manifold ContDiff
namespace PoincareMT.amP
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  {e : M → Qa ℝ (Fin m)} {c0 c1 : ℝ → M}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
def anI (B : M → E →L[ℝ] E →L[ℝ] ℝ) (r : ℝ)
    (A : amP (n := n) e c0 c1) : ℝ :=
  ∫ p in S, (r * B (A.map p) (A.column 0 p) (A.column 0 p) +
    r⁻¹ * B (A.map p) (A.column 1 p) (A.column 1 p)) / 2
theorem ouJ (B : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hpos : ∀ q v, 0 ≤ B q v v) {r : ℝ} (hr : 0 ≤ r)
    (A : amP (n := n) e c0 c1) : 0 ≤ A.anI B r :=
  integral_nonneg fun p => div_nonneg
    (add_nonneg (mul_nonneg hr (hpos _ _))
      (mul_nonneg (inv_nonneg.mpr hr) (hpos _ _))) (by norm_num)
theorem h6O (B : M → E →L[ℝ] E →L[ℝ] ℝ) (hB : Qc B)
    (hei : IsEmbedding e) {K : ℝ} (hb : ∀ q, ‖B q‖ ≤ K)
    (A : amP (n := n) e c0 c1) (r : ℝ) :
    IntegrableOn (fun p => (r * B (A.map p) (A.column 0 p) (A.column 0 p) +
      r⁻¹ * B (A.map p) (A.column 1 p) (A.column 1 p)) / 2) S volume :=
  (((A.czS B hB hei hb 0).const_mul r).add
    ((A.czS B hB hei hb 1).const_mul r⁻¹)).div_const 2
theorem gt5
    (B : M → E →L[ℝ] E →L[ℝ] ℝ) (hB : Qc B)
    (hei : IsEmbedding e) {K : ℝ} (hb : ∀ q, ‖B q‖ ≤ K)
    (A : amP (n := n) e c0 c1) (r : ℝ) :
    A.anI B r =
      (r / 2) * (∫ p in S, B (A.map p) (A.column 0 p) (A.column 0 p)) +
      (r⁻¹ / 2) * (∫ p in S, B (A.map p) (A.column 1 p) (A.column 1 p)) := by
  rw [anI, integral_div, integral_add
    ((A.czS B hB hei hb 0).const_mul r)
    ((A.czS B hB hei hb 1).const_mul r⁻¹),
    integral_const_mul, integral_const_mul]
  ring
theorem ueB
    (B : M → E →L[ℝ] E →L[ℝ] ℝ) (hB : Qc B)
    (hei : IsEmbedding e) {K : ℝ} (hb : ∀ q, ‖B q‖ ≤ K)
    (A : amP (n := n) e c0 c1) (i : Fin 2) :
    (∫ p in S, B (A.map p) (A.column i p) (A.column i p)) ≤ K * ‖A.column i‖ ^ 2 := by
  have hi := (memLp_two_iff_integrable_sq_norm
    (Lp.aestronglyMeasurable (A.column i))).mp (Lp.memLp (A.column i))
  calc
    _ ≤ ∫ p in S, K * ‖A.column i p‖ ^ 2 := by
      apply integral_mono_ae (A.czS B hB hei hb i) (hi.const_mul K)
      exact Eventually.of_forall fun p => by
        have hop := (B (A.map p)).le_opNorm₂ (A.column i p) (A.column i p)
        have hh := mul_le_mul_of_nonneg_right (hb (A.map p)) (sq_nonneg ‖A.column i p‖)
        rw [Real.norm_eq_abs] at hop
        nlinarith [le_abs_self (B (A.map p) (A.column i p) (A.column i p))]
    _ = _ := by rw [integral_const_mul, ← caw.eqZ]
theorem ueC
    (B : M → E →L[ℝ] E →L[ℝ] ℝ) (hB : Qc B)
    (hei : IsEmbedding e) {K : ℝ} (hb : ∀ q, ‖B q‖ ≤ K)
    (hpos : ∀ q v, 0 ≤ B q v v) {lo hi r : ℝ} (hlo : 0 < lo) (hr : r ∈ Icc lo hi)
    (A : amP (n := n) e c0 c1) :
    A.energy B ≤ max lo⁻¹ hi * A.anI B r := by
  have hrpos : 0 < r := hlo.trans_le hr.1
  have h0 : 1 ≤ max lo⁻¹ hi * r := by
    have hh := mul_le_mul_of_nonneg_left hr.1 (inv_nonneg.mpr hlo.le)
    rw [inv_mul_cancel₀ hlo.ne'] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hrpos.le)
  have h1 : 1 ≤ max lo⁻¹ hi * r⁻¹ := by
    have hh := mul_le_mul_of_nonneg_right (hr.2.trans (le_max_right lo⁻¹ hi))
      (inv_nonneg.mpr hrpos.le)
    simpa only [mul_inv_cancel₀ hrpos.ne'] using hh
  calc
    _ ≤ ∫ p in S, max lo⁻¹ hi *
        ((r * B (A.map p) (A.column 0 p) (A.column 0 p) +
          r⁻¹ * B (A.map p) (A.column 1 p) (A.column 1 p)) / 2) := by
      apply integral_mono_ae (A.boa B hB hei hb)
        ((A.h6O B hB hei hb r).const_mul _)
      exact Eventually.of_forall fun p => by
        have hh0 := mul_le_mul_of_nonneg_right h0 (hpos (A.map p) (A.column 0 p))
        have hh1 := mul_le_mul_of_nonneg_right h1 (hpos (A.map p) (A.column 1 p))
        nlinarith
    _ = _ := integral_const_mul _ _
end PoincareMT.amP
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
  [Qd (Qa ℝ (Fin n)) M]
  {e : M → Qa ℝ (Fin m)} {c0 c1 : ℝ → M}
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
local notation "circleMu" => volume.restrict (Icc (0 : ℝ) c9)
theorem amP.ung
    (A : amP (n := n) e c0 c1)
    (a : aW) {rho : ℝ} (jD : 0 < rho) (hKS : Metric.closedBall a rho ⊆ S) :
    ∀ᵐ p ∂mu, cfN a rho (fun i p => A.column i p) p ∈
      range (mfderiv (𝓡 n) (𝓡 m) e (A.map (aWn a rho p))) := by
  have ht (i : Fin 2) := k7z a jD
    (ae_restrict_of_ae_restrict_of_subset hKS (A.tangent i))
  filter_upwards [ht 0, ht 1] with p hp0 hp1
  obtain ⟨v0, hv0⟩ := hp0
  obtain ⟨v1, hv1⟩ := hp1
  let w := fderiv ℝ (aWn a rho) p (EuclideanSpace.single (0 : Fin 2) 1)
  refine ⟨w 0 • v0 + w 1 • v1, ?_⟩
  rw [map_add, map_smul, map_smul, hv0, hv1]
  rfl
theorem amP.unh
    (A : amP (n := n) e c0 c1) (hei : IsClosedEmbedding e)
    (a : aW) {rho : ℝ} (jD : 0 < rho) (hKS : Metric.closedBall a rho ⊆ S) :
    ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1),
      let v := fun x => cfN a rho (fun i p => A.column i p)
        (g8 x s)
      ∃ (gamma : ℝ → M) (w : ℕ → ℝ → EuclideanSpace ℝ (Fin m)),
        Continuous gamma ∧ Function.Periodic gamma c9 ∧
        gamma =ᵐ[circleMu] (fun x => A.map (aWn a rho (g8 x s))) ∧
        MemLp v 2 circleMu ∧
        (∀ x ∈ Icc (0 : ℝ) c9, e (gamma x) - e (gamma 0) = ∫ t in (0 : ℝ)..x, v t) ∧
        (∀ᵐ x ∂circleMu, v x ∈ range (mfderiv (𝓡 n) (𝓡 m) e (gamma x))) ∧
        (∀ j, ContDiff ℝ 1 (w j)) ∧ (∀ j, Function.Periodic (w j) c9) ∧
        TendstoUniformlyOn w (e ∘ gamma) atTop (Icc (0 : ℝ) c9) ∧
        Tendsto (fun j => ∫ x in Icc (0 : ℝ) c9,
          ‖deriv (w j) x - v x‖ ^ 2) atTop (𝓝 0) := by
  classical
  let V := fun i p => A.column i p
  let P := aWn a rho
  let Z := cfN a rho V
  obtain ⟨hu, hv, f, hf, p8, hval, hder⟩ := k7B
    isOpen_interior a jD hKS (e ∘ A.map) V A.a5r
    (fun i => Lp.memLp (A.column i)) A.bIp
  have c9q := k8L f
    (fun j => (hf j).of_le (by simp)) p8 (fun p => e (A.map (P p))) Z hu hv hval hder
  have hprod := bO0.quasiMeasurePreserving.ae
    (A.ung a jD hKS)
  have unj : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1), ∀ᵐ x ∂circleMu,
      Z (g8 x s) ∈ range (mfderiv (𝓡 n) (𝓡 m) e (A.map (P (g8 x s)))) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hprod)
  filter_upwards [c9q, unj] with s hs hts
  obtain ⟨hvs, k, W, _, hW, rP, hWu, huni, hds⟩ := hs
  obtain ⟨hds, avp⟩ := hds
  have hT : 0 < c9 := by unfold c9; positivity
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) c9 := ⟨le_rfl, hT.le⟩
  have hlast : c9 ∈ Icc (0 : ℝ) c9 := ⟨hT.le, le_rfl⟩
  have hWr : MapsTo W (Icc (0 : ℝ) c9) (range e) :=
    oxZ W hT hW hei.isClosed_range
      ⟨e (A.map 0), mem_range_self _⟩ (hWu.mono (fun x hx => hx ▸ mem_range_self _))
  let g0 : ℝ → M := fun x => if h : W x ∈ range e then Classical.choose h else A.map 0
  have hg0 (x : ℝ) (hx : x ∈ Icc (0 : ℝ) c9) : e (g0 x) = W x := by
    simp only [g0, dif_pos (hWr hx)]
    exact Classical.choose_spec (hWr hx)
  have fIb : ContinuousOn g0 (Icc (0 : ℝ) c9) :=
    hei.isEmbedding.continuousOn_iff.mpr (hW.congr hg0)
  have unl : g0 0 = g0 c9 := by
    apply hei.isEmbedding.injective
    rw [hg0 0 h0, hg0 c9 hlast, rP]
  obtain ⟨gamma, kN, cQu, h7H⟩ :=
    ox0 g0 hT fIb unl
  have jvn (x : ℝ) (hx : x ∈ Icc (0 : ℝ) c9) : e (gamma x) = W x :=
    (congrArg e (h7H hx)).trans (hg0 x hx)
  have dmE : gamma =ᵐ[circleMu] (fun x => A.map (P (g8 x s))) := by
    filter_upwards [hWu, ae_restrict_mem measurableSet_Icc] with x hx hxI
    exact hei.isEmbedding.injective ((jvn x hxI).trans hx)
  let w := fun j x => f (k j) (g8 x s)
  have hpoint : ContDiff ℝ 1 (fun x => g8 x s) := by
    have heq : (fun x => g8 x s) = (fun x => g8 0 s +
        x • EuclideanSpace.single (0 : Fin 2) 1) := by
      funext x
      ext i
      fin_cases i <;> simp [g8]
    rw [heq]
    exact contDiff_const.add (contDiff_id.smul contDiff_const)
  have hwc (j : ℕ) : ContDiff ℝ 1 (w j) := ((hf (k j)).of_le (by simp)).comp hpoint
  have hdw (j : ℕ) (x : ℝ) : deriv (w j) x =
      fderiv ℝ (f (k j)) (g8 x s) (EuclideanSpace.single (0 : Fin 2) 1) :=
    (((hf (k j)).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x
      (c9W s x)).deriv
  refine ⟨gamma, w, kN, cQu, dmE, hvs, ?_, ?_, hwc, ?_, ?_, ?_⟩
  · intro x hx
    rw [jvn x hx, jvn 0 h0]
    exact avp x hx
  · filter_upwards [hts, dmE] with x hx hxe
    rw [hxe]
    exact hx
  · intro j x
    exact p8 (k j) x s
  · intro U hU
    filter_upwards [huni U hU] with j hj
    intro x hx
    change (e (gamma x), w j x) ∈ U
    rw [jvn x hx]
    exact hj x hx
  · simpa only [hdw] using hds
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace PoincareMT
theorem eM4
    {X E : Type*} [Jb X] [Qo E]
    {mu : Measure X} {S K : Set X} [DecidablePred (· ∈ K)]
    (hK : MeasurableSet K) (hKS : K ⊆ S)
    {p : ℝ≥0∞} {f g : X → E}
    (hf : MemLp f p (mu.restrict K)) (hg : MemLp g p (mu.restrict S)) :
    MemLp (K.piecewise f g) p (mu.restrict S) := by
  classical
  apply MemLp.piecewise hK
  · rwa [Measure.restrict_restrict hK, inter_eq_left.mpr hKS]
  · exact hg.mono_measure Measure.restrict_le_self
theorem gt4
    {X E : Type*} [Jb X] [Qo E] [Qw ℝ E]
    {mu : Measure X} {S K : Set X} [DecidablePred (· ∈ K)]
    (hK : MeasurableSet K) (hKS : K ⊆ S)
    {f g : X → E} (hf : IntegrableOn f K mu) (hg : IntegrableOn g S mu) :
    (∫ x in S, K.piecewise f g x ∂mu) =
      (∫ x in S, g x ∂mu) + (∫ x in K, f x ∂mu) - ∫ x in K, g x ∂mu := by
  classical
  have fO : IntegrableOn f K (mu.restrict S) := by
    rwa [IntegrableOn, Measure.restrict_restrict hK, inter_eq_left.mpr hKS]
  have hlast : IntegrableOn g Kᶜ (mu.restrict S) :=
    (show Integrable g (mu.restrict S) from hg).mono_measure Measure.restrict_le_self
  rw [integral_piecewise hK fO hlast,
    Measure.restrict_restrict hK, inter_eq_left.mpr hKS,
    Measure.restrict_restrict hK.compl]
  have hset : Kᶜ ∩ S = S \ K := by ext x; simp [and_comm]
  rw [hset, setIntegral_sdiff hK hg hKS]
  abel
theorem bLJ
    {X E : Type*} [Jb X] [Qo E] [Qw ℝ E]
    {mu : Measure X} {u : X → E} {phi : X → ℝ}
    (hu : MemLp u 2 mu) (hp : MemLp phi 2 mu) :
    Integrable (fun x => phi x • u x) mu :=
  memLp_one_iff_integrable.mp (show MemLp (fun x => phi x • u x) 1 mu from MemLp.smul hu hp)
theorem biZ
    {E : Type*} [Qo E] {f : aW → E} (hf : Qc f) :
    MemLp f 2 (volume.restrict (interior pJ)) := by
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
  exact (hf.norm.pow 2).continuousOn.integrableOn_compact
    aR3 |>.mono_set interior_subset
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Topology Manifold
namespace PoincareMT
theorem um7
    {m : ℕ} {M : Type*} [Qb M]
    {e : M → Qa ℝ (Fin m)} (hei : IsClosedEmbedding e)
    {O : Set aW} (hO : IsOpen O)
    (f : aW → M) (U : aW → Qa ℝ (Fin m))
    (hU : Qh U O) (hae : U =ᵐ[volume.restrict O] (e ∘ f)) :
    ∃ F : aW → M, Qh F O ∧
      F =ᵐ[volume.restrict O] f ∧ EqOn (e ∘ F) U O := by
  classical
  have htarget : MapsTo U O (range e) := by
    have hd : Qh (fun p => Metric.infDist (U p) (range e)) O :=
      (Metric.continuous_infDist_pt (range e)).comp_continuousOn hU
    have hz : (fun p => Metric.infDist (U p) (range e)) =ᵐ[volume.restrict O]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [hae] with p hp
      rw [hp]
      exact Metric.infDist_zero_of_mem (mem_range_self (f p))
    have hclosure : O ⊆ closure (interior O) := by
      rw [hO.interior_eq]
      exact subset_closure
    have hzero := Measure.eqOn_of_ae_eq hz hd continuousOn_const hclosure
    intro p hp
    exact (hei.isClosed_range.mem_iff_infDist_zero ⟨e (f 0), mem_range_self _⟩).mpr (hzero hp)
  let F : aW → M := fun p => if h : U p ∈ range e then Classical.choose h else f 0
  have hFe (p : aW) (hp : p ∈ O) : e (F p) = U p := by
    simp only [F, dif_pos (htarget hp)]
    exact Classical.choose_spec (htarget hp)
  refine ⟨F, hei.isEmbedding.continuousOn_iff.mpr (hU.congr hFe), ?_, hFe⟩
  filter_upwards [hae, ae_restrict_mem hO.measurableSet] with p hp hpO
  exact hei.isEmbedding.injective ((hFe p hpO).trans hp)
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  {e : M → Qa ℝ (Fin m)} {c0 c1 : ℝ → M}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
theorem amP.h7D
    (A : amP (n := n) e c0 c1)
    (f : aW → M) (hf : f =ᵐ[mu] A.map) :
    ∃ B : amP (n := n) e c0 c1,
      B.map = f ∧ B.column = A.column ∧
      ∀ Q : M → E →L[ℝ] E →L[ℝ] ℝ, B.energy Q = A.energy Q := by
  have auN : (e ∘ f) =ᵐ[mu] (e ∘ A.map) := hf.fun_comp e
  have hint (phi : aW → ℝ) :
      (∫ p in S, phi p • e (f p)) = ∫ p in S, phi p • e (A.map p) :=
    integral_congr_ae (hf.mono fun p hp => congrArg (fun q => phi p • e q) hp)
  let B : amP (n := n) e c0 c1 := {
    map := f
    a5r := A.a5r.ae_eq auN.symm
    column := A.column
    tangent := fun i => by
      filter_upwards [hf, A.tangent i] with p hp ht
      rw [hp]
      exact ht
    bIp := fun i b => bWv
      (auN.symm.mono fun p hp => congrArg (fun v : E => v b) hp)
      EventuallyEq.rfl (A.bIp i b)
    boundary := fun phi jw => by rw [hint]; exact A.boundary phi jw
    aAh := fun phi jw ajN => by rw [hint]; exact A.aAh phi jw ajN }
  refine ⟨B, rfl, rfl, ?_⟩
  intro Q
  apply integral_congr_ae
  filter_upwards [hf] with p hp
  change (Q (f p) (A.column 0 p) (A.column 0 p) +
    Q (f p) (A.column 1 p) (A.column 1 p)) / 2 = _
  rw [hp]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
omit [T2Space M] in
private theorem ot7
    {g h : RiemannianMetric n M} {c0 c1 d0 d1 : ℝ → M}
    (A : agw g c0 c1) {k E : ℝ} (hk : 0 < k)
    (hcomp : ∀ B : agw g c0 c1,
      ∃ D : agw h d0 d1, D.area ≤ k * B.area + E) :
    aMt h d0 d1 ≤ k * aMt g c0 c1 + E := by
  have hnonempty := juq A
  have _hbounded := fJ1 g c0 c1
  have h : (aMt h d0 d1 - E) / k ≤ aMt g c0 c1 := by
    apply le_csInf hnonempty
    rintro _ ⟨B, rfl⟩
    obtain ⟨D, hD⟩ := hcomp B
    apply (div_le_iff₀ hk).mpr
    have hle := (fJ2 D).trans hD
    nlinarith
  have hle := (div_le_iff₀ hk).mp h
  nlinarith
theorem udC
    {a b : ℝ} {F : bY n M (Icc a b)}
    (hcompact : Qs (univ : Set M))
    {c0 c1 : ℝ → ℝ → M}
    (hc0 : akG F c0 (Icc a b))
    (hc1 : akG F c1 (Icc a b))
    {s : ℝ} (hs : s ∈ Icc a b)
    (A : agw (F.metric s) (fun x => c0 x s) (fun x => c1 x s)) :
    ∃ K C : ℝ, 0 ≤ K ∧ 0 ≤ C ∧ ∀ t ∈ Icc a b,
      aMt (F.metric t) (fun x => c0 x t) (fun x => c1 x t) ≤
        Real.exp ((n : ℝ) * K * |t - s|) ^ 2 *
          (aMt (F.metric s) (fun x => c0 x s) (fun x => c1 x s) +
            C * |t - s|) ∧
      aMt (F.metric s) (fun x => c0 x s) (fun x => c1 x s) ≤
        Real.exp ((n : ℝ) * K * |t - s|) ^ 2 *
          aMt (F.metric t) (fun x => c0 x t) (fun x => c1 x t) +
            C * |t - s| := by
  obtain ⟨K, hK, kq⟩ := ot3 F hcompact
  obtain ⟨C0, hC0, hS0⟩ := otX hc0 (F.metric s)
  obtain ⟨C1, hC1, hS1⟩ := otX hc1 (F.metric s)
  refine ⟨K, C0 + C1, hK, add_nonneg hC0 hC1, ?_⟩
  intro t ht
  let k := Real.exp ((n : ℝ) * K * |t - s|) ^ 2
  have hk : 0 < k := sq_pos_of_pos (Real.exp_pos _)
  let E := (C0 + C1) * |t - s|
  obtain ⟨S0, _hmap0, hs0⟩ := hS0 t ht s hs
  obtain ⟨S1, _hmap1, hs1⟩ := hS1 s hs t ht
  have hs0' : S0.area ≤ C0 * |t - s| := by
    simpa only [abs_sub_comm s t] using hs0
  have yI (B : agw (F.metric s)
      (fun x => c0 x s) (fun x => c1 x s)) :
      ∃ D : agw (F.metric t) (fun x => c0 x t) (fun x => c1 x t),
        D.area ≤ k * B.area + k * E := by
    obtain ⟨C, _hCmap, gt3⟩ := dPJ S0 B
    obtain ⟨D, _hDmap, gma⟩ := dPJ C S1
    have hD : D.area ≤ B.area + E := by
      rw [gma, gt3]
      dsimp only [E]
      nlinarith
    obtain ⟨T, _hTmap, k6Y⟩ := ot1 F hK kq hs ht D
    refine ⟨T, ?_⟩
    calc
      T.area ≤ k * D.area := k6Y
      _ ≤ k * (B.area + E) := mul_le_mul_of_nonneg_left hD hk.le
      _ = _ := mul_add _ _ _
  obtain ⟨At, _hAtarea⟩ := yI A
  have aEm (B : agw (F.metric t)
      (fun x => c0 x t) (fun x => c1 x t)) :
      ∃ D : agw (F.metric s) (fun x => c0 x s) (fun x => c1 x s),
        D.area ≤ k * B.area + E := by
    obtain ⟨T, _hTmap, k6Y⟩ := ot1 F hK kq ht hs B
    have hT : T.area ≤ k * B.area := by
      simpa only [abs_sub_comm s t] using k6Y
    obtain ⟨C, _hCmap, gt3⟩ := dPJ (fJ0 S0) T
    obtain ⟨D, _hDmap, gma⟩ := dPJ C (fJ0 S1)
    refine ⟨D, ?_⟩
    rw [gma, gt3, gtW, gtW]
    dsimp only [E]
    nlinarith
  constructor
  · have h := ot7 A hk yI
    simpa only [k, E, mul_add] using h
  · exact ot7 At hk aEm
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qd lQ M] [Qg (𝓡 3) ∞ M]
omit [Qg (𝓡 3) ∞ M] in
theorem ucm {f : aW → M} {p : aW}
    (hf : Ql (𝓡 2) (𝓡 3) f p) :
    mfderiv (𝓡 2) (𝓡 3) f p (EuclideanSpace.basisFun (Fin 2) ℝ 1) =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => f (g8 (p 0) s)) (p 1) 1 := by
  have w8 : Qq (g8 (p 0))
      (EuclideanSpace.basisFun (Fin 2) ℝ 1) (p 1) := by
    have heq : g8 (p 0) = fun s =>
        g8 (p 0) 0 + s • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
      funext s
      ext i
      fin_cases i <;> simp [g8, EuclideanSpace.basisFun_apply]
    rw [heq]
    simpa only [one_smul, id_eq] using
      ((hasDerivAt_id (p 1)).smul_const (EuclideanSpace.basisFun (Fin 2) ℝ 1)).const_add
        (g8 (p 0) 0)
  have hp : g8 (p 0) (p 1) = p := by
    ext i
    fin_cases i <;> simp [g8]
  have hd : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (g8 (p 0)) (p 1) 1 =
      EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    simpa +instances only [mfderiv_eq_fderiv, fderiv_apply_one_eq_deriv] using! w8.deriv
  have hc := mfderiv_comp_apply_of_eq (p 1) hf
    w8.differentiableAt.mdifferentiableAt hp (1 : ℝ)
  rw [hd] at hc
  exact hc.symm
theorem ott
    (gamma beta : yW (M := M))
    {H : ℝ × (M × M) → M} {p : aW}
    (hH : Qx (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) 1 H
      (p 1, qo gamma (p 0), qo beta (p 0))) :
    Qx (𝓡 2) (𝓡 3) 1
      (fun z : aW => H (z 1, qo gamma (z 0),
        qo beta (z 0))) p := by
  have hp0 : Qx (𝓡 2) 𝓘(ℝ, ℝ) 1 (fun z : aW => z 0) p :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 0).contDiff.contMDiff.contMDiffAt
  have hp1 : Qx (𝓡 2) 𝓘(ℝ, ℝ) 1 (fun z : aW => z 1) p :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1).contDiff.contMDiff.contMDiffAt
  exact hH.comp p (hp1.prodMk
    (((Proofs.lT.bn9 gamma).contMDiffAt.comp p hp0).prodMk
      ((Proofs.lT.bn9 beta).contMDiffAt.comp p hp0)))
theorem ucn
    (g : RiemannianMetric 3 M) (gamma beta : yW (M := M))
    {H : ℝ × (M × M) → M} {S B epsilon : ℝ}
    (hH : ∀ p ∈ pJ,
      ContMDiffAt (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) 1 H
        (p 1, qo gamma (p 0), qo beta (p 0)))
    (hB : ∀ p ∈ pJ,
      ∀ v : TangentSpace (𝓡 3) (qo gamma (p 0)),
        g.cV (qo gamma (p 0)) v ≤ S →
      ∀ w : TangentSpace (𝓡 3) (qo beta (p 0)),
        g.cV (qo beta (p 0)) w ≤ S →
      g.cV (H (p 1, qo gamma (p 0), qo beta (p 0)))
        (mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) H
          (p 1, qo gamma (p 0), qo beta (p 0)) (0, v, w)) ≤ B)
    (kN : ∀ x ∈ Icc (0 : ℝ) c9,
      g.cV (qo gamma x) (jV (qo gamma) x) ≤ S)
    (aam : ∀ x ∈ Icc (0 : ℝ) c9,
      g.cV (qo beta x) (jV (qo beta) x) ≤ S)
    (oM : ∀ x : ℝ, ∀ s ∈ Icc (0 : ℝ) 1,
      g.cV (H (s, qo gamma x, qo beta x))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3)
          (fun t => H (t, qo gamma x, qo beta x)) s 1) =
        (g.edist (qo gamma x) (qo beta x)).toReal)
    (tO : ∀ x : ℝ, g.edist (qo gamma x) (qo beta x) <
      ENNReal.ofReal epsilon)
    {p : aW} (hp : p ∈ pJ) :
    let f : aW → M := fun z => H (z 1, qo gamma (z 0),
      qo beta (z 0))
    g.cV (f p) (mfderiv (𝓡 2) (𝓡 3) f p
      (EuclideanSpace.basisFun (Fin 2) ℝ 0)) ≤ B ∧
    g.cV (f p) (mfderiv (𝓡 2) (𝓡 3) f p
      (EuclideanSpace.basisFun (Fin 2) ℝ 1)) ≤ epsilon := by
  dsimp only
  constructor
  · rw [k6v p
      ((Proofs.lT.bn9 gamma).contMDiffAt.mdifferentiableAt one_ne_zero)
      ((Proofs.lT.bn9 beta).contMDiffAt.mdifferentiableAt one_ne_zero)
      ((hH p hp).mdifferentiableAt one_ne_zero)]
    exact hB p hp _ (kN (p 0) ⟨hp.1, hp.2.1⟩) _ (aam (p 0) ⟨hp.1, hp.2.1⟩)
  · rw [ucm
      ((ott gamma beta (hH p hp)).mdifferentiableAt one_ne_zero)]
    simp only [g8, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [oM (p 0) (p 1) ⟨hp.2.2.1, hp.2.2.2⟩]
    exact (ENNReal.toReal_lt_of_lt_ofReal (tO (p 0))).le
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff
open Poincare.Topology.Plane.Curves
namespace PoincareMT
private theorem uH1
    {U : Set d6} (hU : IsOpen U)
    (H : Jd (ℝ × ℝ) d6)
    {a b delta sigma p : ℝ} (_hdelta : 0 < delta)
    (oO : sigma = 1 ∨ sigma = -1)
    (hsource : Icc a b ×ˢ Ioo (-delta) delta ⊆ H.source)
    (cW : ∀ q ∈ H.source, H q ∈ frontier U ↔ q.2 = 0)
    (hp : p ∈ Icc a b)
    (hpoint : ∃ r ∈ Ioo (0 : ℝ) delta, H (p, sigma * r) ∈ U) :
    ∀ t ∈ Icc a b, ∀ r ∈ Ioo (0 : ℝ) delta, H (t, sigma * r) ∈ U := by
  let S := Icc a b ×ˢ Ioo (0 : ℝ) delta
  let F : ℝ × ℝ → d6 := fun q => H (q.1, sigma * q.2)
  have habs : |sigma| = 1 := by rcases oO with rfl | rfl <;> norm_num
  have hsne : sigma ≠ 0 := by rcases oO with rfl | rfl <;> norm_num
  have hS (q : ℝ × ℝ) (hq : q ∈ S) : (q.1, sigma * q.2) ∈ H.source := by
    apply hsource
    refine ⟨hq.1, abs_lt.mp ?_⟩
    rw [abs_mul, habs, one_mul, abs_of_pos hq.2.1]
    exact hq.2.2
  have hconn : IsPreconnected (F '' S) :=
    (isPreconnected_Icc.prod isPreconnected_Ioo).image F
      (H.continuousOn.comp
        (continuous_fst.prodMk (continuous_const.mul continuous_snd)).continuousOn hS)
  obtain ⟨r, hr, hrU⟩ := hpoint
  have hsub : F '' S ⊆ U := hconn.subset_of_closure_inter_subset hU
    ⟨F (p, r), ⟨(p, r), ⟨hp, hr⟩, rfl⟩, hrU⟩ (by
      rintro z ⟨hz, q, hq, rfl⟩
      by_contra hn
      have hf : F q ∈ frontier U := ⟨hz, by simpa only [hU.interior_eq] using hn⟩
      exact (mul_ne_zero hsne hq.2.1.ne') ((cW _ (hS q hq)).mp hf))
  exact fun t ht r hr => hsub ⟨(t, r), ⟨ht, hr⟩, rfl⟩
theorem h9R
    {gamma : ℝ → d6} (hg : Qj ℝ ∞ gamma) {A B : ℝ}
    (hAB : A < B) (hinj : InjOn gamma (Icc A B))
    (l7 : ∀ t ∈ Ioo A B, deriv gamma t ≠ 0)
    {K U V : Set d6} (hK : Qs K)
    (kO : ∀ t ∈ Ioo A B, gamma t ∉ K)
    (hU : IsOpen U) (hV : IsOpen V) (hdisj : Disjoint U V)
    (hfU : frontier U = gamma '' Icc A B ∪ K) (hfV : frontier V = frontier U) :
    ∃ sigma : ℝ, (sigma = 1 ∨ sigma = -1) ∧
      ∀ t ∈ Ioo A B, ∀ᶠ r in 𝓝[>] (0 : ℝ),
        gamma t + r • (sigma • ajJ (deriv gamma t)) ∈ U := by
  let p := (A + B) / 2
  have hp : p ∈ Ioo A B := ⟨by dsimp only [p]; linarith, by dsimp only [p]; linarith⟩
  obtain ⟨delta, hdelta, H, hsource, hmap, _, _, w8⟩ :=
    jxr hg hinj le_rfl hp.1 hp.2 l7 hK
      (fun t ht => kO t (by have he : t = p := le_antisymm ht.2 ht.1; simpa only [he] using hp))
  have cW : ∀ q ∈ H.source, H q ∈ frontier U ↔ q.2 = 0 := by
    simpa only [hfU] using w8
  obtain ⟨sigma, oO, as2⟩ := oFv
    hU hV hdisj hfV.symm H le_rfl hdelta hsource cW
  have acX : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      gamma p + r • (sigma • ajJ (deriv gamma p)) ∈ U := by
    filter_upwards [Ioo_mem_nhdsGT hdelta] with r hr
    simpa only [hmap, bkz, smul_smul, mul_comm] using as2 p (by simp) r hr
  refine ⟨sigma, oO, ?_⟩
  intro t ht
  have ha : A < min p t := lt_min hp.1 ht.1
  have hb : max p t < B := max_lt hp.2 ht.2
  obtain ⟨rho, jD, J, hJs, en6, _, _, uH2⟩ :=
    jxr hg hinj min_le_max ha hb l7 hK
      (fun s hs => kO s ⟨ha.trans_le hs.1, hs.2.trans_lt hb⟩)
  have c0l : ∀ q ∈ J.source, J q ∈ frontier U ↔ q.2 = 0 := by
    simpa only [hfU] using uH2
  have cQ : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo (0 : ℝ) rho := Ioo_mem_nhdsGT jD
  obtain ⟨r, hr, hrU⟩ := (cQ.and acX).exists
  have hpoint : ∃ r ∈ Ioo (0 : ℝ) rho, J (p, sigma * r) ∈ U :=
    ⟨r, hr, by simpa only [en6, bkz, smul_smul, mul_comm] using hrU⟩
  have lU := uH1 hU J jD oO hJs c0l
    (show p ∈ Icc (min p t) (max p t) from ⟨min_le_left _ _, le_max_left _ _⟩) hpoint
  filter_upwards [Ioo_mem_nhdsGT jD] with r hr
  simpa only [en6, bkz, smul_smul, mul_comm] using
    lU t ⟨min_le_right _ _, le_max_right _ _⟩ r hr
theorem uH3
    {gamma : ℝ → d6} (hg : Qj ℝ ∞ gamma) {T : ℝ}
    (hT : 0 < T) (hinj : InjOn gamma (Icc 0 T))
    (l7 : ∀ t ∈ Ioo (0 : ℝ) T, deriv gamma t ≠ 0)
    {K U V : Set d6} (hK : Qs K)
    (kO : ∀ t ∈ Ioo (0 : ℝ) T, gamma t ∉ K)
    (hU : IsOpen U) (hV : IsOpen V) (hdisj : Disjoint U V)
    (hfU : frontier U = gamma '' Icc 0 T ∪ K) (hfV : frontier V = frontier U) :
    ∃ g : ℝ → d6,
      (g = gamma ∨ g = fun t => gamma (T - t)) ∧ Qj ℝ ∞ g ∧
      InjOn g (Icc 0 T) ∧ g '' Icc 0 T = gamma '' Icc 0 T ∧
      (∀ t ∈ Ioo (0 : ℝ) T, deriv g t ≠ 0) ∧
      (∀ t ∈ Ioo (0 : ℝ) T, g t ∉ K) ∧
      ∀ t ∈ Ioo (0 : ℝ) T, ∀ᶠ r in 𝓝[>] (0 : ℝ),
        g t + r • ajJ (deriv g t) ∈ U := by
  obtain ⟨sigma, oO, acX⟩ := h9R
    hg hT hinj l7 hK kO hU hV hdisj hfU hfV
  rcases oO with rfl | rfl
  · refine ⟨gamma, Or.inl rfl, hg, hinj, rfl, l7, kO, ?_⟩
    simpa only [one_smul] using acX
  · let g : ℝ → d6 := fun t => gamma (T - t)
    have hg' : Qj ℝ ∞ g := hg.comp (contDiff_const.sub contDiff_id)
    have hi' : InjOn g (Icc (0 : ℝ) T) := by
      intro s hs t ht heq
      have he := hinj ⟨by linarith [hs.2], by linarith [hs.1]⟩
        ⟨by linarith [ht.2], by linarith [ht.1]⟩ heq
      linarith
    have himage : g '' Icc 0 T = gamma '' Icc 0 T := by
      change (gamma ∘ fun t => T - t) '' Icc 0 T = _
      rw [image_comp, image_const_sub_Icc]
      simp only [sub_self, sub_zero]
    have ht' (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) : T - t ∈ Ioo (0 : ℝ) T :=
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine ⟨g, Or.inr rfl, hg', hi', himage, ?_, fun t ht => kO _ (ht' t ht), ?_⟩
    · intro t ht
      change deriv (fun s => gamma (T - s)) t ≠ 0
      rw [deriv_comp_const_sub]
      exact neg_ne_zero.mpr (l7 _ (ht' t ht))
    · intro t ht
      simpa only [g, deriv_comp_const_sub, map_neg, neg_one_smul] using acX _ (ht' t ht)
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Function
open scoped Topology ContDiff
namespace PoincareMT
theorem uF3
    {base eta : ℝ → d6} (hb : ContDiff ℝ ∞ base)
    {D p u c : ℝ} (hp : p ∈ Ioo 0 D) (hbi : InjOn base (Icc 0 D))
    (hc : c ≠ 0) (hderiv : deriv eta u = c • deriv base p) :
    ∃ reverse : Bool,
      let zeta : ℝ → d6 := fun t => base (if reverse then D - t else t)
      let q := if reverse then D - p else p
      let k := if reverse then -c else c
      0 < k ∧ q ∈ Ioo 0 D ∧ ContDiff ℝ ∞ zeta ∧ InjOn zeta (Icc 0 D) ∧
      zeta q = base p ∧ deriv eta u = k • deriv zeta q ∧
      zeta '' Icc 0 D = base '' Icc 0 D ∧
      zeta '' Icc 0 q = if reverse then base '' Icc p D else base '' Icc 0 p := by
  by_cases hpos : 0 < c
  · refine ⟨false, ?_⟩
    dsimp only
    exact ⟨hpos, hp, hb, hbi, rfl, hderiv, rfl, rfl⟩
  have hneg : c < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hc
  let zeta : ℝ → d6 := fun t => base (D - t)
  have hz : ContDiff ℝ ∞ zeta := hb.comp (contDiff_const.sub contDiff_id)
  have hzi : InjOn zeta (Icc 0 D) := by
    intro s hs t ht hst
    have hh := hbi
      (show D - s ∈ Icc 0 D from ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      (show D - t ∈ Icc 0 D from ⟨by linarith [ht.2], by linarith [ht.1]⟩) hst
    linarith
  have iaR : deriv zeta (D - p) = -deriv base p := by
    have hd : HasDerivAt base (deriv base p) (D - (D - p)) := by
      simpa only [sub_sub_cancel] using (hb.differentiable (by simp) p).hasDerivAt
    have hh := hd.scomp (D - p) ((hasDerivAt_id (D - p)).const_sub D)
    simpa only [zeta, Function.comp_def, id_eq, neg_one_smul] using hh.deriv
  have himage : zeta '' Icc 0 D = base '' Icc 0 D := by
    change (base ∘ fun t => D - t) '' Icc 0 D = _
    rw [image_comp, image_const_sub_Icc]
    simp only [sub_self, sub_zero]
  have jx0 : zeta '' Icc 0 (D - p) = base '' Icc p D := by
    change (base ∘ fun t => D - t) '' Icc 0 (D - p) = _
    rw [image_comp, image_const_sub_Icc]
    simp only [sub_sub_cancel, sub_zero]
  refine ⟨true, ?_⟩
  dsimp only
  simp only [↓reduceIte]
  refine ⟨neg_pos.mpr hneg, ⟨by linarith [hp.2], by linarith [hp.1]⟩,
    hz, hzi, by simp only [sub_sub_cancel], ?_, himage, jx0⟩
  change deriv eta u = (-c) • deriv zeta (D - p)
  rw [iaR, neg_smul_neg]
  exact hderiv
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
private theorem uFg {X : Set ℝ} (hX : IsOpen X)
    {a b : ℝ} (hab : a ≤ b) (hI : Icc a b ⊆ X) :
    ∃ l u : ℝ, l < a ∧ b < u ∧ Ioo l u ⊆ X := by
  obtain ⟨l, r, hlr, hleft⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hX.mem_nhds (hI (left_mem_Icc.mpr hab)))
  obtain ⟨s, u, hsu, hright⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hX.mem_nhds (hI (right_mem_Icc.mpr hab)))
  refine ⟨l, u, hlr.1, hsu.2, ?_⟩
  intro t ht
  by_cases hta : t < a
  · exact hleft ⟨ht.1, hta.trans hlr.2⟩
  by_cases hbt : b < t
  · exact hright ⟨hsu.1.trans hbt, ht.2⟩
  exact hI ⟨le_of_not_gt hta, le_of_not_gt hbt⟩
theorem uFh
    {gamma : ℝ → d6} (hg : Qc gamma) {T a b : ℝ}
    (j6 : gamma 0 = gamma T) (hinj : InjOn gamma (Ico 0 T))
    (hab : a ≤ b) (ha : 0 < a) (hb : b < T)
    (L : d6 ≃L[ℝ] (ℝ × ℝ))
    (G : Jd ℝ ℝ) {f : ℝ → ℝ}
    (hI : Icc a b ⊆ G.source) (hmono : StrictMonoOn G G.source)
    (r7 : ∀ t ∈ G.source, L (gamma t) = (G t, f (G t))) :
    ∃ W : Set d6, IsOpen W ∧ gamma '' Icc a b ⊆ W ∧
      ∀ z ∈ W, z ∈ gamma '' Icc 0 T ↔ (L z).2 = f (L z).1 := by
  obtain ⟨l, u, hla, hbu, hsub⟩ := uFg G.open_source hab hI
  let R := G.restrOpen (Ioo l u) isOpen_Ioo
  have bAm : R.source = Ioo l u := inter_eq_right.mpr hsub
  have fe5 : StrictMonoOn R R.source := fun _ hx _ hy hxy => hmono hx.1 hy.1 hxy
  obtain ⟨W, hW, hcover, hlocal⟩ := ldb hg j6 hinj
    L R f hab ha hb hla hbu bAm fe5 (fun t ht => r7 t ht.1)
  exact ⟨W, hW, hcover, fun z hz => (hlocal z hz).2⟩
set_option maxHeartbeats 800000 in
theorem uFi
    {gamma : ℝ → d6} (hg : Qc gamma) {T a b : ℝ}
    (j6 : gamma 0 = gamma T) (hinj : InjOn gamma (Ico 0 T))
    (hab : a < b) (ha : 0 < a) (hb : b < T)
    (L : d6 ≃L[ℝ] (ℝ × ℝ))
    (G : Jd ℝ ℝ) {f : ℝ → ℝ}
    (hf : Qt ℝ ∞ f G.target)
    (hI : Icc a b ⊆ G.source) (hmono : StrictMonoOn G G.source)
    (r7 : ∀ t ∈ G.source, L (gamma t) = (G t, f (G t)))
    (himage : G '' Icc a b = Icc (G a) (G b))
    (htarget : Icc (G a) (G b) ⊆ G.target)
    {ua wa ub wb : ℝ} (P : aF9 f (G a) (G b) ua wa ub wb) :
    ∃ delta > 0, ∃ H : OpenPartialHomeomorph (ℝ × ℝ) d6,
      Icc (0 : ℝ) 1 ×ˢ Ioo (-delta) delta ⊆ H.source ∧
      (∀ q, H q = P.aIh L.symm G.open_target hf q) ∧
      Qt ℝ ∞ H H.source ∧ Qt ℝ ∞ H.symm H.target ∧
      ∀ q ∈ H.source, H q ∈ gamma '' Icc 0 T ↔ q.2 = 0 := by
  obtain ⟨W, hW, hcover, hlocal⟩ := uFh
    hg j6 hinj hab.le ha hb L G hI hmono r7
  let F := P.aIh L.symm G.open_target hf
  have hGab : G a < G b := hmono (hI (left_mem_Icc.mpr hab.le))
    (hI (right_mem_Icc.mpr hab.le)) hab
  have mJ := feS L G hf hI hGab.le r7 himage P
  let V := F.source ∩ F ⁻¹' W
  have hV : IsOpen V := F.isOpen_inter_preimage hW
  let H := F.restrOpen V hV
  have h9g (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (t, (0 : ℝ)) ∈ H.source := by
    have hs := P.d6L L.symm G.open_target hf hGab htarget ht
    refine ⟨hs, hs, hcover ?_⟩
    rw [← mJ]
    exact ⟨t, ht, rfl⟩
  obtain ⟨delta, hdelta, aa9⟩ := fe0 H h9g
  have hFi : Qt ℝ ∞ F.symm F.target :=
    (P.ldc G.open_target hf).comp L.contDiff.contDiffOn
      (fun _ hz => hz.2)
  refine ⟨delta, hdelta, H, aa9, fun _ => rfl,
    (P.gvv L.symm G.open_target hf).mono inter_subset_left,
    hFi.mono inter_subset_left, ?_⟩
  intro q hq
  change F q ∈ gamma '' Icc 0 T ↔ q.2 = 0
  rw [hlocal _ hq.2.2, P.eNA, P.a33,
    L.apply_symm_apply]
  change f _ + q.2 = f _ ↔ q.2 = 0
  exact add_eq_left
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff Bundle
namespace PoincareMT
open aOe ah8
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem lgD
    (q V : ℝ → d6) (p : d6) :
    af5 q p V = V := by
  funext t
  simp [af5]
theorem uOc
    (N : ajz) {radius : ℝ} (aao : radius ≠ 0)
    {u : ℝ × ℝ → d6} {S I : Set ℝ}
    (hS : IsOpen S) (hI : IsOpen I)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ u (S ×ˢ I))
    (ow : ∀ s ∈ S, N.metric.og (fun t => u (s, t)) I)
    (fq : ∀ s ∈ S, u (s, 0) = r9 radius s)
    {a b : ℝ} (ha : a ∈ S) (hb : 0 < b) (hsub : Icc (0 : ℝ) b ⊆ I)
    {normal : d6}
    (hunit : N.metric.inner (r9 radius a) normal normal = 1)
    (horth : N.metric.inner (r9 radius a) normal
      (jV (n := 2) (r9 radius) a) = 0)
    (aev : HasDerivAt (fun t => u (a, t)) normal 0) :
    let q : ℝ → d6 := fun t => u (a, t)
    let X : ℝ → d6 := fun t => jV (n := 2) (fun s => u (s, t)) a
    ∃ (W : ℝ → d6) (j v : ℝ → ℝ),
      W 0 = bFq N.metric radius a ∧ j 0 = 1 ∧
      ∀ t ∈ Icc (0 : ℝ) b,
        ContDiffAt ℝ ∞ W t ∧ N.metric.inner (q t) (W t) (W t) = 1 ∧
        N.metric.inner (q t) (W t) (jV (n := 2) q t) = 0 ∧
        afs N.metric q W 1 t = 0 ∧
        j t = N.metric.inner (q t) (X t) (W t) / aot N.metric radius a ∧
        v t = N.metric.inner (q t) (afs N.metric q X 1 t) (W t) /
          aot N.metric radius a ∧
        HasDerivAt j (v t) t ∧
        HasDerivAt v (-(N.connection.aF (q t) / 2) * j t) t ∧
        ContDiffAt ℝ ∞ j t := by
  let q : ℝ → d6 := fun t => u (a, t)
  let X : ℝ → d6 := fun t => jV (n := 2) (fun s => u (s, t)) a
  let speed := aot N.metric radius a
  have hs : 0 < speed := b5B N aao a
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) b := ⟨le_rfl, hb.le⟩
  have hq : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ q I := by
    intro t ht
    exact ((hu.contMDiffAt ((hS.prod hI).mem_nhds ⟨ha, ht⟩)).comp t
      (show ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun r => (a, r)) t from
        contMDiffAt_iff_contDiffAt.mpr (by fun_prop))).contMDiffWithinAt
  have hX (t : ℝ) (ht : t ∈ I) : ContDiffAt ℝ ∞ (af5 q (q t) X) t := by
    rw [lgD]
    exact lge hS hI hu.contDiffOn ha ht
  have hjac (t : ℝ) (ht : t ∈ Icc (0 : ℝ) b) :
      afs N.metric q (afs N.metric q X 1) 1 t =
        -N.connection.curvature (q t) (X t) (jV (n := 2) q t)
          (jV (n := 2) q t) :=
    oHc N hS hI hu ow ha (hsub ht)
  obtain ⟨P, ae1x, uOz, hPi, hP, hpair, oH3⟩ :=
    uOy N aao a hunit horth hb hI hq hsub
      (ow a ha) (fq a ha) aev
  let nu : d6 := !₂[0, 1]
  let Y : ℝ → d6 := fun t => (P t).inverse (X t)
  let W : ℝ → d6 := fun t => P t nu
  let j : ℝ → ℝ := fun t => inner ℝ nu (Y t) / speed
  let v : ℝ → ℝ := fun t => inner ℝ nu (deriv Y t) / speed
  have hY (t : ℝ) (ht : t ∈ Icc (0 : ℝ) b) : ContDiffAt ℝ ∞ Y t :=
    RiemannianMetric.emX (hq.contMDiffAt (hI.mem_nhds (hsub ht)))
      (hPi t ht) (fun w => (hP t ht w).1) (hX t (hsub ht))
  have oH4 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) b) (Z : d6) :
      inner ℝ nu ((P t).inverse Z) = N.metric.inner (q t) Z (W t) := by
    rw [← hpair t ht nu ((P t).inverse Z), (hPi t ht).self_apply_inverse, N.metric.symm]
  have hjeq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) b) :
      j t = N.metric.inner (q t) (X t) (W t) / speed := by
    exact congrArg (fun r => r / speed) (oH4 t ht (X t))
  have uOA : X 0 = jV (n := 2) (r9 radius) a := by
    have heq : (fun s => u (s, 0)) =ᶠ[𝓝 a] r9 radius := by
      filter_upwards [hS.mem_nhds ha] with s hs
      exact fq s hs
    change jV (n := 2) (fun s => u (s, 0)) a = _
    rw [a4e, a4e]
    exact heq.deriv_eq
  have aRb : W 0 = bFq N.metric radius a := uOz
  have cQ3 : j 0 = 1 := by
    rw [hjeq 0 hzero, aRb, uOA]
    change N.metric.inner (u (a, 0))
      (jV (n := 2) (r9 radius) a)
      (bFq N.metric radius a) / speed = 1
    rw [fq a ha]
    have hsq : speed ^ 2 = N.metric.inner (r9 radius a)
        (jV (n := 2) (r9 radius) a)
        (jV (n := 2) (r9 radius) a) :=
      Real.sq_sqrt (Real.sqrt_pos.mp hs).le
    simp only [bFq, map_smul, smul_eq_mul, ← hsq]
    change (speed⁻¹ * speed ^ 2) / speed = 1
    field_simp
  refine ⟨W, j, v, aRb, cQ3, ?_⟩
  intro t ht
  have hW := (hP t ht nu).1
  rw [lgD] at hW
  have jye : N.metric.inner (q t) (W t) (W t) = 1 := by
    change N.metric.inner (q t) (P t nu) (P t nu) = 1
    rw [hpair t ht]
    simp only [nu, PiLp.inner_apply, Fin.sum_univ_two]
    norm_num
  have lgE : N.metric.inner (q t) (W t) (jV (n := 2) q t) = 0 := by
    rw [← oH3 t ht]
    change N.metric.inner (q t) (P t nu) (P t !₂[1, 0]) = 0
    rw [hpair t ht]
    simp only [nu, PiLp.inner_apply, Fin.sum_univ_two]
    norm_num
  have hDY := bZL N.metric hb ht hPi
    (hq.contMDiffAt (hI.mem_nhds (hsub ht))) (hP t ht) ((hX t (hsub ht)).differentiableAt
      (by simp))
  have biB : v t = N.metric.inner (q t)
      (afs N.metric q X 1 t) (W t) / speed := by
    change inner ℝ nu (deriv Y t) / speed = _
    rw [hDY.deriv, oH4 t ht]
  have hdj : HasDerivAt j (v t) t := by
    simpa only [inner_zero_left, add_zero] using
      ((hasDerivAt_const t nu).inner ℝ
        ((hY t ht).differentiableAt (by simp)).hasDerivAt).div_const speed
  have hdv := uCT N hb hI hq hsub hPi hP hpair
    !₂[1, 0] nu (by simp only [PiLp.inner_apply, Fin.sum_univ_two]; norm_num)
    (by simp only [nu, PiLp.inner_apply, Fin.sum_univ_two]; norm_num) oH3 hX hjac ht
  have uOB : HasDerivAt v (-(N.connection.aF (q t) / 2) * j t) t := by
    simpa only [j, v, Y, div_eq_mul_inv, mul_assoc] using! hdv.div_const speed
  refine ⟨hW, jye, lgE, (hP t ht nu).2, hjeq t ht, biB, hdj, uOB, ?_⟩
  exact (contDiffAt_const.inner ℝ (hY t ht)).div_const speed
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle ENNReal NNReal
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M]
theorem uBc
    (g : RiemannianMetric n M) {D : aO g}
    {N : ℕ} (hN : 0 < N) (polygon : aO2 g D N)
    {gamma : ℝ → M} {U : Set (M × M)} {H : ℝ × (M × M) → M}
    (hU : IsOpen U)
    (hH : Qe
      ((𝓘(ℝ, ℝ)).prod ((𝓡 n).prod (𝓡 n))) (𝓡 n) ∞ H
      (Ioo (-1 : ℝ) 2 ×ˢ U))
    (kN : Qp 𝓘(ℝ, ℝ) (𝓡 n) 1 gamma)
    (eNp : ∀ x : ℝ, (gamma x, polygon.map x) ∈ U) :
    ∃ K : ℝ≥0, ∀ x y : pJ,
      g.edist (H (x.1 1, gamma (x.1 0), polygon.map (x.1 0)))
        (H (y.1 1, gamma (y.1 0), polygon.map (y.1 0))) ≤
        (K : ℝ≥0∞) * ENNReal.ofReal ‖(x : aW) - y‖ := by
  let f : aW → M := fun p => H (p 1, gamma (p 0), polygon.map (p 0))
  have afe : Qh f pJ :=
    oC0 polygon hH kN.continuous eNp f rfl
  have kH (j : Fin N) (p : aW) (hp : p ∈ baj j) :
      polygon.map (p 0) = (polygon.side j).map (p 0 - acv N j) := by
    have hs : p 0 - acv N j ∈ Icc (0 : ℝ) (agY N) := by
      constructor <;> linarith [hp.1, hp.2.1]
    have heq := polygon.d42 j (p 0 - acv N j) hs
    simpa only [add_sub_cancel] using heq
  have hpair : ∀ j : Fin N, ∀ p ∈ baj j,
      (gamma (p 0), (polygon.side j).map (p 0 - acv N j)) ∈ U := by
    intro j p hp
    rw [← kH j p hp]
    exact eNp (p 0)
  apply uBd g (f := f) hN
  intro j
  exact uBe g hN j afe
    (fun _ hx => uBf polygon hU hH
      kN.contMDiffOn hpair j hx)
    (fun p hp => by
      change H (p 1, gamma (p 0), polygon.map (p 0)) = _
      rw [kH j p hp])
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle
universe u v w
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem uBA
    (D : aO g) {f : M → ℝ}
    (hf : Qp (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    {Z : Type w} [Qb Z] {gamma : Z → M}
    {V : ∀ z, Qf (𝓡 n) (gamma z)}
    (kN : Qc gamma)
    (hV : Qc (fun z => (⟨gamma z, V z⟩ : Qi (𝓡 n) M))) :
    Qc (fun z => D.k8 f (gamma z) (V z) (V z)) := by
  let : Bundle.RiemannianBundle (Qf (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qy (Qa ℝ (Fin n))
      (Qf (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  have oR := D.bp1 hf
  have aeS := D.smooth.contMDiff.contMDiff
    (show ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      (∞ + 1) (T% (D.gradient f)) univ from by simpa using oR.contMDiffOn)
  have hc := (contMDiffOn_univ.mp aeS).continuous.comp kN
  have hcv := hc.clm_bundle_apply hV
  have hi := hcv.inner_bundle hV
  exact hi.congr (fun z => (D.aHf (hf (gamma z))
    (V z) (V z)).symm)
theorem uBB
    (D : aO g)
    {ι : Type v} [Fintype ι] {Z : Type w} [Qb Z]
    (gamma : Z → ℝ → M)
    (hC2 : ∀ z, Qp 𝓘(ℝ, ℝ) (𝓡 n) 2 (gamma z))
    {e : M → Qa ℝ ι}
    (he : Qp (𝓡 n) 𝓘(ℝ, Qa ℝ ι) ∞ e)
    {U : Set (Qa ℝ ι)} (hU : IsOpen U) (heU : range e ⊆ U)
    {rho : Qa ℝ ι → M}
    (jD : Qe 𝓘(ℝ, Qa ℝ ι) (𝓡 n) ∞ rho U)
    (bEJ : ∀ p, rho (e p) = p)
    (hzero : Qc (fun z : Z × ℝ => e (gamma z.1 z.2)))
    (fO : Qc (fun z : Z × ℝ => deriv (fun y => e (gamma z.1 y)) z.2))
    (kJ : Qc (fun z : Z × ℝ =>
      deriv (deriv (fun y => e (gamma z.1 y))) z.2)) :
    Qc (fun z : Z × ℝ => gamma z.1 z.2) ∧
    Qc (fun z : Z × ℝ => bsK (n := n) (gamma z.1) z.2) ∧
    Qc (fun z : Z × ℝ => dOm D (gamma z.1) z.2) := by
  let W := Qa ℝ ι
  have kN : Qc (fun z : Z × ℝ => gamma z.1 z.2) :=
    (jD.continuousOn.comp_continuous hzero
      (fun _ => heU (mem_range_self _))).congr (fun z => bEJ (gamma z.1 z.2))
  have oD (z : Z) : Qj ℝ 2 (fun x => e (gamma z x)) :=
    ((he.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).comp (hC2 z)).contDiff
  have hderiv (z : Z) (x : ℝ) : Qq (fun y => e (gamma z y))
      (mfderiv (𝓡 n) 𝓘(ℝ, W) e (gamma z x)
        (jV (gamma z) x) : W) x := by
    have hchain : fderiv ℝ (fun y => e (gamma z y)) x =
        (mfderiv (𝓡 n) 𝓘(ℝ, W) e (gamma z x)).comp
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (gamma z) x) := by
      rw [← mfderiv_eq_fderiv]
      exact mfderiv_comp x (he.mdifferentiable (by simp)).mdifferentiableAt
        ((hC2 z x).mdifferentiableAt (by norm_num))
    exact ((oD z).differentiable (by norm_num) x).hasDerivAt.congr_deriv
      (congrArg (fun L : ℝ →L[ℝ] W => L 1) hchain)
  have kYW : Qc (fun z : Z × ℝ =>
      (mfderiv (𝓡 n) 𝓘(ℝ, W) e (gamma z.1 z.2)
        (jV (gamma z.1) z.2) : W)) :=
    fO.congr (fun z => (hderiv z.1 z.2).deriv)
  have eLb : Qc (fun z : Z × ℝ =>
      bsK (n := n) (gamma z.1) z.2) :=
    continuousOn_univ.mp
      (u9.d5g he hU heU jD bEJ
        (fun z : Z × ℝ => gamma z.1 z.2)
        (fun z => jV (gamma z.1) z.2)
        kN.continuousOn kYW.continuousOn)
  have dxC : Qc (fun z : Z × ℝ =>
      (u9.auE D e (gamma z.1 z.2)
        (jV (gamma z.1) z.2) (jV (gamma z.1) z.2) : W)) := by
    apply (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).comp
    apply continuous_pi
    intro i
    have hei : Qp (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => e x i) :=
      (EuclideanSpace.proj i).contDiff.contMDiff.comp he
    exact uBA D hei kN eLb
  have kYX : Qc (fun z : Z × ℝ =>
      (mfderiv (𝓡 n) 𝓘(ℝ, W) e (gamma z.1 z.2)
        (adf D (gamma z.1)
          (fun y => jV (gamma z.1) y) z.2) : W)) := by
    apply (kJ.sub dxC).congr
    intro z
    simp only [Pi.sub_apply]
    rw [u9.gqT D he (hC2 z.1) z.2]
    abel
  exact ⟨kN, eLb, continuousOn_univ.mp
    (u9.d5g he hU heU jD bEJ
      (fun z : Z × ℝ => gamma z.1 z.2)
      (fun z => adf D (gamma z.1)
        (fun y => jV (gamma z.1) y) z.2)
      kN.continuousOn kYX.continuousOn)⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory Bundle
open scoped Manifold ContDiff Topology Bundle ENNReal
universe u
namespace PoincareMT
variable {M : Type u} [Qb M] [T2Space M]
  [Qd lQ M] [Qg (𝓡 3) ∞ M]
theorem uCa
    (g : RiemannianMetric 3 M) (D : aO g)
    {r S B : ℝ} (hr : 0 < r) (hS : 0 ≤ S)
    (H : ℝ × (M × M) → M)
    (hH : Qe
      (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) ∞ H
      (Ioo (-1 : ℝ) 2 ×ˢ
        {pq : M × M | g.edist pq.1 pq.2 < ENNReal.ofReal r}))
    (hB : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p q : M,
      g.edist p q ≤ ENNReal.ofReal (r / 2) →
      ∀ v : Qf (𝓡 3) p, g.cV p v ≤ S →
      ∀ w : Qf (𝓡 3) q, g.cV q w ≤ S →
        g.cV (H (t, p, q))
          (mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) H
            (t, p, q) (0, v, w)) ≤ B)
    {N : ℕ} (hN : 0 < N) (gamma : yW (M := M))
    (polygon : aO2 g D N)
    (bWD : csF gamma polygon)
    (hbound : ∀ x ∈ Icc (0 : ℝ) c9,
      g.cV (qo gamma x)
        (jV (qo gamma) x) ≤ S)
    (tO : ∀ x : ℝ,
      g.edist (qo gamma x) (polygon.map x) < ENNReal.ofReal (r / 2)) :
    ∀ᵐ z ∂volume.restrict pJ,
      g.cV (H (z 1, qo gamma (z 0), polygon.map (z 0)))
        (mfderiv (𝓡 2) (𝓡 3)
          (fun p : aW => H (p 1, qo gamma (p 0),
            polygon.map (p 0))) z (EuclideanSpace.basisFun (Fin 2) ℝ 0)) ≤ B := by
  have hU : IsOpen {pq : M × M | g.edist pq.1 pq.2 < ENNReal.ofReal r} := by
    let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace lQ M
    let : Bundle.RiemannianBundle (Qf (𝓡 3) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let : Qy lQ (Qf (𝓡 3) : M → Type _) :=
      ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
    let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
    exact isOpen_lt continuous_edist continuous_const
  have uCb := oC7 hN polygon
    (Proofs.lT.bn9 gamma)
    (Proofs.lT.bEE gamma) bWD hS hbound
  filter_upwards [oC1 hN] with z hz
  obtain ⟨j, hzj⟩ := hz
  have hcell : z ∈ baj j := interior_subset hzj
  have hdom := lbP hN j hcell
  have htime : z 1 ∈ Icc (0 : ℝ) 1 := ⟨hdom.2.2.1, hdom.2.2.2⟩
  have aI4 : z 1 ∈ Ioo (-1 : ℝ) 2 := by
    constructor <;> linarith [htime.1, htime.2]
  have hs : z 0 - acv N j ∈ Icc (0 : ℝ) (agY N) := by
    constructor <;> linarith [hcell.1, hcell.2.1]
  have am5 : polygon.map (z 0) =
      (polygon.side j).map (z 0 - acv N j) :=
    (lbN polygon j hzj).self_of_nhds
  have oDg : g.edist (qo gamma (z 0))
      ((polygon.side j).map (z 0 - acv N j)) < ENNReal.ofReal (r / 2) := by
    rw [← am5]
    exact tO (z 0)
  have hpq : g.edist (qo gamma (z 0))
      ((polygon.side j).map (z 0 - acv N j)) < ENNReal.ofReal r :=
    oDg.trans ((ENNReal.ofReal_lt_ofReal_iff hr).mpr (by linarith))
  let beta : ℝ → M := fun x => (polygon.side j).map (x - acv N j)
  have dmM : Ql 𝓘(ℝ, ℝ) (𝓡 3)
      (qo gamma) (z 0) :=
    (Proofs.lT.bn9 gamma (z 0)).mdifferentiableAt one_ne_zero
  have d6J : Ql 𝓘(ℝ, ℝ) (𝓡 3)
      (polygon.side j).map (z 0 - acv N j) :=
    ((polygon.side j).smooth.contMDiffAt
      ((polygon.side j).aHN.mem_nhds
        ((polygon.side j).adn hs))).mdifferentiableAt (by simp)
  have uCc : Ql 𝓘(ℝ, ℝ) (𝓡 3) beta (z 0) :=
    d6J.comp (z 0) ((hasDerivAt_id (z 0)).sub_const
      (acv N j)).differentiableAt.mdifferentiableAt
  have cHA : Ql
      (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) H
        (z 1, qo gamma (z 0), beta (z 0)) := by
    have hmem : (z 1, qo gamma (z 0), beta (z 0)) ∈
        Ioo (-1 : ℝ) 2 ×ˢ {pq : M × M | g.edist pq.1 pq.2 < ENNReal.ofReal r} :=
      ⟨aI4, hpq⟩
    exact (hH.contMDiffAt ((isOpen_Ioo.prod hU).mem_nhds hmem)).mdifferentiableAt
      (by simp)
  have h8P : g.cV (beta (z 0)) (jV beta (z 0)) ≤ S := by
    change g.cV ((polygon.side j).map (z 0 - acv N j))
      (jV (fun x => (polygon.side j).map (x - acv N j)) (z 0)) ≤ S
    rw [uA2 (polygon.side j) hs]
    exact uCb j
  have ae3 := oC2
    (gamma := qo gamma) (H := H) polygon j hzj
  have hvalue := ae3.self_of_nhds
  change H (z 1, qo gamma (z 0), polygon.map (z 0)) =
    H (z 1, qo gamma (z 0), beta (z 0)) at hvalue
  have hderiv := ae3.mfderiv_eq (I := 𝓡 2) (I' := 𝓡 3)
  rw [hvalue, hderiv]
  rw [k6v z dmM uCc cHA]
  exact hB (z 1) htime (qo gamma (z 0)) (beta (z 0))
    oDg.le (jV (qo gamma) (z 0))
    (hbound (z 0) ⟨hdom.1, hdom.2.1⟩) (jV beta (z 0)) h8P
theorem uCd
    (g : RiemannianMetric 3 M) (D : aO g)
    (hcompact : Qs (univ : Set M))
    {r : ℝ} (hr : 0 < r) (H : ℝ × (M × M) → M)
    (hH : Qe
      (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) ∞ H
      (Ioo (-1 : ℝ) 2 ×ˢ
        {pq : M × M | g.edist pq.1 pq.2 < ENNReal.ofReal r}))
    {Z : Type*} [Qb Z] [CompactSpace Z]
    (Gamma : Z → yW (M := M)) (ahj : Qc Gamma) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ N0 : ℕ, 0 < N0 ∧
      ∀ N : ℕ, N0 ≤ N → ∀ z : Z,
        ∀ polygon : aO2 g D N,
          csF (Gamma z) polygon →
          (∀ x : ℝ, g.edist (qo (Gamma z) x) (polygon.map x) <
            ENNReal.ofReal (r / 2)) ∧
          ∀ᵐ p ∂volume.restrict pJ,
            g.cV
              (H (p 1, qo (Gamma z) (p 0), polygon.map (p 0)))
              (mfderiv (𝓡 2) (𝓡 3)
                (fun q : aW => H (q 1, qo (Gamma z) (q 0),
                  polygon.map (q 0))) p (EuclideanSpace.basisFun (Fin 2) ℝ 0)) ≤ B := by
  obtain ⟨S, hS, oM⟩ := jun g Gamma ahj
  obtain ⟨B, hB, hbound⟩ :=
    juo g hcompact hr H hH S
  obtain ⟨N0, hN0, aIG⟩ := jwM (S := S) (half_pos hr)
  refine ⟨B, hB, N0, hN0, ?_⟩
  intro N cfS z polygon bWD
  have hN : 0 < N := hN0.trans_le cfS
  have tO : ∀ x : ℝ,
      g.edist (qo (Gamma z) x) (polygon.map x) <
        ENNReal.ofReal (r / 2) := by
    intro x
    exact (oC4 hN polygon
      (Proofs.lT.bn9 (Gamma z))
      (Proofs.lT.bEE (Gamma z))
      bWD hS (oM z) x).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff (half_pos hr)).mpr (aIG N cfS))
  exact ⟨tO, uCa
    g D hr hS H hH hbound hN (Gamma z) polygon bWD (oM z) tO⟩
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Filter Set
open scoped Topology ContDiff ComplexConjugate
namespace Complex
def aKd (z : ℂ) : ℂ := (conj z)⁻¹
@[simp] theorem k5O (z : ℂ) :
    aKd (aKd z) = z := by
  simp only [aKd, map_inv₀, conj_conj, inv_inv]
@[simp] theorem h6l (z : ℂ) :
    aKd z = 0 ↔ z = 0 := by
  simp only [aKd, inv_eq_zero, map_eq_zero]
theorem h6j {z : ℂ} (hz : z ≠ 0) :
    Qz ℝ ∞ aKd z := by
  apply conjCLE.contDiff.contDiffAt.inv
  exact star_ne_zero.mpr hz
theorem k5K :
    Tendsto aKd (cocompact ℂ) (𝓝[≠] (0 : ℂ)) := by
  have hi : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝[≠] (0 : ℂ)) := by
    simpa only [Metric.cobounded_eq_cocompact] using (tendsto_inv₀_cobounded' (α := ℂ))
  exact hi.comp conjCLE.toHomeomorph.isClosedEmbedding.tendsto_cocompact
theorem k5J :
    Tendsto aKd (𝓝[≠] (0 : ℂ)) (cocompact ℂ) := by
  have hi : Tendsto (fun z : ℂ => z⁻¹) (𝓝[≠] (0 : ℂ)) (cocompact ℂ) := by
    simpa only [Metric.cobounded_eq_cocompact] using (tendsto_inv₀_nhdsNE_zero (α := ℂ))
  have hh := conjCLE.toHomeomorph.isClosedEmbedding.tendsto_cocompact.comp hi
  convert! hh using 1
  funext z
  exact (map_inv₀ (starRingEnd ℂ) z).symm
def b0G (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  aKd (f (aKd z))
private theorem fJR (f : ℂ ≃ₜ ℂ) (hf0 : f 0 = 0) :
    Qc (b0G f) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z = 0
  · subst z
    apply continuousAt_iff_punctured_nhds.mpr
    have hh := k5K.mono_right nhdsWithin_le_nhds
    have hlim := hh.comp (f.isClosedEmbedding.tendsto_cocompact.comp
      k5J)
    have hr0 : b0G f 0 = 0 := by
      simp only [b0G, aKd, map_zero, inv_zero, hf0]
    rw [hr0]
    exact hlim
  · have hn : f (aKd z) ≠ 0 := by
      intro hh
      exact hz ((h6l z).mp (f.injective (hh.trans hf0.symm)))
    have hfj : ContinuousAt (fun w => f (aKd w)) z :=
      f.continuous.continuousAt.comp (h6j hz).continuousAt
    exact (h6j hn).continuousAt.comp
      (f := fun w => f (aKd w)) hfj
def fJQ (f : ℂ ≃ₜ ℂ) (hf0 : f 0 = 0) : ℂ ≃ₜ ℂ where
  toFun := b0G f
  invFun := b0G f.symm
  left_inv z := by
    simp only [b0G, k5O, f.symm_apply_apply]
  right_inv z := by
    simp only [b0G, k5O, f.apply_symm_apply]
  continuous_toFun := fJR f hf0
  continuous_invFun := fJR f.symm (f.injective (by
    simpa only [f.apply_symm_apply] using hf0.symm))
theorem orA (f : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0)
    (hf : Qm ℂ f (aKd z))
    (hne : f (aKd z) ≠ 0) :
    Qq (b0G f)
      (conj (deriv f (aKd z)) /
        (z ^ 2 * (conj (f (aKd z))) ^ 2)) z := by
  have hh : Qq (fun y => conj (f (conj y)))
      (conj (deriv f (aKd z))) z⁻¹ := by
    simpa only [Function.comp_def, aKd, map_inv₀, conj_conj]
      using hf.hasDerivAt.conj_conj
  have hn : conj (f (conj z⁻¹)) ≠ 0 := by
    apply star_ne_zero.mpr
    simpa only [← map_inv₀, aKd] using hne
  have hd := (hh.comp z (hasDerivAt_inv hz)).inv hn
  convert! hd using 1
  · funext y
    simp only [Pi.inv_apply, b0G, aKd,
      Function.comp_def, map_inv₀]
  · dsimp only [Function.comp_def]
    simp only [aKd, ← map_inv₀, div_eq_mul_inv, mul_inv_rev, neg_mul]
    ring
theorem orw (f : ℂ ≃ₜ ℂ) (hf0 : f 0 = 0)
    (cZE : ∀ᶠ z in cocompact ℂ, Qm ℂ (f : ℂ → ℂ) z) :
    AnalyticAt ℂ (b0G f) 0 := by
  apply analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    _ (fJR f hf0).continuousAt
  filter_upwards [k5J.eventually cZE,
    self_mem_nhdsWithin] with z hz hzne
  have hne : z ≠ 0 := hzne
  apply (orA f hne hz _).differentiableAt
  intro hh
  exact hne ((h6l z).mp (f.injective (hh.trans hf0.symm)))
theorem orH (f : ℂ ≃ₜ ℂ) (hf0 : f 0 = 0)
    (hf : Qj ℝ ∞ (f : ℂ → ℂ))
    (cZE : ∀ᶠ z in cocompact ℂ, Qm ℂ (f : ℂ → ℂ) z) :
    Qj ℝ ∞ (b0G f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z = 0
  · subst z
    exact (orw f hf0 cZE).contDiffAt.restrict_scalars ℝ
  · have hn : f (aKd z) ≠ 0 := by
      intro hh
      exact hz ((h6l z).mp (f.injective (hh.trans hf0.symm)))
    exact (h6j hn).comp z
      (hf.contDiffAt.comp z (h6j hz))
end Complex
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option maxSynthPendingDepth 3
open Set Bundle Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
theorem otc (P : oY.ac5 F circumference)
    (c : ℝ → ℝ → P.charts.Point) (hc : aeE P.flow c)
    (p : M) {t x : ℝ} (ht : t ∈ Ioo a b)
    (hx : (c x t).1 ∈ (chartAt (Qa ℝ (Fin n)) p).source) :
    Qq
      (deriv (fun y => (chartAt (Qa ℝ (Fin n)) p) (c y t).1))
      (deriv (oc P.flow c t) x • bWr P c p 0 t x +
        oc P.flow c t x •
          (oc P.flow c t x • bWr P c p 1 t x -
            M04.axl (F.connection t) (chartAt (Qa ℝ (Fin n)) p)
              ((chartAt (Qa ℝ (Fin n)) p) (c x t).1)
              (oc P.flow c t x • bWr P c p 0 t x)
              (bWr P c p 0 t x))) x := by
  have hv := ((oY.c8U P.flow c hc (Ioo_subset_Icc_self ht)).differentiable
    (by norm_num) x).hasDerivAt
  have hy := otd P c hc p ht hx 0
  have hprod := hv.smul hy
  have hbase : Qc (fun y => (c y t).1) :=
    continuous_fst.comp (hc.wA_regular t (Ioo_subset_Icc_self ht)).continuous
  have hcongr : Qq (deriv (fun y => (chartAt (Qa ℝ (Fin n)) p) (c y t).1))
      (oc P.flow c t x •
        (oc P.flow c t x • bWr P c p 1 t x -
          M04.axl (F.connection t) (chartAt (Qa ℝ (Fin n)) p)
            ((chartAt (Qa ℝ (Fin n)) p) (c x t).1)
            (oc P.flow c t x • bWr P c p 0 t x)
            (bWr P c p 0 t x)) +
        deriv (oc P.flow c t) x • bWr P c p 0 t x) x := by
    apply hprod.congr_of_eventuallyEq
    filter_upwards [hbase.continuousAt
      ((chartAt (Qa ℝ (Fin n)) p).open_source.mem_nhds hx)] with y hy
    simpa using
      (gtR P c hc p (Ioo_subset_Icc_self ht) hy).deriv
  simpa [add_comm] using hcongr
theorem ua7 (P : oY.ac5 F circumference)
    (c : ℝ → ℝ → P.charts.Point) (hc : aeE P.flow c)
    (p : M) {t x : ℝ} (ht : t ∈ Ioo a b)
    (hx : (c x t).1 ∈ (chartAt (EuclideanSpace ℝ (Fin n)) p).source) :
    HasDerivAt (fun r => (chartAt (EuclideanSpace ℝ (Fin n)) p) (c x r).1)
      (let q : ℝ → EuclideanSpace ℝ (Fin n) :=
        fun y => (chartAt (EuclideanSpace ℝ (Fin n)) p) (c y t).1
       (oc P.flow c t x ^ 2)⁻¹ •
          (deriv (deriv q) x +
            M04.axl (F.connection t) (chartAt (EuclideanSpace ℝ (Fin n)) p)
              (q x) (deriv q x) (deriv q x)) -
         (deriv (oc P.flow c t) x / oc P.flow c t x ^ 3) • deriv q x) t := by
  let q : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun y => (chartAt (EuclideanSpace ℝ (Fin n)) p) (c y t).1
  let v := oc P.flow c t
  let y := fun i => bWr P c p i t
  let A := M04.axl (F.connection t)
    (chartAt (EuclideanSpace ℝ (Fin n)) p) (q x)
  have fO : deriv q x = v x • y 0 x :=
    (gtR P c hc p (Ioo_subset_Icc_self ht) hx).deriv
  have kJ : deriv (deriv q) x = deriv v x • y 0 x +
      v x • (v x • y 1 x - A (v x • y 0 x) (y 0 x)) :=
    (otc P c hc p ht hx).deriv
  have hsum : deriv (deriv q) x + A (deriv q x) (deriv q x) =
      deriv v x • y 0 x + v x ^ 2 • y 1 x := by
    rw [fO, kJ]
    have hA : A (v x • y 0 x) (v x • y 0 x) =
        v x • A (v x • y 0 x) (y 0 x) := map_smul _ _ _
    rw [hA, smul_sub, smul_smul, pow_two]
    abel
  have hv : v x ≠ 0 := (oY.aDl P.flow c hc (Ioo_subset_Icc_self ht) x).ne'
  have hcoef : (v x ^ 2)⁻¹ * deriv v x = (deriv v x / v x ^ 3) * v x := by
    field_simp
  apply (k6h P c hc p ht hx).congr_deriv
  change y 1 x = (v x ^ 2)⁻¹ • (deriv (deriv q) x + A (deriv q x) (deriv q x)) -
    (deriv v x / v x ^ 3) • deriv q x
  rw [hsum, fO]
  simp only [smul_add, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hv), one_smul]
  rw [hcoef]
  abel
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.bSv
open Proofs.M09
variable {M : Type u} [Qb M] [Qd lQ M]
  [Qg (𝓡 3) ∞ M]
private theorem omI (L : (ℝ × ℝ) →L[ℝ] ℝ) (hL : L (0, 1) ≠ 0) :
    Function.Bijective (fun z : ℝ × ℝ => (z.1, L z)) := by
  have hrep (z : ℝ × ℝ) : L z = z.1 * L (1, 0) + z.2 * L (0, 1) := by
    have heq : z = z.1 • (1, 0) + z.2 • (0, 1) := by ext <;> simp
    conv_lhs => rw [heq]
    simp only [map_add, map_smul, smul_eq_mul]
  constructor
  · intro x y hxy
    have h1 := congrArg Prod.fst hxy
    have h2 := congrArg Prod.snd hxy
    change x.1 = y.1 at h1
    change L x = L y at h2
    rw [hrep x, hrep y, h1] at h2
    exact Prod.ext h1 (mul_right_cancel₀ hL (add_left_cancel h2))
  · intro y
    refine ⟨(y.1, (y.2 - y.1 * L (1, 0)) / L (0, 1)), ?_⟩
    refine Prod.ext rfl ?_
    change L (y.1, (y.2 - y.1 * L (1, 0)) / L (0, 1)) = y.2
    rw [hrep (y.1, (y.2 - y.1 * L (1, 0)) / L (0, 1))]
    dsimp only
    rw [div_mul_cancel₀ _ hL]
    ring
private theorem tUr {h : ℝ × ℝ → ℝ} {O : Set (ℝ × ℝ)}
    (hO : IsOpen O) (hh : Qt ℝ ∞ h O) {z : ℝ × ℝ} (hz : z ∈ O)
    (hne : fderiv ℝ h z (0, 1) ≠ 0) :
    ∃ e : Jd (ℝ × ℝ) (ℝ × ℝ),
      (e : (ℝ × ℝ) → ℝ × ℝ) = (fun w => (w.1, h w)) ∧ z ∈ e.source ∧
      e.source ⊆ O ∧ Qt ℝ ∞ e.symm e.target := by
  let f : ℝ × ℝ → ℝ × ℝ := fun w => (w.1, h w)
  let L := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ h z)
  have hL : Function.Bijective L := omI _ hne
  let E := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hL.1)
    (LinearMap.range_eq_top.mpr hL.2)
  have hhs := hh.contDiffAt (hO.mem_nhds hz)
  have hfs : Qz ℝ ∞ f z := contDiffAt_fst.prodMk hhs
  have hder : HasFDerivAt f (E : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) z :=
    hasFDerivAt_fst.prodMk ((hhs.differentiableAt (by simp)).hasFDerivAt)
  let e0 := hfs.toOpenPartialHomeomorph f hder (by simp)
  have hz0 : z ∈ e0.source := hfs.mem_toOpenPartialHomeomorph_source hder (by simp)
  let N := O ∩ (fun w => fderiv ℝ h w (0, 1)) ⁻¹' ({0}ᶜ)
  have hdc : Qh (fun w => fderiv ℝ h w (0, 1)) O :=
    (hh.continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply continuousOn_const
  have hN : IsOpen N := hdc.isOpen_inter_preimage hO isClosed_singleton.isOpen_compl
  let e := e0.restrOpen N hN
  have he : (e : (ℝ × ℝ) → ℝ × ℝ) = f := rfl
  refine ⟨e, he, ⟨hz0, hz, hne⟩, (fun _ hw => hw.2.1), ?_⟩
  intro y hy
  have hw := e.map_target hy
  have hhy := hh.contDiffAt (hO.mem_nhds hw.2.1)
  let Ly := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ h (e.symm y))
  have hLy := omI (fderiv ℝ h (e.symm y)) hw.2.2
  let Ey := ContinuousLinearEquiv.ofBijective Ly (LinearMap.ker_eq_bot.mpr hLy.1)
    (LinearMap.range_eq_top.mpr hLy.2)
  have hdy : HasFDerivAt e (Ey : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) (e.symm y) :=
    hasFDerivAt_fst.prodMk ((hhy.differentiableAt (by simp)).hasFDerivAt)
  exact (e.contDiffAt_symm hy hdy (contDiffAt_fst.prodMk hhy)).contDiffWithinAt
private theorem omJ {J : Set ℝ}
    (loops : ℝ → yW (M := M))
    (hc : Qh (fun z : ℝ × ℝ => qo (loops z.2) z.1) (univ ×ˢ J)) :
    Qc (fun z : J × q9 => loops z.1 z.2) := by
  have ha : IsOpenQuotientMap al7 :=
    ⟨dzI.2, dzI.1,
      jr4⟩
  apply (IsOpenQuotientMap.id.prodMap ha).continuous_comp_iff.mp
  have he : ((fun z : J × q9 => loops z.1 z.2) ∘ Prod.map id al7) =
      (fun z : J × ℝ => qo (loops z.1) z.2) := by
    funext z
    exact ((loops z.1).boundary (al7 z.2)).symm
  rw [he]
  exact hc.comp_continuous (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
    (fun z => ⟨mem_univ _, z.1.property⟩)
omit [Qd lQ M] [Qg (𝓡 3) ∞ M] in
private theorem tUs [T2Space M] {J : Set ℝ} (hJ : IsOpen J)
    {c : J × q9 → M} (hc : Qc c) {q : J} {p : q9}
    (hinj : Function.Injective (fun x => c (q, x))) {A : Set q9}
    (hA : IsOpen A) (hp : p ∈ A) :
    ∃ U : Set (ℝ × M), IsOpen U ∧ ((q : ℝ), c (q, p)) ∈ U ∧
      U ⊆ J ×ˢ univ ∧ ∀ t : J, ∀ x : q9, ((t : ℝ), c (t, x)) ∈ U → x ∈ A := by
  let B : Set ((J × M) × q9) :=
    {z | z.2 ∈ Aᶜ ∧ c (z.1.1, z.2) = z.1.2}
  have hB : IsClosed B :=
    (hA.isClosed_compl.preimage continuous_snd).inter
      (isClosed_eq (hc.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
        (continuous_snd.comp continuous_fst))
  have hbad : IsClosed (Prod.fst '' B) := isClosedMap_fst_of_compactSpace B hB
  let W : Set (J × M) := (Prod.fst '' B)ᶜ
  have hW : IsOpen W := hbad.isOpen_compl
  have hqW : (q, c (q, p)) ∈ W := by
    rintro ⟨⟨⟨t, y⟩, x⟩, ⟨hx, he⟩, heq⟩
    have ht : t = q := congrArg Prod.fst heq
    have hy : y = c (q, p) := congrArg Prod.snd heq
    subst t
    subst y
    exact hx (hinj he ▸ hp)
  let incl : J × M → ℝ × M := fun z => (z.1, z.2)
  have hi : IsOpenMap incl := hJ.isOpenMap_subtype_val.prodMap IsOpenMap.id
  refine ⟨incl '' W, hi W hW, mem_image_of_mem incl hqW, ?_, ?_⟩
  · rintro _ ⟨⟨t, y⟩, _, rfl⟩
    exact ⟨t.property, mem_univ y⟩
  · intro t x htx
    obtain ⟨⟨s, y⟩, hsy, he⟩ := htx
    have hst : s = t := Subtype.ext (congrArg Prod.fst he)
    have hy : y = c (t, x) := congrArg Prod.snd he
    subst s
    subst y
    by_contra hx
    exact hsy ⟨((t, c (t, x)), x), ⟨hx, rfl⟩, rfl⟩
set_option backward.isDefEq.respectTransparency false in
private theorem omK
    (V : (t : ℝ) → (p : M) → Qf (𝓡 3) p) (T : Set ℝ)
    (hV : Qe ((𝓘(ℝ, ℝ)).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) ∞
      (fun z : ℝ × M => (⟨z.2, V z.1 z.2⟩ : Qi (𝓡 3) M)) (T ×ˢ univ))
    (p : M) :
    Qt ℝ ∞ (fun z : ℝ × lQ =>
      mfderiv (𝓡 3) (𝓡 3) (chartAt lQ p)
        ((chartAt lQ p).symm z.2) (V z.1 ((chartAt lQ p).symm z.2)))
      (T ×ˢ (chartAt lQ p).target) := by
  have harg : Qe 𝓘(ℝ, ℝ × lQ) ((𝓘(ℝ, ℝ)).prod (𝓡 3)) ∞
      (fun z : ℝ × lQ => (z.1, (chartAt lQ p).symm z.2))
      (T ×ˢ (chartAt lQ p).target) := by
    have h : Qe ((𝓘(ℝ, ℝ)).prod (𝓡 3)) ((𝓘(ℝ, ℝ)).prod (𝓡 3)) ∞
        (fun z : ℝ × lQ => (z.1, (chartAt lQ p).symm z.2))
        (T ×ˢ (chartAt lQ p).target) :=
      contMDiff_fst.contMDiffOn.prodMk
        (contMDiffOn_chart_symm.comp contMDiff_snd.contMDiffOn (fun _ hz => hz.2))
    convert! h using 1 <;> simp only [modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  have aaL := hV.comp harg (fun _ hz => ⟨hz.1, mem_univ _⟩)
  have lC := (cP9 p).comp aaL
    (fun z hz => (chartAt lQ p).map_target hz.2)
  exact lC.contDiffOn.snd
set_option backward.isDefEq.respectTransparency false in
private theorem tUt (p : M) (U : Set (ℝ × M))
    (hsource : ∀ z ∈ U, z.2 ∈ (chartAt lQ p).source)
    (B : ℝ × M → lQ)
    (hB : Qe ((𝓘(ℝ, ℝ)).prod (𝓡 3)) (𝓡 3) ∞ B U) :
    Qe ((𝓘(ℝ, ℝ)).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) ∞
      (fun z : ℝ × M => (⟨z.2, aaf p (B z) z.2⟩ : Qi (𝓡 3) M)) U := by
  have hpair := (contMDiffOn_chart.comp contMDiff_snd.contMDiffOn hsource).prodMk hB
  have oq : Qp ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) ∞
      (fun z : lQ × lQ => (⟨z.1, z.2⟩ : Qi (𝓡 3) lQ)) := by
    convert! (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓡 3) (n := ∞)) using 1
    rw [chartedSpaceSelf_prod]
    rfl
  have htv := oq.comp_contMDiffOn hpair
  have hc : Qe (𝓡 3) (𝓡 3) ∞
      (chartAt lQ p).symm (chartAt lQ p).target := contMDiffOn_chart_symm
  have ht := hc.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
    (chartAt lQ p).open_target.uniqueMDiffOn
  apply (ht.comp htv (fun z hz => (chartAt lQ p).map_source (hsource z hz))).congr
  intro z hz
  change (⟨z.2, aaf p (B z) z.2⟩ : TangentBundle (𝓡 3) M) =
    ⟨(chartAt lQ p).symm ((chartAt lQ p) z.2),
      mfderivWithin (𝓡 3) (𝓡 3) (chartAt lQ p).symm (chartAt lQ p).target
        ((chartAt lQ p) z.2) (B z)⟩
  rw [mfderivWithin_of_isOpen (chartAt lQ p).open_target
    ((chartAt lQ p).map_source (hsource z hz))]
  have he := aUn p (B z) ((chartAt lQ p) z.2)
    ((chartAt lQ p).map_source (hsource z hz))
  rw [(chartAt lQ p).left_inv (hsource z hz)] at he ⊢
  exact congrArg (Bundle.TotalSpace.mk' lQ z.2) he
set_option backward.isDefEq.respectTransparency false in
private theorem tUu (c : ℝ × ℝ → M) (O : Set (ℝ × ℝ))
    (hO : IsOpen O) (hc : Qe 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ c O)
    (z : ℝ × ℝ) (hz : z ∈ O)
    (hne : jV (n := 3) (fun x => c (z.1, x)) z.2 ≠ 0) :
    ∃ (U : Set (ℝ × M)) (Q : Set (ℝ × ℝ))
      (V : (t : ℝ) → (p : M) → Qf (𝓡 3) p),
      IsOpen U ∧ IsOpen Q ∧ z ∈ Q ∧ Q ⊆ O ∧
      (∀ w ∈ Q, (w.1, c w) ∈ U) ∧
      Qe ((𝓘(ℝ, ℝ)).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) ∞
        (fun w : ℝ × M => (⟨w.2, V w.1 w.2⟩ : Qi (𝓡 3) M)) U ∧
      ∀ w ∈ Q, V w.1 (c w) = jV (n := 3) (fun t => c (t, w.2)) w.1 := by
  let p := c z
  let chart := chartAt lQ p
  let S := O ∩ c ⁻¹' chart.source
  have hS : IsOpen S := hc.continuousOn.isOpen_inter_preimage hO chart.open_source
  have hzS : z ∈ S := ⟨hz, mem_chart_source _ _⟩
  let u : ℝ × ℝ → lQ := fun w => chart (c w)
  have hu : Qt ℝ ∞ u S :=
    (contMDiffOn_chart.comp (hc.mono inter_subset_left) (fun _ hw => hw.2)).contDiffOn
  have hds : Qm ℝ u z :=
    (hu.contDiffAt (hS.mem_nhds hzS)).differentiableAt (by simp)
  have tUv : Qj ℝ ∞ (fun x : ℝ => (z.1, x)) := contDiff_const.prodMk contDiff_id
  have oD : Ql 𝓘(ℝ, ℝ) (𝓡 3) (fun x => c (z.1, x)) z.2 :=
    ((hc.contMDiffAt (hO.mem_nhds hz)).comp z.2
      tUv.contDiffAt.contMDiffAt).mdifferentiableAt (by simp)
  have hsp : Qq (fun x => u (z.1, x)) (fderiv ℝ u z (0, 1)) z.2 := by
    simpa only [Function.comp_def, id_eq] using hds.hasFDerivAt.comp_hasDerivAt z.2
      ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))
  have jU := hsp.unique (bWa p (fun x => c (z.1, x)) z.2 hzS.2 oD)
  have hu0 : fderiv ℝ u z (0, 1) ≠ 0 := by
    intro he
    apply hne
    apply ((mdifferentiable_chart (I := 𝓡 3) p).mfderiv hzS.2).injective
    change mfderiv (𝓡 3) (𝓡 3) chart (c z)
      (jV (n := 3) (fun x => c (z.1, x)) z.2) =
      mfderiv (𝓡 3) (𝓡 3) chart (c z) 0
    rw [map_zero, ← jU, he]
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, fderiv ℝ u z (0, 1) j ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hu0 (by ext j; exact hn j)
  let pr : lQ →L[ℝ] ℝ := EuclideanSpace.proj j
  let h : ℝ × ℝ → ℝ := fun w => pr (u w)
  have hh : Qt ℝ ∞ h S := pr.contDiff.comp_contDiffOn hu
  have hne' : fderiv ℝ h z (0, 1) ≠ 0 := by
    have hd := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1))
      (pr.hasFDerivAt.comp z hds.hasFDerivAt).fderiv
    change fderiv ℝ (pr ∘ u) z (0, 1) ≠ 0
    exact hd.trans_ne hj
  obtain ⟨e, he, hze, heS, hinv⟩ := tUr hS hh hzS hne'
  let A : ℝ × M → ℝ × ℝ := fun w => (w.1, pr (chart w.2))
  let U : Set (ℝ × M) := (univ ×ˢ chart.source) ∩ A ⁻¹' e.target
  have hA : Qe ((𝓘(ℝ, ℝ)).prod (𝓡 3)) 𝓘(ℝ, ℝ × ℝ) ∞ A
      (univ ×ˢ chart.source) := by
    have hhA : Qe ((𝓘(ℝ, ℝ)).prod (𝓡 3)) ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ A
        (univ ×ˢ chart.source) := contMDiff_fst.contMDiffOn.prodMk
      (pr.contDiff.contMDiff.comp_contMDiffOn
        (contMDiffOn_chart.comp contMDiff_snd.contMDiffOn (fun _ hw => hw.2)))
    convert! hhA using 1 <;> simp only [modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  have hU : IsOpen U := hA.continuousOn.isOpen_inter_preimage
    (isOpen_univ.prod chart.open_source) e.open_target
  let B : ℝ × M → lQ := fun w => fderiv ℝ u (e.symm (A w)) (1, 0)
  have u7 := hinv.contMDiffOn.comp (hA.mono inter_subset_left) (fun _ hw => hw.2)
  have hdu : Qt ℝ ∞ (fun w => fderiv ℝ u w (1, 0)) S :=
    (hu.fderiv_of_isOpen hS (by simp)).clm_apply contDiffOn_const
  have hB : Qe ((𝓘(ℝ, ℝ)).prod (𝓡 3)) (𝓡 3) ∞ B U :=
    hdu.contMDiffOn.comp u7 (fun _ hw => heS (e.map_target hw.2))
  let V := fun t p => aaf (c z) (B (t, p)) p
  refine ⟨U, e.source, V, hU, e.open_source, hze, fun w hw => (heS hw).1, ?_,
    tUt p U (fun _ hw => hw.1.2) B hB, ?_⟩
  · intro w hw
    refine ⟨⟨mem_univ _, (heS hw).2⟩, ?_⟩
    change (w.1, pr (chart (c w))) ∈ e.target
    simpa only [he, h, u] using e.map_source hw
  · intro w hw
    have heA : A (w.1, c w) = e w := by rw [he]
    change aaf p (fderiv ℝ u (e.symm (A (w.1, c w))) (1, 0)) (c w) = _
    rw [heA, e.left_inv hw]
    have hcw := hc.contMDiffAt (hO.mem_nhds (heS hw).1)
    have tUw : Qj ℝ ∞ (fun t : ℝ => (t, w.2)) := contDiff_id.prodMk contDiff_const
    have hct : Ql 𝓘(ℝ, ℝ) (𝓡 3) (fun t => c (t, w.2)) w.1 :=
      (hcw.comp w.1 tUw.contDiffAt.contMDiffAt).mdifferentiableAt (by simp)
    have hud : Qm ℝ u w :=
      (hu.contDiffAt (hS.mem_nhds (heS hw))).differentiableAt (by simp)
    apply bOK p (fun t => c (t, w.2)) w.1
      (fderiv ℝ u w (1, 0)) (heS hw).2 hct
    simpa only [Function.comp_def, id_eq] using hud.hasFDerivAt.comp_hasDerivAt w.1
      ((hasDerivAt_id w.1).prodMk (hasDerivAt_const w.1 w.2))
set_option backward.isDefEq.respectTransparency false in
private theorem tUx [T2Space M] {J : Set ℝ} (hJ : IsOpen J)
    (loops : ℝ → yW (M := M))
    (hc : Qe 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞
      (fun w : ℝ × ℝ => qo (loops w.1) w.2) (J ×ˢ univ))
    (q : ℝ) (hq : q ∈ J) (hinj : Function.Injective (loops q : q9 → M))
    (x : ℝ) (hne : jV (n := 3) (qo (loops q)) x ≠ 0) :
    ∃ (U : Set (ℝ × M)) (V : (t : ℝ) → (p : M) → Qf (𝓡 3) p),
      IsOpen U ∧ (q, qo (loops q) x) ∈ U ∧ U ⊆ J ×ˢ univ ∧
      Qe ((𝓘(ℝ, ℝ)).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) ∞
        (fun w : ℝ × M => (⟨w.2, V w.1 w.2⟩ : Qi (𝓡 3) M)) U ∧
      ∀ t y : ℝ, (t, qo (loops t) y) ∈ U →
        V t (qo (loops t) y) =
          jV (n := 3) (fun s => qo (loops s) y) t := by
  let c : ℝ × ℝ → M := fun w => qo (loops w.1) w.2
  obtain ⟨U₀, Q, V, hU₀, hQ, hqx, a1B, r7, hV, hagree⟩ :=
    tUu c (J ×ˢ univ) (hJ.prod isOpen_univ) hc (q, x)
      ⟨hq, mem_univ _⟩ hne
  obtain ⟨T₀, hT₀, X₀, hX₀, tUz⟩ := mem_nhds_prod_iff.mp (hQ.mem_nhds hqx)
  obtain ⟨T, g50, hT, hqT⟩ := mem_nhds_iff.mp hT₀
  obtain ⟨X, tUA, hX, hxX⟩ := mem_nhds_iff.mp hX₀
  have hTX : T ×ˢ X ⊆ Q := fun _ hw => tUz ⟨g50 hw.1, tUA hw.2⟩
  have agL : Qc (fun w : J × q9 => loops w.1 w.2) := by
    apply omJ loops
    exact hc.continuousOn.comp continuous_swap.continuousOn (fun _ hw => ⟨hw.2, hw.1⟩)
  have jsk (s y : ℝ) : loops s (al7 y) = c (s, y) :=
    ((loops s).boundary (al7 y)).symm
  obtain ⟨U₁, hU₁, tUB, omL, hcap⟩ := tUs hJ agL
    (q := ⟨q, hq⟩) (p := al7 x) hinj (jr4 X hX)
    (mem_image_of_mem al7 hxX)
  let U := U₀ ∩ U₁ ∩ (T ×ˢ univ)
  have hU : IsOpen U := (hU₀.inter hU₁).inter (hT.prod isOpen_univ)
  have hqU : (q, c (q, x)) ∈ U :=
    ⟨⟨r7 _ hqx, by simpa only [jsk] using tUB⟩, hqT, mem_univ _⟩
  refine ⟨U, V, hU, hqU, fun _ hw => omL hw.1.2,
    hV.mono (inter_subset_left.trans inter_subset_left), ?_⟩
  intro t y hty
  have htJ : t ∈ J := (omL hty.1.2).1
  have tUC : (t, loops t (al7 y)) ∈ U₁ := by
    simpa only [jsk] using hty.1.2
  obtain ⟨z, hzX, hzy⟩ := hcap ⟨t, htJ⟩ (al7 y) tUC
  have d3r : (fun s => c (s, z)) = (fun s => c (s, y)) := by
    funext s
    rw [← jsk, ← jsk, hzy]
  have htz := hagree (t, z) (hTX ⟨hty.2.1, hzX⟩)
  change V t (c (t, z)) = jV (n := 3) (fun s => c (s, z)) t at htz
  rw [congrFun d3r t, d3r] at htz
  exact htz
set_option backward.isDefEq.respectTransparency false in
private theorem tUD
    (V : (t : ℝ) → (p : M) → Qf (𝓡 3) p) (T : Set ℝ) (hT : IsOpen T)
    (hV : Qe ((𝓘(ℝ, ℝ)).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) ∞
      (fun z : ℝ × M => (⟨z.2, V z.1 z.2⟩ : Qi (𝓡 3) M)) (T ×ˢ univ))
    (q : ℝ) (hq : q ∈ T) (p : M) :
    ∃ (W : Set M) (d : ℝ) (phi : M × ℝ → M),
      IsOpen W ∧ p ∈ W ∧ 0 < d ∧
      Qe ((𝓡 3).prod (𝓘(ℝ, ℝ))) (𝓡 3) ∞ phi (W ×ˢ Ioo (-d) d) ∧
      (∀ y ∈ W, phi (y, 0) = y) ∧
      ∀ y ∈ W, ∀ s ∈ Ioo (-d) d,
        q + s ∈ T ∧ Ql 𝓘(ℝ, ℝ) (𝓡 3) (fun r => phi (y, r)) s ∧
          jV (n := 3) (fun r => phi (y, r)) s = V (q + s) (phi (y, s)) := by
  let c := chartAt lQ p
  let v : ℝ × lQ → lQ := fun z =>
    mfderiv (𝓡 3) (𝓡 3) c (c.symm z.2) (V z.1 (c.symm z.2))
  obtain ⟨beta, Q, d, hQ, hpQ, hQS, hd, aam, hzero, azn⟩ :=
    h4V (T ×ˢ c.target) (hT.prod c.open_target)
      v (omK V T hV p) (q, c p) ⟨hq, c.map_source (mem_chart_source _ _)⟩
  let W : Set M := c.source ∩ (fun y => (q, c y)) ⁻¹' Q
  let phi : M × ℝ → M := fun z => c.symm (beta ((q, c z.1), z.2))
  have hW : IsOpen W := (continuousOn_const.prodMk c.continuousOn).isOpen_inter_preimage
    c.open_source hQ
  have hpW : p ∈ W := ⟨mem_chart_source _ _, hpQ⟩
  have harg : Qe ((𝓡 3).prod (𝓘(ℝ, ℝ))) 𝓘(ℝ, (ℝ × lQ) × ℝ) ∞
      (fun z : M × ℝ => ((q, c z.1), z.2)) (W ×ˢ Ioo (-d) d) := by
    have hin : Qe ((𝓡 3).prod (𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ × lQ) ∞
        (fun z : M × ℝ => (q, c z.1)) (W ×ˢ Ioo (-d) d) := by
      have h : Qe ((𝓡 3).prod (𝓘(ℝ, ℝ))) ((𝓘(ℝ, ℝ)).prod (𝓡 3)) ∞
          (fun z : M × ℝ => (q, c z.1)) (W ×ˢ Ioo (-d) d) :=
        contMDiffOn_const.prodMk
          (contMDiffOn_chart.comp contMDiff_fst.contMDiffOn (fun _ hz => hz.1.1))
      convert! h using 1 <;> simp only [modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    convert! hin.prodMk contMDiff_snd.contMDiffOn using 1 <;>
      simp only [modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  have hb : Qe ((𝓡 3).prod (𝓘(ℝ, ℝ))) (𝓡 3) ∞
      (fun z : M × ℝ => beta ((q, c z.1), z.2)) (W ×ˢ Ioo (-d) d) :=
    aam.contMDiffOn.comp harg (fun _ hz => ⟨hz.1.2, hz.2⟩)
  have jw : Qe ((𝓡 3).prod (𝓘(ℝ, ℝ))) (𝓡 3) ∞
      phi (W ×ˢ Ioo (-d) d) :=
    contMDiffOn_chart_symm.comp hb (fun z hz => (azn _ hz.1.2 _ hz.2).1.2)
  refine ⟨W, d, phi, hW, hpW, hd, jw, ?_, ?_⟩
  · intro y hy
    exact (congrArg c.symm (hzero (q, c y) hy.2)).trans (c.left_inv hy.1)
  · intro y hy s hs
    have ho := azn (q, c y) hy.2 s hs
    have hc := (mdifferentiable_chart (I := 𝓡 3) p).mdifferentiableAt_symm ho.1.2
    have ha := ho.2.differentiableAt.mdifferentiableAt
    refine ⟨ho.1.1, hc.comp s ha, ?_⟩
    have hv := ep9 p (fun r => beta ((q, c y), r))
      univ s (v (q + s, beta ((q, c y), s))) (uniqueDiffWithinAt_univ) ho.2 ho.1.2
    simp only [acy, mfderivWithin_univ] at hv
    change jV (n := 3) (fun r => c.symm (beta ((q, c y), r))) s =
      mfderiv (𝓡 3) (𝓡 3) c.symm (beta ((q, c y), s))
        (v (q + s, beta ((q, c y), s))) at hv
    change jV (n := 3) (fun r => c.symm (beta ((q, c y), r))) s = _
    rw [hv]
    rw [← aUn p _ _ ho.1.2]
    exact bms p _ _ (c.map_target ho.1.2)
set_option backward.isDefEq.respectTransparency false in
private theorem tUE
    (V : (t : ℝ) → (p : M) → Qf (𝓡 3) p) (T : Set ℝ) (hT : IsOpen T)
    (hV : Qe ((𝓘(ℝ, ℝ)).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) ∞
      (fun z : ℝ × M => (⟨z.2, V z.1 z.2⟩ : Qi (𝓡 3) M)) (T ×ˢ univ))
    (f g : ℝ → M) (q : ℝ) (hq : q ∈ T) (heq : f q = g q)
    (hf : ∀ᶠ t in 𝓝 q, t ∈ T ∧ Ql 𝓘(ℝ, ℝ) (𝓡 3) f t ∧
      jV (n := 3) f t = V t (f t))
    (hg : ∀ᶠ t in 𝓝 q, t ∈ T ∧ Ql 𝓘(ℝ, ℝ) (𝓡 3) g t ∧
      jV (n := 3) g t = V t (g t)) : f =ᶠ[𝓝 q] g := by
  let p := f q
  let c := chartAt lQ p
  let v : ℝ × lQ → lQ := fun z =>
    mfderiv (𝓡 3) (𝓡 3) c (c.symm z.2) (V z.1 (c.symm z.2))
  have hp : f q ∈ c.source := mem_chart_source _ _
  have hfc : ∀ᶠ t in 𝓝 q, f t ∈ c.source :=
    hf.self_of_nhds.2.1.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hp)
  have hgc : ∀ᶠ t in 𝓝 q, g t ∈ c.source :=
    hg.self_of_nhds.2.1.continuousAt.preimage_mem_nhds
      (c.open_source.mem_nhds (heq ▸ hp))
  have hf' : ∀ᶠ t in 𝓝 q, (t, c (f t)) ∈ T ×ˢ c.target ∧
      Qq (fun s => c (f s)) (v (t, c (f t))) t := by
    filter_upwards [hf, hfc] with t ht hc
    refine ⟨⟨ht.1, c.map_source hc⟩, ?_⟩
    have hh := bWa p f t hc ht.2.1
    change HasDerivAt (fun s => c (f s))
      (mfderiv (𝓡 3) (𝓡 3) c (c.symm (c (f t))) (V t (c.symm (c (f t))))) t
    rw [c.left_inv hc]
    simpa only [ht.2.2] using hh
  have hg' : ∀ᶠ t in 𝓝 q, (t, c (g t)) ∈ T ×ˢ c.target ∧
      Qq (fun s => c (g s)) (v (t, c (g t))) t := by
    filter_upwards [hg, hgc] with t ht hc
    refine ⟨⟨ht.1, c.map_source hc⟩, ?_⟩
    have hh := bWa p g t hc ht.2.1
    change HasDerivAt (fun s => c (g s))
      (mfderiv (𝓡 3) (𝓡 3) c (c.symm (c (g t))) (V t (c.symm (c (g t))))) t
    rw [c.left_inv hc]
    simpa only [ht.2.2] using hh
  have he := jsl (T ×ˢ c.target) (hT.prod c.open_target) v
    ((omK V T hV p).of_le (by simp))
    (fun t => c (f t)) (fun t => c (g t)) q ⟨hq, c.map_source hp⟩
    (congrArg c heq) hf' hg'
  filter_upwards [he, hfc, hgc] with t ht hf hg
  exact c.injOn hf hg ht
theorem omC [T2Space M]
    (V : (t : ℝ) → (p : M) → Qf (𝓡 3) p) (T : Set ℝ) (hT : IsOpen T)
    (hV : Qe ((𝓘(ℝ, ℝ)).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) ∞
      (fun z : ℝ × M => (⟨z.2, V z.1 z.2⟩ : Qi (𝓡 3) M)) (T ×ˢ univ))
    (I : Set ℝ) (hI : IsOpen I) (hconn : IsPreconnected I) (hIT : I ⊆ T)
    (f g : ℝ → M) (q : ℝ) (hq : q ∈ I) (heq : f q = g q)
    (hf : ∀ t ∈ I, Ql 𝓘(ℝ, ℝ) (𝓡 3) f t ∧
      jV (n := 3) f t = V t (f t))
    (hg : ∀ t ∈ I, Ql 𝓘(ℝ, ℝ) (𝓡 3) g t ∧
      jV (n := 3) g t = V t (g t)) : EqOn f g I := by
  let : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp hconn
  let A : Set I := {t | f t = g t}
  have hfc : Qh f I := fun t ht => (hf t ht).1.continuousAt.continuousWithinAt
  have hgc : Qh g I := fun t ht => (hg t ht).1.continuousAt.continuousWithinAt
  have hclosed : IsClosed A := isClosed_eq hfc.domRestrict hgc.domRestrict
  have hopen : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have hf' : ∀ᶠ r in 𝓝 (t : ℝ), r ∈ T ∧ Ql 𝓘(ℝ, ℝ) (𝓡 3) f r ∧
        jV (n := 3) f r = V r (f r) :=
      Filter.Eventually.mono (hI.mem_nhds t.property) (fun r hr => ⟨hIT hr, hf r hr⟩)
    have hg' : ∀ᶠ r in 𝓝 (t : ℝ), r ∈ T ∧ Ql 𝓘(ℝ, ℝ) (𝓡 3) g r ∧
        jV (n := 3) g r = V r (g r) :=
      Filter.Eventually.mono (hI.mem_nhds t.property) (fun r hr => ⟨hIT hr, hg r hr⟩)
    exact continuousAt_subtype_val.preimage_mem_nhds
      (tUE V T hT hV f g t (hIT t.property) ht hf' hg')
  have bFk : A = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨⟨q, hq⟩, heq⟩
  intro t ht
  have hm : (⟨t, ht⟩ : I) ∈ A := by rw [bFk]; exact mem_univ _
  exact hm
set_option backward.isDefEq.respectTransparency false in
theorem omB [T2Space M]
    (V : (t : ℝ) → (p : M) → Qf (𝓡 3) p) (T : Set ℝ) (hT : IsOpen T)
    (hV : Qe ((𝓘(ℝ, ℝ)).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) ∞
      (fun z : ℝ × M => (⟨z.2, V z.1 z.2⟩ : Qi (𝓡 3) M)) (T ×ˢ univ))
    (q : ℝ) (hq : q ∈ T) (K : Set M) (hK : Qs K) (hne : K.Nonempty) :
    ∃ (G : Set M) (d : ℝ) (dQ : M × ℝ → M),
      IsOpen G ∧ K ⊆ G ∧ 0 < d ∧ (∀ s ∈ Ioo (-d) d, q + s ∈ T) ∧
      Qe ((𝓡 3).prod (𝓘(ℝ, ℝ))) (𝓡 3) ∞ dQ (G ×ˢ Ioo (-d) d) ∧
      (∀ y ∈ G, dQ (y, 0) = y) ∧
      ∀ y ∈ G, ∀ s ∈ Ioo (-d) d,
        Ql 𝓘(ℝ, ℝ) (𝓡 3) (fun r => dQ (y, r)) s ∧
          jV (n := 3) (fun r => dQ (y, r)) s = V (q + s) (dQ (y, s)) := by
  classical
  choose W d phi hW hp hd jw hzero azn using (fun p => tUD V T hT hV q hq p)
  obtain ⟨S, hcover⟩ := hK.elim_finite_subcover W hW
    (fun p _ => mem_iUnion.mpr ⟨p, hp p⟩)
  have hS : S.Nonempty := by
    obtain ⟨p, hpK⟩ := hne
    obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp (hcover hpK)
    exact ⟨i, hi⟩
  let δ := S.inf' hS d
  have hδ : 0 < δ := (Finset.lt_inf'_iff hS).mpr (fun i _ => hd i)
  have hδd (i : M) (hi : i ∈ S) : δ ≤ d i := Finset.inf'_le d hi
  have cQ (i : M) (hi : i ∈ S) : Ioo (-δ) δ ⊆ Ioo (-(d i)) (d i) := by
    intro s hs
    exact ⟨lt_of_le_of_lt (neg_le_neg (hδd i hi)) hs.1, hs.2.trans_le (hδd i hi)⟩
  let G : Set M := ⋃ i ∈ S, W i
  have hG : IsOpen G := isOpen_biUnion (fun i _ => hW i)
  have hchoose (y : G) : ∃ i, i ∈ S ∧ (y : M) ∈ W i := by
    obtain ⟨i, hi, hy⟩ := mem_iUnion₂.mp y.property
    exact ⟨i, hi, hy⟩
  choose idx jsm h4W using hchoose
  let dQ : M × ℝ → M := fun z => if h : z.1 ∈ G then phi (idx ⟨z.1, h⟩) z else z.1
  let T' : Set ℝ := (fun s => q + s) ⁻¹' T
  let V' := fun s p => V (q + s) p
  have hT' : IsOpen T' := hT.preimage (continuous_const.add continuous_id)
  have hV' : Qe ((𝓘(ℝ, ℝ)).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) ∞
      (fun z : ℝ × M => (⟨z.2, V' z.1 z.2⟩ : Qi (𝓡 3) M)) (T' ×ˢ univ) :=
    hV.comp ((contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
      (fun _ hz => ⟨hz.1, mem_univ _⟩)
  have htime : ∀ s ∈ Ioo (-δ) δ, q + s ∈ T := by
    obtain ⟨i, hi⟩ := hS
    intro s hs
    exact (azn i i (hp i) s (cQ i hi hs)).1
  have omM : (0 : ℝ) ∈ Ioo (-δ) δ := by constructor <;> linarith
  have adq (i j y : M) (hi : i ∈ S) (hj : j ∈ S)
      (hyi : y ∈ W i) (hyj : y ∈ W j) :
      EqOn (fun s => phi i (y, s)) (fun s => phi j (y, s)) (Ioo (-δ) δ) := by
    apply omC V' T' hT' hV' (Ioo (-δ) δ) isOpen_Ioo isPreconnected_Ioo
      (fun s hs => htime s hs) _ _ 0 omM
      ((hzero i y hyi).trans (hzero j y hyj).symm)
    · intro s hs
      exact (azn i y hyi s (cQ i hi hs)).2
    · intro s hs
      exact (azn j y hyj s (cQ j hj hs)).2
  have heq (i : M) (hi : i ∈ S) (y : M) (hy : y ∈ W i) (s : ℝ) (hs : s ∈ Ioo (-δ) δ) :
      dQ (y, s) = phi i (y, s) := by
    have hyG : y ∈ G := mem_iUnion₂.mpr ⟨i, hi, hy⟩
    change (if h : y ∈ G then phi (idx ⟨y, h⟩) (y, s) else y) = _
    rw [dif_pos hyG]
    exact adq _ i y (jsm ⟨y, hyG⟩) hi (h4W ⟨y, hyG⟩) hy hs
  refine ⟨G, δ, dQ, hG, hcover, hδ, htime, ?_, ?_, ?_⟩
  · intro z hz
    let i := idx ⟨z.1, hz.1⟩
    have hi := jsm ⟨z.1, hz.1⟩
    have hzW := h4W ⟨z.1, hz.1⟩
    have hlocal := (jw i).contMDiffAt
      ((hW i).prod isOpen_Ioo |>.mem_nhds ⟨hzW, cQ i hi hz.2⟩)
    have ae3 : dQ =ᶠ[𝓝 z] phi i := by
      filter_upwards [(hW i |>.prod isOpen_Ioo).mem_nhds ⟨hzW, hz.2⟩] with w hw
      exact heq i hi w.1 hw.1 w.2 hw.2
    exact (hlocal.congr_of_eventuallyEq ae3).contMDiffWithinAt
  · intro y hy
    exact (heq _ (jsm ⟨y, hy⟩) y (h4W ⟨y, hy⟩) 0 omM).trans
      (hzero _ y (h4W ⟨y, hy⟩))
  · intro y hy s hs
    let i := idx ⟨y, hy⟩
    have hi := jsm ⟨y, hy⟩
    have hyW := h4W ⟨y, hy⟩
    have hh := (azn i y hyW s (cQ i hi hs)).2
    have ae3 : (fun r => dQ (y, r)) =ᶠ[𝓝 s] (fun r => phi i (y, r)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
      exact heq i hi y hyW r hr
    refine ⟨hh.1.congr_of_eventuallyEq ae3, ?_⟩
    have hder := congrArg (fun L : ℝ →L[ℝ] Qf (𝓡 3) (dQ (y, s)) => L 1)
      (ae3.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3))
    exact hder.trans (hh.2.trans (congrArg (fun p => (V (q + s) p : lQ))
      ae3.self_of_nhds.symm))
set_option backward.isDefEq.respectTransparency false in
private theorem tUF {ι : Type*} [Fintype ι]
    (U : ι → Set (ℝ × M)) (hU : ∀ i, IsOpen (U i))
    (ρ : ι → ℝ × M → ℝ)
    (hρ : ∀ i, Qp ((𝓘(ℝ, ℝ)).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (ρ i))
    (hsupp : ∀ i, tsupport (ρ i) ⊆ U i)
    (X : ι → ℝ → (p : M) → Qf (𝓡 3) p)
    (hX : ∀ i, Qe ((𝓘(ℝ, ℝ)).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) ∞
      (fun z : ℝ × M => (⟨z.2, X i z.1 z.2⟩ : Qi (𝓡 3) M)) (U i)) :
    Qp ((𝓘(ℝ, ℝ)).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) ∞
      (fun z : ℝ × M => (⟨z.2, ∑ i, ρ i z • X i z.1 z.2⟩ : Qi (𝓡 3) M)) := by
  let P := (𝓘(ℝ, ℝ)).prod (𝓡 3)
  let A : ι → (z : ℝ × M) → Qf P z := fun i z => (0, X i z.1 z.2)
  have hA (i : ι) : Qp P (P.prod 𝓘(ℝ, ℝ × lQ)) ∞
      (fun z : ℝ × M => (⟨z, ρ i z • A i z⟩ : Qi P (ℝ × M))) :=
    (hρ i).contMDiffOn.smul_section_of_tsupport (hU i) (hsupp i)
      (jsn (X i) (U i) (hX i))
  have hsum : Qp P (P.prod 𝓘(ℝ, ℝ × lQ)) ∞
      (fun z : ℝ × M => (⟨z, ∑ i, ρ i z • A i z⟩ : Qi P (ℝ × M))) :=
    ContMDiff.sum_section (fun i _ => hA i)
  have r8 : Qp (P.prod 𝓘(ℝ, ℝ × lQ)) ((𝓡 3).prod (𝓡 3)) ∞
      (tangentMap P (𝓡 3) (@Prod.snd ℝ M)) :=
    (contMDiff_snd (n := ∞)).contMDiff_tangentMap (by simp)
  apply (r8.comp hsum).congr
  intro z
  change (⟨z.2, ∑ i, ρ i z • X i z.1 z.2⟩ : TangentBundle (𝓡 3) M) =
    tangentMap ((𝓘(ℝ, ℝ)).prod (𝓡 3)) (𝓡 3) (@Prod.snd ℝ M)
      ⟨z, ∑ i, ρ i z • A i z⟩
  rw [tangentMap_prodSnd]
  apply congrArg (fun v : Qf (𝓡 3) z.2 => (⟨z.2, v⟩ : Qi (𝓡 3) M))
  change (∑ i, ρ i z • X i z.1 z.2) = (∑ i, ρ i z • A i z).2
  calc
    _ = ∑ i, (ContinuousLinearMap.snd ℝ ℝ lQ) (ρ i z • A i z) := rfl
    _ = _ := (map_sum (ContinuousLinearMap.snd ℝ ℝ lQ) _ _).symm
set_option backward.isDefEq.respectTransparency false in
theorem tT5 [T2Space M] [SigmaCompactSpace M]
    {J : Set ℝ} (hJ : IsOpen J) (loops : ℝ → yW (M := M))
    (hc : Qe 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞
      (fun w : ℝ × ℝ => qo (loops w.1) w.2) (J ×ˢ univ))
    (q : ℝ) (hq : q ∈ J) (hinj : Function.Injective (loops q : q9 → M))
    (hreg : ∀ x, jV (n := 3) (qo (loops q)) x ≠ 0) :
    ∃ (T : Set ℝ) (V : (t : ℝ) → (p : M) → Qf (𝓡 3) p),
      IsOpen T ∧ q ∈ T ∧ T ⊆ J ∧
      Qp ((𝓘(ℝ, ℝ)).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) ∞
        (fun w : ℝ × M => (⟨w.2, V w.1 w.2⟩ : Qi (𝓡 3) M)) ∧
      ∀ t ∈ T, ∀ x : ℝ, V t (qo (loops t) x) =
        jV (n := 3) (fun s => qo (loops s) x) t := by
  classical
  have hlocal (p : q9) :
      ∃ (U : Set (ℝ × M)) (V : (t : ℝ) → (y : M) → Qf (𝓡 3) y),
        IsOpen U ∧ (q, loops q p) ∈ U ∧ U ⊆ J ×ˢ univ ∧
        Qe ((𝓘(ℝ, ℝ)).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) ∞
          (fun w : ℝ × M => (⟨w.2, V w.1 w.2⟩ : Qi (𝓡 3) M)) U ∧
        ∀ t x : ℝ, (t, qo (loops t) x) ∈ U →
          V t (qo (loops t) x) =
            jV (n := 3) (fun s => qo (loops s) x) t := by
    obtain ⟨x, rfl⟩ := dzI.2 p
    have he : loops q (al7 x) = qo (loops q) x :=
      ((loops q).boundary (al7 x)).symm
    rw [he]
    exact tUx hJ loops hc q hq hinj x (hreg x)
  choose U X hU hcenter hUJ hX hagree using hlocal
  let K : Set (ℝ × M) := range (fun p : q9 => (q, loops q p))
  have hK : Qs K := isCompact_range (continuous_const.prodMk (loops q).continuous)
  obtain ⟨S, hcover⟩ := hK.elim_finite_subcover U hU (by
    rintro _ ⟨p, rfl⟩
    exact mem_iUnion.mpr ⟨p, hcenter p⟩)
  let O : Option S → Set (ℝ × M) := fun i => i.elim Kᶜ (fun p => U p)
  let Y : Option S → ℝ → (p : M) → Qf (𝓡 3) p :=
    fun i => i.elim (fun _ _ => 0) (fun p => X p)
  have hO : ∀ i, IsOpen (O i) := fun i => by
    cases i with
    | none => exact hK.isClosed.isOpen_compl
    | some p => exact hU p
  have kL : univ ⊆ ⋃ i, O i := by
    intro w _
    by_cases hw : w ∈ K
    · obtain ⟨p, hp, hwU⟩ := mem_iUnion₂.mp (hcover hw)
      exact mem_iUnion.mpr ⟨some ⟨p, hp⟩, hwU⟩
    · exact mem_iUnion.mpr ⟨none, hw⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    ((𝓘(ℝ, ℝ)).prod (𝓡 3)) isClosed_univ O hO kL
  have hY (i : Option S) :
      Qe ((𝓘(ℝ, ℝ)).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) ∞
        (fun w : ℝ × M => (⟨w.2, Y i w.1 w.2⟩ : Qi (𝓡 3) M)) (O i) := by
    cases i with
    | none => exact ((Bundle.contMDiff_zeroSection (IB := 𝓡 3) (F := lQ)
        (𝕜 := ℝ) (E := Qf (𝓡 3))).comp contMDiff_snd).contMDiffOn
    | some p => exact hX p
  let V := fun t p => ∑ i : Option S, ρ i (t, p) • Y i t p
  have hV := tUF O hO (fun i => ρ i)
    (fun i => (ρ i).contMDiff) hρ Y hY
  let N : Set (ℝ × M) := (tsupport (ρ none))ᶜ
  have hN : IsOpen N := (isClosed_tsupport _).isOpen_compl
  have hKN : K ⊆ N := fun w hw hws => hρ none hws hw
  have aev (t x : ℝ) (htx : (t, qo (loops t) x) ∈ N) :
      V t (qo (loops t) x) =
        jV (n := 3) (fun s => qo (loops s) x) t := by
    have hsum : ∑ i : Option S, ρ i (t, qo (loops t) x) = 1 := by
      simpa only [finsum_eq_sum_of_fintype] using
        ρ.sum_eq_one (mem_univ (t, qo (loops t) x))
    change (∑ i : Option S, ρ i (t, qo (loops t) x) •
      Y i t (qo (loops t) x)) = _
    calc
      _ = ∑ i : Option S, ρ i (t, qo (loops t) x) •
          jV (n := 3) (fun s => qo (loops s) x) t := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : ρ i (t, qo (loops t) x) = 0
        · simp only [hi, zero_smul]
        · have hmem := hρ i (subset_tsupport (ρ i) (Function.mem_support.mpr hi))
          cases i with
          | none => exact False.elim (htx (subset_tsupport (ρ none) (Function.mem_support.mpr hi)))
          | some p => rw [show Y (some p) t (qo (loops t) x) =
                jV (n := 3) (fun s => qo (loops s) x) t from
              hagree p t x hmem]
      _ = _ := by rw [← Finset.sum_smul, hsum, one_smul]
  have a0x : Qc (fun w : J × q9 => loops w.1 w.2) :=
    omJ loops
      (hc.continuousOn.comp continuous_swap.continuousOn (fun _ hw => ⟨hw.2, hw.1⟩))
  have iJ : ∀ᶠ t : J in 𝓝 ⟨q, hq⟩, ∀ p : q9, ((t : ℝ), loops t p) ∈ N := by
    have hh := isCompact_univ.eventually_forall_of_forall_eventually
      (x₀ := (⟨q, hq⟩ : J)) (P := fun t : J => fun p : q9 =>
        ((t : ℝ), loops t p) ∈ N) (fun p (_ : p ∈ (univ : Set q9)) =>
        (hN.preimage ((continuous_subtype_val.comp continuous_fst).prodMk a0x)).mem_nhds
          (show ((q : ℝ), loops q p) ∈ N from hKN ⟨p, rfl⟩))
    simpa only [mem_univ, forall_true_left] using hh
  obtain ⟨B, hBsub, hB, hqB⟩ := mem_nhds_iff.mp iJ
  refine ⟨Subtype.val '' B, V, hJ.isOpenMap_subtype_val B hB, ⟨⟨q, hq⟩, hqB, rfl⟩,
    (by rintro t ⟨s, _, rfl⟩; exact s.property), hV, ?_⟩
  rintro t ⟨s, hs, rfl⟩ x
  apply aev
  have he : loops s (al7 x) = qo (loops s) x :=
    ((loops s).boundary (al7 x)).symm
  simpa only [he] using hBsub hs (al7 x)
end PoincareMT.bSv
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.aAy
variable {M : Type*} [Qb M]
  [Qd lQ M] [Qg (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {connection : aO g}
  {γ : yW (M := M)}
noncomputable def aAf (S : aAy g connection γ)
    (z : aW) : ℝ :=
  g.inner (S.disk.map z) (S.bLv z 0) (S.bLv z 0)
theorem k2D (S : aAy g connection γ) :
    Qh S.aAf n7 :=
  fIS g S.disk.map (fun z => S.bLv z 0)
    (fun z => S.bLv z 0) (S.h4y 0)
    (S.h4y 0)
theorem jr1 (S : aAy g connection γ)
    {z : aW} (hz : z ∈ n7) (i j : Fin 2) :
    g.inner (S.disk.map z) (S.bLv z i) (S.bLv z j) =
      if i = j then S.aAf z else 0 := by
  have heq : EqOn
      (fun w => g.inner (S.disk.map w) (S.bLv w i) (S.bLv w j))
      (fun w => if i = j then S.aAf w else 0)
      (Metric.ball (0 : aW) 1) := by
    intro w hw
    obtain ⟨c, hc⟩ := S.dmb w hw
    have hpair (k l : Fin 2) :
        g.inner (S.disk.map w) (S.bLv w k) (S.bLv w l) =
          if k = l then c else 0 := by
      simpa only [S.h4z hw, xZ, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] using
        congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A k l) hc
    have xg : S.aAf w = c := by
      simpa only [aAf, ite_true] using hpair 0 0
    dsimp only
    rw [xg]
    exact hpair i j
  have hleft := fIS g S.disk.map
    (fun w => S.bLv w i) (fun w => S.bLv w j)
    (S.h4y i) (S.h4y j)
  have hright : Qh (fun w => if i = j then S.aAf w else 0)
      n7 := by
    split_ifs
    · exact S.k2D
    · exact continuousOn_const
  exact heq.of_subset_closure hleft hright Metric.ball_subset_closedBall (by
    rw [closure_ball (0 : aW) one_ne_zero]
    exact Subset.rfl) hz
theorem fIZ (S : aAy g connection γ) (z : aW) :
    0 ≤ S.aAf z := by
  by_cases h : S.bLv z 0 = 0
  · simp [aAf, h]
  · exact (g.pos (S.disk.map z) (S.bLv z 0) h).le
theorem jr2 (S : aAy g connection γ)
    {z : aW} (hz : z ∈ n7) (v : aW) :
    g.inner (S.disk.map z)
      (mfderivWithin (𝓡 2) (𝓡 3) S.disk.map n7 z v)
      (mfderivWithin (𝓡 2) (𝓡 3) S.disk.map n7 z v) =
        S.aAf z * ‖v‖ ^ 2 := by
  have hv : v = v 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
      v 1 • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext i
    fin_cases i <;> simp [EuclideanSpace.single]
  have hd : mfderivWithin (𝓡 2) (𝓡 3) S.disk.map n7 z v =
      v 0 • S.bLv z 0 + v 1 • S.bLv z 1 := by
    conv_lhs => rw [hv]
    simp only [map_add, map_smul, bLv]
  rw [hd]
  simp only [map_add, add_apply, map_smul,
    smul_apply, smul_eq_mul, S.jr1 hz]
  simp only [Fin.isValue, ite_true, zero_ne_one, one_ne_zero, ite_false, mul_zero,
    add_zero, zero_add, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  ring
theorem tRf (S : aAy g connection γ)
    {z : aW} (hz : z ∈ n7) :
    S.aAf z = 0 ↔
      mfderivWithin (𝓡 2) (𝓡 3) S.disk.map n7 z = 0 := by
  constructor
  · intro hc
    ext v
    change mfderivWithin (𝓡 2) (𝓡 3) S.disk.map n7 z v = 0
    by_contra hv
    have hpos := g.pos (S.disk.map z)
      (mfderivWithin (𝓡 2) (𝓡 3) S.disk.map n7 z v) hv
    rw [S.jr2 hz, hc, zero_mul] at hpos
    exact (lt_irrefl 0) hpos
  · intro hd
    simp [aAf, bLv, hd]
theorem jr3 (S : aAy g connection γ) :
    {z : aW | z ∈ n7 ∧ S.aAf z = 0}.Finite := by
  convert S.jrR using 1
  ext z
  exact and_congr_right fun hz => S.tRf hz
end PoincareMT.aAy
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.ak2
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
  {gE : RiemannianMetric n (Qa ℝ (Fin n))}
theorem k2k
    (D : aO g) (DE : aO gE) (p : M)
    {f : aW → M} {U : Set aW} (hU : IsOpen U)
    (hf : ContMDiffOn (𝓡 2) (𝓡 n) ∞ f U) {x : aW} (hx : x ∈ U)
    (hsource : f x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) p).source)
    (d7 : ∀ᶠ y in 𝓝 ((chartAt (EuclideanSpace ℝ (Fin n)) p) (f x)),
      ∀ a b : EuclideanSpace ℝ (Fin n),
        gE.inner y a b = g.inner ((chartAt (EuclideanSpace ℝ (Fin n)) p).symm y)
          (mfderiv (𝓡 n) (𝓡 n) (chartAt (EuclideanSpace ℝ (Fin n)) p).symm y a)
          (mfderiv (𝓡 n) (𝓡 n) (chartAt (EuclideanSpace ℝ (Fin n)) p).symm y b))
    (ai3 : b91 D f x = 0) :
    let G := (chartAt (EuclideanSpace ℝ (Fin n)) p) ∘ f
    (∑ i : Fin 2, fderiv ℝ (fderiv ℝ G) x
      (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ i)) +
      ∑ i : Fin 2, ajw DE (G x)
        (fderiv ℝ G x (EuclideanSpace.basisFun (Fin 2) ℝ i))
        (fderiv ℝ G x (EuclideanSpace.basisFun (Fin 2) ℝ i)) = 0 := by
  let q := chartAt (EuclideanSpace ℝ (Fin n)) p
  have hi : (mfderiv (𝓡 n) (𝓡 n) q.symm (q (f x))).IsInvertible :=
    ⟨(mdifferentiable_chart (I := 𝓡 n) p).symm.mfderiv (q.map_source hsource), rfl⟩
  have hsum : (∑ i : Fin 2, a5a DE (q ∘ f) x
      (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ i)) = 0 := by
    apply hi.injective
    rw [map_zero, map_sum]
    calc
      _ = ∑ i : Fin 2, h4q D f x
          (EuclideanSpace.basisFun (Fin 2) ℝ i)
          (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
        apply Finset.sum_congr rfl
        intro i _
        exact (k2l D DE p hU hf hx hsource d7 _ _).symm
      _ = 0 := ai3
  simpa only [a5a, Finset.sum_add_distrib, q] using hsum
end PoincareMT.ak2
namespace PoincareMT.aAy
variable {M : Type*} [Qb M]
  [Qd lQ M] [Qg (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {connection : aO g}
  {γ : yW (M := M)}
theorem jrP (S : aAy g connection γ)
    {x : aW} (hx : x ∈ Metric.ball (0 : aW) 1) :
    let q := chartAt lQ (S.disk.map x)
    let G := q ∘ S.disk.map
    ∃ (gE : RiemannianMetric 3 lQ) (DE : aO gE) (W : Set aW),
      IsOpen W ∧ x ∈ W ∧ W ⊆ Metric.ball (0 : aW) 1 ∧
      MapsTo S.disk.map W q.source ∧ ContDiffOn ℝ ∞ G W ∧
      (∀ z ∈ W, ∀ u v : lQ,
        gE.inner (G z) u v = g.inner (q.symm (G z))
          (mfderiv (𝓡 3) (𝓡 3) q.symm (G z) u)
          (mfderiv (𝓡 3) (𝓡 3) q.symm (G z) v)) ∧
      ∀ z ∈ W,
        (∑ i : Fin 2, fderiv ℝ (fderiv ℝ G) z
          (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ i)) +
          ∑ i : Fin 2, ak2.ajw DE (G z)
            (fderiv ℝ G z (EuclideanSpace.basisFun (Fin 2) ℝ i))
            (fderiv ℝ G z (EuclideanSpace.basisFun (Fin 2) ℝ i)) = 0 := by
  let q := chartAt lQ (S.disk.map x)
  let G := q ∘ S.disk.map
  obtain ⟨gE, DE, hE⟩ := fIT g (S.disk.map x)
  have d7 : ∀ᶠ y in 𝓝 (G x), ∀ a b : lQ,
      gE.inner y a b = g.inner (q.symm y)
        (mfderiv (𝓡 3) (𝓡 3) q.symm y a)
        (mfderiv (𝓡 3) (𝓡 3) q.symm y b) := by
    simpa only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id, q, G,
      Function.comp_apply, id_eq] using hE
  obtain ⟨V, asj, hVopen, hxV⟩ := mem_nhds_iff.mp d7
  let W₀ := Metric.ball (0 : aW) 1 ∩ S.disk.map ⁻¹' q.source
  have hW₀ : IsOpen W₀ := S.clj.continuousOn.isOpen_inter_preimage
    Metric.isOpen_ball q.open_source
  have k2m : x ∈ W₀ := ⟨hx, mem_chart_source lQ (S.disk.map x)⟩
  have hG : ContDiffOn ℝ ∞ G W₀ :=
    (contMDiffOn_chart.comp (S.clj.mono inter_subset_left)
      (fun _ hz => hz.2)).contDiffOn
  let W := W₀ ∩ G ⁻¹' V
  have hW : IsOpen W := hG.continuousOn.isOpen_inter_preimage hW₀ hVopen
  refine ⟨gE, DE, W, hW, ⟨k2m, hxV⟩, fun _ hz => hz.1.1,
    (fun _ hz => hz.1.2), hG.mono inter_subset_left,
    (fun z hz => asj hz.2), ?_⟩
  intro z hz
  apply ak2.k2k connection DE (S.disk.map x)
    Metric.isOpen_ball S.clj hz.1.1 hz.1.2 _ (S.harmonic z hz.1.1)
  exact mem_of_superset (hVopen.mem_nhds hz.2) asj
end PoincareMT.aAy
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Topology
namespace PoincareMT.atB
theorem tRc {M : Type*} [Qb M] [T2Space M]
    {gamma : q9 → M} (kN : Qc gamma)
    (hinj : Function.Injective gamma) {J : Set ℝ} (hJ : IsOpen J) {s : ℝ} (hs : s ∈ J) :
    ∃ U : Set M, IsOpen U ∧ gamma (al7 s) ∈ U ∧
      ∀ q ∈ U, q ∈ range gamma → ∃ t ∈ J, gamma (al7 t) = q := by
  let A := al7 '' J
  have hA : IsOpen A := jr4 J hJ
  have hbad : IsClosed (gamma '' Aᶜ) :=
    (kN.isClosedEmbedding hinj).isClosedMap _ hA.isClosed_compl
  refine ⟨(gamma '' Aᶜ)ᶜ, hbad.isOpen_compl, ?_, ?_⟩
  · rintro ⟨p, hp, he⟩
    have hp' : p = al7 s := hinj he
    exact hp (hp' ▸ mem_image_of_mem al7 hs)
  · intro q hq hqr
    obtain ⟨p, rfl⟩ := hqr
    have hp : p ∈ A := by
      by_contra hn
      exact hq ⟨p, hn, rfl⟩
    obtain ⟨t, ht, he⟩ := hp
    exact ⟨t, ht, congrArg gamma he⟩
end PoincareMT.atB
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set MeasureTheory Filter Metric Bundle
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qd lQ M] [Qg (𝓡 3) ∞ M]
  {N : ℕ} {e : M → Qa ℝ (Fin N)} {γ : q9 → M}
  {g : RiemannianMetric 3 M} {connection : aO g}
structure dzS (connection : aO g)
    (F : awE e γ) (f : aW → M) : Prop where
  smooth : Qe (𝓡 2) (𝓡 3) ∞ f (ball (0 : aW) 1)
  k3E : f =ᵐ[volume.restrict (ball (0 : aW) 1)] F.value
  on3 : ∀ i : Fin 2,
    (fun z => fderiv ℝ (e ∘ f) z (EuclideanSpace.basisFun (Fin 2) ℝ i)) =ᵐ[
      volume.restrict (ball (0 : aW) 1)] F.derivative i
  harmonic : ∀ z ∈ ball (0 : aW) 1, b91 connection f z = 0
theorem on4 (F : awE e γ) {f : aW → M}
    (he : Qp (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p))
    (hf : dzS connection F f) :
    ∀ᵐ z ∂volume.restrict (ball (0 : aW) 1), ∀ i j : Fin 2,
      xZ g f z i j = aTv g e (F.value z)
        (F.derivative i z) (F.derivative j z) := by
  filter_upwards [hf.k3E, (ae_all_iff.mpr hf.on3),
    ae_restrict_mem isOpen_ball.measurableSet] with z hvalue hderiv hz
  have hdf := (hf.smooth.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt
    (by simp)
  have hchain (i : Fin 2) : F.derivative i z =
      mfderiv (𝓡 3) (𝓡 N) e (f z)
        (mfderiv (𝓡 2) (𝓡 3) f z (EuclideanSpace.basisFun (Fin 2) ℝ i)) := by
    rw [← hderiv i, ← mfderiv_eq_fderiv,
      mfderiv_comp z (he.mdifferentiableAt (by simp)) hdf]
    rfl
  intro i j
  rw [← hvalue, hchain i, hchain j, jsA g e (f z) (hinj (f z))]
  rfl
theorem tXq (F : awE e γ) {f : aW → M}
    (he : Qp (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p))
    (hf : dzS connection F f) :
    dxr g f = F.area g := by
  have a99 := on4 F he hinj hf
  have hclosed : ∀ᵐ z ∂volume.restrict n7, ∀ i j : Fin 2,
      xZ g f z i j = aTv g e (F.value z)
        (F.derivative i z) (F.derivative j z) := by
    filter_upwards [ep8, ae_restrict_of_ae (ae_imp_of_ae_restrict a99)]
      with z hz hG
    exact hG hz
  unfold dxr awE.area
  apply integral_congr_ae
  filter_upwards [hclosed] with z hz
  have hsymm : xZ g f z 1 0 = xZ g f z 0 1 :=
    g.symm _ _ _
  change Real.sqrt (max 0 (xZ g f z).det) =
    Real.sqrt (aTv g e (F.value z) (F.derivative 0 z) (F.derivative 0 z) *
      aTv g e (F.value z) (F.derivative 1 z) (F.derivative 1 z) -
      (aTv g e (F.value z) (F.derivative 0 z) (F.derivative 1 z)) ^ 2)
  rw [max_eq_right (k3F g f z).det_nonneg,
    Matrix.det_fin_two, hsymm, ← pow_two, hz 0 0, hz 1 1, hz 0 1]
theorem k2z (F : awE e γ) {f : aW → M}
    (he : Qp (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p))
    (hf : dzS connection F f) (abP : F.Conformal g) :
    ∀ z ∈ ball (0 : aW) 1, ∃ c : ℝ,
      xZ g f z = c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  let : RiemannianBundle (Qf (𝓡 3) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : Qy (Qa ℝ (Fin 3))
      (Qf (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  have hcol (i : Fin 2) : Qh (fun z => (⟨f z,
      mfderiv (𝓡 2) (𝓡 3) f z (EuclideanSpace.basisFun (Fin 2) ℝ i)⟩ :
        Qi (𝓡 3) M)) (ball (0 : aW) 1) := by
    intro z hz
    exact (RiemannianMetric.ceO
      (hf.smooth.contMDiffAt (isOpen_ball.mem_nhds hz)) _).continuousAt.continuousWithinAt
  have hG (i j : Fin 2) : Qh (fun z => xZ g f z i j)
      (ball (0 : aW) 1) := (hcol i).inner_bundle (hcol j)
  have hae : ∀ᵐ z ∂volume.restrict (ball (0 : aW) 1),
      xZ g f z 0 0 = xZ g f z 1 1 ∧ xZ g f z 0 1 = 0 := by
    filter_upwards [on4 F he hinj hf,
      ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall abP] with z hz hc
    rw [hz 0 0, hz 1 1, hz 0 1]
    exact hc
  have hdiag := Measure.eqOn_open_of_ae_eq (hae.mono fun _ h => h.1) isOpen_ball (hG 0 0) (hG 1 1)
  have aPp := Measure.eqOn_open_of_ae_eq (hae.mono fun _ h => h.2) isOpen_ball
    (hG 0 1) continuous_const.continuousOn
  intro z hz
  refine ⟨xZ g f z 0 0, ?_⟩
  have hsymm : xZ g f z 1 0 = xZ g f z 0 1 := g.symm _ _ _
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.smul_apply, Matrix.one_apply]
  · exact aPp hz
  · exact hsymm.trans (aPp hz)
  · exact (hdiag hz).symm
end PoincareMT
end
section
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff SchwartzMap ENNReal
namespace PoincareMT.avb
private theorem oqk {p : ℂ} (hp : ‖p‖ = 1)
    {K : Set aW} (hK : Qs K)
    (hleft : ∀ z ∈ K, bfr p (aoX p z) = z)
    (hQ : Qh (bfr p) (aoX p '' K))
    (u : Lp ℝ 2 (volume.restrict K)) :
    MemLp (fun w => u (bfr p w)) 2
      (volume.restrict (aoX p '' K)) := by
  let P := aoX p
  let Q := bfr p
  have hP := bWn p
  have hZ : Qs (P '' K) := hK.image hP.continuous
  have hinj : InjOn P K := fun x hx y hy hxy => by
    have hh := congrArg Q hxy
    dsimp only [Q, P] at hh
    rwa [hleft x hx, hleft y hy] at hh
  have hm : AEStronglyMeasurable (fun w => u (Q w)) (volume.restrict (P '' K)) :=
    (Lp.stronglyMeasurable u).aestronglyMeasurable.comp_aemeasurable
      (hQ.aemeasurable hZ.measurableSet)
  apply (memLp_two_iff_integrable_sq hm).mpr
  apply (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hK.measurableSet
    (fun z _ => (hP.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt) hinj _).mpr
  have hJ : ContinuousOn (fun z : aW => Real.exp (-z 1) ^ 2) K := by fun_prop
  have huI : IntegrableOn (fun z => u z ^ 2) K := (Lp.memLp u).integrable_sq
  apply (IntegrableOn.continuousOn_mul hJ huI hK).congr
  filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
  dsimp only [Q]
  rw [h5V hp, abs_of_nonneg (sq_nonneg _), hleft z hz]
  rfl
private theorem jty {K : Set aW} (hK : Qs K)
    {a f : aW → ℝ} (ha : Qh a K)
    (hf : MemLp f 2 (volume.restrict K)) :
    MemLp (fun z => a z * f z) 2 (volume.restrict K) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ha
  apply hf.of_le_mul (c := C) ((ha.aestronglyMeasurable hK.measurableSet).mul hf.1)
  filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
  simpa only [Pi.mul_apply, norm_mul] using
    mul_le_mul_of_nonneg_right (hC z hz) (norm_nonneg (f z))
theorem t4h :
    ∃ R : ℝ, 0 < R ∧ ∀ {p : ℂ}, ‖p‖ = 1 → ∀ r : ℝ, 0 < r → r ≤ R →
      let K := closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}
      let P := aoX p
      let Q := bfr p
      P '' K ⊆ n7 ∧
      (∀ z ∈ K, Q (P z) = z) ∧
      ∀ (u : Lp ℝ 2 (volume.restrict K))
        (d : Fin 2 → Lp ℝ 2 (volume.restrict K)) (b : ℝ → ℝ),
        (∀ (test : 𝓢(aW, ℝ)) (k : Fin 2),
          (∫ z in K, d k z * test z +
            u z * fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ k)) =
            -(EuclideanSpace.basisFun (Fin 2) ℝ 1) k *
              ∫ s in (-r)..r, b s * test (s • EuclideanSpace.basisFun (Fin 2) ℝ 0)) →
        let D := fun i w => ∑ k : Fin 2,
          ((fderiv ℝ P (Q w) (EuclideanSpace.basisFun (Fin 2) ℝ k)) i /
            Real.exp (-(Q w) 1) ^ 2) * d k (Q w)
        MemLp (fun w => u (Q w)) 2 (volume.restrict (P '' K)) ∧
        (∀ i, MemLp (D i) 2 (volume.restrict (P '' K))) ∧
        ∀ (test : 𝓢(aW, ℝ)) (i : Fin 2),
          (∫ w in P '' K, D i w * test w +
            u (Q w) * fderiv ℝ test w (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
            ∫ s in (-r)..r, b s *
              test (P (s • EuclideanSpace.basisFun (Fin 2) ℝ 0)) *
                P (s • EuclideanSpace.basisFun (Fin 2) ℝ 0) i := by
  obtain ⟨R, hR, apj⟩ := fJG
  refine ⟨R, hR, ?_⟩
  intro p hp r hr hrR
  obtain ⟨t4i, eMm, t4j, _C, _hC, _hmap⟩ := apj p hp
  dsimp only
  let P := aoX p
  let Q := bfr p
  let K := closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}
  let Z := P '' K
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let J := fun z : aW => Real.exp (-z 1) ^ 2
  have hP := bWn p
  have hK : IsCompact K := (isCompact_closedBall (0 : aW) r).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj 1).continuous)
  have hZ : IsCompact Z := hK.image hP.continuous
  have hKR : K ⊆ closedBall (0 : aW) R ∩ {z | 0 ≤ z 1} :=
    inter_subset_inter (closedBall_subset_closedBall hrR) Subset.rfl
  have hleft (z : aW) (hz : z ∈ K) : Q (P z) = z := t4i z (hKR hz).1
  have hQ : ContinuousOn Q Z := by
    intro w hw
    exact (t4j w (image_mono hKR hw)).continuousAt.continuousWithinAt
  have hinj : InjOn P K := fun x hx y hy hxy => by
    have hh := congrArg Q hxy
    rwa [hleft x hx, hleft y hy] at hh
  have hJ : Continuous J := by fun_prop
  have fdY (z : aW) : 0 < J z := sq_pos_of_pos (Real.exp_pos _)
  refine ⟨?_, hleft, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact eMm (hKR hz)
  intro u d b alh
  let D := fun i w => ∑ k : Fin 2, ((fderiv ℝ P (Q w) (e k)) i / J (Q w)) * d k (Q w)
  have huL := oqk hp hK hleft hQ u
  have hdL (k : Fin 2) := oqk hp hK hleft hQ (d k)
  have hcoef (i k : Fin 2) : ContinuousOn
      (fun w => (fderiv ℝ P (Q w) (e k)) i / J (Q w)) Z := by
    have hc : Continuous (fun z => (fderiv ℝ P z (e k)) i) :=
      (EuclideanSpace.proj i).continuous.comp
        ((hP.continuous_fderiv (by simp)).clm_apply continuous_const)
    exact (hc.comp_continuousOn hQ).div (hJ.comp_continuousOn hQ)
      (fun w _ => (fdY (Q w)).ne')
  have hDL (i : Fin 2) : MemLp (D i) 2 (volume.restrict Z) := by
    have h0 := jty hZ (hcoef i 0) (hdL 0)
    have h1 := jty hZ (hcoef i 1) (hdL 1)
    simpa +instances only [D, Fin.sum_univ_two, Pi.add_apply, Q] using! h0.add h1
  refine ⟨huL, hDL, ?_⟩
  intro test i
  obtain ⟨oF, alb, _hschi, t4k⟩ :=
    aqW.eqh isOpen_univ (0 : aW) hr.le (subset_univ _)
  let f (k : Fin 2) := fun z => test (P z) * (fderiv ℝ P z (e k)) i
  have hfD (k : Fin 2) : ContDiff ℝ ∞ (fun z => fderiv ℝ P z (e k)) :=
    (hP.fderiv_right (show (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω) by simp)).clm_apply
      contDiff_const
  have hf (k : Fin 2) : ContDiff ℝ ∞ (f k) :=
    ((test.smooth (⊤ : ℕ∞)).comp hP).mul
      ((EuclideanSpace.proj i : aW →L[ℝ] ℝ).contDiff.comp (hfD k))
  have hprod (k : Fin 2) : HasCompactSupport (fun z => oF z * f k z) := alb.mul_right
  let T (k : Fin 2) : 𝓢(aW, ℝ) :=
    (hprod k).toSchwartzMap ((oF.smooth (⊤ : ℕ∞)).mul (hf k))
  have hT (k : Fin 2) (z : aW) (hz : z ∈ closedBall (0 : aW) r) :
      (T k) =ᶠ[𝓝 z] f k := by
    filter_upwards [(t4k z hz).1] with w hw
    change oF w * f k w = f k w
    rw [hw, one_mul]
  let term (k : Fin 2) := fun z => d k z * T k z + u z * fderiv ℝ (T k) z (e k)
  let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hterm (k : Fin 2) : IntegrableOn (term k) K := by
    have hdt : Continuous (fun z => fderiv ℝ (T k) z (e k)) :=
      ((T k).smooth 1).continuous_fderiv one_ne_zero |>.clm_apply continuous_const
    have h1 := (jty hK (T k).continuous.continuousOn
      (Lp.memLp (d k))).integrable (by norm_num : (1 : ENNReal) ≤ 2)
    have h2 := (jty hK hdt.continuousOn
      (Lp.memLp u)).integrable (by norm_num : (1 : ENNReal) ≤ 2)
    simpa +instances only [term, Pi.add_apply, mul_comm, IntegrableOn] using! h1.add h2
  have hpoint (z : aW) (hz : z ∈ K) :
      J z * (D i (P z) * test (P z) +
        u (Q (P z)) * fderiv ℝ test (P z) (e i)) = ∑ k : Fin 2, term k z := by
    have hsum := t2s hp test (test.smooth 1) z i
    have bmv (k : Fin 2) : T k z = f k z := (hT k z hz.1).self_of_nhds
    have hTD (k : Fin 2) : fderiv ℝ (T k) z = fderiv ℝ (f k) z := (hT k z hz.1).fderiv_eq
    change (∑ k : Fin 2, fderiv ℝ (f k) z (e k)) = J z * fderiv ℝ test (P z) (e i) at hsum
    simp only [term, bmv, hTD, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum, hleft z hz]
    dsimp only [D]
    rw [hleft z hz]
    simp only [Fin.sum_univ_two, f]
    field_simp [(fdY z).ne']
  have hvol : (∫ w in Z, D i w * test w + u (Q w) * fderiv ℝ test w (e i)) =
      ∫ z in K, ∑ k : Fin 2, term k z := by
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume hK.measurableSet
      (fun z _ => (hP.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt) hinj]
    apply setIntegral_congr_fun hK.measurableSet
    intro z hz
    dsimp only
    rw [h5V hp, abs_of_nonneg (sq_nonneg _)]
    exact hpoint z hz
  rw [hvol]
  simp_rw [Fin.sum_univ_two]
  rw [integral_add (hterm 0) (hterm 1)]
  change (∫ z in K, d 0 z * T 0 z + u z * fderiv ℝ (T 0) z (e 0)) +
    (∫ z in K, d 1 z * T 1 z + u z * fderiv ℝ (T 1) z (e 1)) = _
  rw [alh (T 0) 0, alh (T 1) 1]
  norm_num [EuclideanSpace.basisFun_apply]
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro s hs
  have hsI : s ∈ Icc (-r) r := by simpa only [uIcc_of_le (by linarith : -r ≤ r)] using hs
  have dzG : s • e 0 ∈ closedBall (0 : aW) r := by
    rw [mem_closedBall_zero_iff, norm_smul, e.norm_eq_one, mul_one, Real.norm_eq_abs]
    exact abs_le.mpr hsI
  have ax8 : -(b s * T 1 (s • e 0)) =
      b s * test (P (s • e 0)) * P (s • e 0) i := by
    rw [(hT 1 (s • e 0) dzG).self_of_nhds]
    dsimp only [f]
    have hc := congrArg (fun w : aW => w i)
      (dz2 p (s • e 0)).2
    have hi : (fderiv ℝ P (s • e 0) (e 1)) i = -P (s • e 0) i := by
      fin_cases i <;> simpa [e, EuclideanSpace.basisFun_apply] using hc
    rw [hi]
    ring
  simpa only [P, e, EuclideanSpace.basisFun_apply] using ax8
end PoincareMT.avb
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric Filter MeasureTheory
open scoped Topology ContDiff SchwartzMap LineDeriv InnerProductSpace
namespace PoincareMT.avb
open bOV
private theorem t43 {N : ℕ}
    (u : Fin N → ahl 2) (f v : Fin N → aW → ℝ)
    (E : aW → ℝ) (hE0 : ∀ z, 0 ≤ E z)
    {U : Set aW} (hU : IsOpen U) {C : ℝ} (hC : 0 ≤ C)
    (hgrowth : ∀ j, ∀ᵐ z ∂volume, z ∈ U → |f j z| ≤ C * E z)
    (hv : ∀ j, Qh (v j) U)
    (huv : ∀ j, (u j : aW → ℝ) =ᵐ[volume.restrict U] v j)
    {p : aW} (hp : p ∈ U) :
    ∃ r > 0, ball p r ⊆ U ∧ ∃ V ≥ 0,
      (∀ x ∈ ball p r, ∀ j, |v j x| ≤ V) ∧
      ∀ x ∈ ball p r, ∀ᵐ z ∂volume, z ∈ ball p r →
        |∑ j : Fin N, f j z * (u j z - v j x)| ≤ E z / 2 := by
  classical
  let ε := 1 / (4 * ((N : ℝ) + 1) * (C + 1))
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have xg : (N : ℝ) * (C * (2 * ε)) ≤ 1 / 2 := by
    have hden : 0 < 4 * ((N : ℝ) + 1) * (C + 1) := by positivity
    have heq : 4 * ((N : ℝ) + 1) * (C + 1) * ε = 1 := mul_one_div_cancel hden.ne'
    have hh : (N : ℝ) * C ≤ ((N : ℝ) + 1) * (C + 1) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) N]
    have hprod := mul_le_mul_of_nonneg_right hh hε.le
    nlinarith only [hprod, heq]
  have lZ (j : Fin N) : ∀ᶠ x in 𝓝 p, |v j x - v j p| < ε := by
    have hc := (hv j p hp).continuousAt (hU.mem_nhds hp)
    simpa only [mem_ball, dist_eq_norm, Real.norm_eq_abs] using
      hc.tendsto.eventually (isOpen_ball.mem_nhds (mem_ball_self hε))
  have hmem : ∀ᶠ x in 𝓝 p, x ∈ U := hU.mem_nhds hp
  have iJ : ∀ᶠ x in 𝓝 p, x ∈ U ∧ ∀ j, |v j x - v j p| < ε :=
    hmem.and (eventually_all.mpr lZ)
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp iJ
  let V := ε + ∑ j : Fin N, |v j p|
  have hV : 0 ≤ V := add_nonneg hε.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨r, hr, fun x hx => (hrU hx).1, V, hV, ?_, ?_⟩
  · intro x hx j
    calc
      |v j x| = |(v j x - v j p) + v j p| := by rw [sub_add_cancel]
      _ ≤ |v j x - v j p| + |v j p| := by
        simpa only [Real.norm_eq_abs] using norm_add_le (v j x - v j p) (v j p)
      _ ≤ V := add_le_add ((hrU hx).2 j).le
        (Finset.single_le_sum (fun k _ => abs_nonneg (v k p)) (Finset.mem_univ j))
  intro x hx
  have hAE (j : Fin N) : ∀ᵐ z ∂volume, z ∈ U → u j z = v j z :=
    (ae_restrict_iff' hU.measurableSet).mp (huv j)
  filter_upwards [ae_all_iff.mpr hgrowth, ae_all_iff.mpr hAE] with z hfz huz hz
  have hzU := (hrU hz).1
  have hdiff (j : Fin N) : |u j z - v j x| ≤ 2 * ε := by
    rw [huz j hzU]
    calc
      |v j z - v j x| ≤ |v j z - v j p| + |v j p - v j x| := abs_sub_le _ _ _
      _ ≤ ε + ε := add_le_add ((hrU hz).2 j).le
        (by rw [abs_sub_comm]; exact ((hrU hx).2 j).le)
      _ = 2 * ε := by ring
  calc
    |∑ j : Fin N, f j z * (u j z - v j x)| ≤
        ∑ j : Fin N, |f j z * (u j z - v j x)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin N, |f j z| * |u j z - v j x| := by simp_rw [abs_mul]
    _ ≤ ∑ _j : Fin N, (C * E z) * (2 * ε) := Finset.sum_le_sum fun j _ =>
      mul_le_mul (hfz j hzU) (hdiff j) (abs_nonneg _) (mul_nonneg hC (hE0 z))
    _ = ((N : ℝ) * (C * (2 * ε))) * E z := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ ≤ (1 / 2) * E z := mul_le_mul_of_nonneg_right xg (hE0 z)
    _ = E z / 2 := by ring
set_option maxHeartbeats 1400000 in
theorem onT {N : ℕ} (u : Fin N → ahl 2)
    (d : Fin N → Fin 2 → ahl 2) (f v : Fin N → aW → ℝ)
    (hf : ∀ j, Integrable (f j)) {U : Set aW} (hU : IsOpen U)
    {S : ℝ} (hfs : ∀ j, Function.support (f j) ⊆ closedBall (0 : aW) S)
    (aaj : ∀ j i (φ : 𝓢(aW, ℝ)),
      ⟪d j i, φ.toLp 2 volume⟫_ℝ =
        -(∫ z, u j z * fderiv ℝ φ z (EuclideanSpace.single i 1)))
    (heq : ∀ j (φ : 𝓢(aW, ℝ)), Jc φ → tsupport φ ⊆ U →
      (∑ i : Fin 2, ⟪d j i, (∂_{EuclideanSpace.single i (1 : ℝ)} φ).toLp 2 volume⟫_ℝ) =
        -(∫ z, f j z * φ z))
    {C B H β Λ R : ℝ} (hC : 0 ≤ C) (hH : 0 ≤ H) (hβ : 0 < β)
    (hΛ : 0 ≤ Λ) (hR : 0 < R)
    (hgrowth : ∀ j, ∀ᵐ z ∂volume, z ∈ U →
      |f j z| ≤ C * (∑ k : Fin N, ∑ i : Fin 2, (d k i z) ^ 2))
    (hbound : ∀ j, ∀ᵐ z ∂volume, ‖u j z‖ ≤ B)
    (hv : ∀ j, Qh (v j) U)
    (huv : ∀ j, (u j : aW → ℝ) =ᵐ[volume.restrict U] v j)
    (aru : ∀ x ∈ U, ∀ z ∈ U, ∀ j, |v j z - v j x| ≤ H * ‖z - x‖ ^ β)
    {p : aW} (hp : p ∈ U)
    (avF : ∀ x ∈ ball p R, ∀ r : ℝ, 0 < r → r ≤ R →
      (∫ z in closedBall x r, ∑ j : Fin N, ∑ i : Fin 2, (d j i z) ^ 2) ≤
        Λ * r ^ (2 * β)) :
    ∀ j, Qz ℝ 1 (v j) p := by
  let E := fun z => ∑ j : Fin N, ∑ i : Fin 2, (d j i z) ^ 2
  have hE : Integrable E := integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun i _ => (Lp.memLp (d j i)).integrable_sq
  have hE0 (z : aW) : 0 ≤ E z := by dsimp only [E]; positivity
  obtain ⟨r0, hr0, hsub, V, hV, hvalue, cQ⟩ :=
    t43 u f v E hE0 hU hC hgrowth hv huv hp
  have hp0 : p ∈ ball p r0 := mem_ball_self hr0
  have oqA (j : Fin N) : ∀ᵐ z ∂volume, z ∈ ball p r0 → |f j z| ≤ C * E z := by
    filter_upwards [hgrowth j] with z hz hzU
    exact hz (hsub hzU)
  have heq0 (j : Fin N) (φ : 𝓢(aW, ℝ)) (hc : Jc φ)
      (hs : tsupport φ ⊆ ball p r0) :
      (∑ i : Fin 2, ⟪d j i, (∂_{EuclideanSpace.single i (1 : ℝ)} φ).toLp 2 volume⟫_ℝ) =
        -(∫ z, f j z * φ z) := heq j φ hc (hs.trans hsub)
  have t44 (x : aW) (hx : x ∈ ball p r0) (j : Fin N) :
      ∀ᵐ z ∂volume, z ∈ ball p r0 → |u j z - v j x| ≤ H * ‖z - x‖ ^ β := by
    filter_upwards [(ae_restrict_iff' hU.measurableSet).mp (huv j)] with z hz hzU
    rw [hz (hsub hzU)]
    exact aru x (hsub hx) z (hsub hzU) j
  have z5 := t45 E hE hE0 p hR hβ hΛ avF
  obtain ⟨a, ha, zQ⟩ := t46 u d f v hf isOpen_ball hfs aaj heq0
    hC hV hH hβ oqA hbound hvalue cQ t44 hp0 z5
  obtain ⟨r, hr, _hrsub, l7⟩ := t47 u d f v hf isOpen_ball hfs aaj heq0
    hC ha oqA (fun j => (hv j).mono hsub)
    (fun j => ae_restrict_of_ae_restrict_of_subset hsub (huv j)) hp0 zQ
  intro j
  exact (l7 j p (mem_ball_self hr)).contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr))
end PoincareMT.avb
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric MeasureTheory Filter
open scoped Topology NNReal
namespace PoincareMT.aqW
theorem jsL {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {v : ℝ → E} {g : E → F} {a b : ℝ} {S : Set E} {K : ℝ≥0}
    (hv : Qr v a b) (hg : Qv K g S)
    (hvs : MapsTo v (uIcc a b) S) : Qr (g ∘ v) a b := by
  unfold AbsolutelyContinuousOnInterval at hv ⊢
  apply squeeze_zero' (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg)
    ?_ (by simpa only [mul_zero] using hv.const_mul (K : ℝ))
  rw [eventually_inf_principal]
  filter_upwards with I hI
  calc
    _ ≤ ∑ i ∈ Finset.range I.1, (K : ℝ) * dist (v (I.2 i).1) (v (I.2 i).2) := by
      apply Finset.sum_le_sum
      intro i hi
      exact hg.dist_le_mul _ (hvs (hI.1 i hi).1) _ (hvs (hI.1 i hi).2)
    _ = _ := (Finset.mul_sum _ _ _).symm
theorem on5 {N : ℕ} {v : ℝ → Qa ℝ (Fin N)} {a b : ℝ}
    (hv : ∀ j, Qr (fun t => v t j) a b) :
    Qr v a b := by
  have hnorm (w : Qa ℝ (Fin N)) : ‖w‖ ≤ ∑ j, ‖w j‖ := by
    have hw := (EuclideanSpace.basisFun (Fin N) ℝ).sum_repr w
    calc
      _ = ‖∑ j, w j • EuclideanSpace.basisFun (Fin N) ℝ j‖ := by
        rw [show (∑ j, w j • EuclideanSpace.basisFun (Fin N) ℝ j) = w from hw]
      _ ≤ ∑ j, ‖w j • EuclideanSpace.basisFun (Fin N) ℝ j‖ := norm_sum_le _ _
      _ = _ := by simp only [norm_smul, OrthonormalBasis.norm_eq_one, mul_one]
  unfold AbsolutelyContinuousOnInterval at hv ⊢
  have hsum := tendsto_finsetSum Finset.univ (fun j _ => hv j)
  simp only [Finset.sum_const_zero] at hsum
  apply squeeze_zero (fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg) ?_ hsum
  intro I
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  simpa only [dist_eq_norm, PiLp.sub_apply] using hnorm (v (I.2 i).1 - v (I.2 i).2)
theorem gs7 {E : Type*} [Qo E]
    [Qw ℝ E] [CompleteSpace E] {v d : ℝ → E} {a b : ℝ} (hab : a < b)
    (hd : Qu d volume a b)
    (hinc : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, v t - v s = ∫ θ in s..t, d θ) :
    ∀ᵐ t ∂volume.restrict (Icc a b), Qq v (d t) t := by
  have hna : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ a := by simp [ae_iff, measure_singleton]
  have hnb : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ b := by simp [ae_iff, measure_singleton]
  filter_upwards [ae_restrict_of_ae hd.ae_hasDerivAt_integral,
    ae_restrict_of_ae hna, ae_restrict_of_ae hnb,
    ae_restrict_mem measurableSet_Icc] with t ht hta htb htI
  have htopen : t ∈ Ioo a b :=
    ⟨lt_of_le_of_ne htI.1 hta.symm, lt_of_le_of_ne htI.2 htb⟩
  have hD := (ht (by simpa only [uIcc_of_le hab.le] using htI) a
    (by simp only [uIcc_of_le hab.le, left_mem_Icc, hab.le])).const_add (v a)
  apply hD.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds htopen] with y hy
  exact (eq_add_of_sub_eq (hinc a ⟨le_rfl, hab.le⟩ y ⟨hy.1.le, hy.2.le⟩)).trans
    (add_comm _ _)
theorem jsM {E : Type*} [Qo E]
    [Qw ℝ E] [CompleteSpace E] {v d : ℝ → E} {g : E → ℝ}
    {a b : ℝ} {S : Set E} {K : ℝ≥0} (hab : a < b)
    (hv : Qr v a b) (hg : Qv K g S)
    (hvs : MapsTo v (uIcc a b) S)
    (hgD : ∀ t ∈ Icc a b, Qm ℝ g (v t))
    (hd : Qu d volume a b)
    (hinc : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, v t - v s = ∫ θ in s..t, d θ) :
    Qr (g ∘ v) a b ∧
      (∀ᵐ t ∂volume.restrict (Icc a b),
        Qq (g ∘ v) (fderiv ℝ g (v t) (d t)) t) ∧
      Qu (fun t => fderiv ℝ g (v t) (d t)) volume a b ∧
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
        g (v t) - g (v s) = ∫ θ in s..t, fderiv ℝ g (v θ) (d θ) := by
  have hAC := jsL hv hg hvs
  have hchain : ∀ᵐ t ∂volume.restrict (Icc a b),
      Qq (g ∘ v) (fderiv ℝ g (v t) (d t)) t := by
    filter_upwards [gs7 hab hd hinc,
      ae_restrict_mem measurableSet_Icc] with t ht htI
    exact (hgD t htI).hasFDerivAt.comp_hasDerivAt t ht
  have heq : deriv (g ∘ v) =ᵐ[volume.restrict (Icc a b)]
      fun t => fderiv ℝ g (v t) (d t) := hchain.mono fun _ ht => ht.deriv
  have hI : Qu (fun t => fderiv ℝ g (v t) (d t)) volume a b :=
    hAC.intervalIntegrable_deriv.congr_ae (ae_restrict_of_ae_restrict_of_subset
      (by simpa only [uIoc_of_le hab.le] using Ioc_subset_Icc_self) heq)
  refine ⟨hAC, hchain, hI, fun s hs t ht => ?_⟩
  have hsub : uIcc s t ⊆ uIcc a b := by
    rw [uIcc_of_le hab.le]
    exact uIcc_subset_Icc hs ht
  change (g ∘ v) t - (g ∘ v) s = _
  rw [← (hAC.mono hsub).integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae_restrict
  exact ae_restrict_of_ae_restrict_of_subset
    (uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht)) heq
end PoincareMT.aqW
end
section
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology ContDiff Manifold SchwartzMap
namespace PoincareMT.aLT
theorem ooo {N : ℕ}
    (g : RiemannianMetric N (Qa ℝ (Fin N)))
    (x : aW) {R : ℝ} (hR : 0 < R)
    (X : atO (fun y : Qa ℝ (Fin N) => y) (ball x (8 * R)))
    (a : Qa ℝ (Fin N)) {ε : ℝ} (hε : 0 < ε)
    (csw : MapsTo X.value (ball x (8 * R)) (ball a (ε / 2)))
    (V : Qa ℝ (Fin N) → Qa ℝ (Fin N))
    (hV : Qj ℝ 1 V) (CV : NNReal) (hCV : ∀ y, ‖fderiv ℝ V y‖ ≤ (CV : ℝ))
    (φ : 𝓢(aW, ℝ)) (hc : Jc φ) (hs : tsupport φ ⊆ ball x R)
    (hcmp : ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ →
      (∫ z in closedBall x (2 * R), csx g X.value X.derivative z) ≤
        ∫ z in closedBall x (2 * R), csx g
          (bSw X.value V φ t) (aTj X.value X.derivative V φ t) z) :
    IntegrableOn (dPt g X.value X.derivative V φ) (closedBall x (2 * R)) ∧
      (∫ z in closedBall x (2 * R), dPt g X.value X.derivative V φ z) = 0 := by
  obtain ⟨hI, hderiv⟩ := tYE g x hR X a hε csw V hV CV hCV φ hc hs
  obtain ⟨δ, hδ, hcmp⟩ := hcmp
  have hzero : bSw X.value V φ 0 = X.value := by
    funext z
    simp only [bSw, zero_smul, add_zero]
  have c9z : aTj X.value X.derivative V φ 0 = X.derivative := by
    funext i z
    simp only [aTj, zero_smul, add_zero]
  have hmin : IsLocalMin (fun t : ℝ => ∫ z in closedBall x (2 * R), csx g
      (bSw X.value V φ t) (aTj X.value X.derivative V φ t) z) 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
    have ht' : |t| < δ := by simpa only [mem_ball, Real.dist_eq, sub_zero] using ht
    rw [hzero, c9z]
    exact hcmp t ht'
  exact ⟨hI, hmin.hasDerivAt_eq_zero hderiv⟩
theorem tYo {N : ℕ}
    (g : RiemannianMetric N (Qa ℝ (Fin N))) (k : Fin N)
    (a : Qa ℝ (Fin N)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (V : Qa ℝ (Fin N) → Qa ℝ (Fin N)) (C : NNReal),
      Qj ℝ 1 V ∧ (∀ y, ‖fderiv ℝ V y‖ ≤ (C : ℝ)) ∧
        ∀ y ∈ ball a ε, V y = caf g k y ∧
          fderiv ℝ V y = fderiv ℝ (caf g k) y := by
  let χ : ContDiffBump a :=
    { rIn := ε
      rOut := 2 * ε
      rIn_pos := hε
      rIn_lt_rOut := by linarith }
  let V := fun y => χ y • caf g k y
  have hV : Qj ℝ 1 V :=
    χ.contDiff.smul ((ool g k).of_le (by simp))
  have hcomp : Jc V := χ.hasCompactSupport.smul_right
  obtain ⟨C, hC⟩ := (hcomp.fderiv ℝ).exists_bound_of_continuous
    (hV.continuous_fderiv one_ne_zero)
  refine ⟨V, ⟨max C 0, le_max_right _ _⟩, hV,
    fun y => (hC y).trans (le_max_left _ _), ?_⟩
  intro y hy
  have heq : V =ᶠ[𝓝 y] caf g k := by
    filter_upwards [χ.eventuallyEq_one_of_mem_ball hy] with z hz
    change χ z • caf g k z = caf g k z
    simp only [hz, Pi.one_apply, one_smul]
  exact ⟨heq.eq_of_nhds, heq.fderiv_eq⟩
theorem tYp {N : ℕ}
    {g : RiemannianMetric N (Qa ℝ (Fin N))} (D : aO g)
    (X : aW → Qa ℝ (Fin N))
    (A : Fin 2 → aW → Qa ℝ (Fin N))
    (V : Qa ℝ (Fin N) → Qa ℝ (Fin N))
    (φ : 𝓢(aW, ℝ)) (k : Fin N) (z : aW)
    (hV : V (X z) = caf g k (X z))
    (hDV : fderiv ℝ V (X z) = fderiv ℝ (caf g k) (X z)) :
    dPt g X A V φ z =
      (∑ i : Fin 2, fderiv ℝ φ z (EuclideanSpace.basisFun (Fin 2) ℝ i) * (A i z) k) -
        φ z * ∑ i : Fin 2, (ak2.ajw D (X z) (A i z) (A i z)) k := by
  unfold dPt
  rw [hV, hDV]
  calc
    _ = ∑ i : Fin 2, (fderiv ℝ φ z (EuclideanSpace.basisFun (Fin 2) ℝ i) * (A i z) k -
        φ z * (ak2.ajw D (X z) (A i z) (A i z)) k) :=
      Finset.sum_congr rfl fun i _ => tX8 D k (X z) (A i z) _ _
    _ = _ := by rw [Finset.sum_sub_distrib, Finset.mul_sum]
end PoincareMT.aLT
end
end
section
open Set MeasureTheory Metric
open scoped Topology
namespace PoincareMT.aqW
private theorem tY5 {E : Type*} [Qo E]
    {d : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hd : MemLp d 2 (volume.restrict (Icc a b))) :
    (∫ t in Icc a b, ‖d t‖) ^ 2 ≤ (b - a) * ∫ t in Icc a b, ‖d t‖ ^ 2 := by
  have hi : IntegrableOn d (Icc a b) := hd.integrable (by norm_num)
  have hc := gsR (mu := volume.restrict (Icc a b))
    (f := fun t => ‖d t‖) (w := fun _ => (1 : ℝ))
    (ae_of_all _ (fun _ => zero_le_one)) (integrable_const 1)
    (by simpa only [mul_one] using hi.norm)
    (by simpa only [mul_one] using hd.norm.integrable_sq)
  simpa only [mul_one, integral_const, Measure.restrict_apply_univ, Real.volume_Icc,
    Measure.real, ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul] using hc
theorem gta {E : Type*} [Qo E]
    [Qw ℝ E] {v d : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hd : MemLp d 2 (volume.restrict (Icc a b)))
    (hinc : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      v t - v s = ∫ θ in s..t, d θ) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      ‖v t - v s‖ ^ 2 ≤ (b - a) * ∫ θ in Icc a b, ‖d θ‖ ^ 2 := by
  intro s hs t ht
  have hi : IntegrableOn d (Icc a b) := hd.integrable (by norm_num)
  have hnorm : ‖v t - v s‖ ≤ ∫ θ in Icc a b, ‖d θ‖ := by
    rw [hinc s hs t ht]
    refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
    apply setIntegral_mono_set hi.norm (ae_of_all _ (fun _ => norm_nonneg _))
    exact ae_of_all _ (fun _ hz =>
      (uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht)) hz)
  have hc := tY5 hab hd
  have hnonneg : 0 ≤ ∫ θ in Icc a b, ‖d θ‖ := integral_nonneg (fun _ => norm_nonneg _)
  nlinarith [norm_nonneg (v t - v s)]
theorem k3Q {E : Type*} [Qo E] [Qw ℝ E]
    (u v : E) (r θ : ℝ) :
    ‖(-r * Real.sin θ) • u + (r * Real.cos θ) • v‖ ^ 2 ≤
      r ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  let a := -r * Real.sin θ
  let b := r * Real.cos θ
  have hnorm : ‖a • u + b • v‖ ≤ |a| * ‖u‖ + |b| * ‖v‖ := by
    simpa only [norm_smul, Real.norm_eq_abs] using norm_add_le (a • u) (b • v)
  have hcs : (|a| * ‖u‖ + |b| * ‖v‖) ^ 2 ≤
      (|a| ^ 2 + |b| ^ 2) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    nlinarith only [sq_nonneg (|a| * ‖v‖ - |b| * ‖u‖)]
  rw [sq_abs, sq_abs] at hcs
  have hab : a ^ 2 + b ^ 2 = r ^ 2 := by
    calc
      _ = r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by dsimp only [a, b]; ring
      _ = r ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  rw [hab] at hcs
  have hn : 0 ≤ |a| * ‖u‖ + |b| * ‖v‖ := by positivity
  change ‖a • u + b • v‖ ^ 2 ≤ _
  nlinarith [norm_nonneg (a • u + b • v)]
end PoincareMT.aqW
namespace PoincareMT.atO
open aqW
end PoincareMT.atO
end
section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ENNReal
universe u
namespace PoincareMT
theorem czF.comp_homeomorph {β : C(q9, q9)}
    (hβ : czF β) (H : q9 ≃ₜ q9) :
    czF (β.comp ⟨H, H.continuous⟩) := by
  let A := range (fun h : q9 ≃ₜ q9 =>
    (⟨h, h.continuous⟩ : C(q9, q9)))
  let T := fun f : C(q9, q9) => f.comp ⟨H, H.continuous⟩
  have hT : Qc T := ContinuousMap.continuous_precomp ⟨H, H.continuous⟩
  have hh : T β ∈ closure (T '' A) := mem_closure_image hT.continuousAt hβ
  apply (closure_mono (show T '' A ⊆ A from ?_)) hh
  rintro _ ⟨_, ⟨h, rfl⟩, rfl⟩
  exact ⟨H.trans h, rfl⟩
theorem czF.surjective {β : C(q9, q9)}
    (hβ : czF β) : Function.Surjective β := by
  intro y
  by_contra aso
  have kO : MapsTo β univ ({y}ᶜ : Set q9) := by
    intro x _ hx
    exact aso ⟨x, hx⟩
  have hn := ContinuousMap.eventually_mapsTo isCompact_univ
    (isClosed_singleton (x := y)).isOpen_compl kO
  obtain ⟨f, hfn, hf⟩ := mem_closure_iff_nhds.mp hβ _ hn
  obtain ⟨H, rfl⟩ := hf
  exact hfn (mem_univ (H.symm y)) (H.apply_symm_apply y)
set_option maxHeartbeats 1600000 in
theorem ooU
    {M : Type u} [Qb M] {N : ℕ}
    {e : M → Qa ℝ (Fin N)} {γ : q9 → M}
    (he : Qc e) (hγ : Qc γ) (F : awE e γ)
    (φ ψ : aW → aW)
    (hφ : Qj ℝ 1 φ) (hψ : ∀ z ∈ n7, Qz ℝ 1 ψ z)
    (clq : MapsTo φ n7 n7)
    (cQi : MapsTo ψ n7 n7)
    (cHq : ∀ z, ‖z‖ = 1 → ‖φ z‖ = 1)
    (c9J : ∀ z, ‖z‖ = 1 → ‖ψ z‖ = 1)
    (hleft : ∀ z ∈ n7, ψ (φ z) = z)
    (hright : ∀ z ∈ n7, φ (ψ z) = z) :
    ∃ G : awE e γ, G.value = F.value ∘ φ ∧
      (∀ z : q9, G.parameter z = F.parameter ⟨φ z, cHq z z.property⟩) ∧
      ∀ i, G.derivative i =ᵐ[volume.restrict n7] fun z =>
        ∑ j : Fin 2, (fderiv ℝ φ z (EuclideanSpace.basisFun (Fin 2) ℝ i)) j •
          F.derivative j (φ z) := by
  classical
  obtain ⟨Cd, _hCd, hdom⟩ := oo8 φ ψ (fun _ _ => hφ.contDiffAt)
    hψ clq cQi hleft hright
  obtain ⟨Cb, _hCb, c9M⟩ := k4h φ ψ hφ.continuous hψ
    cHq c9J hleft hright
  have hpull {P : aW → Prop} (hP : ∀ᵐ z ∂volume.restrict n7, P z) :
      ∀ᵐ z ∂volume.restrict n7, P (φ z) :=
    ae_of_ae_map hφ.continuous.measurable.aemeasurable
      (ae_mono hdom (Measure.ae_smul_measure hP Cd))
  have k4i {P : aW → Prop} (hP : ∀ᵐ z ∂aER, P z) :
      ∀ᵐ z ∂aER, P (φ z) :=
    ae_of_ae_map hφ.continuous.measurable.aemeasurable
      (ae_mono c9M (Measure.ae_smul_measure hP Cb))
  choose u d b hu hd hb htrace using fun j => t0F φ ψ hφ hψ
    clq cQi cHq c9J hleft hright (F.d56 j)
  let f := e ∘ F.value ∘ φ
  let v (i : Fin 2) (z : aW) :=
    ∑ k : Fin 2, (fderiv ℝ φ z (EuclideanSpace.basisFun (Fin 2) ℝ i)) k •
      F.derivative k (φ z)
  have hu' (j : Fin N) : u j =ᵐ[volume.restrict n7] fun z => f z j := by
    filter_upwards [hu j, hpull (cHp F.bAb j),
      hpull F.czJ] with z hz hc hv
    rw [hz, hc, hv]
    rfl
  have hd' (j : Fin N) (i : Fin 2) : d j i =ᵐ[volume.restrict n7]
      fun z => v i z j := by
    filter_upwards [hd j i, hpull (cHp (F.derivative 0) j),
      hpull (cHp (F.derivative 1) j)] with z hz h0 h1
    rw [hz]
    simp only [Fin.sum_univ_two, h0, h1, v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hf : MemLp f 2 (volume.restrict n7) :=
    MemLp.of_eval_piLp fun j => (Lp.memLp (u j)).ae_eq (hu' j)
  have hv (i : Fin 2) : MemLp (v i) 2 (volume.restrict n7) :=
    MemLp.of_eval_piLp fun j => (Lp.memLp (d j i)).ae_eq (hd' j i)
  let U := hf.toLp f
  let V (i : Fin 2) := (hv i).toLp (v i)
  have hU (j : Fin N) : bmx U j = u j := by
    apply Lp.ext
    filter_upwards [cHp U j, hf.coeFn_toLp, hu' j] with z hz hfu huj
    rw [hz, hfu, huj]
  have hV (j : Fin N) (i : Fin 2) : bmx (V i) j = d j i := by
    apply Lp.ext
    filter_upwards [cHp (V i) j, (hv i).coeFn_toLp,
      hd' j i] with z hz hvz hdj
    rw [hz, hvz, hdj]
  have hc_mem (z : q9) : z.val ∈ n7 := mem_closedBall_zero_iff.mpr z.property.le
  let H : q9 ≃ₜ q9 := {
    toFun := fun z => ⟨φ z, cHq z z.property⟩
    invFun := fun z => ⟨ψ z, c9J z z.property⟩
    left_inv := fun z => Subtype.ext (hleft z (hc_mem z))
    right_inv := fun z => Subtype.ext (hright z (hc_mem z))
    continuous_toFun := (hφ.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := by
      apply Continuous.subtype_mk
      apply continuous_iff_continuousAt.mpr
      intro z
      exact ((hψ z (hc_mem z)).continuousAt.comp continuous_subtype_val.continuousAt) }
  let β := F.parameter.comp ⟨H, H.continuous⟩
  let Γ (j : Fin N) : C(q9, ℝ) :=
    ⟨fun z => e (γ (F.parameter z)) j,
      (EuclideanSpace.proj j).continuous.comp (he.comp (hγ.comp F.parameter.continuous))⟩
  have hclosed : IsClosed {z : aW | ‖z‖ = 1} := isClosed_eq continuous_norm continuous_const
  choose W hW using fun j => ContinuousMap.exists_extension'
    hclosed.isClosedEmbedding_subtypeVal (Γ j)
  have t1U (j : Fin N) : F.boundary j =ᵐ[aER] W j := by
    apply (ae_map_iff Proofs.lT.aDi.continuous.measurable.aemeasurable
      (measurableSet_eq_fun (Lp.stronglyMeasurable (F.boundary j)).measurable
        (W j).continuous.measurable)).mpr
    filter_upwards [F.eqq j, d6a (F.boundary j)] with t ht hc
    rw [← hc, ht]
    exact (congrFun (hW j) ⟨Proofs.lT.lO t, Proofs.lT.amC t⟩).symm
  have t1V (j : Fin N) : a5q (b j) =ᵐ[
      volume.restrict (Icc (-Real.pi) Real.pi)]
        fun t => e (γ (β ⟨Proofs.lT.lO t, Proofs.lT.amC t⟩)) j := by
    have hh : b j =ᵐ[aER] fun z => W j (φ z) :=
      (hb j).trans (k4i (t1U j))
    filter_upwards [d6a (b j),
      ae_of_ae_map Proofs.lT.aDi.continuous.measurable.aemeasurable hh]
      with t ht hbz
    rw [ht, hbz]
    exact congrFun (hW j) ⟨φ (Proofs.lT.lO t),
      cHq _ (Proofs.lT.amC t)⟩
  let G : awE e γ := {
    value := F.value ∘ φ
    bAb := U
    czJ := hf.coeFn_toLp
    derivative := V
    parameter := β
    cZG := F.cZG.comp_homeomorph H
    boundary := b
    eqq := t1V
    d56 := by
      intro j
      rw [hU j]
      simp_rw [hV j]
      exact htrace j }
  exact ⟨G, rfl, fun _ => rfl, fun i => (hv i).coeFn_toLp⟩
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qd lQ M] [Qg (𝓡 3) ∞ M]
  {a b : ℝ} {F : bY 3 M (Icc a b)}
theorem k3h {K0 K1 K2 : ℝ}
    (bounds : awg F K0 K1 K2)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (gamma : yW (M := M))
    (hD : Nonempty (aok (F.metric s) gamma)) :
    als (F.metric t) gamma ≤
      Real.exp ((2 * K2) * |t - s|) * als (F.metric s) gamma := by
  obtain ⟨D0⟩ := hD
  have hdiv : als (F.metric t) gamma / Real.exp ((2 * K2) * |t - s|) ≤
      als (F.metric s) gamma := by
    unfold als
    refine le_csInf ?_ ?_
    · exact ⟨D0.area, D0, rfl⟩
    · rintro _ ⟨D, rfl⟩
      apply (div_le_iff₀ (Real.exp_pos _)).mpr
      exact ((dMF (F.metric t) gamma
        (k3g bounds hs ht D)).trans
        (tV6 bounds hs ht D)).trans_eq (mul_comm _ _)
  exact ((div_le_iff₀ (Real.exp_pos _)).mp hdiv).trans_eq (mul_comm _ _)
theorem onz [T2Space M] [SecondCountableTopology M]
    (ag7 : aVC.{u}) (aoN : aLi.{u})
    (compact : Qs (univ : Set M)) (V : cln F)
    {Gamma : ContinuousMap abk (yW (M := M))} {zeta : ℝ}
    (C : bmm V.flow.geometry Gamma zeta) (hab : a < b)
    {circumference : ℝ} (h : 0 < circumference) (hlt : circumference < 1)
    (z : abk) (s t : Icc a b) :
    als (F.metric t) ((C.solutions circumference h).projected t z) ≤
      Real.exp ((2 * V.flow.geometry.K2) * |(t : ℝ) - s|) *
        als (F.metric s) ((C.solutions circumference h).projected s z) +
      Real.exp ((2 * V.flow.geometry.K2) * (b - a)) *
        d53 C * |(t : ℝ) - s| := by
  let S := C.solutions circumference h
  have htime := tWb ag7 aoN compact V C hab h hlt z t s t
  have d7 := k3h V.flow.geometry.bounds s.2 t.2
    (S.projected s z)
    (jsv aoN compact S s z)
  have hle := (le_abs_self
    (als (F.metric t) (S.projected t z) -
      als (F.metric t) (S.projected s z))).trans htime
  linarith
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff
namespace PoincareMT
variable {M : Type*} [Qb M]
  [Qd lQ M] [Qg (𝓡 3) ∞ M]
  {a b : ℝ} {F : bY 3 M (Icc a b)}
  {Gamma : ContinuousMap abk (yW (M := M))} {zeta : ℝ}
theorem odT (G : bbY F)
    (Q : d44 F G) (A : cGY F Gamma zeta)
    (solutions : ∀ circumference (h : 0 < circumference),
      ept (G.product circumference h) A) :
    Nonempty {C : bmm G Gamma zeta // C.approximation = A} := by
  let L := cr1 (F.metric a) Gamma
  let Theta := (A.count : ℝ) * Real.pi
  let B := max (L + 1) Theta + 1
  have dOv := joX (F.metric a) Gamma
  have hL : 0 ≤ L := dOv.2.2.1
  have hB : 0 < B := by
    have h := le_max_left (L + 1) Theta
    dsimp only [B]
    linarith
  have hBL : L + 1 ≤ B := by
    have h := le_max_left (L + 1) Theta
    dsimp only [B]
    linarith
  have tC8 : Theta ≤ B := by
    have h := le_max_right (L + 1) Theta
    dsimp only [B]
    linarith
  obtain ⟨D⟩ := Q.odQ B B hB.le hB.le
  have hab : a < b := by
    obtain ⟨s, hs, t, ht, hne⟩ := F.nontrivial
    by_contra! h
    apply hne
    linarith [hs.1, hs.2, ht.1, ht.2]
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have oey (circumference : ℝ) (h : 0 < circumference) (cQ : circumference < 1)
      (z : abk) :
      aik (G.product circumference h).flow
        (fun x _ => aOo (G.product circumference h)
          (qo (A.family z)) x) a ≤ L + 1 :=
    (A.tC2 (G.product circumference h) z).trans (add_le_add le_rfl cQ.le)
  have oez (circumference : ℝ) (h : 0 < circumference) (z : abk) :
      aDk (G.product circumference h).flow
        (fun x _ => aOo (G.product circumference h)
          (qo (A.family z)) x) a ≤ Theta :=
    A.tC3 (G.product circumference h) z
  have oeA (circumference : ℝ) (h : 0 < circumference) (cQ : circumference < 1)
      (z : abk) :
      aik (G.product circumference h).flow (solutions circumference h |>.curve z) a ≤
        L + 1 := by
    rw [u9.oeB (G.product circumference h).flow
      (d := fun x _ => aOo (G.product circumference h)
        (qo (A.family z)) x)
      (solutions circumference h |>.cGZ z)]
    exact oey circumference h cQ z
  have tC9 (circumference : ℝ) (h : 0 < circumference) (z : abk) :
      aDk (G.product circumference h).flow
        (solutions circumference h |>.curve z) a ≤ Theta := by
    rw [u9.oeC (G.product circumference h).flow
      (d := fun x _ => aOo (G.product circumference h)
        (qo (A.family z)) x)
      (solutions circumference h |>.cGZ z)]
    exact oez circumference h z
  let C : bmm G Gamma zeta :=
    { approximation := A
      tBM := dOv.1
      tBN := dOv.2.1
      dyY := B
      hOy := hB
      joQ := hBL
      kWn := tC8
      a93 := D
      kWo := oey
      odR := oez
      solutions := solutions
      hOG := by
        intro circumference h cQ z t ht
        have E := Q.joP circumference h b hab le_rfl
          (solutions circumference h |>.curve z)
          (b0q (solutions circumference h |>.shrinking z))
        exact (E.joK a t ha ht ht.1).trans
          (mul_le_mul_of_nonneg_right (oeA circumference h cQ z)
            (Real.exp_pos _).le)
      odS := by
        intro circumference h cQ z t ht
        have E := Q.joP circumference h b hab le_rfl
          (solutions circumference h |>.curve z)
          (b0q (solutions circumference h |>.shrinking z))
        apply (E.kWi a t ha ht ht.1).trans
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        have hsum := add_le_add (tC9 circumference h z)
          (oeA circumference h cQ z)
        simpa only [add_comm] using hsum }
  exact ⟨⟨C, rfl⟩⟩
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set MeasureTheory Filter
open scoped Manifold ContDiff Bundle intervalIntegral Topology
universe u
namespace PoincareMT.u9
open oY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ}
theorem oef [T2Space M]
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) {K R J V : ℝ}
    (hK : 0 ≤ K) (hR : 0 ≤ R) (hJ : 0 ≤ J) (hV : 0 ≤ V)
    (af6 : awg F K K K)
    (d46 : ∀ r ∈ Ioo a b, ∀ y, oc F c r y ≤ V)
    (bdD : ∀ r ∈ Ioo a b, ∀ y, abB F c r y ≤ R)
    (cr2 : ∀ r ∈ Ioo a b, ∀ y,
      (F.metric r).cV (c y r) (abb F c 1 r y) ≤
        J / Real.sqrt (r - a))
    {t : ℝ} (ht : t ∈ Icc a b) (x : ℝ) :
    Qu
      (fun r => deriv (fun y =>
        ajm F c r y + abB F c r y) x) volume a t ∧
    deriv (oc F c t) x / oc F c t x =
      deriv (oc F c a) x / oc F c a x -
        (∫ r in a..t, deriv (fun y =>
          ajm F c r y + abB F c r y) x) ∧
    |deriv (oc F c t) x / oc F c t x -
        deriv (oc F c a) x / oc F c a x| ≤
      V * ((K + 2 * K * Real.sqrt R) * (t - a) +
        4 * Real.sqrt R * J * Real.sqrt (t - a)) := by
  let A : ℝ × ℝ → ℝ := fun z =>
    ajm F c z.2 z.1 + abB F c z.2 z.1
  let Ax : ℝ × ℝ → ℝ := M08.aue A
  let B : ℝ → ℝ := fun r => V * (K + 2 * K * Real.sqrt R) +
    (2 * V * Real.sqrt R * J) * (r - a) ^ (-(1 / 2 : ℝ))
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have hopen : IsOpen (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) := isOpen_univ.prod isOpen_Ioo
  have hA : Qt ℝ ∞ A (univ ×ˢ Ioo a b) :=
    czi F c hc
  have hAx : Qt ℝ ∞ Ax (univ ×ˢ Ioo a b) :=
    M08.b48 hopen A hA
  have hdiff (r : ℝ) (hr : r ∈ Ioo a b) (y : ℝ) :
      Qq (fun y => A (y, r)) (Ax (y, r)) y := by
    have hmem : (y, r) ∈ (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) := ⟨mem_univ _, hr⟩
    have hd : Qm ℝ A (y, r) :=
      (hA.contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by simp)
    exact M08.bkj A (p := (y, r)) hd
  have hbound (r : ℝ) (hr : r ∈ Ioo a b) (y : ℝ) : ‖Ax (y, r)‖ ≤ B r := by
    have hk0 := bIe F c r y
    have hk : ah2 F c r y ≤ Real.sqrt R := by
      nlinarith only [bLo F c r y, bdD r hr y,
        Real.sq_sqrt hR, Real.sqrt_nonneg R]
    have hu : 0 ≤ J / Real.sqrt (r - a) := div_nonneg hJ (Real.sqrt_nonneg _)
    have hnorm : 0 ≤ (F.metric r).cV (c y r)
        (abb F c 1 r y) := Real.sqrt_nonneg _
    have hco : K + 2 * K * ah2 F c r y +
        2 * ah2 F c r y *
          (F.metric r).cV (c y r) (abb F c 1 r y) ≤
        K + 2 * K * Real.sqrt R + 2 * Real.sqrt R * (J / Real.sqrt (r - a)) := by
      apply add_le_add
      · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hk
          (show 0 ≤ 2 * K by positivity))
      · exact (mul_le_mul_of_nonneg_left (cr2 r hr y) (by positivity)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by norm_num)) hu)
    have eLa : 0 ≤ K + 2 * K * ah2 F c r y +
        2 * ah2 F c r y *
          (F.metric r).cV (c y r) (abb F c 1 r y) := by positivity
    have hp : (r - a) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (r - a))⁻¹ := by
      rw [Real.rpow_neg (sub_nonneg.mpr hr.1.le), ← Real.sqrt_eq_rpow]
    rw [Real.norm_eq_abs, ← (hdiff r hr y).deriv]
    calc
      _ ≤ oc F c r y *
          (K + 2 * K * ah2 F c r y + 2 * ah2 F c r y *
            (F.metric r).cV (c y r) (abb F c 1 r y)) :=
        fcx F c hc af6 hr y
      _ ≤ V * (K + 2 * K * Real.sqrt R +
          2 * Real.sqrt R * (J / Real.sqrt (r - a))) :=
        mul_le_mul (d46 r hr y) hco eLa hV
      _ = B r := by dsimp only [B]; rw [hp]; ring
  have hpow : Qu (fun r : ℝ => (r - a) ^ (-(1 / 2 : ℝ))) volume a t := by
    simpa only [zero_add, sub_add_cancel] using
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t - a)
        (r := -(1 / 2 : ℝ)) (by norm_num)).comp_sub_right a
  have hB : Qu B volume a t :=
    intervalIntegrable_const.add (hpow.const_mul _)
  have hAint (y : ℝ) : Qu (fun r => A (y, r)) volume a t :=
    kWJ F c hc af6 y
      (fun r hr => bdD r hr y) ha ht ht.1
  have kWK : AEStronglyMeasurable (fun r => Ax (x, r))
      (volume.restrict (uIoc a t)) := by
    rw [uIoc_of_le ht.1, ← restrict_Ioo_eq_restrict_Ioc]
    have sO : Qc (fun r : ℝ => (x, r)) := continuous_const.prodMk continuous_id
    have hmaps : MapsTo (fun r : ℝ => (x, r)) (Ioo a t) (univ ×ˢ Ioo a b) := by
      intro r hr
      exact ⟨mem_univ _, hr.1, hr.2.trans_le ht.2⟩
    have hcont : Qh (fun r => Ax (x, r)) (Ioo a t) := by
      simpa only [Function.comp_def] using hAx.continuousOn.comp sO.continuousOn hmaps
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  have hderiv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y r => A (y, r)) (F' := fun y r => Ax (y, r))
    (x₀ := x) (s := univ) (bound := B) (a := a) (b := t)
    (by simp) (Eventually.of_forall fun y => (hAint y).def'.aestronglyMeasurable)
    (hAint x) kWK (by
      filter_upwards [volume.ae_ne t] with r hrt
      intro hr y _
      rw [uIoc_of_le ht.1] at hr
      exact hbound r ⟨hr.1, (lt_of_le_of_ne hr.2 hrt).trans_le ht.2⟩ y)
    hB (by
      filter_upwards [volume.ae_ne t] with r hrt
      intro hr y _
      rw [uIoc_of_le ht.1] at hr
      exact hdiff r ⟨hr.1, (lt_of_le_of_ne hr.2 hrt).trans_le ht.2⟩ y)
  have hEq : EqOn (fun r => Ax (x, r))
      (fun r => deriv (fun y =>
        ajm F c r y + abB F c r y) x) (uIoo a t) := by
    intro r hr
    rw [uIoo_of_le ht.1] at hr
    exact (hdiff r ⟨hr.1, hr.2.trans_le ht.2⟩ x).deriv.symm
  have hI := intervalIntegral.integral_congr_uIoo (μ := volume) hEq
  have heq (y : ℝ) : Real.log (oc F c t y) =
      Real.log (oc F c a y) - ∫ r in a..t, A (y, r) :=
    jo2 F c hc af6 y
      (fun r hr => bdD r hr y) ha ht ht.1
  have tCC := ((c8U F c hc ha).differentiable (by norm_num) x).hasDerivAt.log
    (aDl F c hc ha x).ne'
  have kWL := ((c8U F c hc ht).differentiable (by norm_num) x).hasDerivAt.log
    (aDl F c hc ht x).ne'
  have kWM := (tCC.sub hderiv.2).congr_of_eventuallyEq (Eventually.of_forall heq)
  have oA := kWL.unique kWM
  rw [hI] at oA
  refine ⟨hderiv.1.congr_uIoo hEq, oA, ?_⟩
  have kWN : (∫ r in a..t, (r - a) ^ (-(1 / 2 : ℝ))) = 2 * Real.sqrt (t - a) := by
    rw [intervalIntegral.integral_comp_sub_right
      (f := fun r : ℝ => r ^ (-(1 / 2 : ℝ))) a, sub_self,
      integral_rpow (Or.inl (by norm_num))]
    norm_num [← Real.sqrt_eq_rpow]
    ring
  have hBI : (∫ r in a..t, B r) = V *
      ((K + 2 * K * Real.sqrt R) * (t - a) +
        4 * Real.sqrt R * J * Real.sqrt (t - a)) := by
    dsimp only [B]
    rw [intervalIntegral.integral_add intervalIntegrable_const (hpow.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, kWN]
    simp only [smul_eq_mul]
    ring
  have jo3 := intervalIntegral.norm_integral_le_of_norm_le
    (f := fun r => Ax (x, r)) ht.1 (by
      filter_upwards [volume.ae_ne t] with r hrt
      intro hr
      exact hbound r ⟨hr.1, (lt_of_le_of_ne hr.2 hrt).trans_le ht.2⟩ x) hB
  rw [hBI, hI, Real.norm_eq_abs] at jo3
  calc
    _ = |-(∫ r in a..t, deriv (fun y =>
        ajm F c r y + abB F c r y) x)| := by
      rw [oA]
      congr 1
      ring
    _ = _ := abs_neg _
    _ ≤ _ := jo3
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology Bundle intervalIntegral ENNReal
universe u
namespace PoincareMT.u9
open Proofs.lT
theorem tB3
    {M : Type u} [Qb M] [T2Space M]
    [Qd lQ M] [Qg (𝓡 3) ∞ M]
    {a b : ℝ} (F : bY 3 M (Set.Icc a b))
    (hcompact : Qs (Set.univ : Set M))
    (Gamma : C(abk, yW (M := M)))
    (N0 : ℕ) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ N : ℕ, 0 < N ∧ N0 ≤ N ∧
      ∃ polygon : abk →
        aO2 (F.metric a) (F.connection a) N,
        (∀ z (j : Fin N), (polygon z).vertices j =
          qo (Gamma z) (acv N j)) ∧
        ∃ family : C(abk, yW (M := M)),
          (∀ z x, qo (family z) x =
            aZx (polygon z) x) ∧
          (∀ z, Qp 𝓘(ℝ, ℝ) (𝓡 3) ∞
            (qo (family z))) ∧
          Qc (fun p : abk × ℝ =>
            bsK (n := 3) (qo (family p.1)) p.2) ∧
          Qc (fun p : abk × ℝ =>
            dOm (F.connection a)
              (qo (family p.1)) p.2) ∧
          ∀ z (x : q9),
            (F.metric a).edist (family z x) (Gamma z x) < ENNReal.ofReal epsilon := by
  classical
  let g := F.metric a
  let : CompactSpace M := isCompact_univ_iff.mp hcompact
  let : RiemannianBundle (Qf (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qy lQ (Qf (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
  let fHA : Metric.sphere (0 : lQ) 1 ≃ₜ abk :=
    Homeomorph.setCongr (by ext z; exact mem_sphere_zero_iff_norm)
  let : CompactSpace abk := fHA.compactSpace
  let gamma : abk → ℝ → M := fun z => qo (Gamma z)
  let speed : abk → ℝ → ℝ := fun z t =>
    g.cV (gamma z t) (jV (gamma z) t)
  have hP : 0 < c9 := Real.two_pi_pos
  have kN (z : abk) : Qp 𝓘(ℝ, ℝ) (𝓡 3) 1 (gamma z) :=
    bn9 (Gamma z)
  have p8 (z : abk) : Function.Periodic (gamma z) c9 :=
    bEE (Gamma z)
  have oM (z : abk) : Qc (speed z) :=
    dxo g (Gamma z)
  have nQ : Qc (fun w : abk × ℝ =>
      bsK (gamma w.1) w.2) :=
    fcw.comp
      ((Gamma.continuous.comp continuous_fst).prodMk continuous_snd)
  have hvalue : Qc (fun w : abk × ℝ => gamma w.1 w.2) :=
    (FiberBundle.continuous_proj lQ (Qf (𝓡 3))).comp nQ
  have hQ7 : Qc
      (fun w : abk × Icc (0 : ℝ) c9 =>
        bsK (gamma w.1) w.2) :=
    nQ.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have fHB : Qc (fun w : abk × Icc (0 : ℝ) c9 =>
      speed w.1 w.2) :=
    (hQ7.inner_bundle hQ7).sqrt
  obtain ⟨S0, hS0⟩ := (isCompact_range fHB).bddAbove
  let S : ℝ := max S0 0
  have hS : 0 ≤ S := le_max_right _ _
  have fHC (z : abk) {t : ℝ} (ht : t ∈ Icc 0 c9) :
      speed z t ≤ S := by
    have hm : speed z t ∈ range
        (fun w : abk × Icc (0 : ℝ) c9 => speed w.1 w.2) :=
      ⟨(z, ⟨t, ht⟩), rfl⟩
    exact (hS0 hm).trans (le_max_left _ _)
  have hQ8 (z : abk) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
      (ht : t ≤ c9) : g.edist (gamma z s) (gamma z t) ≤
        ENNReal.ofReal (S * (t - s)) := by
    have hd := g.crT (kN z).contMDiffOn
      (show t ∈ Icc s t from ⟨hst, le_rfl⟩)
    rw [M04.cey g (kN z) hst] at hd
    apply hd.trans (ENNReal.ofReal_le_ofReal ?_)
    have hi := intervalIntegral.integral_mono_on (μ := volume) hst
      ((oM z).intervalIntegrable s t) (continuous_const.intervalIntegrable s t)
      (fun v hv => fHC z ⟨hs.trans hv.1, hv.2.trans ht⟩)
    simpa +instances only [intervalIntegral.integral_const, smul_eq_mul, mul_comm,
      speed, M04.aPt, jV] using! hi
  obtain ⟨r, hr, H, hH, ad5, _hdiag, _huniq⟩ :=
    gq1 g hcompact
  let eta : ℝ := min r (epsilon / 3)
  have jh : 0 < eta := lt_min hr (by positivity)
  obtain ⟨N, abo⟩ := exists_nat_gt
    (max ((N0 : ℝ) + 1) ((S + 1) * c9 / eta))
  have oet : N0 < N := by
    have h := (le_max_left _ _).trans_lt abo
    exact_mod_cast (show (N0 : ℝ) < N by linarith only [h])
  have hN : 0 < N := (Nat.zero_le N0).trans_lt oet
  let ell := agY N
  have hell : 0 < ell := bve hN
  have cPB : (N : ℝ) * ell = c9 := bLm hN
  have aIG : (S + 1) * ell < eta := by
    have hh := (div_lt_iff₀ jh).mp ((le_max_right _ _).trans_lt abo)
    change (S + 1) * (c9 / (N : ℝ)) < eta
    rw [← mul_div_assoc]
    exact (div_lt_iff₀ (by exact_mod_cast hN)).mpr (by nlinarith only [hh])
  have hQ9 : S * ell < eta :=
    (mul_lt_mul_of_pos_right (lt_add_one S) hell).trans aIG
  have fHE (j : Fin N) : 0 ≤ acv N j ∧
      acv N j + ell ≤ c9 := by
    refine ⟨mul_nonneg (Nat.cast_nonneg _) hell.le, ?_⟩
    have hj : (j.val : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt j.isLt
    calc
      _ = ((j.val : ℝ) + 1) * ell := by dsimp only [acv, ell]; ring
      _ ≤ (N : ℝ) * ell := mul_le_mul_of_nonneg_right hj hell.le
      _ = c9 := cPB
  let vertices : abk → Fin N → M := fun z j => gamma z (acv N j)
  have bHN (j : Fin N) : Qc (fun z => vertices z j) :=
    hvalue.comp (continuous_id.prodMk continuous_const)
  have hRY (z : abk) (j : Fin N) :
      g.edist (vertices z j) (vertices z (finRotate N j)) ≤ ENNReal.ofReal (S * ell) := by
    have hh := hQ8 z (fHE j).1 (le_add_of_nonneg_right hell.le)
      (fHE j).2
    rw [← fcy (p8 z) hN j] at hh
    simpa only [add_sub_cancel_left] using hh
  have hadj (z : abk) (j : Fin N) :
      g.edist (vertices z j) (vertices z (finRotate N j)) < ENNReal.ofReal r :=
    (hRY z j).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr
      (hQ9.trans_le (min_le_left _ _)))
  have hunit : Icc (0 : ℝ) 1 ⊆ Ioo (-1 : ℝ) 2 := by
    intro s hs
    constructor <;> linarith [hs.1, hs.2]
  have jg {s : ℝ} (hs : s ∈ Icc 0 ell) : ell⁻¹ * s ∈ Icc (0 : ℝ) 1 := by
    refine ⟨mul_nonneg (inv_nonneg.mpr hell.le) hs.1, ?_⟩
    calc
      ell⁻¹ * s ≤ ell⁻¹ * ell := mul_le_mul_of_nonneg_left hs.2 (by positivity)
      _ = 1 := inv_mul_cancel₀ hell.ne'
  let side (z : abk) (j : Fin N) :
      cfk g (F.connection a) ell
        (vertices z j) (vertices z (finRotate N j)) := by
    let p := vertices z j
    let q := vertices z (finRotate N j)
    let alpha : ℝ → M := fun s => H (ell⁻¹ * s, p, q)
    let V : Set ℝ := (fun s : ℝ => ell⁻¹ * s) ⁻¹' Ioo (-1 : ℝ) 2
    have ow := (ad5 p q (hadj z j)).2.2.1
    have aal : g.og alpha V := ow.comp_mul ell⁻¹
    have hsub : Icc 0 ell ⊆ V := fun _ hs => hunit (jg hs)
    have hconstant (s : ℝ) (hs : s ∈ Icc 0 ell) :
        g.cV (alpha s) (jV alpha s) = (g.edist p q).toReal / ell := by
      have hdiff := (ow.contMDiffAt_infty (hsub hs)).mdifferentiableAt (by simp)
      have u7 : Qq (fun v : ℝ => ell⁻¹ * v) ell⁻¹ s := by
        simpa using (hasDerivAt_id s).const_mul ell⁻¹
      have hCs : g.cV (H (ell⁻¹ * s, p, q))
          (jV (n := 3) (fun v => H (v, p, q)) (ell⁻¹ * s)) =
            (g.edist p q).toReal := by
        simpa only [jV] using! (ad5 p q (hadj z j)).2.2.2.1 _ (hsub hs)
      change g.cV (H (ell⁻¹ * s, p, q))
        (jV (fun v => H (ell⁻¹ * v, p, q)) s) = _
      rw [b47 hdiff u7, g.ckU,
        abs_of_nonneg (inv_nonneg.mpr hell.le), hCs]
      exact (div_eq_inv_mul _ _).symm
    exact {
      map := alpha
      domain := V
      aHN := isOpen_Ioo.preimage (continuous_const.mul continuous_id)
      adn := hsub
      smooth := aal.contMDiffOn_infty
      start := by simpa only [alpha, mul_zero] using (ad5 p q (hadj z j)).1
      finish := by simpa only [alpha, inv_mul_cancel₀ hell.ne'] using
        (ad5        p q (hadj z j)).2.1
      speed := (g.edist p q).toReal / ell
      eK1 := div_nonneg ENNReal.toReal_nonneg hell.le
      epr := hconstant
      equation := fun _ hs => aal.joT (F.connection a) hs
      minimizing := by
        rw [g.cPA hconstant, sub_zero,
          ← ENNReal.ofReal_mul (div_nonneg ENNReal.toReal_nonneg hell.le),
          div_mul_cancel₀ _ hell.ne', ENNReal.ofReal_toReal]
        exact ne_top_of_lt (hadj z j) }
  let polygon : abk → aO2 g (F.connection a) N :=
    fun z => kWP hN ⟨vertices z⟩ (side z)
  let beta : abk → ℝ → M := fun z => aZx (polygon z)
  have aam (z : abk) : Qp 𝓘(ℝ, ℝ) (𝓡 3) ∞ (beta z) :=
    gqY (polygon z) hN
  have hR5 (z : abk) : Function.Periodic (beta z) c9 :=
    kWz (polygon z) hN
  let rN : ℝ → ℝ := fun s => ell⁻¹ * aM1 N s
  have hrN : Qj ℝ ∞ rN := contDiff_const.mul (gqR N)
  have fHF : ContDiff ℝ ∞ (deriv rN) := by simpa using hrN.iterate_deriv 1
  have kXa : ContDiff ℝ ∞ (deriv (deriv rN)) := by simpa using hrN.iterate_deriv 2
  have dy3 {s : ℝ} (hs : s ∈ Icc 0 ell) : rN s ∈ Icc (0 : ℝ) 1 := by
    apply jg
    simpa only [Int.cast_zero, zero_mul, zero_add, sub_zero] using
      hO5 hN 0 hs
  have kXb : rN 0 = 0 := by simp [rN, gqS]
  have kXc : rN ell = 1 := by
    have hh : aM1 N ell = ell := by
      simpa only [Int.cast_one, one_mul] using hO6 hN 1
    change ell⁻¹ * aM1 N ell = 1
    rw [hh, inv_mul_cancel₀ hell.ne']
  have hR6 (s : ℝ) : deriv rN s = ell⁻¹ * aPH N s :=
    ((fcv N s).const_mul ell⁻¹).deriv
  have kXd (s : ℝ) : deriv (deriv rN) s = ell⁻¹ * deriv (aPH N) s := by
    rw [show deriv rN = (fun v => ell⁻¹ * aPH N v) from funext hR6]
    exact (((d45 N).differentiable (by simp) s).hasDerivAt.const_mul _).deriv
  have hflat (j : ℤ) : deriv rN ((j : ℝ) * ell) = 0 ∧
      deriv (deriv rN) ((j : ℝ) * ell) = 0 := by
    rw [hR6, kXd]
    constructor
    · simpa only [iteratedDeriv_zero, mul_zero] using
        congrArg (fun x : ℝ => ell⁻¹ * x) (fHo hN 0 j)
    · simpa only [iteratedDeriv_one, mul_zero] using
        congrArg (fun x : ℝ => ell⁻¹ * x) (fHo hN 1 j)
  have dlH : deriv rN 0 = 0 ∧ deriv (deriv rN) 0 = 0 := by simpa using hflat 0
  have hR7 : deriv rN ell = 0 ∧ deriv (deriv rN) ell = 0 := by simpa using hflat 1
  have hR8 (z : abk) (j : Fin N) {s : ℝ} (hs : s ∈ Icc 0 ell) :
      beta z (acv N j + s) =
        H (rN s, vertices z j, vertices z (finRotate N j)) := by
    have hh := hO4 (polygon z) hN j hs
    have hf : aM1 N (acv N j + s) - acv N j =
        aM1 N s := by
      have hshift : aM1 N (s + acv N j) =
          aM1 N s + acv N j := by
        simpa only [Int.cast_natCast, acv] using
          hO7 hN s (j.val : ℤ)
      rw [add_comm (acv N j) s, hshift, add_sub_cancel_right]
    rw [hf] at hh
    exact hh
  let z0 : abk := ⟨EuclideanSpace.single (0 : Fin 3) 1, by simp⟩
  let : Nonempty M := ⟨gamma z0 0⟩
  obtain ⟨d, e, he, hemb, hinj⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 3) (M := M)
  obtain ⟨U, rho, hU, heU, jD, bEJ, _hnearest, _hunique⟩ :=
    czj e hemb he hinj
  let W := Qa ℝ (Fin d)
  let I := (𝓘(ℝ, ℝ)).prod ((𝓡 3).prod (𝓡 3))
  let Omega : Set (ℝ × (M × M)) := Ioo (-1 : ℝ) 2 ×ˢ
    {pq : M × M | g.edist pq.1 pq.2 < ENNReal.ofReal r}
  have aoV : IsOpen Omega := isOpen_Ioo.prod
    (isOpen_lt (continuous_fst.edist continuous_snd) continuous_const)
  let T0 : ℝ × (M × M) → W := fun w => e (H w)
  let T1 : ℝ × (M × M) → W := fun w => deriv (fun s => T0 (s, w.2)) w.1
  let T2 : ℝ × (M × M) → W := fun w => deriv (fun s => T1 (s, w.2)) w.1
  have hpartial (f : ℝ × (M × M) → W)
      (hf : Qe I 𝓘(ℝ, W) ∞ f Omega) :
      Qe I 𝓘(ℝ, W) ∞ (fun w => deriv (fun s => f (s, w.2)) w.1) Omega := by
    have hone : Qp 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ)).tangent ∞
        (fun s : ℝ => (⟨s, 1⟩ : Qi 𝓘(ℝ, ℝ) ℝ)) :=
      contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
    have hzero : Qp ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)).tangent ∞
        (fun pq : M × M => (⟨pq, 0⟩ : Qi ((𝓡 3).prod (𝓡 3)) (M × M))) :=
      contMDiff_zeroSection ℝ (Qf ((𝓡 3).prod (𝓡 3)))
    have adi : Qp I I.tangent ∞
        (fun w : ℝ × (M × M) => (⟨w, (1, 0)⟩ : Qi I (ℝ × (M × M)))) :=
      contMDiff_equivTangentBundleProd_symm.comp
        ((hone.comp contMDiff_fst).prodMk (hzero.comp contMDiff_snd))
    have ht := hf.contMDiffOn_tangentMapWithin (m := ∞) (by simp) aoV.uniqueMDiffOn
    have hc := (contMDiff_snd_tangentBundle_modelSpace W 𝓘(ℝ, W)).comp_contMDiffOn
      (ht.comp adi.contMDiffOn (fun w (hw : w ∈ Omega) => hw))
    apply hc.congr
    intro w hw
    have hdf := (hf.contMDiffAt (aoV.mem_nhds hw)).mdifferentiableAt (by simp)
    have hi : Ql 𝓘(ℝ, ℝ) I (fun s : ℝ => (s, w.2)) w.1 :=
      mdifferentiableAt_id.prodMk mdifferentiableAt_const
    have hchain := mfderiv_comp_apply w.1 hdf hi (1 : ℝ)
    have cZi : mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => (s, w.2)) w.1 1 = (1, 0) := by
      have hprod := mfderiv_prodMk (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ))
        (I'' := (𝓡 3).prod (𝓡 3)) (f := id)
        (g := fun _ : ℝ => w.2) (x := w.1) mdifferentiableAt_id mdifferentiableAt_const
      rw [mfderiv_id, mfderiv_const] at hprod
      exact congrArg (fun L : ℝ →L[ℝ] (ℝ × (lQ × lQ)) => L 1) hprod
    rw [cZi] at hchain
    change deriv (fun s => f (s, w.2)) w.1 = mfderivWithin I 𝓘(ℝ, W) f Omega w (1, 0)
    rw [mfderivWithin_of_isOpen aoV hw]
    simpa +instances only [Function.comp_def, mfderiv_eq_fderiv] using! hchain
  have hT0 : Qe I 𝓘(ℝ, W) ∞ T0 Omega := he.comp_contMDiffOn hH
  have hT1 : Qe I 𝓘(ℝ, W) ∞ T1 Omega := hpartial T0 hT0
  have hT2 : Qe I 𝓘(ℝ, W) ∞ T2 Omega := hpartial T1 hT1
  have sO (f : ℝ × (M × M) → W) (hf : Qe I 𝓘(ℝ, W) ∞ f Omega)
      (z : abk) (j : Fin N) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 2) :
      Qm ℝ (fun s => f (s, vertices z j, vertices z (finRotate N j))) t := by
    have hm : (t, vertices z j, vertices z (finRotate N j)) ∈ Omega := ⟨ht, hadj z j⟩
    exact mdifferentiableAt_iff_differentiableAt.mp
      (((hf.contMDiffAt (aoV.mem_nhds hm)).mdifferentiableAt (by simp)).comp t
        (mdifferentiableAt_id.prodMk mdifferentiableAt_const))
  let B : abk → ℝ → W := fun z x => e (beta z x)
  have hB (z : abk) : Qj ℝ ∞ (B z) := (he.comp (aam z)).contDiff
  have hB1 (z : abk) : Qj ℝ ∞ (deriv (B z)) := by
    simpa using (hB z).iterate_deriv 1
  let J : abk → ℝ → (W × W) × W := fun z x =>
    ((B z x, deriv (B z) x), deriv (deriv (B z)) x)
  let cell : Fin N → abk → ℝ → (W × W) × W := fun j z s =>
    ((T0 (rN s, vertices z j, vertices z (finRotate N j)),
      deriv rN s • T1 (rN s, vertices z j, vertices z (finRotate N j))),
      (deriv rN s) ^ 2 • T2 (rN s, vertices z j, vertices z (finRotate N j)) +
        deriv (deriv rN) s • T1 (rN s, vertices z j, vertices z (finRotate N j)))
  have kXe (z : abk) (j : Fin N) {s : ℝ} (hs : s ∈ Icc 0 ell) :
      J z (acv N j + s) = cell j z s := by
    let q : ℝ → W := fun v => T0 (rN v, vertices z j, vertices z (finRotate N j))
    let q1 : ℝ → W := fun v => deriv rN v •
      T1 (rN v, vertices z j, vertices z (finRotate N j))
    have hqd (v : ℝ) (hv : v ∈ Icc 0 ell) : Qq q (q1 v) v := by
      exact ((sO T0 hT0 z j (hunit (dy3 hv))).hasDerivAt.scomp v
        ((hrN.differentiable (by simp) v).hasDerivAt))
    have hR9 (v : ℝ) (hv : v ∈ Icc 0 ell) : Qq q1
        ((deriv rN v) ^ 2 • T2 (rN v, vertices z j, vertices z (finRotate N j)) +
          deriv (deriv rN) v • T1 (rN v, vertices z j, vertices z (finRotate N j))) v := by
      have hd := ((fHF.differentiable (by simp) v).hasDerivAt).smul
        ((sO T1 hT1 z j (hunit (dy3 hv))).hasDerivAt.scomp v
          ((hrN.differentiable (by simp) v).hasDerivAt))
      simpa +instances only [q1, T2, Pi.smul_apply, Function.comp_def, smul_smul, pow_two]
        using! hd
    have heq : EqOn (fun v => B z (acv N j + v)) q (Icc 0 ell) :=
      fun v hv => congrArg e (hR8 z j hv)
    have fO (v : ℝ) (hv : v ∈ Icc 0 ell) :
        deriv (B z) (acv N j + v) = q1 v := by
      have hu := uniqueDiffOn_Icc hell v hv
      have hdf : Qm ℝ (fun w => B z (acv N j + w)) v :=
        ((hB z).differentiable (by simp) _).comp v
          ((differentiableAt_const (acv N j)).add differentiableAt_id)
      have hd := derivWithin_congr heq (heq hv)
      rw [hdf.derivWithin hu, (hqd v hv).differentiableAt.derivWithin hu,
        deriv_comp_const_add, (hqd v hv).deriv] at hd
      exact hd
    have kJ : deriv (deriv (B z)) (acv N j + s) =
        (cell j z s).2 := by
      have hu := uniqueDiffOn_Icc hell s hs
      have hdf : Qm ℝ (fun w => deriv (B z) (acv N j + w)) s :=
        ((hB1 z).differentiable (by simp) _).comp s
          ((differentiableAt_const (acv N j)).add differentiableAt_id)
      have hd := derivWithin_congr fO (fO s hs)
      rw [hdf.derivWithin hu, (hR9 s hs).differentiableAt.derivWithin hu,
        deriv_comp_const_add, (hR9 s hs).deriv] at hd
      exact hd
    exact Prod.ext (Prod.ext (heq hs) (fO s hs)) kJ
  let clamp : ℝ → ℝ := fun s => projIcc 0 1 (by norm_num) (rN s)
  have bqd : Qc clamp := continuous_subtype_val.comp
    (continuous_projIcc.comp hrN.continuous)
  have kXf (s : ℝ) : clamp s ∈ Icc (0 : ℝ) 1 := (projIcc _ _ _ _).property
  have kXg {s : ℝ} (hs : s ∈ Icc 0 ell) : clamp s = rN s := by
    exact congrArg Subtype.val (projIcc_of_mem (by norm_num) (dy3 hs))
  let data : Fin N → abk × ℝ → (W × W) × W := fun j w =>
    ((T0 (clamp w.2, vertices w.1 j, vertices w.1 (finRotate N j)),
      deriv rN w.2 • T1 (clamp w.2, vertices w.1 j, vertices w.1 (finRotate N j))),
      (deriv rN w.2) ^ 2 • T2 (clamp w.2, vertices w.1 j, vertices w.1 (finRotate N j)) +
        deriv (deriv rN) w.2 • T1 (clamp w.2, vertices w.1 j, vertices w.1 (finRotate N j)))
  have z4 (j : Fin N) : Qc (data j) := by
    let input : abk × ℝ → ℝ × (M × M) := fun w =>
      (clamp w.2, vertices w.1 j, vertices w.1 (finRotate N j))
    have hi : Qc input := (bqd.comp continuous_snd).prodMk
      (((bHN j).comp continuous_fst).prodMk ((bHN (finRotate N j)).comp continuous_fst))
    have hm (w : abk × ℝ) : input w ∈ Omega :=
      ⟨hunit (kXf w.2), hadj w.1 j⟩
    have h0 := hT0.continuousOn.comp_continuous (f := input) hi hm
    have h1 := hT1.continuousOn.comp_continuous (f := input) hi hm
    have h2 := hT2.continuousOn.comp_continuous (f := input) hi hm
    exact (h0.prodMk ((fHF.continuous.comp continuous_snd).smul h1)).prodMk
      ((((fHF.continuous.comp continuous_snd).pow 2).smul h2).add
        ((kXa.continuous.comp continuous_snd).smul h1))
  let alpha : Fin N → ℝ → C(abk, (W × W) × W) := fun j s =>
    ⟨fun z => data j (z, s), (z4 j).comp (continuous_id.prodMk continuous_const)⟩
  have aal (j : Fin N) : Qc (alpha j) :=
    ContinuousMap.continuous_of_continuous_uncurry _ ((z4 j).comp continuous_swap)
  have fHG (j : Fin N) (z : abk) {s : ℝ} (hs : s ∈ Icc 0 ell) :
      alpha j s z = cell j z s := by
    change data j (z, s) = cell j z s
    dsimp only [data]
    rw [kXg hs]
  have hmatch (j : Fin N) : alpha j ell = alpha (finRotate N j) 0 := by
    apply ContinuousMap.ext
    intro z
    rw [fHG j z ⟨hell.le, le_rfl⟩,
      fHG (finRotate N j) z ⟨le_rfl, hell.le⟩]
    simp only [cell, kXb, kXc, dlH.1, dlH.2, hR7.1, hR7.2,
      zero_smul, zero_pow (by omega : (2 : ℕ) ≠ 0), zero_add]
    rw [show T0 (1, vertices z j, vertices z (finRotate N j)) =
      e (vertices z (finRotate N j)) from congrArg e (ad5 _ _ (hadj z j)).2.1,
      show T0 (0, vertices z (finRotate N j), vertices z (finRotate N (finRotate N j))) =
        e (vertices z (finRotate N j)) from congrArg e (ad5 _ _ (hadj z (finRotate N j))).1]
  obtain ⟨Q, hQ, hQP, kXh⟩ := kWQ hN hell alpha
    (fun j => (aal j).continuousOn) hmatch
  rw [cPB] at hQP
  have hcover {x : ℝ} (hx : x ∈ Icc 0 c9) :
      ∃ j : Fin N, ∃ s ∈ Icc 0 ell, x = acv N j + s := by
    rcases lt_or_eq_of_le hx.2 with hlt | rfl
    · have dy4 : 0 ≤ x / ell := div_nonneg hx.1 hell.le
      have hj : Nat.floor (x / ell) < N := (Nat.floor_lt dy4).mpr
        ((div_lt_iff₀ hell).mpr (by simpa only [cPB] using hlt))
      let j : Fin N := ⟨Nat.floor (x / ell), hj⟩
      refine ⟨j, x - acv N j, ⟨?_, ?_⟩, by ring⟩
      · exact sub_nonneg.mpr ((le_div_iff₀ hell).mp (Nat.floor_le dy4))
      · have hh := (div_lt_iff₀ hell).mp (Nat.lt_floor_add_one (x / ell))
        change x - (Nat.floor (x / ell) : ℝ) * ell ≤ ell
        nlinarith only [hh]
    · let j : Fin N := ⟨N - 1, by omega⟩
      refine ⟨j, ell, ⟨hell.le, le_rfl⟩, ?_⟩
      have hn : ((N - 1 : ℕ) : ℝ) + 1 = N := by exact_mod_cast (by omega : N - 1 + 1 = N)
      change c9 = ((N - 1 : ℕ) : ℝ) * ell + ell
      rw [← cPB, ← hn]
      ring
  have kXi (z : abk) : Function.Periodic (J z) c9 := by
    have hp0 : Function.Periodic (B z) c9 := fun x => congrArg e (hR5 z x)
    have hp1 := hp0.a2J ((hB z).differentiable (by simp))
    have hp2 := hp1.a2J ((hB1 z).differentiable (by simp))
    exact fun x => Prod.ext (Prod.ext (hp0 x) (hp1 x)) (hp2 x)
  have aoW (z : abk) (x : ℝ) : Q x z = J z x := by
    have hon {x : ℝ} (hx : x ∈ Icc 0 c9) : Q x z = J z x := by
      obtain ⟨j, s, hs, rfl⟩ := hcover hx
      rw [show acv N j = (j.val : ℝ) * ell from rfl, kXh j s hs]
      exact (fHG j z hs).trans (kXe z j hs).symm
    let k : ℤ := Int.floor (x / c9)
    let y : ℝ := x - (k : ℝ) * c9
    have hy : y ∈ Icc 0 c9 := by
      have h0 := (le_div_iff₀ hP).mp (Int.floor_le (x / c9))
      have h1 := (div_lt_iff₀ hP).mp (Int.lt_floor_add_one (x / c9))
      dsimp only [y, k]
      constructor <;> linarith only [h0, h1]
    have hx : x = y + (k : ℝ) * c9 := by dsimp [y]; ring
    rw [hx, hQP.int_mul k y, (kXi z).int_mul k y]
    exact hon hy
  have hJ : Qc (fun w : abk × ℝ => J w.1 w.2) := by
    have hc := continuous_eval.comp ((hQ.comp continuous_snd).prodMk continuous_fst)
    exact hc.congr (fun w => aoW w.1 w.2)
  have hab : a < b := by
    obtain ⟨s, hs, t, ht, hne⟩ := F.nontrivial
    by_contra! h
    apply hne
    linarith [hs.1, hs.2, ht.1, ht.2]
  obtain ⟨kXj, hSh, kXk⟩ := joZ F
    (fun _ : abk => a) continuous_const (fun _ => ⟨le_rfl, hab.le⟩) beta
    (fun z => (aam z).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
    he hU heU jD bEJ hJ.fst.fst hJ.fst.snd hJ.snd
  obtain ⟨family, acg⟩ := joU beta hR5
    (fun z => (aam z).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 1)) kXj hSh
  have fHH (z : abk) : qo (family z) = beta z := funext (acg z)
  refine ⟨N, hN, oet.le, polygon, fun _ _ => rfl, family, acg,
    fun z => by rw [fHH z]; exact aam z, ?_, ?_, ?_⟩
  · simpa only [fHH] using hSh
  · simpa only [fHH] using kXk
  · intro z x
    obtain ⟨t, ht, htx⟩ := cOw x
    have ht' : t ∈ Icc 0 c9 := ht
    obtain ⟨j, s, hs, hts⟩ := hcover ht'
    have hpoint : g.edist (beta z t) (vertices z j) ≤ ENNReal.ofReal (S * ell) := by
      rw [hts, hR8 z j hs]
      have hh := (ad5 _ _ (hadj z j)).2.2.2.2.2
        (rN s) (dy3 hs) 0 ⟨le_rfl, zero_le_one⟩
      rw [(ad5 _ _ (hadj z j)).1, sub_zero,
        abs_of_nonneg (dy3 hs).1] at hh
      rw [hh]
      calc
        _ ≤ 1 * g.edist (vertices z j) (vertices z (finRotate N j)) :=
          mul_le_mul_left (by simpa using ENNReal.ofReal_le_ofReal (dy3 hs).2) _
        _ ≤ _ := by simpa only [one_mul] using hRY z j
    have bon : g.edist (vertices z j) (gamma z t) ≤ ENNReal.ofReal (S * ell) := by
      have horder : acv N j ≤ t := by linarith only [hs.1, hts]
      have hh := hQ8 z (fHE j).1 horder ht'.2
      apply hh.trans (ENNReal.ofReal_le_ofReal ?_)
      apply mul_le_mul_of_nonneg_left _ hS
      linarith only [hs.2, hts]
    have iJ : g.edist (beta z t) (gamma z t) < ENNReal.ofReal epsilon := by
      apply (edist_triangle _ (vertices z j) _).trans_lt
      apply (add_le_add hpoint bon).trans_lt
      rw [← ENNReal.ofReal_add (mul_nonneg hS hell.le) (mul_nonneg hS hell.le)]
      apply (ENNReal.ofReal_lt_ofReal_iff hepsilon).mpr
      have hh := hQ9.trans_le (min_le_right r (epsilon / 3))
      linarith only [hh, hepsilon]
    have agL : (⟨lO t, amC t⟩ : q9) = x :=
      Subtype.ext htx
    have fq (loop : yW (M := M)) :
        qo loop t = loop x := by
      calc
        _ = loop ⟨lO t, amC t⟩ :=
          loop.boundary ⟨lO t, amC t⟩
        _ = loop x := congrArg loop agL
    have htrace : family z x = beta z t :=
      (fq (family z)).symm.trans (acg z t)
    have bon : gamma z t = Gamma z x := fq (Gamma z)
    change g.edist (family z x) (Gamma z x) < _
    rw [htrace, ← bon]
    exact iJ
end PoincareMT.u9
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Bundle Manifold Set
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
open oY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ}
theorem k0H [T2Space M]
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) {K R : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R)
    (af6 : awg F K K K)
    {t : ℝ} (ht : t ∈ Ioo a b) (x : ℝ)
    (kq : abB F c t x ≤ R)
    (bFf : ∀ v : Fin 5 → TangentSpace (𝓡 n) (c x t),
      (∀ i, (F.metric t).cV (c x t) (v i) ≤ 1) →
        |(F.connection t).j7
          (F.connection t).wX (c x t) v| ≤ K)
    (aZC : ∀ v : Fin 4 → TangentSpace (𝓡 n) (c x t),
      (∀ i, (F.metric t).cV (c x t) (v i) ≤ 1) →
        |(F.connection t).j7
          ((F.connection t).j7
            (F.connection t).v9) (c x t) v| ≤ K) :
    let C := 14 * R + 10 * K + 1 + 4 * R ^ 3 + 2 * R * K * (7 * R + 6) +
      (K * (46 * R + 32)) ^ 2
    deriv (fun s => aiN F c 1 s x) t -
        am2 F c t (aiN F c 1 t) x ≤
      -aiN F c 2 t x + C * aiN F c 1 t x + C := by
  let p := c x t
  let g := F.metric t
  let D := F.connection t
  let Rm := D.wX
  let T := D.j7 D.v9
  let U := D.j7 T
  let J := D.j7 Rm
  let S := afv F c t x
  let H := abb F c 0 t x
  let B := abb F c 1 t x
  let V := abb F c 2 t x
  let k := ah2 F c t x
  let q := abB F c t x
  let beta := aiN F c 1 t x
  let oF := aiN F c 2 t x
  let u := g.cV p B
  let w := g.cV p V
  let N := g.inner p H B
  let r := ajm F c t
  let E := J p ![S, H, S, B, S] + Rm p ![B, S, B, S] +
    2 * Rm p ![H, S, B, H] - 2 * U p ![S, S, S, B] +
    U p ![S, B, S, S] - 3 * T p ![H, S, B] -
    3 * T p ![S, H, B] + 3 * T p ![B, S, H]
  let L := deriv (fun s => aiN F c 1 s x) t -
    am2 F c t (aiN F c 1 t) x
  let C := 14 * R + 10 * K + 1 + 4 * R ^ 3 + 2 * R * K * (7 * R + 6) +
    (K * (46 * R + 32)) ^ 2
  change L ≤ -oF + C * beta + C
  have ht' := Ioo_subset_Icc_self ht
  have hS : g.cV p S = 1 := bxQ F c hc ht' x
  have hH : g.cV p H = k := rfl
  have hB : g.cV p B = u := rfl
  have hV : g.cV p V = w := rfl
  have hk : 0 ≤ k := bIe F c t x
  have hq : 0 ≤ q := bOJ F c t x
  have aam : 0 ≤ beta := (g.toRiemannianMetric.toCore p).re_inner_nonneg B
  have alb : 0 ≤ oF := (g.toRiemannianMetric.toCore p).re_inner_nonneg V
  have hun : 0 ≤ u := Real.sqrt_nonneg _
  have hkq : k ^ 2 = q := bLo F c t x
  have hu : u ^ 2 = beta := Real.sq_sqrt aam
  have hw : w ^ 2 = oF := Real.sq_sqrt alb
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hn (Z : TangentSpace (𝓡 n) p) : ‖Z‖ = g.cV p Z := by
    rw [norm_eq_sqrt_real_inner]
    rfl
  have hN : |N| ≤ k * u := by
    change |inner ℝ H B| ≤ k * u
    simpa only [hn, hH, hB] using abs_real_inner_le_norm H B
  have dl4 : N ^ 2 ≤ q * beta := by
    change (inner ℝ H B) ^ 2 ≤ inner ℝ H H * inner ℝ B B
    simpa only [pow_two] using real_inner_mul_inner_self_le H B
  have hVH : |g.inner p V H| ≤ w * k := by
    change |inner ℝ V H| ≤ w * k
    simpa only [hn, hV, hH] using abs_real_inner_le_norm V H
  have m5 (Y Z : TangentSpace (𝓡 n) p) :
      |D.e4 p Y Z| ≤ K * g.cV p Y * g.cV p Z := by
    have h := bz6 g D.v9
      (M04.isSmoothCovariantTensor_ricciEvaluation D) p
      (fun v hv => af6.e4 t ht' p (v 0) (v 1) (hv 0) (hv 1)) ![Y, Z]
    simpa [aO.v9, Fin.prod_univ_succ, mul_assoc] using h
  have k08 : |D.e4 p B B| ≤ K * beta := by
    simpa only [hB, mul_assoc, ← pow_two, hu] using m5 B B
  have hr : |r x| ≤ K := by
    change |D.e4 p S S| ≤ K
    simpa only [hS, mul_one] using m5 S S
  have afn := k0K F c hc hK af6 ht x aZC
  change |ab4 F c t r x| ≤ K * (1 + 2 * k) ∧
    |am2 F c t r x| ≤ K * (1 + 5 * k + 2 * u + 2 * q) at afn
  have hE := ojW F c hc hK af6 ht x bFf aZC
  change |E| ≤ K * beta + K * (2 * q + 10 * k + 3) * u at hE
  have heq := ojX F c hc ht x
  change L = -2 * oF - 2 * D.e4 p B B + (2 * q + 6 * r x) * beta +
    12 * N ^ 2 + 6 * ab4 F c t r x * N -
    4 * q * g.inner p V H - 2 * q * am2 F c t r x + 2 * E at heq
  have k09 : -2 * D.e4 p B B ≤ 2 * K * beta := by
    nlinarith only [(abs_le.mp k08).1]
  have k1a : (2 * q + 6 * r x) * beta ≤ (2 * q + 6 * K) * beta := by
    have h := mul_le_mul_of_nonneg_right (abs_le.mp hr).2 aam
    nlinarith only [h]
  have mD : 6 * ab4 F c t r x * N ≤
      6 * K * k * u + 12 * K * q * u := by
    have hmul : |ab4 F c t r x * N| ≤ K * (1 + 2 * k) * (k * u) := by
      rw [abs_mul]
      exact mul_le_mul afn.1 hN (abs_nonneg _) (by positivity)
    calc
      _ ≤ 6 * (K * (1 + 2 * k) * (k * u)) := by
        nlinarith only [le_abs_self (ab4 F c t r x * N), hmul]
      _ = _ := by rw [← hkq]; ring
  have k1b : -4 * q * g.inner p V H ≤ 4 * q * k * w := by
    have h := mul_le_mul_of_nonneg_left (abs_le.mp hVH).1 (show 0 ≤ 4 * q by positivity)
    nlinarith only [h]
  have k1c : -2 * q * am2 F c t r x ≤
      2 * q * K * (1 + 5 * k + 2 * u + 2 * q) := by
    have h := mul_le_mul_of_nonneg_left (abs_le.mp afn.2).1
      (show 0 ≤ 2 * q by positivity)
    nlinarith only [h]
  have z8 : L ≤ -2 * oF + (14 * q + 10 * K) * beta +
      K * (20 * q + 26 * k + 6) * u + 4 * q * k * w +
      2 * q * K * (1 + 5 * k + 2 * q) := by
    nlinarith only [heq, k09, k1a, dl4, mD, k1b,
      k1c, (abs_le.mp hE).2]
  have hqR : q ≤ R := kq
  have hkR : k ≤ R + 1 := by
    nlinarith only [hkq, hqR, sq_nonneg (k - 1)]
  have hq3 : q ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ hq hqR 3
  have fdk : 4 * q * k * w ≤ oF + 4 * q ^ 3 := by
    have hs : 0 ≤ 4 * q ^ 3 - 4 * q * k * w + oF := by
      calc
        _ = (2 * q * k - w) ^ 2 := by rw [← hkq, ← hw]; ring
        _ ≥ 0 := sq_nonneg _
    linarith only [hs]
  let A := 14 * R + 10 * K + 1
  let D0 := K * (46 * R + 32)
  let G := 4 * R ^ 3 + 2 * R * K * (7 * R + 6) + D0 ^ 2
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hcoef : (14 * q + 10 * K) * beta ≤ (14 * R + 10 * K) * beta := by
    exact mul_le_mul_of_nonneg_right (by linarith only [hqR]) aam
  have aj7 : K * (20 * q + 26 * k + 6) * u ≤ D0 * u := by
    apply mul_le_mul_of_nonneg_right _ hun
    apply mul_le_mul_of_nonneg_left _ hK
    linarith only [hqR, hkR]
  have hconstant : 2 * q * K * (1 + 5 * k + 2 * q) ≤
      2 * R * K * (7 * R + 6) := by
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hqR (by norm_num)) hK
    · linarith only [hkR, hqR]
    · positivity
    · positivity
  have k1d : D0 * u ≤ beta + D0 ^ 2 := by
    nlinarith only [sq_nonneg (u - D0), hu, aam, sq_nonneg D0]
  have hbound : L ≤ -oF + A * beta + G := by
    dsimp only [A, G]
    nlinarith only [z8, fdk, hq3, hcoef, aj7, hconstant, k1d]
  have hC : C = A + G := by dsimp only [C, A, G, D0]; ring
  rw [hC]
  nlinarith only [hbound, mul_nonneg hG aam, hA]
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
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ}
theorem tNG [T2Space M]
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) (m : ℕ) (hm : 2 ≤ m)
    {K L : ℝ} (hK : 0 ≤ K) (hL : 1 ≤ L)
    {t : ℝ} (ht : t ∈ Ioo a b) (x : ℝ)
    (a6x : ∀ i, i < m →
      (F.metric t).cV (c x t) (abb F c i t x) ≤ L)
    (m5 : ∀ d, d ≤ m + 1 →
      ∀ v : Fin (2 + d) → TangentSpace (𝓡 n) (c x t),
        (∀ i, (F.metric t).cV (c x t) (v i) ≤ 1) →
          |(F.connection t).aaC
            (F.connection t).v9 d (c x t) v| ≤ K) :
    let A := fun y => ajm F c t y + abB F c t y
    let Aj := fun j => ((ab4 F c t)^[j]) A x
    let w := (F.metric t).cV (c x t) (abb F c m t x)
    let D0 := (Nat.factorial (m + 3) : ℝ) * K * L ^ (m + 3) +
      (2 : ℝ) ^ (m + 1) * L ^ 2
    (∀ j, j < m → |Aj j| ≤ D0) ∧
      |Aj m| ≤ D0 * (1 + w) ∧
      |Aj (m + 1) - 2 * (F.metric t).inner (c x t)
        (abb F c 0 t x) (abb F c (m + 1) t x)| ≤
          D0 * (1 + w) := by
  classical
  let g := F.metric t
  let p := c x t
  let J := abb F c
  let P := fun i j => g.inner p (J i t x) (J j t x)
  let N := fun i => g.cV p (J i t x)
  let w := N m
  let r := ajm F c t
  let q := abB F c t
  let A := fun y => r y + q y
  let B := (Nat.factorial (m + 3) : ℝ) * K * L ^ (m + 3)
  let U := (2 : ℝ) ^ (m + 1) * L ^ 2
  have hN (i : ℕ) : 0 ≤ N i := Real.sqrt_nonneg _
  have hw : 0 ≤ w := hN m
  have hL0 : 0 ≤ L := le_trans zero_le_one hL
  have hB : 0 ≤ B := mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) hK) (pow_nonneg hL0 _)
  have fdi : B ≤ B * (1 + w) := by
    nlinarith only [mul_nonneg hB hw]
  have bOR : 0 ≤ L ^ 2 := sq_nonneg L
  have k01 : L ≤ L ^ 2 := by nlinarith only [hL]
  have hLw : L * w ≤ L ^ 2 * (1 + w) := by
    calc
      _ ≤ L ^ 2 * w := mul_le_mul_of_nonneg_right k01 hw
      _ ≤ L ^ 2 * (1 + w) := by nlinarith only [bOR]
  have k02 : L ^ 2 ≤ L ^ 2 * (1 + w) := by
    nlinarith only [mul_nonneg bOR hw]
  have hinner (i j : ℕ) : |P i j| ≤ N i * N j := by
    let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    have hn (Z : TangentSpace (𝓡 n) p) : ‖Z‖ = g.cV p Z := by
      rw [norm_eq_sqrt_real_inner]
      rfl
    change |inner ℝ (J i t x) (J j t x)| ≤ _
    simpa only [hn] using abs_real_inner_le_norm (J i t x) (J j t x)
  have h3v (i j : ℕ) (hi : i < m) (hj : j < m) : |P i j| ≤ L ^ 2 := by
    have hmul := mul_le_mul (a6x i hi) (a6x j hj) (hN j) hL0
    exact (hinner i j).trans (by simpa only [pow_two] using hmul)
  have h3y (i j : ℕ) (hi : i ≤ m) (hj : j ≤ m)
      (hnot : ¬(i = m ∧ j = m)) : |P i j| ≤ L ^ 2 * (1 + w) := by
    by_cases him : i = m
    · subst i
      have hjm : j < m := by omega
      calc
        _ ≤ w * N j := hinner m j
        _ ≤ w * L := mul_le_mul_of_nonneg_left (a6x j hjm) hw
        _ = L * w := mul_comm _ _
        _ ≤ _ := hLw
    · by_cases hjm : j = m
      · subst j
        calc
          _ ≤ N i * w := hinner i m
          _ ≤ L * w := mul_le_mul_of_nonneg_right (a6x i (by omega)) hw
          _ ≤ _ := hLw
      · exact (h3v i j (by omega) (by omega)).trans k02
  have hpair (j : ℕ) :
      ((ab4 F c t)^[j]) q x =
        ∑ z ∈ Finset.HasAntidiagonal.antidiagonal j, (j.choose z.1 : ℝ) * P z.1 z.2 := by
    have h := k0R F c hc 1 1 j ht x
    dsimp only at h
    have fEe : q = fun y => (F.metric t).inner (c y t)
        (adK F c t y) (adK F c t y) := rfl
    rw [fEe]
    simpa only [Nat.add_comm 1, abb,
      P, J, g, p] using h
  have al5 (j : ℕ) :
      (∑ z ∈ Finset.HasAntidiagonal.antidiagonal j, (j.choose z.1 : ℝ)) = (2 : ℝ) ^ j := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact_mod_cast Nat.sum_range_choose j
  have hsum (j : ℕ) (S : Finset (ℕ × ℕ)) (hS : S ⊆ Finset.HasAntidiagonal.antidiagonal j)
      (C : ℝ) (hC : 0 ≤ C) (hp : ∀ z ∈ S, |P z.1 z.2| ≤ C) :
      |∑ z ∈ S, (j.choose z.1 : ℝ) * P z.1 z.2| ≤ (2 : ℝ) ^ j * C := by
    calc
      _ ≤ ∑ z ∈ S, |(j.choose z.1 : ℝ) * P z.1 z.2| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ z ∈ S, (j.choose z.1 : ℝ) * C := by
        apply Finset.sum_le_sum
        intro z hz
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hp z hz) (Nat.cast_nonneg _)
      _ = (∑ z ∈ S, (j.choose z.1 : ℝ)) * C := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ z ∈ Finset.HasAntidiagonal.antidiagonal j, (j.choose z.1 : ℝ)) * C :=
        mul_le_mul_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg hS (fun z _ _ => Nat.cast_nonneg _)) hC
      _ = (2 : ℝ) ^ j * C := by rw [al5]
  have k03 (j : ℕ) (hj : j < m) :
      |((ab4 F c t)^[j]) q x| ≤ U := by
    rw [hpair]
    have hb := hsum j (Finset.HasAntidiagonal.antidiagonal j) (fun _ hz => hz) (L ^ 2) bOR (by
      intro z hz
      have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hz
      exact h3v z.1 z.2 (by omega) (by omega))
    exact hb.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)) bOR)
  have k04 : |((ab4 F c t)^[m]) q x| ≤ U * (1 + w) := by
    rw [hpair]
    have hb := hsum m (Finset.HasAntidiagonal.antidiagonal m) (fun _ hz => hz)
      (L ^ 2 * (1 + w)) (mul_nonneg bOR (by positivity)) (by
        intro z hz
        have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hz
        exact h3y z.1 z.2 (by omega) (by omega) (by omega))
    have hpow : (2 : ℝ) ^ m ≤ 2 ^ (m + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    exact (hb.trans (mul_le_mul_of_nonneg_right hpow
      (mul_nonneg bOR (by positivity)))).trans_eq (by dsimp only [U]; ring)
  have k05 : |((ab4 F c t)^[m + 1]) q x -
      2 * P 0 (m + 1)| ≤ U * (1 + w) := by
    let S := Finset.HasAntidiagonal.antidiagonal (m + 1)
    let e0 : ℕ × ℕ := (0, m + 1)
    let e1 : ℕ × ℕ := (m + 1, 0)
    let f := fun z : ℕ × ℕ => ((m + 1).choose z.1 : ℝ) * P z.1 z.2
    have he0 : e0 ∈ S := by simp only [S, e0, Finset.HasAntidiagonal.mem_antidiagonal, zero_add]
    have he1 : e1 ∈ S.erase e0 := by
      refine Finset.mem_erase.mpr ⟨?_, ?_⟩
      · intro h
        have hfst := congrArg Prod.fst h
        dsimp only [e0, e1] at hfst
        omega
      · simp only [S, e1, Finset.HasAntidiagonal.mem_antidiagonal, add_zero]
    have hzero := Finset.sum_erase_add S f he0
    have hlast := Finset.sum_erase_add (S.erase e0) f he1
    have hf0 : f e0 = P 0 (m + 1) := by
      simp only [f, e0, Nat.choose_zero_right, Nat.cast_one, one_mul]
    have hf1 : f e1 = P (m + 1) 0 := by
      simp only [f, e1, Nat.choose_self, Nat.cast_one, one_mul]
    rw [hf0] at hzero
    rw [hf1] at hlast
    have hsym : P (m + 1) 0 = P 0 (m + 1) := g.symm p _ _
    have heq : (∑ z ∈ S, f z) - 2 * P 0 (m + 1) =
        ∑ z ∈ (S.erase e0).erase e1, f z := by
      linarith only [hzero, hlast, hsym]
    rw [hpair]
    change |(∑ z ∈ S, f z) - 2 * P 0 (m + 1)| ≤ _
    rw [heq]
    have hb := hsum (m + 1) ((S.erase e0).erase e1)
      (fun _ hz => (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2)
      (L ^ 2 * (1 + w)) (mul_nonneg bOR (by positivity)) (by
        intro z hz
        have hz1 := Finset.mem_erase.mp hz
        have hz0 := Finset.mem_erase.mp hz1.2
        have hdiag := Finset.HasAntidiagonal.mem_antidiagonal.mp hz0.2
        have jra : z.1 ≠ 0 := by
          intro h
          apply hz0.1
          apply Prod.ext h
          dsimp only [e0]
          omega
        have k06 : z.2 ≠ 0 := by
          intro h
          apply hz1.1
          apply Prod.ext
          · dsimp only [e1]
            omega
          · exact h
        exact h3y z.1 z.2 (by omega) (by omega) (by omega))
    exact hb.trans_eq (by dsimp only [U]; ring)
  have hA : ContDiff ℝ ∞ A :=
    (czi F c hc).comp_contDiff
      (contDiff_id.prodMk contDiff_const) (fun _ => ⟨mem_univ _, ht⟩)
  have hq : ContDiff ℝ ∞ q :=
    (cG9 F c hc).comp_contDiff
      (contDiff_id.prodMk contDiff_const) (fun _ => ⟨mem_univ _, ht⟩)
  have hr : ContDiff ℝ ∞ r := by
    have heq : (fun y => A y - q y) = r := by
      funext y
      dsimp only [A]
      ring
    have h := hA.sub hq
    rwa [heq] at h
  have hv : ContDiff ℝ ∞ (oc F c t) :=
    (bqj F c hc).comp_contDiff
      (contDiff_id.prodMk contDiff_const) (fun _ => ⟨mem_univ _, ht⟩)
  have hvi := hv.inv (fun y => (aDl F c hc (Ioo_subset_Icc_self ht) y).ne')
  have hsmooth (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (j : ℕ) :
      ContDiff ℝ ∞ (((ab4 F c t)^[j]) f) := by
    induction j with
    | zero => exact hf
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact hvi.mul (contDiff_infty_iff_deriv.mp ih).2
  have hsplit (j : ℕ) : ((ab4 F c t)^[j]) A =
      fun y => ((ab4 F c t)^[j]) r y +
        ((ab4 F c t)^[j]) q y := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      funext y
      have hd := (((hsmooth r hr j).differentiable (by simp) y).hasDerivAt).fun_add
        (((hsmooth q hq j).differentiable (by simp) y).hasDerivAt)
      rw [ab4, hd.deriv]
      simp only [Function.iterate_succ_apply', ab4]
      ring
  have fdj := tNp F c hc m hK hL ht x a6x m5
  change (∀ j, j ≤ m → |((ab4 F c t)^[j]) r x| ≤ B) ∧
    |((ab4 F c t)^[m + 1]) r x| ≤ B * (1 + w) at fdj
  change (∀ j, j < m → |((ab4 F c t)^[j]) A x| ≤ B + U) ∧
    |((ab4 F c t)^[m]) A x| ≤ (B + U) * (1 + w) ∧
    |((ab4 F c t)^[m + 1]) A x - 2 * P 0 (m + 1)| ≤
      (B + U) * (1 + w)
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add (fdj.1 j (by omega)) (k03 j hj))
  · rw [hsplit]
    exact ((abs_add_le _ _).trans
      (add_le_add ((fdj.1 m le_rfl).trans fdi) k04)).trans_eq (by ring)
  · rw [hsplit]
    rw [show ((ab4 F c t)^[m + 1]) r x +
        ((ab4 F c t)^[m + 1]) q x - 2 * P 0 (m + 1) =
      ((ab4 F c t)^[m + 1]) r x +
        (((ab4 F c t)^[m + 1]) q x - 2 * P 0 (m + 1)) by ring]
    exact ((abs_add_le _ _).trans (add_le_add fdj.2 k05)).trans_eq (by ring)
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
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ}
theorem tOc [T2Space M]
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) (m : ℕ) (hm : 2 ≤ m)
    {rho K L : ℝ} (jD : 0 < rho) (bK3 : rho ≤ 1)
    (hK : 0 ≤ K) (hL : 1 ≤ L)
    {t : ℝ} (ht : t ∈ Ioo a b) (x : ℝ)
    (a6x : ∀ i, i < m → rho ^ (i + 1) *
      (F.metric t).cV (c x t) (abb F c i t x) ≤ L)
    (m5 : ∀ d, d ≤ m + 1 →
      ∀ v : Fin (2 + d) → TangentSpace (𝓡 n) (c x t),
        (∀ i, (F.metric t).cV (c x t) (v i) ≤ 1) →
          |(F.connection t).aaC
            (F.connection t).v9 d (c x t) v| ≤ K) :
    let A := fun y => ajm F c t y + abB F c t y
    let Aj := fun j => ((ab4 F c t)^[j]) A x
    let w := rho ^ (m + 1) *
      (F.metric t).cV (c x t) (abb F c m t x)
    let D0 := (Nat.factorial (m + 3) : ℝ) * K * L ^ (m + 3) +
      (2 : ℝ) ^ (m + 1) * L ^ 2
    (∀ j, j < m → rho ^ (j + 2) * |Aj j| ≤ D0) ∧
      rho ^ (m + 2) * |Aj m| ≤ D0 * (1 + w) ∧
      rho ^ (m + 3) * |Aj (m + 1) - 2 * (F.metric t).inner (c x t)
        (abb F c 0 t x) (abb F c (m + 1) t x)| ≤
          D0 * (1 + w) := by
  classical
  let g := F.metric t
  let p := c x t
  let J := abb F c
  let P := fun i j => g.inner p (J i t x) (J j t x)
  let N := fun i => rho ^ (i + 1) * g.cV p (J i t x)
  let w := N m
  let r := ajm F c t
  let q := abB F c t
  let A := fun y => r y + q y
  let B := (Nat.factorial (m + 3) : ℝ) * K * L ^ (m + 3)
  let U := (2 : ℝ) ^ (m + 1) * L ^ 2
  have hN (i : ℕ) : 0 ≤ N i :=
    mul_nonneg (pow_nonneg jD.le _) (Real.sqrt_nonneg _)
  have hw : 0 ≤ w := hN m
  have hL0 : 0 ≤ L := le_trans zero_le_one hL
  have hB : 0 ≤ B := mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) hK) (pow_nonneg hL0 _)
  have fdi : B ≤ B * (1 + w) := by
    nlinarith only [mul_nonneg hB hw]
  have bOR : 0 ≤ L ^ 2 := sq_nonneg L
  have k01 : L ≤ L ^ 2 := by nlinarith only [hL]
  have hLw : L * w ≤ L ^ 2 * (1 + w) := by
    calc
      _ ≤ L ^ 2 * w := mul_le_mul_of_nonneg_right k01 hw
      _ ≤ L ^ 2 * (1 + w) := by nlinarith only [bOR]
  have k02 : L ^ 2 ≤ L ^ 2 * (1 + w) := by
    nlinarith only [mul_nonneg bOR hw]
  have hinner (i j : ℕ) : rho ^ (i + j + 2) * |P i j| ≤ N i * N j := by
    let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    have hn (Z : TangentSpace (𝓡 n) p) : ‖Z‖ = g.cV p Z := by
      rw [norm_eq_sqrt_real_inner]
      rfl
    have hb : |P i j| ≤ g.cV p (J i t x) * g.cV p (J j t x) := by
      change |inner ℝ (J i t x) (J j t x)| ≤ _
      simpa only [hn] using abs_real_inner_le_norm (J i t x) (J j t x)
    calc
      _ ≤ rho ^ (i + j + 2) *
          (g.cV p (J i t x) * g.cV p (J j t x)) :=
        mul_le_mul_of_nonneg_left hb (pow_nonneg jD.le _)
      _ = N i * N j := by
        dsimp only [N]
        rw [show i + j + 2 = (i + 1) + (j + 1) by omega, pow_add]
        ring
  have h3v (i j : ℕ) (hi : i < m) (hj : j < m) :
      rho ^ (i + j + 2) * |P i j| ≤ L ^ 2 := by
    have hmul := mul_le_mul (a6x i hi) (a6x j hj) (hN j) hL0
    exact (hinner i j).trans (by simpa only [pow_two] using hmul)
  have h3y (i j : ℕ) (hi : i ≤ m) (hj : j ≤ m)
      (hnot : ¬(i = m ∧ j = m)) :
      rho ^ (i + j + 2) * |P i j| ≤ L ^ 2 * (1 + w) := by
    by_cases him : i = m
    · subst i
      have hjm : j < m := by omega
      calc
        _ ≤ w * N j := hinner m j
        _ ≤ w * L := mul_le_mul_of_nonneg_left (a6x j hjm) hw
        _ = L * w := mul_comm _ _
        _ ≤ _ := hLw
    · by_cases hjm : j = m
      · subst j
        calc
          _ ≤ N i * w := hinner i m
          _ ≤ L * w := mul_le_mul_of_nonneg_right (a6x i (by omega)) hw
          _ ≤ _ := hLw
      · exact (h3v i j (by omega) (by omega)).trans k02
  have hpair (j : ℕ) :
      ((ab4 F c t)^[j]) q x =
        ∑ z ∈ Finset.HasAntidiagonal.antidiagonal j, (j.choose z.1 : ℝ) * P z.1 z.2 := by
    have h := k0R F c hc 1 1 j ht x
    dsimp only at h
    have fEe : q = fun y => (F.metric t).inner (c y t)
        (adK F c t y) (adK F c t y) := rfl
    rw [fEe]
    simpa only [Nat.add_comm 1, abb, P, J, g, p] using h
  have al5 (j : ℕ) :
      (∑ z ∈ Finset.HasAntidiagonal.antidiagonal j, (j.choose z.1 : ℝ)) = (2 : ℝ) ^ j := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact_mod_cast Nat.sum_range_choose j
  have hsum (j : ℕ) (S : Finset (ℕ × ℕ)) (hS : S ⊆ Finset.HasAntidiagonal.antidiagonal j)
      (C : ℝ) (hC : 0 ≤ C)
      (hp : ∀ z ∈ S, rho ^ (j + 2) * |P z.1 z.2| ≤ C) :
      rho ^ (j + 2) * |∑ z ∈ S, (j.choose z.1 : ℝ) * P z.1 z.2| ≤
        (2 : ℝ) ^ j * C := by
    calc
      _ ≤ rho ^ (j + 2) * ∑ z ∈ S, |(j.choose z.1 : ℝ) * P z.1 z.2| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
          (pow_nonneg jD.le _)
      _ = ∑ z ∈ S, rho ^ (j + 2) * |(j.choose z.1 : ℝ) * P z.1 z.2| :=
        Finset.mul_sum _ _ _
      _ ≤ ∑ z ∈ S, (j.choose z.1 : ℝ) * C := by
        apply Finset.sum_le_sum
        intro z hz
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        calc
          _ = (j.choose z.1 : ℝ) * (rho ^ (j + 2) * |P z.1 z.2|) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hp z hz) (Nat.cast_nonneg _)
      _ = (∑ z ∈ S, (j.choose z.1 : ℝ)) * C := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ z ∈ Finset.HasAntidiagonal.antidiagonal j, (j.choose z.1 : ℝ)) * C :=
        mul_le_mul_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg hS (fun z _ _ => Nat.cast_nonneg _)) hC
      _ = (2 : ℝ) ^ j * C := by rw [al5]
  have k03 (j : ℕ) (hj : j < m) :
      rho ^ (j + 2) * |((ab4 F c t)^[j]) q x| ≤ U := by
    rw [hpair]
    have hb := hsum j (Finset.HasAntidiagonal.antidiagonal j) (fun _ hz => hz) (L ^ 2) bOR (by
      intro z hz
      have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hz
      simpa only [h] using h3v z.1 z.2 (by omega) (by omega))
    exact hb.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)) bOR)
  have k04 : rho ^ (m + 2) * |((ab4 F c t)^[m]) q x| ≤
      U * (1 + w) := by
    rw [hpair]
    have hb := hsum m (Finset.HasAntidiagonal.antidiagonal m) (fun _ hz => hz)
      (L ^ 2 * (1 + w)) (mul_nonneg bOR (by positivity)) (by
        intro z hz
        have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hz
        simpa only [h] using h3y z.1 z.2 (by omega) (by omega) (by omega))
    have hpow : (2 : ℝ) ^ m ≤ 2 ^ (m + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    exact (hb.trans (mul_le_mul_of_nonneg_right hpow
      (mul_nonneg bOR (by positivity)))).trans_eq (by dsimp only [U]; ring)
  have k05 : rho ^ (m + 3) * |((ab4 F c t)^[m + 1]) q x -
      2 * P 0 (m + 1)| ≤ U * (1 + w) := by
    let S := Finset.HasAntidiagonal.antidiagonal (m + 1)
    let e0 : ℕ × ℕ := (0, m + 1)
    let e1 : ℕ × ℕ := (m + 1, 0)
    let f := fun z : ℕ × ℕ => ((m + 1).choose z.1 : ℝ) * P z.1 z.2
    have he0 : e0 ∈ S := by simp only [S, e0, Finset.HasAntidiagonal.mem_antidiagonal, zero_add]
    have he1 : e1 ∈ S.erase e0 := by
      refine Finset.mem_erase.mpr ⟨?_, ?_⟩
      · intro h
        have hfst := congrArg Prod.fst h
        dsimp only [e0, e1] at hfst
        omega
      · simp only [S, e1, Finset.HasAntidiagonal.mem_antidiagonal, add_zero]
    have hzero := Finset.sum_erase_add S f he0
    have hlast := Finset.sum_erase_add (S.erase e0) f he1
    have hf0 : f e0 = P 0 (m + 1) := by
      simp only [f, e0, Nat.choose_zero_right, Nat.cast_one, one_mul]
    have hf1 : f e1 = P (m + 1) 0 := by
      simp only [f, e1, Nat.choose_self, Nat.cast_one, one_mul]
    rw [hf0] at hzero
    rw [hf1] at hlast
    have hsym : P (m + 1) 0 = P 0 (m + 1) := g.symm p _ _
    have heq : (∑ z ∈ S, f z) - 2 * P 0 (m + 1) =
        ∑ z ∈ (S.erase e0).erase e1, f z := by
      linarith only [hzero, hlast, hsym]
    rw [hpair]
    change rho ^ (m + 3) * |(∑ z ∈ S, f z) - 2 * P 0 (m + 1)| ≤ _
    rw [heq]
    have hb := hsum (m + 1) ((S.erase e0).erase e1)
      (fun _ hz => (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2)
      (L ^ 2 * (1 + w)) (mul_nonneg bOR (by positivity)) (by
        intro z hz
        have hz1 := Finset.mem_erase.mp hz
        have hz0 := Finset.mem_erase.mp hz1.2
        have hdiag := Finset.HasAntidiagonal.mem_antidiagonal.mp hz0.2
        have jra : z.1 ≠ 0 := by
          intro h
          apply hz0.1
          apply Prod.ext h
          dsimp only [e0]
          omega
        have k06 : z.2 ≠ 0 := by
          intro h
          apply hz1.1
          apply Prod.ext
          · dsimp only [e1]
            omega
          · exact h
        simpa only [hdiag] using h3y z.1 z.2 (by omega) (by omega) (by omega))
    exact hb.trans_eq (by dsimp only [U]; ring)
  have hA : ContDiff ℝ ∞ A :=
    (czi F c hc).comp_contDiff
      (contDiff_id.prodMk contDiff_const) (fun _ => ⟨mem_univ _, ht⟩)
  have hq : ContDiff ℝ ∞ q :=
    (cG9 F c hc).comp_contDiff
      (contDiff_id.prodMk contDiff_const) (fun _ => ⟨mem_univ _, ht⟩)
  have hr : ContDiff ℝ ∞ r := by
    have heq : (fun y => A y - q y) = r := by
      funext y
      dsimp only [A]
      ring
    have h := hA.sub hq
    rwa [heq] at h
  have hv : ContDiff ℝ ∞ (oc F c t) :=
    (bqj F c hc).comp_contDiff
      (contDiff_id.prodMk contDiff_const) (fun _ => ⟨mem_univ _, ht⟩)
  have hvi := hv.inv (fun y => (aDl F c hc (Ioo_subset_Icc_self ht) y).ne')
  have hsmooth (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (j : ℕ) :
      ContDiff ℝ ∞ (((ab4 F c t)^[j]) f) := by
    induction j with
    | zero => exact hf
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact hvi.mul (contDiff_infty_iff_deriv.mp ih).2
  have hsplit (j : ℕ) : ((ab4 F c t)^[j]) A =
      fun y => ((ab4 F c t)^[j]) r y +
        ((ab4 F c t)^[j]) q y := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      funext y
      have hd := (((hsmooth r hr j).differentiable (by simp) y).hasDerivAt).fun_add
        (((hsmooth q hq j).differentiable (by simp) y).hasDerivAt)
      rw [ab4, hd.deriv]
      simp only [Function.iterate_succ_apply', ab4]
      ring
  have fdj :
      (∀ j, j ≤ m → rho ^ (j + 2) * |((ab4 F c t)^[j]) r x| ≤ B) ∧
      rho ^ (m + 3) * |((ab4 F c t)^[m + 1]) r x| ≤ B * (1 + w) := by
    let D := F.connection t
    let V : ℕ → TangentSpace (𝓡 n) (c x t) := fun i =>
      match i with
      | 0 => afv F c t x
      | j + 1 => abb F c j t x
    let VN := fun i => rho ^ i * (F.metric t).cV (c x t) (V i)
    let ev := fun Q : aMr 2 =>
      D.aaC D.v9 Q.order (c x t)
        (fun i => V (Q.jet i))
    have hVN (i : ℕ) : 0 ≤ VN i :=
      mul_nonneg (pow_nonneg jD.le _) (Real.sqrt_nonneg _)
    have gsu : VN 0 = 1 := by
      simpa only [VN, V, pow_zero, one_mul] using
        bxQ F c hc (Ioo_subset_Icc_self ht) x
    have jrj (i : ℕ) (hi : i ≤ m) : VN i ≤ L := by
      cases i with
      | zero => exact gsu.le.trans hL
      | succ i => exact a6x i (by omega)
    have hpow : 1 ≤ L ^ (m + 3) := by
      simpa only [pow_zero] using pow_le_pow_right₀ hL (Nat.zero_le (m + 3))
    have c9h {k : ℕ} (s : Finset (Fin k)) (f : Fin k → ℕ)
        (aiL : ∑ i ∈ s, f i ≤ m) (hcard : s.card ≤ m + 3) :
        ∏ i ∈ s, VN (f i) ≤ L ^ (m + 3) := by
      have cQ (i : Fin k) (hi : i ∈ s) : f i ≤ m :=
        (Finset.single_le_sum (fun j _ => Nat.zero_le (f j)) hi).trans aiL
      have hp := Finset.prod_le_prod (fun i _ => hVN (f i))
        (fun i hi => jrj (f i) (cQ i hi))
      exact (hp.trans_eq (Finset.prod_const L)).trans (pow_le_pow_right₀ hL hcard)
    have k0M {k : ℕ} (s : Finset (Fin k)) (f : Fin k → ℕ)
        (aiL : ∑ i ∈ s, f i ≤ m + 1) (hcard : s.card ≤ m + 3) :
        ∏ i ∈ s, VN (f i) ≤ L ^ (m + 3) * (1 + w) := by
      by_cases hex : ∃ i ∈ s, f i = m + 1
      · obtain ⟨i, hi, hfi⟩ := hex
        have hsum := Finset.sum_erase_add s f hi
        have hzero (j : Fin k) (hj : j ∈ s.erase i) : f j = 0 := by
          have hle := Finset.single_le_sum (fun z _ => Nat.zero_le (f z)) hj
          omega
        have hrest : ∏ j ∈ s.erase i, VN (f j) = 1 := by
          apply Finset.prod_eq_one
          intro j hj
          rw [hzero j hj, gsu]
        rw [← Finset.prod_erase_mul s (fun j => VN (f j)) hi, hrest, one_mul, hfi]
        change w ≤ _
        nlinarith only [hpow, hw]
      · have cQ (i : Fin k) (hi : i ∈ s) : f i ≤ m := by
          have hle := Finset.single_le_sum (fun z _ => Nat.zero_le (f z)) hi
          have hne : f i ≠ m + 1 := fun h => hex ⟨i, hi, h⟩
          omega
        have hp := Finset.prod_le_prod (fun i _ => hVN (f i))
          (fun i hi => jrj (f i) (cQ i hi))
        have hp' := (hp.trans_eq (Finset.prod_const L)).trans (pow_le_pow_right₀ hL hcard)
        nlinarith only [hp', hpow, hw]
    have hiter (d : ℕ) :
        vX (D.aaC D.v9 d) := by
      induction d with
      | zero => exact M04.isSmoothCovariantTensor_ricciEvaluation D
      | succ d ih => exact M04.aBA D ih
    have hterm (j : ℕ) (Q : aMr 2) (horder : Q.order ≤ m + 1)
        (aiL : Q.order + ∑ i, Q.jet i = j) :
        (j ≤ m → rho ^ (j + 2) * |ev Q| ≤ K * L ^ (m + 3)) ∧
        (j ≤ m + 1 → rho ^ (j + 2) * |ev Q| ≤ K * L ^ (m + 3) * (1 + w)) := by
      have hb := bz6 (F.metric t)
        (D.aaC D.v9 Q.order)
        (hiter _) (c x t) (m5 Q.order horder) (fun i => V (Q.jet i))
      change |ev Q| ≤ K * ∏ i, (F.metric t).cV (c x t) (V (Q.jet i)) at hb
      have fGC : (∏ i, VN (Q.jet i)) = rho ^ (∑ i, Q.jet i) *
          ∏ i, (F.metric t).cV (c x t) (V (Q.jet i)) := by
        dsimp only [VN]
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      have abK : rho ^ (j + 2) * |ev Q| ≤ K * ∏ i, VN (Q.jet i) := by
        calc
          _ ≤ rho ^ (j + 2) *
              (K * ∏ i, (F.metric t).cV (c x t) (V (Q.jet i))) :=
            mul_le_mul_of_nonneg_left hb (pow_nonneg jD.le _)
          _ = rho ^ (Q.order + 2) * (K * ∏ i, VN (Q.jet i)) := by
            rw [fGC, show j + 2 = (Q.order + 2) + (∑ i, Q.jet i) by omega, pow_add]
            ring
          _ ≤ 1 * (K * ∏ i, VN (Q.jet i)) := mul_le_mul_of_nonneg_right
            (pow_le_one₀ jD.le bK3) (mul_nonneg hK (Finset.prod_nonneg (fun i _ => hVN _)))
          _ = _ := one_mul _
      have hcard : (Finset.univ : Finset (Fin (2 + Q.order))).card ≤ m + 3 := by
        rw [Finset.card_univ, Fintype.card_fin]
        omega
      constructor
      · intro hj
        exact abK.trans (mul_le_mul_of_nonneg_left
          (c9h Finset.univ Q.jet (by omega) hcard) hK)
      · intro hj
        exact (abK.trans (mul_le_mul_of_nonneg_left
          (k0M Finset.univ Q.jet (by omega) hcard) hK)).trans_eq (by ring)
    have hlist (j : ℕ) (E : List (Int × aMr 2)) {C : ℝ}
        (hE : ∀ e ∈ E, rho ^ (j + 2) * |ev e.2| ≤ C) :
        rho ^ (j + 2) * |bWg F c D.v9 E t x| ≤
          (aLh E : ℝ) * C := by
      induction E with
      | nil => simp [bWg, aLh]
      | cons e E ih =>
        have hp := ih (fun z hz => hE z (List.mem_cons_of_mem e hz))
        have he := mul_le_mul_of_nonneg_left (hE e List.mem_cons_self) (abs_nonneg (e.1 : ℝ))
        have hcast : |(e.1 : ℝ)| = (e.1.natAbs : ℝ) := by
          simp only [Nat.cast_natAbs, Int.cast_abs]
        have he' : rho ^ (j + 2) * |(e.1 : ℝ) * ev e.2| ≤ (e.1.natAbs : ℝ) * C := by
          calc
            _ = |(e.1 : ℝ)| * (rho ^ (j + 2) * |ev e.2|) := by rw [abs_mul]; ring
            _ ≤ _ := by simpa only [hcast] using he
        change rho ^ (j + 2) * |(e.1 : ℝ) * ev e.2 +
          bWg F c D.v9 E t x| ≤ _
        calc
          _ ≤ rho ^ (j + 2) * (|(e.1 : ℝ) * ev e.2| +
              |bWg F c D.v9 E t x|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) (pow_nonneg jD.le _)
          _ = rho ^ (j + 2) * |(e.1 : ℝ) * ev e.2| +
              rho ^ (j + 2) * |bWg F c D.v9 E t x| :=
            mul_add _ _ _
          _ ≤ (e.1.natAbs : ℝ) * C + (aLh E : ℝ) * C :=
            add_le_add he' hp
          _ = _ := by simp only [aLh, List.map_cons,
            List.sum_cons, Nat.cast_add, add_mul]
    have al5 (j : ℕ) (hj : j ≤ m + 1) :
        (aLh (bxU j) : ℝ) ≤
          (Nat.factorial (m + 3) : ℝ) := by
      exact_mod_cast (gsk j).2.2.2.trans
        (Nat.factorial_le (by omega : j + 2 ≤ m + 3))
    constructor
    · intro j hj
      change rho ^ (j + 2) * |((ab4 F c t)^[j]) (ajm F c t) x| ≤ B
      rw [(jq9 F c hc j ht x).1]
      have hb := hlist j (bxU j) (by
        intro e he
        have hs := (gsk j).1 e he
        exact (hterm j e.2 (by omega) hs.1).1 hj)
      calc
        _ ≤ (aLh (bxU j) : ℝ) *
            (K * L ^ (m + 3)) := hb
        _ ≤ (Nat.factorial (m + 3) : ℝ) * (K * L ^ (m + 3)) :=
          mul_le_mul_of_nonneg_right (al5 j (by omega)) (by positivity)
        _ = B := by dsimp only [B]; ring
    · change rho ^ (m + 3) *
        |((ab4 F c t)^[m + 1]) (ajm F c t) x| ≤ B * (1 + w)
      rw [(jq9 F c hc (m + 1) ht x).1]
      have hb := hlist (m + 1) (bxU (m + 1)) (by
        intro e he
        have hs := (gsk (m + 1)).1 e he
        exact (hterm (m + 1) e.2 hs.2 hs.1).2 le_rfl)
      calc
        _ ≤ (aLh (bxU (m + 1)) : ℝ) *
            (K * L ^ (m + 3) * (1 + w)) := hb
        _ ≤ (Nat.factorial (m + 3) : ℝ) * (K * L ^ (m + 3) * (1 + w)) :=
          mul_le_mul_of_nonneg_right (al5 (m + 1) le_rfl)
            (mul_nonneg (mul_nonneg hK (pow_nonneg hL0 _)) (by positivity))
        _ = B * (1 + w) := by dsimp only [B]; ring
  change (∀ j, j < m → rho ^ (j + 2) * |((ab4 F c t)^[j]) A x| ≤ B + U) ∧
    rho ^ (m + 2) * |((ab4 F c t)^[m]) A x| ≤ (B + U) * (1 + w) ∧
    rho ^ (m + 3) * |((ab4 F c t)^[m + 1]) A x - 2 * P 0 (m + 1)| ≤
      (B + U) * (1 + w)
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    rw [hsplit]
    calc
      _ ≤ rho ^ (j + 2) * (|((ab4 F c t)^[j]) r x| +
          |((ab4 F c t)^[j]) q x|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (pow_nonneg jD.le _)
      _ = _ := mul_add _ _ _
      _ ≤ _ := add_le_add (fdj.1 j (by omega)) (k03 j hj)
  · rw [hsplit]
    calc
      _ ≤ rho ^ (m + 2) * (|((ab4 F c t)^[m]) r x| +
          |((ab4 F c t)^[m]) q x|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (pow_nonneg jD.le _)
      _ = _ := mul_add _ _ _
      _ ≤ B * (1 + w) + U * (1 + w) :=
        add_le_add ((fdj.1 m le_rfl).trans fdi) k04
      _ = _ := by ring
  · rw [hsplit]
    rw [show ((ab4 F c t)^[m + 1]) r x +
        ((ab4 F c t)^[m + 1]) q x - 2 * P 0 (m + 1) =
      ((ab4 F c t)^[m + 1]) r x +
        (((ab4 F c t)^[m + 1]) q x - 2 * P 0 (m + 1)) by ring]
    calc
      _ ≤ rho ^ (m + 3) * (|((ab4 F c t)^[m + 1]) r x| +
          |((ab4 F c t)^[m + 1]) q x - 2 * P 0 (m + 1)|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (pow_nonneg jD.le _)
      _ = _ := mul_add _ _ _
      _ ≤ B * (1 + w) + U * (1 + w) := add_le_add fdj.2 k05
      _ = _ := by ring
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle
universe u v
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
theorem kXZ (F : bY n M (Icc a b))
    {e : M → W} (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (_heU : range e ⊆ U) {ρ : W → M}
    (hρ : ContMDiffOn 𝓘(ℝ, W) (𝓡 n) ∞ ρ U) (_hρe : ∀ p, ρ (e p) = p)
    (t : ℝ) {f : ℝ → W} (hf : ContDiff ℝ 2 f)
    (anG : ∀ x, f x ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (f x) (deriv f x) ≠ 0)
    (nT : ∀ x, f x = e (ρ (f x))) :
    let c := fun x (_ : ℝ) => ρ (f x)
    let A := fun x => awC F ρ t (f x) (deriv f x)
    let B := fun x => aHn F e ρ t (f x) (deriv f x)
    ∀ x, mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t) (adK F c t x) =
      A x • deriv (deriv f) x + B x + (deriv A x / 2) • deriv f x := by
  let c := fun x (_ : ℝ) => ρ (f x)
  let A := fun x => awC F ρ t (f x) (deriv f x)
  let B := fun x => aHn F e ρ t (f x) (deriv f x)
  change ∀ x, mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t) (adK F c t x) =
    A x • deriv (deriv f) x + B x + (deriv A x / 2) • deriv f x
  have oD : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 2 (fun y => c y t) :=
    (hρ.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).comp_contMDiff
      hf.contMDiff (fun x => (anG x).1)
  have abx (x : ℝ) : jV (n := n) (fun y => c y t) x =
      mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (f x) (deriv f x) := by
    change (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (ρ ∘ f) x) 1 = _
    erw [mfderiv_comp x
      ((hρ.contMDiffAt (hU.mem_nhds (anG x).1)).mdifferentiableAt (by simp))
      ((hf.contMDiff x).mdifferentiableAt (by norm_num)),
      ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv]
    rfl
  have ajq (x : ℝ) : jV (n := n) (fun y => c y t) x ≠ 0 := by
    rw [abx]
    exact (anG x).2
  have heq : (fun y => e (c y t)) = f := funext fun y => (nT y).symm
  have hA (x : ℝ) : A x = (oc F c t x ^ 2)⁻¹ := by
    dsimp only [A, awC]
    rw [← abx x]
    exact congrArg (fun z : ℝ => z⁻¹) (oY.cr6 F c t x).symm
  have hB (x : ℝ) : B x = -(A x • auE (F.connection t) e (c x t)
      (jV (fun y => c y t) x) (jV (fun y => c y t) x)) := by
    dsimp only [B, aHn, A]
    rw [abx x]
  intro x
  have kq := fHL F he c (t := t) oD ajq x
  rw [heq, ← hA x] at kq
  have agN := ohY F hU hρ t hf anG x
  change deriv A x / 2 = -(deriv (oc F c t) x / oc F c t x ^ 3)
    at agN
  change mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t) (adK F c t x) =
    A x • deriv (deriv f) x + B x + (deriv A x / 2) • deriv f x
  rw [kq, hB, agN, smul_sub, neg_smul]
  abel
theorem ohV (F : bY n M (Icc a b))
    {e : M → W} (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {ρ : W → M}
    (hρ : ContMDiffOn 𝓘(ℝ, W) (𝓡 n) ∞ ρ U) (hρe : ∀ p, ρ (e p) = p)
    {T : ℝ} (haT : a < T) (hTb : T ≤ b) {q : ℝ → ℝ → W}
    (hq : ContDiffOn ℝ ∞ (Function.uncurry q) (Icc a T ×ˢ univ))
    (anG : ∀ t ∈ Icc a T, ∀ x, q t x ∈ U ∧
      mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (q t x) (deriv (q t) x) ≠ 0)
    (nT : ∀ t ∈ Icc a T, ∀ x, q t x = e (ρ (q t x))) :
    let c := fun x t => ρ (q t x)
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞
        (fun z : ℝ × ℝ => c z.1 z.2) (univ ×ˢ Icc a T) ∧
      (∀ t ∈ Icc a T, ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun x => c x t)) ∧
      (∀ t ∈ Icc a T, ∀ x, jV (n := n) (fun y => c y t) x ≠ 0) ∧
      ContinuousOn (fun z : ℝ × ℝ =>
        (⟨c z.1 z.2, jV (n := n) (fun y => c y z.2) z.1⟩ :
          TangentBundle (𝓡 n) M)) (univ ×ˢ Icc a T) ∧
      ContinuousOn (fun z : ℝ × ℝ =>
        (⟨c z.1 z.2, adK F c z.2 z.1⟩ :
          TangentBundle (𝓡 n) M)) (univ ×ˢ Icc a T) := by
  let S : Set (ℝ × ℝ) := Icc a T ×ˢ univ
  let c := fun x t => ρ (q t x)
  let A := fun t x => awC F ρ t (q t x) (deriv (q t) x)
  let B := fun t x => aHn F e ρ t (q t x) (deriv (q t) x)
  have hqx := eLc (uniqueDiffOn_Icc haT)
    (m := ∞) (by simp) hq
  have jpp := eLc (uniqueDiffOn_Icc haT)
    (q := fun t => deriv (q t)) (m := ∞) (n := ∞) (by simp) hqx
  have oD (t : ℝ) (ht : t ∈ Icc a T) : ContDiff ℝ ∞ (q t) :=
    contDiffOn_univ.mp (hq.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun _ _ => ⟨ht, mem_univ _⟩))
  have jqj (t : ℝ) (ht : t ∈ Icc a T) :
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun x => c x t) :=
    hρ.comp_contMDiff (oD t ht).contMDiff (fun x => (anG t ht x).1)
  have hc : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞
      (fun z : ℝ × ℝ => c z.2 z.1) S :=
    hρ.comp hq.contMDiffOn (fun z hz => (anG z.1 hz.1 z.2).1)
  have hswap : ContDiff ℝ ∞ (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
    contDiff_snd.prodMk contDiff_fst
  have kZO : MapsTo (Prod.swap : ℝ × ℝ → ℝ × ℝ) (univ ×ˢ Icc a T) S :=
    fun _ hz => ⟨hz.2, hz.1⟩
  have cPV : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞
      (fun z : ℝ × ℝ => c z.1 z.2) (univ ×ˢ Icc a T) :=
    hc.comp hswap.contMDiff.contMDiffOn kZO
  have abx (t : ℝ) (ht : t ∈ Icc a T) (x : ℝ) :
      jV (n := n) (fun y => c y t) x =
        mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (q t x) (deriv (q t) x) := by
    change (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (ρ ∘ q t) x) 1 = _
    erw [mfderiv_comp x
      ((hρ.contMDiffAt (hU.mem_nhds (anG t ht x).1)).mdifferentiableAt (by simp))
      (((oD t ht).contMDiff x).mdifferentiableAt (by simp)),
      ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv]
    rfl
  have ajq (t : ℝ) (ht : t ∈ Icc a T) (x : ℝ) :
      jV (n := n) (fun y => c y t) x ≠ 0 := by
    rw [abx t ht x]
    exact (anG t ht x).2
  have u7 : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ =>
      ((z.1, q z.1 z.2), deriv (q z.1) z.2)) S :=
    (contDiffOn_fst.prodMk hq).prodMk hqx
  have hmap : MapsTo (fun z : ℝ × ℝ =>
      ((z.1, q z.1 z.2), deriv (q z.1) z.2)) S
      {z : (ℝ × W) × W | z.1.1 ∈ Icc a b ∧ z.1.2 ∈ U ∧
        mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1.2 z.2 ≠ 0} := by
    intro z hz
    exact ⟨⟨hz.1.1, hz.1.2.trans hTb⟩, anG z.1 hz.1 z.2⟩
  obtain ⟨hA0, hB0, _⟩ := d5k F he hU hρ
  have hA : ContDiffOn ℝ ∞ (Function.uncurry A) S := by
    simpa only [Function.comp_def, Function.uncurry_def, A] using hA0.comp u7 hmap
  have hB : ContDiffOn ℝ ∞ (Function.uncurry B) S := by
    simpa only [Function.comp_def, Function.uncurry_def, B] using hB0.comp u7 hmap
  have hAx := eLc (uniqueDiffOn_Icc haT)
    (q := A) (m := ∞) (n := ∞) (by simp) hA
  have tJk : ContinuousOn (fun z : ℝ × ℝ =>
      mfderiv (𝓡 n) 𝓘(ℝ, W) e (c z.2 z.1) (adK F c z.1 z.2)) S := by
    apply (((hA.continuousOn.smul jpp.continuousOn).add hB.continuousOn).add
      ((hAx.div_const 2).continuousOn.smul hqx.continuousOn)).congr
    intro z hz
    exact kXZ F he hU heU hρ hρe z.1
      ((oD z.1 hz.1).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
      (anG z.1 hz.1) (nT z.1 hz.1) z.2
  have tJl : ContinuousOn (fun z : ℝ × ℝ =>
      mfderiv (𝓡 n) 𝓘(ℝ, W) e (c z.2 z.1)
        (jV (n := n) (fun y => c y z.1) z.2)) S := by
    apply hqx.continuousOn.congr
    intro z hz
    have heq : (fun y => e (c y z.1)) = q z.1 :=
      funext fun y => (nT z.1 hz.1 y).symm
    have hd : fderiv ℝ (fun y => e (c y z.1)) z.2 =
        (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c z.2 z.1)).comp
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun y => c y z.1) z.2) := by
      rw [← mfderiv_eq_fderiv]
      exact mfderiv_comp z.2 (he.mdifferentiable (by simp)).mdifferentiableAt
        (((jqj z.1 hz.1) z.2).mdifferentiableAt (by simp))
    rw [heq] at hd
    exact (congrArg (fun D : ℝ →L[ℝ] W => D 1) hd).symm
  refine ⟨cPV, jqj, ajq, ?_, ?_⟩
  · exact d5g he hU heU hρ hρe
      (fun z : ℝ × ℝ => c z.1 z.2)
      (fun z => jV (n := n) (fun y => c y z.2) z.1)
      cPV.continuousOn (tJl.comp hswap.continuous.continuousOn kZO)
  · exact d5g he hU heU hρ hρe
      (fun z : ℝ × ℝ => c z.1 z.2) (fun z => adK F c z.2 z.1)
      cPV.continuousOn (tJk.comp hswap.continuous.continuousOn kZO)
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
theorem kZL (F : bY n M (Icc a b))
    {e : M → W} (he : Qp (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) {ρ : W → M}
    (hρ : Qe 𝓘(ℝ, W) (𝓡 n) ∞ ρ U)
    {K : Set (W × W)} (hK : Qs K)
    (hsub : K ⊆ {z : W × W | z.1 ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1 z.2 ≠ 0})
    (k : ℕ) {tau : ℝ} (kB : 0 ≤ tau) (cPP : tau < b - a) :
    ∃ C : C(ℝ × (W × W), ℝ × W), Qj ℝ k C ∧ Jc C ∧
      ∃ O : Set (ℝ × (W × W)), IsOpen O ∧ Icc 0 tau ×ˢ K ⊆ O ∧
        O ⊆ Iio (b - a) ×ˢ
          {z : W × W | z.1 ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1 z.2 ≠ 0} ∧
        ∀ z ∈ O, 0 ≤ z.1 → C z =
          (1 - awC F ρ (a + z.1) z.2.1 z.2.2,
            aHn F e ρ (a + z.1) z.2.1 z.2.2) := by
  let Ω : Set (W × W) := {z | z.1 ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1 z.2 ≠ 0}
  let f : ℝ × (W × W) → ℝ × W := fun z =>
    (1 - awC F ρ (a + z.1) z.2.1 z.2.2,
      aHn F e ρ (a + z.1) z.2.1 z.2.2)
  have hΩ : IsOpen Ω := fcN F hU hρ
  obtain ⟨d5m, dzf, _⟩ := d5k F he hU hρ
  have u7 : Qj ℝ ∞
      (fun z : ℝ × (W × W) => ((a + z.1, z.2.1), z.2.2)) := by fun_prop
  have hmaps : MapsTo (fun z : ℝ × (W × W) => ((a + z.1, z.2.1), z.2.2))
      (Ico 0 (b - a) ×ˢ Ω)
      {z : (ℝ × W) × W | z.1.1 ∈ Icc a b ∧ z.1.2 ∈ U ∧
        mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1.2 z.2 ≠ 0} := by
    intro z hz
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩
  have hA := d5m.comp (s := Ico 0 (b - a) ×ˢ Ω) u7.contDiffOn hmaps
  have hB := dzf.comp (s := Ico 0 (b - a) ×ˢ Ω) u7.contDiffOn hmaps
  have hf : Qt ℝ ∞ f (Ico 0 (b - a) ×ˢ Ω) :=
    (contDiffOn_const.sub hA).prodMk hB
  obtain ⟨C, hC, hCc, O, hO, hKO, hOU, heq⟩ :=
    oft k hΩ hK hsub (kB.trans_lt cPP)
      kB cPP f (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl k))
  exact ⟨C, hC, hCc, O, hO, hKO, hOU,
    fun z hz ht => heq ⟨hz, ht, mem_univ _⟩⟩
end PoincareMT.u9
end
section
open Set
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
theorem ohZ (F : bY n M (Icc a b))
    {e : M → W} (he : Qp (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {ρ : W → M}
    (hρ : Qe 𝓘(ℝ, W) (𝓡 n) ∞ ρ U) (hρe : ∀ p, ρ (e p) = p)
    {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (hTb : a + T ≤ b)
    (q : ℝ → ℝ → W)
    (hqc : Qh (Function.uncurry q) (Icc (0 : ℝ) T ×ˢ univ))
    (c81 : Qh (fun z : ℝ × ℝ => deriv (q z.1) z.2)
      (Icc (0 : ℝ) T ×ˢ univ))
    (hper : ∀ t ∈ Icc (0 : ℝ) T, Function.Periodic (q t) L)
    (oD : ∀ t ∈ Icc (0 : ℝ) T, Qj ℝ 2 (q t))
    (anG : ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      q t x ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (q t x) (deriv (q t) x) ≠ 0)
    (htime : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x, Qq (fun s => q s x)
      (awC F ρ (a + t) (q t x) (deriv (q t) x) •
          iteratedDeriv 2 (q t) x +
        aHn F e ρ (a + t) (q t x) (deriv (q t) x)) t)
    (oC : ∀ x, q 0 x = e (ρ (q 0 x))) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x, q t x = e (ρ (q t x)) := by
  let r : W → W := e ∘ ρ
  let j : ℝ × ℝ → W × W := fun z => (q z.1 z.2, deriv (q z.1) z.2)
  let K0 := j '' (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) L)
  let P : W × W → W × W := fun z => (r z.1, fderiv ℝ r z.1 z.2)
  let K := K0 ∪ P '' K0
  let Ω : Set (W × W) := {z | z.1 ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1 z.2 ≠ 0}
  obtain ⟨hr, hDr, hleft⟩ := boq he hU heU hρ hρe
  have hjc : Qh j (Icc (0 : ℝ) T ×ˢ univ) := hqc.prodMk c81
  have hK0 : Qs K0 :=
    (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (hjc.mono (prod_mono_right (subset_univ _)))
  have hX5 : K0 ⊆ Ω := by
    rintro z ⟨p, hp, rfl⟩
    exact anG p.1 hp.1 p.2
  have b5h (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (x : ℝ) : j (t, x) ∈ K0 := by
    have kZJ : Function.Periodic (deriv (q t)) L := by
      intro y
      have heq : (fun z => q t (z + L)) = q t := funext (hper t ht)
      rw [← deriv_comp_add_const, heq]
    have kZK : Function.Periodic (fun y => j (t, y)) L := by
      intro y
      exact Prod.ext (hper t ht y) (kZJ y)
    obtain ⟨y, hy, hxy⟩ := kZK.exists_mem_Ico₀ hL x
    exact ⟨(t, y), ⟨ht, hy.1, hy.2.le⟩, hxy.symm⟩
  have tJd : Qh (fderiv ℝ r) U :=
    (hr.fderiv_of_isOpen hU (m := ∞) (by simp)).continuousOn
  have hPc : Qh P (U ×ˢ univ) :=
    (hr.continuousOn.comp continuous_fst.continuousOn (fun _ hz => hz.1)).prodMk
      ((tJd.comp continuous_fst.continuousOn (fun _ hz => hz.1)).clm_apply
        continuous_snd.continuousOn)
  have hK1 : Qs (P '' K0) :=
    hK0.image_of_continuousOn (hPc.mono (fun z hz => ⟨(hX5 hz).1, mem_univ _⟩))
  have tJe : P '' K0 ⊆ Ω := by
    rintro z ⟨w, hw, rfl⟩
    have hwΩ := hX5 hw
    refine ⟨heU (mem_range_self (ρ w.1)), ?_⟩
    change mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (e (ρ w.1))
      (fderiv ℝ (e ∘ ρ) w.1 w.2) ≠ 0
    rw [hDr w.1 hwΩ.1 w.2, hleft]
    exact hwΩ.2
  have hK : Qs K := hK0.union hK1
  have hKsub : K ⊆ Ω := union_subset hX5 tJe
  obtain ⟨mu, Lambda, hmu, _hLambda, _LA, _LB, LD, hbounds, _hLA, _hLB, hLD⟩ :=
    oe4 F he hU hρ hK hKsub
  have aar (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : a + t ∈ Icc a b :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have tJf : Qh (fun z : ℝ × ℝ => q z.2 z.1)
      (univ ×ˢ Icc (0 : ℝ) T) :=
    hqc.comp continuous_swap.continuousOn (fun _ hz => ⟨hz.2, hz.1⟩)
  have hpres : ∀ x t, t ∈ Icc (0 : ℝ) T → q t x = r (q t x) := by
    apply tJg
      (S := K) (p := L) (alpha := mu) (K := LD)
      (A := fun t => awC F ρ (a + t))
      (B := fun t => aHn F e ρ (a + t))
      (q := fun x t => q t x) (qx := fun x t => deriv (q t) x)
      (qxx := fun x t => iteratedDeriv 2 (q t) x)
      (qt := fun x t => awC F ρ (a + t) (q t x) (deriv (q t) x) •
        iteratedDeriv 2 (q t) x +
          aHn F e ρ (a + t) (q t x) (deriv (q t) x))
      hL hT hmu hU (hr.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
      (fun z _ => heU (mem_range_self (ρ z))) tJf
      (fun x t ht => (anG t ht x).1) hper
    · intro x t ht
      exact ((oD t (Ioo_subset_Icc_self ht)).differentiable (by norm_num) x).hasDerivAt
    · intro x t ht
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
      simpa only [iteratedDeriv_one] using
        ((oD t (Ioo_subset_Icc_self ht)).differentiable_iteratedDeriv
          1 (by norm_num) x).hasDerivAt
    · intro x t ht
      exact htime t ht x
    · intro x t ht
      exact (hbounds (a + t) (aar t (Ioo_subset_Icc_self ht)) (j (t, x))
        (Or.inl (b5h t (Ioo_subset_Icc_self ht) x))).1
    · intro x t ht
      rfl
    · intro x t ht
      exact Or.inl (b5h t (Ioo_subset_Icc_self ht) x)
    · intro x t ht
      exact Or.inr (mem_image_of_mem P (b5h t (Ioo_subset_Icc_self ht) x))
    · intro t ht
      exact hLD (a + t) (aar t (Ioo_subset_Icc_self ht))
    · intro x t ht
      exact tJh F he hU heU hρ hρe (a + t)
        (anG t (Ioo_subset_Icc_self ht) x).1 (deriv (q t) x)
    · exact oC
  exact fun t ht x => hpres x t ht
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Bundle Manifold
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.u9
open oY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  [T2Space M] {ι : Type v} [Fintype ι] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
theorem ogd
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) {e : M → W}
    (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {K0 K1 K2 : ℝ} (h0 : 0 ≤ K0) (h1 : 0 ≤ K1) (h2 : 0 ≤ K2)
    (af6 : awg F K0 K1 K2)
    {t : ℝ} (ht : t ∈ Ioo a b) (x : ℝ)
    {E1 E2 : ℝ} (hE1 : 0 ≤ E1) (_hE2 : 0 ≤ E2)
    (hde : ∀ V : TangentSpace (𝓡 n) (c x t),
      Norm.norm (E := W) (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t) V) ≤
        E1 * (F.metric t).cV (c x t) V)
    (hE : ∀ V Y : TangentSpace (𝓡 n) (c x t),
      ‖auE (F.connection t) e (c x t) V Y‖ ≤
        E2 * (F.metric t).cV (c x t) V * (F.metric t).cV (c x t) Y) :
    let H := adK F c t x
    let DtH := adf (F.connection t) (fun r => c x r)
      (fun r => adK F c r x) t
    let B : W := HAdd.hAdd (α := W) (β := W) (γ := W)
      (auE (F.connection t) e (c x t) H H)
      (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t) DtH)
    HasDerivAt (fun r => (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x r)
      (adK F c r x) : W)) B t ∧
      ‖B‖ ≤ E2 * ah2 F c t x ^ 2 +
        E1 * ((F.metric t).cV (c x t) (abb F c 2 t x) +
          2 * ah2 F c t x ^ 3 + (K0 + 4 * K2) * ah2 F c t x +
          4 * K1 + 2 * ah2 F c t x *
            (F.metric t).cV (c x t) (abb F c 1 t x)) := by
  dsimp only
  let p := c x t
  let g := F.metric t
  let D := F.connection t
  let H := adK F c t x
  let H2 := abb F c 2 t x
  let DtH := adf D (fun r => c x r)
    (fun r => adK F c r x) t
  let de : TangentSpace (𝓡 n) p →L[ℝ] W := mfderiv (𝓡 n) 𝓘(ℝ, W) e p
  let k := ah2 F c t x
  let u1 := g.cV p (abb F c 1 t x)
  let u2 := g.cV p H2
  let Q := 2 * k ^ 3 + (K0 + 4 * K2) * k + 4 * K1 + 2 * k * u1
  have hopen : IsOpen (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) := isOpen_univ.prod isOpen_Ioo
  have hmem : (x, t) ∈ (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) := ⟨mem_univ _, ht⟩
  have htime : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun r : ℝ => (x, r)) t :=
    (contDiffAt_const.prodMk contDiffAt_id).contMDiffAt
  have aak : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun r => c x r) t :=
    (hc.aoa.contMDiffAt (hopen.mem_nhds hmem)).comp t htime
  have cZl := (((bsO F c hc 0).contMDiffAt
    (hopen.mem_nhds hmem)).comp t htime).mdifferentiableAt (by simp)
  have hd := hV7 D he aak
    (fun r => adK F c r x) cZl
  rw [hc.equation t ht x] at hd
  refine ⟨hd, ?_⟩
  have hQ : g.cV p (DtH - H2) ≤ Q :=
    of5 F c hc h0 h1 h2 af6 ht x
  have hnorm : g.cV p DtH ≤ u2 + Q := by
    let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    have hn (Z : TangentSpace (𝓡 n) p) : ‖Z‖ = g.cV p Z := by
      rw [norm_eq_sqrt_real_inner]
      rfl
    have htri := norm_add_le (DtH - H2) H2
    rw [sub_add_cancel, hn, hn, hn] at htri
    change g.cV p DtH ≤ u2 + Q
    change g.cV p (DtH - H2) ≤ Q at hQ
    change g.cV p DtH ≤ g.cV p (DtH - H2) + u2 at htri
    linarith only [htri, hQ]
  change ‖auE D e p H H + de DtH‖ ≤
      E2 * k ^ 2 + E1 * (u2 + 2 * k ^ 3 + (K0 + 4 * K2) * k + 4 * K1 + 2 * k * u1)
  calc
    _ ≤ ‖auE D e p H H‖ + ‖de DtH‖ := norm_add_le _ _
    _ ≤ E2 * k * k + E1 * (u2 + Q) :=
      add_le_add (hE H H) ((hde DtH).trans (mul_le_mul_of_nonneg_left hnorm hE1))
    _ = _ := by dsimp only [Q]; ring
theorem oeK
    (F : bY n M (Icc a b)) (hcompact : Qs (univ : Set M)) (hab : a < b)
    {e : M → W} (he : Qp (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {K0 K1 K2 : ℝ} (h0 : 0 ≤ K0) (h1 : 0 ≤ K1) (h2 : 0 ≤ K2)
    (af6 : awg F K0 K1 K2)
    {kappa J1 J2 : ℝ} (aaS : 0 ≤ kappa) (hJ1 : 0 ≤ J1) (hJ2 : 0 ≤ J2) :
    ∃ C ≥ 0, ∀ (c : ℝ → ℝ → M), aeE F c →
      ∀ (sigma tau : ℝ), a ≤ sigma → sigma ≤ tau → tau ≤ b →
      (∀ r ∈ Ioo sigma tau, ∀ x : ℝ, ah2 F c r x ≤ kappa) →
      (∀ r ∈ Ioo sigma tau, ∀ x : ℝ,
        (F.metric r).cV (c x r) (abb F c 1 r x) ≤ J1) →
      (∀ r ∈ Ioo sigma tau, ∀ x : ℝ,
        (F.metric r).cV (c x r) (abb F c 2 r x) ≤ J2) →
      ∀ s ∈ Icc sigma tau, ∀ t ∈ Icc sigma tau, ∀ x : ℝ,
        ‖HSub.hSub (α := W) (β := W) (γ := W)
          (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x s) (adK F c s x))
          (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t) (adK F c t x))‖ ≤ C * |s - t| := by
  obtain ⟨E1, E2, _E3, ⟨hE1, hE2, _hE3⟩, hE⟩ :=
    epv F hcompact he
  let C := E2 * kappa ^ 2 +
    E1 * (J2 + 2 * kappa ^ 3 + (K0 + 4 * K2) * kappa + 4 * K1 + 2 * kappa * J1)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro c hc sigma tau has hst htb hk hu hw s hs t ht x
  let H : ℝ → W := fun r =>
    mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x r) (adK F c r x)
  by_cases hlt : sigma < tau
  · have hder (r : ℝ) (hr : r ∈ Ioo sigma tau) :
        Qm ℝ H r ∧ ‖deriv H r‖ ≤ C := by
      have hr' : r ∈ Ioo a b := ⟨has.trans_lt hr.1, hr.2.trans_le htb⟩
      have c87 := Ioo_subset_Icc_self hr'
      obtain ⟨hd, hb⟩ := ogd F c hc he
        h0 h1 h2 af6 hr' x hE1 hE2
        (fun V => (hE r c87 (c x r) V 0 0).1)
        (fun V Y => (hE r c87 (c x r) V Y 0).2.1)
      refine ⟨hd.differentiableAt, ?_⟩
      change ‖deriv (fun z => (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x z)
        (adK F c z x) : W)) r‖ ≤ C
      rw [hd.deriv]
      apply hb.trans
      have hkr := hk r hr x
      have hur := hu r hr x
      have hwr := hw r hr x
      have hk0 := bIe F c r x
      have hu0 : 0 ≤ (F.metric r).cV (c x r) (abb F c 1 r x) :=
        Real.sqrt_nonneg _
      dsimp only [C]
      gcongr
    have hclosed : Qh H (Icc sigma tau) :=
      ((hWk F c hab hc he).2.1).comp
        (continuous_const.prodMk continuous_id).continuousOn
        (fun r hr => ⟨mem_univ _, ⟨has.trans hr.1, hr.2.trans htb⟩⟩)
    have hopen : Qv ⟨C, hC⟩ H (Ioo sigma tau) :=
      (convex_Ioo sigma tau).lipschitzOnWith_of_nnnorm_deriv_le
        (fun r hr => (hder r hr).1) (fun r hr => (hder r hr).2)
    have hclosure : Qv ⟨C, hC⟩ H (Icc sigma tau) := by
      have hcont : Qh H (closure (Ioo sigma tau)) := by
        simpa only [closure_Ioo hlt.ne] using hclosed
      simpa only [closure_Ioo hlt.ne] using LipschitzOnWith.closure hcont hopen
    simpa only [dist_eq_norm, Real.norm_eq_abs] using! hclosure.dist_le_mul s hs t ht
  · have heq : sigma = tau := le_antisymm hst (le_of_not_gt hlt)
    have aap : s = t := by
      rw [heq] at hs ht
      exact (le_antisymm hs.2 hs.1).trans (le_antisymm ht.2 ht.1).symm
    subst t
    simp
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Bundle Manifold
open scoped Manifold ContDiff Bundle BigOperators
universe u v
namespace PoincareMT.u9
open oY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  [T2Space M] {ι : Type v} [Fintype ι] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
theorem gqX
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) {e : M → W}
    (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {t : ℝ} (ht : t ∈ Ioo a b) (x : ℝ) :
    let de : TangentSpace (𝓡 n) (c x t) →L[ℝ] W :=
      mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t)
    HasDerivAt (fun y => (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c y t)
      (adK F c t y) : W))
      (oc F c t x • (de (abb F c 1 t x) +
        auE (F.connection t) e (c x t)
          (afv F c t x) (adK F c t x))) x := by
  classical
  dsimp only
  let p := c x t
  let D := F.connection t
  let v := oc F c t x
  let S := afv F c t x
  let H := adK F c t x
  let B := abb F c 1 t x
  let de : TangentSpace (𝓡 n) p →L[ℝ] W := mfderiv (𝓡 n) 𝓘(ℝ, W) e p
  have hv : v ≠ 0 := (aDl F c hc (Ioo_subset_Icc_self ht) x).ne'
  have hX : jV (fun y => c y t) x = v • S := by
    dsimp only [S, afv]
    rw [smul_smul, mul_inv_cancel₀ hv, one_smul]
  have hDX : adf D (fun y => c y t)
      (fun y => adK F c t y) x = v • B := by
    dsimp only [B, abb, arh]
    rw [smul_smul, mul_inv_cancel₀ hv, one_smul]
  have hE : auE D e p (v • S) H = v • auE D e p S H := by
    ext i
    have hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun q => e q i) :=
      (EuclideanSpace.proj i).contDiff.contMDiff.comp he
    obtain ⟨L, hL⟩ := (M04.cG3 D hf).1 p
    have hu (Y : TangentSpace (𝓡 n) p) : Function.update ![S, H] 0 Y = ![Y, H] := by
      ext j
      fin_cases j <;> simp [Function.update]
    change D.k8 (fun q => e q i) p (v • S) H =
      v * D.k8 (fun q => e q i) p S H
    simpa [hu, ← hL, smul_eq_mul] using L.map_update_smul ![S, H] 0 v S
  have hopen : IsOpen (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) := isOpen_univ.prod isOpen_Ioo
  have hmem : (x, t) ∈ (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) := ⟨mem_univ _, ht⟩
  have aak : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun y => c y t) x :=
    (hc.aoa.contMDiffAt (hopen.mem_nhds hmem)).comp x
      (contDiffAt_id.prodMk contDiffAt_const).contMDiffAt
  have hY := grv F c hc ht 0 x
  have hd := hV7 D he aak
    (fun y => adK F c t y) hY
  change HasDerivAt (fun y => (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c y t)
    (adK F c t y) : W))
    (auE D e p (jV (fun y => c y t) x) H +
      de (adf D (fun y => c y t)
        (fun y => adK F c t y) x)) x at hd
  rw [hX, hDX, hE, map_smul] at hd
  convert! hd using 1
  dsimp only [v, D, p, S, H, B, de]
  simp only [smul_add]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring
theorem tFl
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) {e : M → W}
    (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {t : ℝ} (ht : t ∈ Ioo a b) (x : ℝ) :
    let D := F.connection t
    let p := c x t
    let v := oc F c t x
    let S := afv F c t x
    let H := adK F c t x
    let B := abb F c 1 t x
    let de : TangentSpace (𝓡 n) p →L[ℝ] W := mfderiv (𝓡 n) 𝓘(ℝ, W) e p
    let T : ι → r6 n M 2 :=
      fun i q w => D.k8 (fun z => e z i) q (w 0) (w 1)
    let bb0 : ℝ → ℝ → W := fun r y =>
      mfderiv (𝓡 n) 𝓘(ℝ, W) e (c y r) (adK F c r y)
    let Q := adf D (fun r => c x r)
      (fun r => adK F c r x) t - abb F c 2 t x
    HasDerivAt (fun r => bb0 r x)
      ((v ^ 2)⁻¹ • iteratedDeriv 2 (bb0 t) x + de Q -
        (deriv (oc F c t) x / v ^ 3) • deriv (bb0 t) x -
        (2 : ℝ) • auE D e p S B -
        WithLp.toLp 2 (fun i => D.j7 (T i) p ![S, S, H])) t := by
  classical
  dsimp only
  let D := F.connection t
  let p := c x t
  let v := oc F c t x
  let vx := deriv (oc F c t) x
  let S := afv F c t
  let H := adK F c t
  let B := abb F c 1 t
  let H2 := abb F c 2 t x
  let de (y : ℝ) : TangentSpace (𝓡 n) (c y t) →L[ℝ] W :=
    mfderiv (𝓡 n) 𝓘(ℝ, W) e (c y t)
  let E (y : ℝ) := auE D e (c y t)
  let T : ι → r6 n M 2 :=
    fun i q w => D.k8 (fun z => e z i) q (w 0) (w 1)
  let J := WithLp.toLp 2 (fun i => D.j7 (T i) p ![S x, S x, H x])
  let bb0 : ℝ → ℝ → W := fun r y =>
    mfderiv (𝓡 n) 𝓘(ℝ, W) e (c y r) (adK F c r y)
  let DtH := adf D (fun r => c x r)
    (fun r => adK F c r x) t
  let C : ℝ → W := fun y => de y (B y) + E y (S y) (H y)
  have hv : v ≠ 0 := (aDl F c hc (Ioo_subset_Icc_self ht) x).ne'
  have hX : jV (fun y => c y t) x = v • S x := by
    dsimp only [S, afv]
    rw [smul_smul, mul_inv_cancel₀ hv, one_smul]
  have hDS : adf D (fun y => c y t) S x = v • H x := by
    dsimp only [H, adK, arh]
    rw [smul_smul, mul_inv_cancel₀ hv, one_smul]
  have hDH : adf D (fun y => c y t) H x = v • B x := by
    dsimp only [B, abb, arh]
    rw [smul_smul, mul_inv_cancel₀ hv, one_smul]
  have hDB : adf D (fun y => c y t) B x = v • H2 := by
    dsimp only [H2, abb, arh]
    rw [smul_smul, mul_inv_cancel₀ hv, one_smul]
    rfl
  have hT (i : ι) : vX (T i) :=
    M04.cG3 D ((EuclideanSpace.proj i).contDiff.contMDiff.comp he)
  have jpI (Y Z : TangentSpace (𝓡 n) p) : E x (v • Y) Z = v • E x Y Z := by
    ext i
    obtain ⟨L, hL⟩ := (hT i).1 p
    have hu (A : TangentSpace (𝓡 n) p) : Function.update ![Y, Z] 0 A = ![A, Z] := by
      ext j
      fin_cases j <;> simp [Function.update]
    change T i p ![v • Y, Z] = v * T i p ![Y, Z]
    simpa only [hu, ← hL, smul_eq_mul] using L.map_update_smul ![Y, Z] 0 v Y
  have kX7 (Y Z : TangentSpace (𝓡 n) p) : E x Y (v • Z) = v • E x Y Z := by
    ext i
    obtain ⟨L, hL⟩ := (hT i).1 p
    have hu (A : TangentSpace (𝓡 n) p) : Function.update ![Y, Z] 1 A = ![Y, A] := by
      ext j
      fin_cases j <;> simp [Function.update]
    change T i p ![Y, v • Z] = v * T i p ![Y, Z]
    simpa only [hu, ← hL, smul_eq_mul] using L.map_update_smul ![Y, Z] 1 v Z
  have hJ : WithLp.toLp 2 (fun i => D.j7 (T i) p
      ![v • S x, S x, H x]) = v • J := by
    ext i
    obtain ⟨L, hL⟩ := (M04.aBA D (hT i)).1 p
    have hu (A : TangentSpace (𝓡 n) p) : Function.update ![S x, S x, H x] 0 A =
        ![A, S x, H x] := by
      ext j
      fin_cases j <;> simp [Function.update]
    change D.j7 (T i) p ![v • S x, S x, H x] =
      v * D.j7 (T i) p ![S x, S x, H x]
    simpa only [hu, ← hL, smul_eq_mul] using L.map_update_smul ![S x, S x, H x] 0 v (S x)
  have hopen : IsOpen (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) := isOpen_univ.prod isOpen_Ioo
  have hmem : (x, t) ∈ (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) := ⟨mem_univ _, ht⟩
  have aak : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun y => c y t) x :=
    (hc.aoa.contMDiffAt (hopen.mem_nhds hmem)).comp x
      (contDiffAt_id.prodMk contDiffAt_const).contMDiffAt
  have htime : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun r : ℝ => (x, r)) t :=
    (contDiffAt_const.prodMk contDiffAt_id).contMDiffAt
  have hXh : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun r => c x r) t :=
    (hc.aoa.contMDiffAt (hopen.mem_nhds hmem)).comp t htime
  have cZl := (((bsO F c hc 0).contMDiffAt
    (hopen.mem_nhds hmem)).comp t htime).mdifferentiableAt (by simp)
  have hdt := hV7 D he hXh
    (fun r => adK F c r x) cZl
  rw [hc.equation t ht x] at hdt
  have hB := hV7 D he aak B
    (grv F c hc ht 1 x)
  change HasDerivAt (fun y => de y (B y))
    (E x (jV (fun y => c y t) x) (B x) +
      de x (adf D (fun y => c y t) B x)) x at hB
  rw [hX, hDB, jpI, map_smul] at hB
  have hE := ofs D he aak S H
    (jpJ F c hc ht x)
    (grv F c hc ht 0 x)
  change HasDerivAt (fun y => E y (S y) (H y))
    (WithLp.toLp 2 (fun i => D.j7 (T i) p
        ![jV (fun y => c y t) x, S x, H x]) +
      E x (adf D (fun y => c y t) S x) (H x) +
      E x (S x) (adf D (fun y => c y t) H x)) x at hE
  rw [hX, hDS, hDH, hJ, jpI, kX7] at hE
  have hC : HasDerivAt C
      (v • (de x H2 + (2 : ℝ) • E x (S x) (B x) + E x (H x) (H x) + J)) x := by
    apply (hB.add hE).congr_deriv
    simp only [smul_add, smul_smul]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have oM : ContDiff ℝ ∞ (oc F c t) :=
    (bqj F c hc).comp_contDiff
      (contDiff_id.prodMk contDiff_const) (fun _ => ⟨mem_univ _, ht⟩)
  have fO : deriv (bb0 t) = fun y => oc F c t y • C y := by
    funext y
    exact (gqX F c hc he ht y).deriv
  have kJ : iteratedDeriv 2 (bb0 t) x =
      v ^ 2 • (de x H2 + (2 : ℝ) • E x (S x) (B x) + E x (H x) (H x) + J) +
        vx • C x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, fO]
    have hd := ((oM.differentiable (by simp) x).hasDerivAt).fun_smul hC
    simpa only [Pi.smul_apply, v, vx, smul_smul, pow_two] using hd.deriv
  change HasDerivAt (fun r => bb0 r x)
    ((v ^ 2)⁻¹ • iteratedDeriv 2 (bb0 t) x + de x (DtH - H2) -
      (vx / v ^ 3) • deriv (bb0 t) x - (2 : ℝ) • E x (S x) (B x) - J) t
  apply hdt.congr_deriv
  change E x (H x) (H x) + de x DtH = _
  rw [kJ, fO, map_sub]
  simp only [smul_add, smul_smul]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hv]
  ring
theorem kXV
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) {e : M → W}
    (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {K0 K1 K2 : ℝ} (h0 : 0 ≤ K0) (h1 : 0 ≤ K1) (h2 : 0 ≤ K2)
    (af6 : awg F K0 K1 K2)
    {t : ℝ} (ht : t ∈ Ioo a b) (x : ℝ)
    {E1 E2 E3 : ℝ} (hE1 : 0 ≤ E1) (_hE2 : 0 ≤ E2) (_hE3 : 0 ≤ E3)
    (hde : ∀ V : TangentSpace (𝓡 n) (c x t),
      Norm.norm (E := W) (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t) V) ≤
        E1 * (F.metric t).cV (c x t) V)
    (hE : ∀ V Z : TangentSpace (𝓡 n) (c x t),
      ‖auE (F.connection t) e (c x t) V Z‖ ≤
        E2 * (F.metric t).cV (c x t) V * (F.metric t).cV (c x t) Z)
    (hJ : ∀ V Y Z : TangentSpace (𝓡 n) (c x t),
      ‖WithLp.toLp 2 (fun i : ι => (F.connection t).j7
          (fun q w => (F.connection t).k8 (fun z => e z i) q (w 0) (w 1))
          (c x t) ![V, Y, Z])‖ ≤
        E3 * (F.metric t).cV (c x t) V * (F.metric t).cV (c x t) Y *
          (F.metric t).cV (c x t) Z) :
    let bb0 : ℝ → ℝ → W := fun r y =>
      mfderiv (𝓡 n) 𝓘(ℝ, W) e (c y r) (adK F c r y)
    let v := oc F c t x
    let k := ah2 F c t x
    let u := (F.metric t).cV (c x t) (abb F c 1 t x)
    ‖deriv (bb0 t) x‖ ≤ v * (E1 * u + E2 * k) ∧
      ‖deriv (fun r => bb0 r x) t - (v ^ 2)⁻¹ • iteratedDeriv 2 (bb0 t) x‖ ≤
        E1 * (2 * k ^ 3 + (K0 + 4 * K2) * k + 4 * K1 + 2 * k * u) +
          (|deriv (oc F c t) x| / v ^ 2) * (E1 * u + E2 * k) +
          2 * E2 * u + E3 * k := by
  dsimp only
  let p := c x t
  let g := F.metric t
  let D := F.connection t
  let v := oc F c t x
  let vx := deriv (oc F c t) x
  let k := ah2 F c t x
  let u := g.cV p (abb F c 1 t x)
  let S := afv F c t x
  let H := adK F c t x
  let B := abb F c 1 t x
  let de : TangentSpace (𝓡 n) p →L[ℝ] W := mfderiv (𝓡 n) 𝓘(ℝ, W) e p
  let E := auE D e p
  let J := WithLp.toLp 2 (fun i : ι => D.j7
    (fun q w => D.k8 (fun z => e z i) q (w 0) (w 1)) p ![S, S, H])
  let Q := adf D (fun r => c x r)
    (fun r => adK F c r x) t - abb F c 2 t x
  let bb0 : ℝ → ℝ → W := fun r y =>
    mfderiv (𝓡 n) 𝓘(ℝ, W) e (c y r) (adK F c r y)
  let C := 2 * k ^ 3 + (K0 + 4 * K2) * k + 4 * K1 + 2 * k * u
  have hv : 0 < v := aDl F c hc (Ioo_subset_Icc_self ht) x
  have hS : g.cV p S = 1 := bxQ F c hc (Ioo_subset_Icc_self ht) x
  have hH : g.cV p H = k := rfl
  have fO : ‖deriv (bb0 t) x‖ ≤ v * (E1 * u + E2 * k) := by
    have hd := (gqX F c hc he ht x).deriv
    change deriv (bb0 t) x = v • (de B + E S H) at hd
    rw [hd, norm_smul, Real.norm_eq_abs, abs_of_pos hv]
    apply mul_le_mul_of_nonneg_left _ hv.le
    calc
      ‖de B + E S H‖ ≤ ‖de B‖ + ‖E S H‖ := norm_add_le _ _
      _ ≤ E1 * u + E2 * k := by
        have hEB := hE S H
        change ‖E S H‖ ≤ E2 * g.cV p S * g.cV p H at hEB
        rw [hS, hH, mul_one] at hEB
        exact add_le_add (hde B) hEB
  refine ⟨fO, ?_⟩
  have hQ : ‖de Q‖ ≤ E1 * C :=
    (hde Q).trans (mul_le_mul_of_nonneg_left
      (of5 F c hc h0 h1 h2 af6 ht x) hE1)
  have hEB : ‖E S B‖ ≤ E2 * u := by
    have hb := hE S B
    change ‖E S B‖ ≤ E2 * g.cV p S * u at hb
    simpa only [hS, mul_one] using hb
  have hJb : ‖J‖ ≤ E3 * k := by
    have hb := hJ S S H
    change ‖J‖ ≤ E3 * g.cV p S * g.cV p S * g.cV p H at hb
    simpa only [hS, hH, mul_one] using hb
  have bFa : ‖(vx / v ^ 3) • deriv (bb0 t) x‖ ≤
      (|vx| / v ^ 2) * (E1 * u + E2 * k) := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hv]
    calc
      (|vx| / v ^ 3) * ‖deriv (bb0 t) x‖ ≤
          (|vx| / v ^ 3) * (v * (E1 * u + E2 * k)) :=
        mul_le_mul_of_nonneg_left fO (by positivity)
      _ = _ := by field_simp
  have htwo : ‖(2 : ℝ) • E S B‖ ≤ 2 * E2 * u := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hEB (by norm_num : (0 : ℝ) ≤ 2)
  have heq : deriv (fun r => bb0 r x) t - (v ^ 2)⁻¹ • iteratedDeriv 2 (bb0 t) x =
      de Q - (vx / v ^ 3) • deriv (bb0 t) x - (2 : ℝ) • E S B - J := by
    have hd := (tFl F c hc he ht x).deriv
    change deriv (fun r => bb0 r x) t =
      (v ^ 2)⁻¹ • iteratedDeriv 2 (bb0 t) x + de Q -
        (vx / v ^ 3) • deriv (bb0 t) x - (2 : ℝ) • E S B - J at hd
    rw [hd]
    abel
  change ‖deriv (fun r => bb0 r x) t - (v ^ 2)⁻¹ • iteratedDeriv 2 (bb0 t) x‖ ≤
    E1 * C + (|vx| / v ^ 2) * (E1 * u + E2 * k) + 2 * E2 * u + E3 * k
  rw [heq]
  calc
    ‖de Q - (vx / v ^ 3) • deriv (bb0 t) x - (2 : ℝ) • E S B - J‖ ≤
        ‖de Q - (vx / v ^ 3) • deriv (bb0 t) x - (2 : ℝ) • E S B‖ + ‖J‖ :=
      norm_sub_le _ _
    _ ≤ (‖de Q - (vx / v ^ 3) • deriv (bb0 t) x‖ + ‖(2 : ℝ) • E S B‖) + ‖J‖ :=
      add_le_add (norm_sub_le _ _) (le_refl _)
    _ ≤ ‖de Q‖ + ‖(vx / v ^ 3) • deriv (bb0 t) x‖ + ‖(2 : ℝ) • E S B‖ + ‖J‖ :=
      add_le_add (add_le_add (norm_sub_le _ _) (le_refl _)) (le_refl _)
    _ ≤ _ := add_le_add (add_le_add (add_le_add hQ bFa) htwo) hJb
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.u9
open oY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ}
theorem ofG [T2Space M]
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) (v0 : ℝ) {t : ℝ} (ht : t ∈ Icc a b) (x : ℝ) :
    Qq (fun y => (oc F c t y ^ 2)⁻¹ - (v0 ^ 2)⁻¹)
      (-2 * deriv (oc F c t) x / oc F c t x ^ 3) x := by
  have hv := (aDl F c hc ht x).ne'
  have hd := ((c8U F c hc ht).differentiable (by norm_num) x).hasDerivAt
  convert! ((hd.pow 2).inv (pow_ne_zero 2 hv)).sub_const ((v0 ^ 2)⁻¹) using 1
  simp only [Pi.pow_apply]
  field_simp
  ring
theorem tEy [T2Space M]
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) {K R J v0 : ℝ}
    (hK : 0 ≤ K) (hR : 0 ≤ R) (hJ : 0 ≤ J) (hv0 : 0 < v0)
    (af6 : awg F K K K)
    (awR : ∀ y, oc F c a y = v0)
    (bdD : ∀ r ∈ Ioo a b, ∀ y, abB F c r y ≤ R)
    (cr2 : ∀ r ∈ Ioo a b, ∀ y,
      (F.metric r).cV (c y r) (abb F c 1 r y) ≤
        J / Real.sqrt (r - a))
    {t : ℝ} (ht : t ∈ Icc a b) (x : ℝ) :
    let v := oc F c t
    let η := fun y => (v y ^ 2)⁻¹ - (v0 ^ 2)⁻¹
    let B := K + R
    let m := v0 * Real.exp (-B * (b - a))
    let V := v0 * Real.exp (B * (b - a))
    |v x - v0| ≤ V * B * (t - a) ∧
      |η x| ≤ (2 * V * B / m ^ 3) * (t - a) ∧
      |deriv η x| ≤ (2 * V ^ 2 / m ^ 3) *
        ((K + 2 * K * Real.sqrt R) * (t - a) +
          4 * Real.sqrt R * J * Real.sqrt (t - a)) := by
  dsimp only
  let v := oc F c t
  let η := fun y => (v y ^ 2)⁻¹ - (v0 ^ 2)⁻¹
  let B := K + R
  let δ := b - a
  let τ := t - a
  let m := v0 * Real.exp (-B * δ)
  let V := v0 * Real.exp (B * δ)
  let Q := (K + 2 * K * Real.sqrt R) * τ + 4 * Real.sqrt R * J * Real.sqrt τ
  have hB : 0 ≤ B := add_nonneg hK hR
  have hδ : 0 ≤ δ := sub_nonneg.mpr (ht.1.trans ht.2)
  have hτ : 0 ≤ τ := sub_nonneg.mpr ht.1
  have hτδ : τ ≤ δ := sub_le_sub_right ht.2 a
  have hm : 0 < m := mul_pos hv0 (Real.exp_pos _)
  have hV : 0 < V := mul_pos hv0 (Real.exp_pos _)
  have hv : 0 < v x := aDl F c hc ht x
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hBδ : 0 ≤ B * δ := mul_nonneg hB hδ
  have hBτ : 0 ≤ B * τ := mul_nonneg hB hτ
  have jpy : B * τ ≤ B * δ := mul_le_mul_of_nonneg_left hτδ hB
  have oM := dy5 F c hc af6 x (fun r hr => bdD r hr x)
    ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  rw [awR] at oM
  change v0 * Real.exp (-B * τ) ≤ v x ∧ v x ≤ v0 * Real.exp (B * τ) at oM
  have fcM : v x ∈ Icc m V := by
    constructor
    · exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by nlinarith only [jpy])) hv0.le).trans oM.1
    · exact oM.2.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr jpy) hv0.le)
  have tEz : v0 ∈ Icc m V := by
    constructor
    · have h := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (show -B * δ ≤ 0 by nlinarith only [hBδ])) hv0.le
      simpa only [Real.exp_zero, mul_one] using h
    · have h := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hBδ) hv0.le
      simpa only [Real.exp_zero, mul_one] using h
  have dOH (z : ℝ) (hz : z ∈ Icc (-B * δ) (B * δ)) :
      |Real.exp z - 1| ≤ Real.exp (B * δ) * |z| := by
    have h := (convex_Icc (-B * δ) (B * δ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ => (Real.hasDerivAt_exp y).hasDerivWithinAt)
      (fun y hy => by simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos y)] using
        Real.exp_le_exp.mpr hy.2)
      (show (0 : ℝ) ∈ Icc (-B * δ) (B * δ) by constructor <;> nlinarith only [hBδ]) hz
    simpa only [Real.norm_eq_abs, Real.exp_zero, sub_zero] using h
  have aeB := dOH (B * τ) ⟨by nlinarith only [hBδ, hBτ], jpy⟩
  have aec := dOH (-B * τ)
    ⟨by nlinarith only [jpy], by nlinarith only [hBδ, hBτ]⟩
  rw [abs_of_nonneg hBτ] at aeB
  have tEA : |-B * τ| = B * τ := by
    rw [neg_mul, abs_neg, abs_of_nonneg hBτ]
  rw [tEA] at aec
  have ofH : |v x - v0| ≤ V * B * τ := by
    apply abs_le.mpr
    constructor
    · have h := mul_le_mul_of_nonneg_left (abs_le.mp aec).1 hv0.le
      dsimp only [V]
      nlinarith only [h, oM.1]
    · have h := mul_le_mul_of_nonneg_left (abs_le.mp aeB).2 hv0.le
      dsimp only [V]
      nlinarith only [h, oM.2]
  have tEB (z : ℝ) (hz : z ∈ Icc m V) :
      HasDerivAt (fun y : ℝ => (y ^ 2)⁻¹) (-2 / z ^ 3) z := by
    have hz0 : z ≠ 0 := (hm.trans_le hz.1).ne'
    convert! ((hasDerivAt_id z).pow 2).inv (pow_ne_zero 2 hz0) using 1
    simp only [Pi.pow_apply, id_eq]
    field_simp
    ring
  have tEC (z : ℝ) (hz : z ∈ Icc m V) : ‖-2 / z ^ 3‖ ≤ 2 / m ^ 3 := by
    have hz0 : 0 < z := hm.trans_le hz.1
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hz0]
    norm_num only [abs_neg]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ hm.le hz.1 3)
  have hInv := (convex_Icc m V).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (tEB z hz).hasDerivWithinAt) tEC tEz fcM
  have hη : |η x| ≤ (2 * V * B / m ^ 3) * τ := by
    change |(v x ^ 2)⁻¹ - (v0 ^ 2)⁻¹| ≤ _
    calc
      _ ≤ (2 / m ^ 3) * |v x - v0| := by simpa only [Real.norm_eq_abs] using hInv
      _ ≤ (2 / m ^ 3) * (V * B * τ) :=
        mul_le_mul_of_nonneg_left ofH (by positivity)
      _ = _ := by ring
  have oR : |deriv v x| ≤ V ^ 2 * Q :=
    gq9 F c hc hK hR hJ hv0 af6 awR bdD cr2 ht x
  have hx9 : |deriv η x| ≤ (2 * V ^ 2 / m ^ 3) * Q := by
    have hd := (ofG F c hc v0 ht x).deriv
    change deriv η x = -2 * deriv v x / v x ^ 3 at hd
    rw [hd, abs_div, abs_mul, abs_pow, abs_of_pos hv]
    norm_num only [abs_neg]
    calc
      2 * |deriv v x| / v x ^ 3 ≤ 2 * (V ^ 2 * Q) / v x ^ 3 := by
        gcongr
      _ ≤ 2 * (V ^ 2 * Q) / m ^ 3 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ hm.le fcM.1 3)
      _ = _ := by ring
  exact ⟨ofH, hη, hx9⟩
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.u9
open oY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  [T2Space M] {a b : ℝ}
local notation "X" => C(AddCircle c9, ℝ)
theorem tEQ
    (F : bY n M (Icc a b)) (hab : a < b)
    {K R J m0 V0 : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R) (hJ : 0 ≤ J)
    (af6 : awg F K K K)
    (hm0 : 0 < m0) (hmV : m0 ≤ V0)
    (c : ℕ → ℝ → ℝ → M) (hc : ∀ j, aeE F (c j))
    (v0n : ℕ → ℝ) (fHT : ∀ j, v0n j ∈ Icc m0 V0)
    (z5 : ∀ j x, oc F (c j) a x = v0n j)
    (kq : ∀ j t, t ∈ Ioo a b → ∀ x, abB F (c j) t x ≤ R)
    (nQ : ∀ j t, t ∈ Ioo a b → ∀ x,
      (F.metric t).cV (c j x t) (abb F (c j) 1 t x) ≤
        J / Real.sqrt (t - a))
    (V W B : ℕ → ℝ → X) (v B0 : ℝ → X)
    (bmp : ∀ j t, t ∈ Icc a b → ∀ x : ℝ,
      V j t (x : AddCircle c9) = oc F (c j) t x)
    (dOJ : ∀ j t, t ∈ Icc a b → ∀ x : ℝ,
      W j t (x : AddCircle c9) = deriv (oc F (c j) t) x)
    (fHX : ∀ j t, t ∈ Ioo a b → ∀ x : ℝ,
      B j t (x : AddCircle c9) =
        deriv (fun y => ajm F (c j) t y + abB F (c j) t y) x)
    (hvc : ContinuousOn v (Icc a b))
    (bE9 : TendstoUniformlyOn V v atTop (Icc a b))
    (a7x : ∀ t ∈ Ioo a b, Tendsto (fun j => B j t) atTop (𝓝 (B0 t))) :
    let _ : Fact (0 < c9) := ⟨by unfold c9; positivity⟩
    ∃ g : ℝ → X, ContinuousOn g (Icc a b) ∧
      TendstoUniformlyOn W g atTop (Icc a b) ∧
      (∀ t ∈ Icc a b, ∀ x : ℝ, g t (x : AddCircle c9) =
        -v t (x : AddCircle c9) *
          ((∫ r in a..t, B0 r) (x : AddCircle c9))) ∧
      g a = 0 ∧
      ∀ t ∈ Icc a b, ∀ x : ℝ,
        HasDerivAt (fun y : ℝ => v t (y : AddCircle c9))
          (g t (x : AddCircle c9)) x := by
  let : Fact (0 < c9) := ⟨by unfold c9; positivity⟩
  dsimp only
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  let cfm := V0 * Real.exp ((K + R) * (b - a))
  have ae0j : 0 ≤ cfm := mul_nonneg (hm0.le.trans hmV) (Real.exp_pos _).le
  have dlP (j : ℕ) (t : ℝ) (ht : t ∈ Icc a b) (x : ℝ) :
      oc F (c j) t x ≤ cfm := by
    have h := (dy5 F (c j) (hc j) af6 x
      (fun r hr => kq j r hr x) ha ht ht.1).2
    rw [z5 j x] at h
    exact h.trans (mul_le_mul (fHT j).2
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (sub_le_sub_right ht.2 a) (add_nonneg hK hR)))
      (Real.exp_pos _).le (hm0.le.trans hmV))
  let major : ℝ → ℝ := fun t => cfm * (K + 2 * K * Real.sqrt R) +
    (2 * cfm * Real.sqrt R * J) * (t - a) ^ (-(1 / 2 : ℝ))
  have arJ (j : ℕ) (t : ℝ) (ht : t ∈ Ioo a b) : ‖B j t‖ ≤ major t := by
    have aoM : 0 ≤ t - a := sub_nonneg.mpr ht.1.le
    have tER : 0 ≤ major t := by dsimp only [major]; positivity
    apply (ContinuousMap.norm_le (B j t) tER).mpr
    intro z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [fHX j t ht x, Real.norm_eq_abs]
    have hk0 := bIe F (c j) t x
    have hk : ah2 F (c j) t x ≤ Real.sqrt R := by
      nlinarith only [bIe F (c j) t x, bLo F (c j) t x,
        kq j t ht x, Real.sq_sqrt hR, Real.sqrt_nonneg R]
    have hu : 0 ≤ J / Real.sqrt (t - a) := div_nonneg hJ (Real.sqrt_nonneg _)
    have hco : K + 2 * K * ah2 F (c j) t x +
        2 * ah2 F (c j) t x *
          (F.metric t).cV (c j x t) (abb F (c j) 1 t x) ≤
        K + 2 * K * Real.sqrt R + 2 * Real.sqrt R * (J / Real.sqrt (t - a)) := by
      apply add_le_add
      · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hk (by positivity))
      · exact (mul_le_mul_of_nonneg_left (nQ j t ht x)
          (by positivity)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by norm_num)) hu)
    have hp : (t - a) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (t - a))⁻¹ := by
      rw [Real.rpow_neg (sub_nonneg.mpr ht.1.le), ← Real.sqrt_eq_rpow]
    calc
      _ ≤ oc F (c j) t x *
          (K + 2 * K * ah2 F (c j) t x +
            2 * ah2 F (c j) t x *
              (F.metric t).cV (c j x t) (abb F (c j) 1 t x)) :=
        fcx F (c j) (hc j) af6 ht x
      _ ≤ oc F (c j) t x *
          (K + 2 * K * Real.sqrt R + 2 * Real.sqrt R * (J / Real.sqrt (t - a))) :=
        mul_le_mul_of_nonneg_left hco (aPJ F (c j) t x)
      _ ≤ cfm * (K + 2 * K * Real.sqrt R +
          2 * Real.sqrt R * (J / Real.sqrt (t - a))) :=
        mul_le_mul_of_nonneg_right (dlP j t (Ioo_subset_Icc_self ht) x) (by positivity)
      _ = major t := by dsimp only [major]; rw [hp]; ring
  have hpow : IntervalIntegrable (fun t : ℝ => (t - a) ^ (-(1 / 2 : ℝ))) volume a b := by
    simpa only [zero_add, sub_add_cancel] using
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b - a)
        (r := -(1 / 2 : ℝ)) (by norm_num)).comp_sub_right a
  have tES : IntegrableOn major (Icc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mp
      (intervalIntegrable_const.add (hpow.const_mul _))
  let N : ℕ → ℝ × ℝ → ℝ := fun j z =>
    ajm F (c j) z.2 z.1 + abB F (c j) z.2 z.1
  have hopen : IsOpen (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) := isOpen_univ.prod isOpen_Ioo
  have hN (j : ℕ) : ContDiffOn ℝ ∞ (N j) (univ ×ˢ Ioo a b) :=
    czi F (c j) (hc j)
  have hDN (j : ℕ) : ContDiffOn ℝ ∞ (M08.aue (N j))
      (univ ×ˢ Ioo a b) := M08.b48 hopen (N j) (hN j)
  have hder (j : ℕ) (t : ℝ) (ht : t ∈ Ioo a b) (x : ℝ) :
      HasDerivAt (fun y => N j (y, t)) (M08.aue (N j) (x, t)) x := by
    have hd : DifferentiableAt ℝ (N j) (x, t) :=
      ((hN j).contDiffAt (hopen.mem_nhds ⟨mem_univ _, ht⟩)).differentiableAt (by simp)
    exact M08.bkj (N j) (p := (x, t)) hd
  have hBc (j : ℕ) : ContinuousOn (B j) (Ioo a b) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply ContinuousMap.continuous_of_continuous_uncurry
    have hquot : IsOpenQuotientMap
        (fun p : Ioo a b × ℝ => (p.1, (p.2 : AddCircle c9))) :=
      IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
    apply hquot.continuous_comp_iff.mp
    have hcomp : Continuous (fun p : Ioo a b × ℝ =>
        M08.aue (N j) (p.2, p.1.1)) :=
      (hDN j).continuousOn.comp_continuous
        (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
        (fun p => ⟨mem_univ _, p.1.2⟩)
    exact hcomp.congr (fun p =>
      ((fHX j p.1.1 p.1.2 p.2).trans (hder j p.1.1 p.1.2 p.2).deriv).symm)
  obtain ⟨hBi, _hB0i, hIc, kXT⟩ :=
    intervalIntegral.ofF
      (fn := B) (f := B0) (μ := volume) (bound := major) hab.le
      (fun j => by
        rw [← restrict_Ioo_eq_restrict_Icc]
        exact (hBc j).aestronglyMeasurable measurableSet_Ioo) tES
      (fun j => by
        rw [← restrict_Ioo_eq_restrict_Icc]
        filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
        exact arJ j t ht)
      (by
        rw [← restrict_Ioo_eq_restrict_Icc]
        filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
        exact a7x t ht)
  let I : ℝ → X := fun t => ∫ r in a..t, B0 r
  let In : ℕ → ℝ → X := fun j t => ∫ r in a..t, B j r
  let g : ℝ → X := fun t => -v t * I t
  let gn : ℕ → ℝ → X := fun j t => -V j t * In j t
  have grq (j : ℕ) : ContinuousOn (In j) (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using
      intervalIntegral.continuousOn_primitive_interval' (a := a) (hBi j) (by
        simpa only [uIcc_of_le hab.le] using ha)
  have hVc (j : ℕ) : ContinuousOn (V j) (Icc a b) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply ContinuousMap.continuous_of_continuous_uncurry
    have hquot : IsOpenQuotientMap
        (fun p : Icc a b × ℝ => (p.1, (p.2 : AddCircle c9))) :=
      IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
    apply hquot.continuous_comp_iff.mp
    have hcomp : Continuous (fun p : Icc a b × ℝ => oc F (c j) p.1.1 p.2) :=
      (bdE F (c j) (hc j)).comp_continuous
        (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
        (fun p => ⟨mem_univ _, p.1.2⟩)
    exact hcomp.congr (fun p => (bmp j p.1.1 p.1.2 p.2).symm)
  have hgc : ContinuousOn g (Icc a b) := hvc.neg.mul hIc
  have tET (j : ℕ) : ContinuousOn (gn j) (Icc a b) := (hVc j).neg.mul (grq j)
  have tEU : TendstoUniformlyOn gn g atTop (Icc a b) := by
    have hVp := (hvc.tendsto_domRestrict_iff_tendstoUniformlyOn hVc).mpr bE9
    have hIp := (hIc.tendsto_domRestrict_iff_tendstoUniformlyOn grq).mpr kXT
    apply (hgc.tendsto_domRestrict_iff_tendstoUniformlyOn tET).mp
    exact hVp.neg.mul hIp
  have heq (j : ℕ) (t : ℝ) (ht : t ∈ Icc a b) : W j t = gn j t := by
    apply ContinuousMap.ext
    intro z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    change W j t (x : AddCircle c9) =
      -V j t (x : AddCircle c9) *
        ((∫ r in a..t, B j r) (x : AddCircle c9))
    rw [dOJ j t ht x, bmp j t ht x]
    have hsub : uIcc a t ⊆ uIcc a b := by
      rw [uIcc_of_le ht.1, uIcc_of_le hab.le]
      exact Icc_subset_Icc le_rfl ht.2
    have aZA : (∫ r in a..t, B j r) (x : AddCircle c9) =
        ∫ r in a..t,
          deriv (fun y => ajm F (c j) r y + abB F (c j) r y) x := by
      have hcomm : (∫ r in a..t, B j r) (x : AddCircle c9) =
          ∫ r in a..t, B j r (x : AddCircle c9) :=
        ((ContinuousMap.evalCLM ℝ (x : AddCircle c9)).intervalIntegral_comp_comm
          ((hBi j).mono_set hsub)).symm
      rw [hcomm]
      apply intervalIntegral.integral_congr_ae
      filter_upwards [volume.ae_ne t] with r hrt
      intro hr
      rw [uIoc_of_le ht.1] at hr
      exact fHX j r ⟨hr.1, (lt_of_le_of_ne hr.2 hrt).trans_le ht.2⟩ x
    rw [aZA]
    exact kXQ F (c j) (hc j) hK hR hJ
      (hm0.trans_le (fHT j).1) af6 (z5 j) (kq j) (nQ j) ht x
  have eLn : TendstoUniformlyOn W g atTop (Icc a b) :=
    tEU.congr (Eventually.of_forall fun j t ht => (heq j t ht).symm)
  refine ⟨g, hgc, eLn, fun _ _ _ => rfl, ?_, ?_⟩
  · change -v a * (∫ r in a..a, B0 r) = 0
    rw [intervalIntegral.integral_same, mul_zero]
  · intro t ht x
    have hWu := (ContinuousMap.tendsto_iff_tendstoUniformly.mp
      (eLn.tendsto_at ht)).comp (fun y : ℝ => (y : AddCircle c9))
    apply hasDerivAt_of_tendstoUniformly
      (f := fun j (y : ℝ) => V j t (y : AddCircle c9)) hWu
      (Eventually.of_forall ?_) ?_ x
    · intro j y
      have hfun : (fun z : ℝ => V j t (z : AddCircle c9)) =
          oc F (c j) t := funext (bmp j t ht)
      change HasDerivAt (fun z : ℝ => V j t (z : AddCircle c9))
        (W j t (y : AddCircle c9)) y
      rw [hfun, dOJ j t ht y]
      exact ((c8U F (c j) (hc j) ht).differentiable (by norm_num) y).hasDerivAt
    · intro y
      exact (continuous_eval_const (y : AddCircle c9)).tendsto (v t)
        |>.comp (bE9.tendsto_at ht)
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ}
theorem tDz [T2Space M]
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) {K R J v0 : ℝ}
    (hK : 0 ≤ K) (hR : 0 ≤ R) (hJ : 0 ≤ J) (hv0 : 0 < v0)
    (af6 : awg F K K K)
    (awR : ∀ y, oc F c a y = v0)
    (bdD : ∀ t ∈ Ioo a b, ∀ x, abB F c t x ≤ R)
    (cr2 : ∀ t ∈ Ioo a b, ∀ x,
      (F.metric t).cV (c x t) (abb F c 1 t x) ≤
        J / Real.sqrt (t - a))
    {s : ℝ} (_has : a ≤ s) (hsb : s < b) :
    ∃ G : C(Icc a s, C(AddCircle c9, ℝ)),
      ∀ (t : Icc a s) (x : ℝ),
        G t (x : AddCircle c9) =
          deriv (oc F c (t : ℝ)) x := by
  classical
  let v : ℝ × ℝ → ℝ := fun z => oc F c z.2 z.1
  let W : ℝ × ℝ → ℝ := fun z => deriv (oc F c z.2) z.1
  let Ω : Set (ℝ × ℝ) := univ ×ˢ Ioo a b
  let D : Set (ℝ × ℝ) := univ ×ˢ Icc a s
  have hΩ : IsOpen Ω := isOpen_univ.prod isOpen_Ioo
  have hv : Qt ℝ ∞ v Ω := oY.bqj F c hc
  have hdx (t : ℝ) (ht : t ∈ Ioo a b) (x : ℝ) :
      Qq (oc F c t) (M08.aue v (x, t)) x :=
    M08.bkj v (p := (x, t))
      ((hv.contDiffAt (hΩ.mem_nhds ⟨mem_univ _, ht⟩)).differentiableAt (by simp))
  have hW : Qh W Ω :=
    ((M08.b48 hΩ v hv).congr
      (fun z hz => (hdx z.2 hz.2 z.1).deriv)).continuousOn
  have hzero (x : ℝ) : W (x, a) = 0 := by
    change deriv (oc F c a) x = 0
    rw [show oc F c a = (fun _ : ℝ => v0) from funext awR]
    exact deriv_const x v0
  let V := v0 * Real.exp ((K + R) * (b - a))
  let B : ℝ → ℝ := fun t => V ^ 2 *
    ((K + 2 * K * Real.sqrt R) * (t - a) +
      4 * Real.sqrt R * J * Real.sqrt (t - a))
  have hB : Continuous B := by dsimp only [B]; fun_prop
  have hBa : B a = 0 := by
    simp only [B, sub_self, Real.sqrt_zero, mul_zero, add_zero]
  have hbound (z : ℝ × ℝ) (hz : z ∈ D) : ‖W z‖ ≤ B z.2 := by
    rw [Real.norm_eq_abs]
    exact gq9 F c hc hK hR hJ hv0 af6 awR bdD cr2
      ⟨hz.2.1, hz.2.2.trans hsb.le⟩ z.1
  have hclosed : Qh W D := by
    intro z hz
    by_cases ht : a < z.2
    · exact (hW.continuousAt (hΩ.mem_nhds
        ⟨mem_univ _, ht, hz.2.2.trans_lt hsb⟩)).continuousWithinAt
    · have hta : z.2 = a := le_antisymm (le_of_not_gt ht) hz.2.1
      have hwz : W z = 0 := by
        change deriv (oc F c z.2) z.1 = 0
        rw [hta]
        exact hzero z.1
      have hlim : Tendsto (fun p : ℝ × ℝ => B p.2) (𝓝[D] z) (𝓝 0) := by
        have hcB : Qc (fun p : ℝ × ℝ => B p.2) := hB.comp continuous_snd
        have dOw : Tendsto (fun p : ℝ × ℝ => B p.2) (𝓝[D] z) (𝓝 (B z.2)) :=
          hcB.continuousAt.continuousWithinAt
        simpa only [hta, hBa] using dOw
      change Tendsto W (𝓝[D] z) (𝓝 (W z))
      rw [hwz]
      exact squeeze_zero_norm' (by
        filter_upwards [self_mem_nhdsWithin] with p hp
        exact hbound p hp) hlim
  have hper (t : Icc a s) :
      Function.Periodic (fun x => W (x, (t : ℝ))) c9 := by
    have hp := oY.czl F c hc ⟨t.2.1, t.2.2.trans hsb.le⟩
    intro x
    change deriv (oc F c t) (x + c9) = deriv (oc F c t) x
    rw [← deriv_comp_add_const]
    exact congrArg (fun f : ℝ → ℝ => deriv f x) (funext hp)
  let Q : Icc a s → C(AddCircle c9, ℝ) := fun t =>
    ⟨(hper t).lift,
      (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples c9)).continuous_iff.mpr
        (hclosed.comp_continuous (continuous_id.prodMk continuous_const)
          (fun _ => ⟨mem_univ _, t.2⟩))⟩
  have hrep (t : Icc a s) (x : ℝ) : Q t (x : AddCircle c9) = W (x, t) := by
    simp only [Q, ContinuousMap.coe_mk, Function.Periodic.lift_coe]
  have hQ : Qc Q := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    have hquot : IsOpenQuotientMap
        (fun p : Icc a s × ℝ => (p.1, (p.2 : AddCircle c9))) :=
      IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
    apply hquot.continuous_comp_iff.mp
    have hcomp : Qc (fun p : Icc a s × ℝ => W (p.2, (p.1 : ℝ))) :=
      hclosed.comp_continuous
        (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
        (fun p => ⟨mem_univ _, p.1.2⟩)
    exact hcomp.congr (fun p => (hrep p.1 p.2).symm)
  exact ⟨⟨Q, hQ⟩, hrep⟩
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Manifold ContDiff Topology
universe u v w
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {Z : Type w} [Qb Z]
  [CompactSpace Z] [Nonempty Z] {a b L0 : ℝ} [Fact (0 < L0)]
local notation "W" => EuclideanSpace ℝ ι
local notation "X" => C(AddCircle L0, W)
local notation "J" => ((X × X) × X) × ℝ
theorem tGr
    (F : bY n M (Icc a b)) {tau : ℝ} (kB : tau ∈ Icc a b)
    {e : M → W} (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {ρ : W → M}
    (hρ : ContMDiffOn 𝓘(ℝ, W) (𝓡 n) ∞ ρ U) (hρe : ∀ p, ρ (e p) = p)
    (gamma : Z → ℝ → M)
    (p8 : ∀ z, Function.Periodic (gamma z) L0)
    (hC2 : ∀ z, ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 2 (gamma z))
    (ajq : ∀ z x, jV (n := n) (gamma z) x ≠ 0)
    (Q : Z → J) (hQ : Continuous Q)
    (qO : ∀ z (x : ℝ),
      (Q z).1.1.1 (x : AddCircle L0) = e (gamma z x) ∧
      (Q z).1.1.2 (x : AddCircle L0) = deriv (fun y => e (gamma z y)) x ∧
      (Q z).1.2 (x : AddCircle L0) = deriv (deriv (fun y => e (gamma z y))) x)
    (oM : ∀ z x, oc F (fun y _ => gamma z y) tau x = (Q z).2)
    {O : Set J} (hO : IsOpen O) (hQO : range Q ⊆ O)
    (eps : ℕ → ℝ) (oQ : ∀ j, 0 < eps j)
    (bfj : Tendsto eps atTop (𝓝 0)) :
    ∃ P : ℕ → Finset J,
      (∀ j, (P j).Nonempty) ∧
      (∀ j p, p ∈ P j →
        let r : ℝ → W := fun x => p.1.1.1 (x : AddCircle L0)
        0 < p.2 ∧ ContDiff ℝ ∞ r ∧ Function.Periodic r L0 ∧
          (∀ x, r x ∈ U ∧ e (ρ (r x)) = r x) ∧
          (∀ x, mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (r x) (deriv r x) ≠ 0) ∧
          (∀ x : ℝ, HasDerivAt r (p.1.1.2 (x : AddCircle L0)) x ∧
            HasDerivAt (fun y : ℝ => p.1.1.2 (y : AddCircle L0))
              (p.1.2 (x : AddCircle L0)) x) ∧
          (∀ x, oc F (fun y _ => ρ (r y)) tau x = p.2)) ∧
      (∀ j p, p ∈ P j → ∃ z, dist p (Q z) < eps j) ∧
      (∀ j z, ∃ p, p ∈ P j ∧ dist p (Q z) < eps j) ∧
      IsCompact (range Q ∪ ⋃ j, (P j : Set J)) ∧
      (range Q ∪ ⋃ j, (P j : Set J)) ⊆ O := by
  classical
  let Good : J → Prop := fun p =>
    let r : ℝ → W := fun x => p.1.1.1 (x : AddCircle L0)
    0 < p.2 ∧ ContDiff ℝ ∞ r ∧ Function.Periodic r L0 ∧
      (∀ x, r x ∈ U ∧ e (ρ (r x)) = r x) ∧
      (∀ x, mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (r x) (deriv r x) ≠ 0) ∧
      (∀ x : ℝ, HasDerivAt r (p.1.1.2 (x : AddCircle L0)) x ∧
        HasDerivAt (fun y : ℝ => p.1.1.2 (y : AddCircle L0))
          (p.1.2 (x : AddCircle L0)) x) ∧
      (∀ x, oc F (fun y _ => ρ (r y)) tau x = p.2)
  have descend (f : ℝ → W) (hf : Continuous f) (hp : Function.Periodic f L0) :
      ∃ q : X, ∀ x : ℝ, q (x : AddCircle L0) = f x := by
    refine ⟨⟨hp.lift,
      (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples L0)).continuous_iff.mpr hf⟩,
      fun x => Function.Periodic.lift_coe hp x⟩
  have approximate (z : Z) (δ : ℝ) (hδ : 0 < δ) :
      ∃ p : J, Good p ∧ dist p (Q z) ≤ δ := by
    have hv : 0 < (Q z).2 := by
      rw [← oM z 0]
      exact Real.sqrt_pos.mpr ((F.metric tau).pos _ _ (ajq z 0))
    obtain ⟨r, m, hm, tIr, hr, hrp, hfix, kZr, hY9, iJ⟩ :=
      tIs F he hU heU hρ hρe kB
        (Fact.out : 0 < L0) (p8 z) (hC2 z) (ajq z) hv (oM z) hδ
    have hr1 : ContDiff ℝ ∞ (deriv r) := (contDiff_infty_iff_deriv.mp hr).2
    have jqb := hrp.a2J (hr.differentiable (by simp))
    have tIt := jqb.a2J (hr1.differentiable (by simp))
    obtain ⟨r0, h0⟩ := descend r hr.continuous hrp
    obtain ⟨r1, h1⟩ := descend (deriv r) hr1.continuous jqb
    obtain ⟨r2, h2⟩ := descend (deriv (deriv r)) (hr1.continuous_deriv (by simp)) tIt
    have adX : Good (((r0, r1), r2), m) := by
      have cP4 := hfix
      have d5u := kZr
      have bHF := hY9
      rw [← funext h0] at cP4 d5u bHF
      dsimp only [Good]
      refine ⟨hm, ?_, ?_, cP4, d5u, ?_, bHF⟩
      · rw [funext h0]
        exact hr
      · rw [funext h0]
        exact hrp
      · intro x
        constructor
        · rw [funext h0, h1]
          exact ((hr.differentiable (by simp)) x).hasDerivAt
        · rw [funext h1, h2]
          exact ((hr1.differentiable (by simp)) x).hasDerivAt
    have hd0 : dist r0 (Q z).1.1.1 ≤ δ := by
      apply (ContinuousMap.dist_le hδ.le).mpr
      intro q
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
      rw [h0, (qO z x).1, dist_eq_norm]
      exact (iJ x).1.le
    have hd1 : dist r1 (Q z).1.1.2 ≤ δ := by
      apply (ContinuousMap.dist_le hδ.le).mpr
      intro q
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
      rw [h1, (qO z x).2.1, dist_eq_norm]
      exact (iJ x).2.1.le
    have hd2 : dist r2 (Q z).1.2 ≤ δ := by
      apply (ContinuousMap.dist_le hδ.le).mpr
      intro q
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
      rw [h2, (qO z x).2.2, dist_eq_norm]
      exact (iJ x).2.2.le
    refine ⟨(((r0, r1), r2), m), adX, ?_⟩
    simp only [Prod.dist_eq]
    exact max_le (max_le (max_le hd0 hd1) hd2)
      (by simpa only [Real.dist_eq] using tIr.le)
  let K : Set J := range Q
  have hK : IsCompact K := isCompact_range hQ
  have hKne : K.Nonempty := range_nonempty Q
  obtain ⟨eta, jh, gno⟩ := hK.exists_thickening_subset_open hO hQO
  let delta : ℕ → ℝ := fun j => min (eps j / 4) (eta / 4)
  have akF (j : ℕ) : 0 < delta j :=
    lt_min (div_pos (oQ j) (by norm_num)) (div_pos jh (by norm_num))
  have jqc (j : ℕ) : 2 * delta j < eps j := by
    have h := min_le_left (eps j / 4) (eta / 4)
    dsimp only [delta]
    linarith [oQ j]
  have bHO (j : ℕ) : delta j < eta := by
    have h := min_le_right (eps j / 4) (eta / 4)
    dsimp only [delta]
    linarith
  have level (j : ℕ) : ∃ P : Finset J,
      P.Nonempty ∧ (∀ p ∈ P, Good p) ∧
      (∀ p ∈ P, ∃ z, dist p (Q z) ≤ delta j) ∧
      ∀ z, ∃ p ∈ P, dist p (Q z) < 2 * delta j := by
    obtain ⟨T, hTK, hTfin, hcover⟩ :=
      Metric.finite_approx_of_totallyBounded hK.totallyBounded (delta j) (akF j)
    let : Fintype T := hTfin.fintype
    have centers (q : T) : ∃ z, Q z = (q : J) := hTK q.property
    choose z hz using centers
    have samples (q : T) : ∃ p : J, Good p ∧ dist p (q : J) ≤ delta j := by
      obtain ⟨p, hp, hd⟩ := approximate (z q) (delta j) (akF j)
      exact ⟨p, hp, by simpa only [hz q] using hd⟩
    choose sample bE4 ohB using samples
    let P : Finset J := Finset.univ.image sample
    have hmem (q : T) : sample q ∈ P := Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩
    obtain ⟨q, hq, _hqnear⟩ := mem_iUnion₂.mp (hcover hKne.choose_spec)
    refine ⟨P, ⟨sample ⟨q, hq⟩, hmem _⟩, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨q, _hq, rfl⟩ := Finset.mem_image.mp hp
      exact bE4 q
    · intro p hp
      obtain ⟨q, _hq, rfl⟩ := Finset.mem_image.mp hp
      exact ⟨z q, by simpa only [hz q] using ohB q⟩
    · intro w
      obtain ⟨q, hq, iJ⟩ := mem_iUnion₂.mp (hcover (mem_range_self w))
      refine ⟨sample ⟨q, hq⟩, hmem _, ?_⟩
      have bpW : dist q (Q w) < delta j := (dist_comm _ _).trans_lt iJ
      calc
        dist (sample ⟨q, hq⟩) (Q w) ≤
            dist (sample ⟨q, hq⟩) q + dist q (Q w) := dist_triangle _ _ _
        _ < delta j + delta j := add_lt_add_of_le_of_lt (ohB _) bpW
        _ = 2 * delta j := by ring
  choose P bIh kZs cP5 a38 using level
  have iJ (j : ℕ) (p : J) (hp : p ∈ P j) : ∃ z, dist p (Q z) < eps j := by
    obtain ⟨z, hz⟩ := cP5 j p hp
    exact ⟨z, hz.trans_lt (by linarith [jqc j, akF j])⟩
  have hcover (j : ℕ) (z : Z) : ∃ p, p ∈ P j ∧ dist p (Q z) < eps j := by
    obtain ⟨p, hp, hd⟩ := a38 j z
    exact ⟨p, hp, hd.trans (jqc j)⟩
  let bkl : Set J := K ∪ ⋃ j, (P j : Set J)
  have anG : bkl ⊆ O := by
    intro p hp
    rcases hp with hp | hp
    · exact hQO hp
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hp
      obtain ⟨z, hz⟩ := cP5 j p hj
      exact gno (Metric.mem_thickening_iff.mpr
        ⟨Q z, mem_range_self _, hz.trans_lt (bHO j)⟩)
  let hZg : ℕ → Set J := fun N => ⋃ j ∈ (Finset.range N : Set ℕ), (P j : Set J)
  have ohC (N : ℕ) : (hZg N).Finite :=
    (Finset.finite_toSet _).biUnion (fun j _ => (P j).finite_toSet)
  have ohD (N j : ℕ) (hj : j < N) {p : J} (hp : p ∈ P j) : p ∈ hZg N :=
    mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj, hp⟩
  have tIu (N : ℕ) : hZg N ⊆ bkl := by
    intro p hp
    obtain ⟨j, _hj, hp⟩ := mem_iUnion₂.mp hp
    exact Or.inr (mem_iUnion.mpr ⟨j, hp⟩)
  have cQ (ε : ℝ) (hε : 0 < ε) : ∃ N, ∀ j ≥ N, eps j < ε :=
    eventually_atTop.mp (bfj.eventually (gt_mem_nhds hε))
  have ajC : TotallyBounded bkl := by
    apply Metric.totallyBounded_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := cQ (ε / 3) (by positivity)
    obtain ⟨T, _hTK, hTfin, bdn⟩ :=
      Metric.finite_approx_of_totallyBounded hK.totallyBounded (ε / 3) (by positivity)
    refine ⟨T ∪ hZg N, hTfin.union (ohC N), ?_⟩
    intro p hp
    rcases hp with hp | hp
    · obtain ⟨q, hq, b8Q⟩ := mem_iUnion₂.mp (bdn hp)
      refine mem_iUnion₂.mpr ⟨q, Or.inl hq, ?_⟩
      exact (Metric.mem_ball.mp b8Q).trans (by linarith)
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hp
      by_cases hjN : j < N
      · exact mem_iUnion₂.mpr
          ⟨p, Or.inr (ohD N j hjN hj), Metric.mem_ball_self hε⟩
      · obtain ⟨z, hz⟩ := iJ j p hj
        obtain ⟨q, hq, b8Q⟩ := mem_iUnion₂.mp (bdn (mem_range_self z))
        refine mem_iUnion₂.mpr ⟨q, Or.inl hq, ?_⟩
        have hsum := (dist_triangle p (Q z) q).trans_lt (add_lt_add hz b8Q)
        exact hsum.trans (by linarith [hN j (Nat.le_of_not_gt hjN)])
  have hclosed : IsClosed bkl := by
    apply isOpen_compl_iff.mp
    apply Metric.isOpen_iff.mpr
    intro y hy
    have hyK : y ∈ Kᶜ := fun h => hy (Or.inl h)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hK.isClosed.isOpen_compl y hyK
    obtain ⟨N, hN⟩ := cQ (ε / 3) (by positivity)
    have tIv : y ∈ (hZg N)ᶜ := fun h => hy (tIu N h)
    obtain ⟨η, hη, tIw⟩ :=
      Metric.isOpen_iff.mp (ohC N).isClosed.isOpen_compl y tIv
    refine ⟨min (ε / 3) η, lt_min (by positivity) hη, ?_⟩
    intro p hp hpk
    have hpε : dist p y < ε / 3 := hp.trans_le (min_le_left _ _)
    have hpη : dist p y < η := hp.trans_le (min_le_right _ _)
    rcases hpk with hpk | hpk
    · exact hball (hpε.trans (by linarith)) hpk
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hpk
      by_cases hjN : j < N
      · exact tIw hpη (ohD N j hjN hj)
      · obtain ⟨z, hz⟩ := iJ j p hj
        have hz' : dist (Q z) p < ε / 3 := by
          rw [dist_comm]
          exact hz.trans (hN j (Nat.le_of_not_gt hjN))
        have hd : dist (Q z) y < ε :=
          ((dist_triangle _ p _).trans_lt (add_lt_add hz' hpε)).trans (by linarith)
        exact hball hd (mem_range_self z)
  exact ⟨P, bIh, kZs, iJ, hcover, ajC.isCompact_of_isClosed hclosed, anG⟩
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
local notation "X" => C(AddCircle c9, W)
local notation "XR" => C(AddCircle c9, ℝ)
theorem ofl
    (F : bY n M (Icc a b)) (hab : a < b)
    {e : M → W} (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U)
    {ρ : W → M} (hρ : ContMDiffOn 𝓘(ℝ, W) (𝓡 n) ∞ ρ U)
    (hρe : ∀ p, ρ (e p) = p)
    {K R m0 V0 : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R)
    (af6 : awg F K K K)
    (hm0 : 0 < m0) (hmV : m0 ≤ V0)
    (cn : ℕ → ℝ → ℝ → M) (hcn : ∀ j, aeE F (cn j))
    (a8S : ℕ → ℝ) (v0 : ℝ) (bE7 : ∀ j, a8S j ∈ Icc m0 V0)
    (hv0 : Tendsto a8S atTop (𝓝 v0))
    (z5 : ∀ j x, oc F (cn j) a x = a8S j)
    (kq : ∀ j t, t ∈ Ioo a b → ∀ x, abB F (cn j) t x ≤ R)
    (Rn Sn Hn : ℕ → C(Icc a b, X)) (r s h : C(Icc a b, X))
    (hRn : Tendsto Rn atTop (𝓝 r)) (hSn : Tendsto Sn atTop (𝓝 s))
    (hHn : Tendsto Hn atTop (𝓝 h))
    (a2L : ∀ j (t : Icc a b) (x : ℝ),
      Rn j t (x : AddCircle c9) = e (cn j x t))
    (bz5 : ∀ j (t : Icc a b) (x : ℝ), Sn j t (x : AddCircle c9) =
      (mfderiv (𝓡 n) 𝓘(ℝ, W) e (cn j x t) (afv F (cn j) t x) : W))
    (biO : ∀ j (t : Icc a b) (x : ℝ), Hn j t (x : AddCircle c9) =
      (mfderiv (𝓡 n) 𝓘(ℝ, W) e (cn j x t) (adK F (cn j) t x) : W))
    (hrU : ∀ (t : Icc a b) z, r t z ∈ U)
    (Vn Wn : ℕ → ℝ → XR) (v g : ℝ → XR)
    (bmp : ∀ j t, t ∈ Icc a b → ∀ x : ℝ,
      Vn j t (x : AddCircle c9) = oc F (cn j) t x)
    (dOJ : ∀ j t, t ∈ Icc a b → ∀ x : ℝ,
      Wn j t (x : AddCircle c9) = deriv (oc F (cn j) t) x)
    (hv : ContinuousOn v (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hV : TendstoUniformlyOn Vn v atTop (Icc a b))
    (hW : TendstoUniformlyOn Wn g atTop (Icc a b))
    (alA : ∀ t ∈ Icc a b, ∀ x : ℝ, 0 < v t (x : AddCircle c9)) :
    let c : ℝ → ℝ → M := fun x t =>
      ρ (r (projIcc a b hab.le t) (x : AddCircle c9))
    akG F c (Icc a b) ∧
      (∀ (t : Icc a b) (x : ℝ), e (c x t) = r t (x : AddCircle c9) ∧
        (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t) (afv F c t x) : W) =
          s t (x : AddCircle c9) ∧
        (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t) (adK F c t x) : W) =
          h t (x : AddCircle c9) ∧
        oc F c t x = v t (x : AddCircle c9) ∧
        deriv (oc F c t) x = g t (x : AddCircle c9)) ∧
      (∀ x, oc F c a x = v0) ∧
      ∀ tau t, a ≤ tau → tau ≤ t → t ≤ b → ∀ x,
        oc F c t x = oc F c tau x * Real.exp
          (-∫ u in tau..t, ajm F c u x + abB F c u x) := by
  classical
  let : Fact (0 < c9) := ⟨by unfold c9; positivity⟩
  dsimp only
  let pi : ℝ → Icc a b := projIcc a b hab.le
  let c : ℝ → ℝ → M := fun x t => ρ (r (pi t) (x : AddCircle c9))
  have hpi : Continuous pi := continuous_projIcc
  have fc0 (t : ℝ) (ht : t ∈ Icc a b) : pi t = ⟨t, ht⟩ :=
    projIcc_of_mem hab.le ht
  have hlim (Qn : ℕ → C(Icc a b, X)) (q : C(Icc a b, X))
      (hQ : Tendsto Qn atTop (𝓝 q)) :
      TendstoUniformlyOn (fun j t => Qn j (pi t)) (fun t => q (pi t)) atTop (Icc a b) :=
    ((ContinuousMap.tendsto_iff_tendstoUniformly.mp hQ).comp pi).tendstoUniformlyOn
  obtain ⟨hc, aKL, _htime, _htrace⟩ :=
    tE7 F he hU heU hρ hρe cn hcn
      (fun j t => Rn j (pi t)) (fun j t => Sn j (pi t)) (fun j t => Hn j (pi t))
      Vn Wn
      (fun j t ht x => by simpa only [fc0 t ht] using a2L j ⟨t, ht⟩ x)
      (fun j t ht x => by simpa only [fc0 t ht] using bz5 j ⟨t, ht⟩ x)
      (fun j t ht x => by simpa only [fc0 t ht] using biO j ⟨t, ht⟩ x)
      bmp dOJ (fun t => r (pi t)) (fun t => s (pi t)) (fun t => h (pi t)) v g
      (r.continuous.comp hpi).continuousOn (s.continuous.comp hpi).continuousOn
      (h.continuous.comp hpi).continuousOn hv hg
      (hlim Rn r hRn) (hlim Sn s hSn) (hlim Hn h hHn) hV hW
      (fun t _ x => hrU (pi t) (x : AddCircle c9)) alA
  have oM (t : ℝ) (ht : t ∈ Icc a b) (x : ℝ) :
      oc F c t x = v t (x : AddCircle c9) :=
    (aKL t ht x).2.2.1
  have oR (t : ℝ) (ht : t ∈ Icc a b) (x : ℝ) :
      deriv (oc F c t) x = g t (x : AddCircle c9) :=
    (aKL t ht x).2.2.2.1
  have ohF (t : Icc a b) (x : ℝ) :
      (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t) (adK F c t x) : W) =
        h t (x : AddCircle c9) := by
    simpa only [fc0 t t.property] using (aKL t t.property x).2.2.2.2
  have a2N (t : Icc a b) (x : ℝ) : e (c x t) = r t (x : AddCircle c9) := by
    have hz := (continuous_eval_const (x : AddCircle c9)).tendsto (r t)
      |>.comp ((continuous_eval_const t).tendsto r |>.comp hRn)
    have anG (j : ℕ) : Rn j t (x : AddCircle c9) ∈ U := by
      rw [a2L]
      exact heU (mem_range_self _)
    have hpost := ((he.continuous.comp_continuousOn hρ.continuousOn)
      _ (hrU t (x : AddCircle c9))).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hz, Eventually.of_forall anG⟩)
    have heq (j : ℕ) : e (ρ (Rn j t (x : AddCircle c9))) =
        Rn j t (x : AddCircle c9) := by rw [a2L, hρe]
    have nT := tendsto_nhds_unique
      (hpost.congr' (Eventually.of_forall heq)) hz
    simpa only [c, fc0 t t.property, Function.comp_def] using nT
  have z4 := b9I hc he
  have ohG (t : Icc a b) (x : ℝ) :
      (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t) (afv F c t x) : W) =
        s t (x : AddCircle c9) := by
    have fO : HasDerivAt (fun y : ℝ => r t (y : AddCircle c9))
        (v t (x : AddCircle c9) • s t (x : AddCircle c9)) x := by
      simpa only [fc0 t t.property] using (aKL t t.property x).1
    have hpush : (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t)
        (jV (fun y => c y t) x) : W) =
        v t (x : AddCircle c9) • s t (x : AddCircle c9) :=
      ((z4.2.1 t t.property x).congr_of_eventuallyEq
        (Eventually.of_forall (fun y => (a2N t y).symm))).unique fO
    rw [afv, map_smul, hpush, oM t t.property x,
      smul_smul, inv_mul_cancel₀ (alA t t.property x).ne', one_smul]
  obtain ⟨Ac, A0c, hAc, d5n, tIy⟩ :=
    ofR F he hU heU hρ hρe cn
      Rn Sn Hn r s h hRn hSn hHn a2L bz5 biO hrU
  let A : ℕ → ℝ → XR := fun j t => Ac j (pi t)
  let A0 : ℝ → XR := fun t => A0c (pi t)
  have gmZ : Continuous A0 := A0c.continuous.comp hpi
  have czu (j : ℕ) (t : ℝ) (ht : t ∈ Ioo a b) (x : ℝ) :
      A j t (x : AddCircle c9) =
        ajm F (cn j) t x + abB F (cn j) t x := by
    simpa only [A, fc0 t (Ioo_subset_Icc_self ht)] using
      d5n j ⟨t, Ioo_subset_Icc_self ht⟩ x
  have a0q (t : ℝ) (_ht : t ∈ Ioo a b) :
      Tendsto (fun j => A j t) atTop (𝓝 (A0 t)) :=
    (continuous_eval_const (pi t)).tendsto A0c |>.comp hAc
  have hleft := (boq he hU heU hρ hρe).2.2
  have tIz (t : ℝ) (ht : t ∈ Icc a b) (x : ℝ) :
      A0 t (x : AddCircle c9) =
        ajm F c t x + abB F c t x := by
    simp only [A0, fc0 t ht]
    rw [tIy, ← ohG ⟨t, ht⟩ x, ← ohF ⟨t, ht⟩ x, ← a2N ⟨t, ht⟩ x,
      hleft, hleft, hρe]
    rfl
  obtain ⟨v', _hv'cont, hV', oA, _hv'bounds, _hv'initial⟩ :=
    ofE F hab hK hR af6 hm0 hmV cn hcn
      a8S v0 bE7 hv0 z5 kq Vn A A0 bmp czu a0q
  have heq (t : ℝ) (ht : t ∈ Icc a b) : v' t = v t :=
    tendsto_nhds_unique (hV'.tendsto_at ht) (hV.tendsto_at ht)
  have hscalar (t : ℝ) (ht : t ∈ Icc a b) (x : ℝ) :
      v t (x : AddCircle c9) =
        v0 * Real.exp (-∫ u in a..t, A0 u (x : AddCircle c9)) := by
    rw [← heq t ht, oA t ht x]
    have hcomm : (∫ u in a..t, A0 u) (x : AddCircle c9) =
        ∫ u in a..t, A0 u (x : AddCircle c9) :=
      ((ContinuousMap.evalCLM ℝ (x : AddCircle c9)).intervalIntegral_comp_comm
        (gmZ.intervalIntegrable a t)).symm
    rw [hcomm]
  refine ⟨hc, ?_, ?_, ?_⟩
  · intro t x
    exact ⟨a2N t x, ohG t x, ohF t x,
      oM t t.property x, oR t t.property x⟩
  · intro x
    rw [oM a ⟨le_rfl, hab.le⟩ x, hscalar a ⟨le_rfl, hab.le⟩ x,
      intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one]
  · intro tau t biQ bdG htb x
    have ht : t ∈ Icc a b := ⟨biQ.trans bdG, htb⟩
    have kB : tau ∈ Icc a b := ⟨biQ, bdG.trans htb⟩
    have hcx : Continuous (fun u => A0 u (x : AddCircle c9)) :=
      (continuous_eval_const (x : AddCircle c9)).comp gmZ
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcx.intervalIntegrable a tau) (hcx.intervalIntegrable tau t)
    have hInt : (∫ u in tau..t, A0 u (x : AddCircle c9)) =
        ∫ u in tau..t, ajm F c u x + abB F c u x := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le bdG] at hu
      exact tIz u ⟨biQ.trans hu.1, hu.2.trans htb⟩ x
    rw [oM t ht x, oM tau kB x, hscalar t ht x, hscalar tau kB x,
      ← hInt, ← hsplit, neg_add, Real.exp_add, mul_assoc]
end PoincareMT.u9
end
section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT.u9
open amv cfq c88
theorem tIH
    {iota E : Type*} [Countable iota]
    [Qo E] [Qw ℝ E] [SecondCountableTopology E]
    [Jb (State iota)] [BorelSpace (State iota)]
    (lambda : iota → NNReal) (w : State iota) {a5n c9a : ℝ}
    (bLs : 0 < a5n) (eLs : 0 < c9a)
    (M : E →L[ℝ] State iota →L[ℝ] State iota)
    (G : ℝ × State iota → E) (Q : ℝ × State iota → State iota)
    (hG : Qj ℝ 1 G) (hQ : Qj ℝ 1 Q) (hzero : G (0, w) = 0)
    (zO : ∀ R : ℝ, 0 ≤ R → ∃ KG KQ : NNReal, ∀ t u v,
      ‖u‖ ≤ R → ‖v‖ ≤ R →
        ‖G (t, u) - G (t, v)‖ ≤ KG * ‖u - v‖ ∧
        ‖Q (t, u) - Q (t, v)‖ ≤ KQ * ‖u - v‖)
    {O : Set (ℝ × State iota)} (hO : IsOpen O) (hw : (0, w) ∈ O)
    (hext : ∀ k : ℕ, ∃ (Gk : ℝ × State iota → E) (Qk : ℝ × State iota → State iota),
      Qj ℝ k Gk ∧ Qj ℝ k Qk ∧
      ∀ t u, 0 ≤ t → (t, u) ∈ O → G (t, u) = Gk (t, u) ∧ Q (t, u) = Qk (t, u)) :
    ∃ T : ℝ, ∃ hT : 0 < T, T ≤ a5n ∧ T ≤ 1 ∧
      ∃ (F : aiB iota T) (u : State iota → aiB iota T)
        (U : Set (State iota)) (V : Set (State iota × aiB iota T)),
        ‖F‖ < c9a / 2 ∧ IsOpen U ∧ w ∈ U ∧ IsOpen V ∧ (w, F) ∈ V ∧
        u w = F ∧ Qt ℝ ∞ u U ∧
        Qt ℝ ∞ (fun w' => avR lambda w' hT.le (u w')) U ∧
        (∀ w' ∈ U, ∀ t : Icc (0 : ℝ) T,
          ((t : ℝ), avR lambda w' hT.le (u w') t) ∈ O) ∧
        (∀ w' ∈ U, ∀ᵐ t ∂aeL T, ∀ ht : t ∈ Icc (0 : ℝ) T,
          u w' t =
            M (G (t, avR lambda w' hT.le (u w') ⟨t, ht⟩))
              (aII lambda w' t + awD hT.le lambda (u w') t -
                aea lambda
                  (avR lambda w' hT.le (u w') ⟨t, ht⟩)) +
              Q (t, avR lambda w' hT.le (u w') ⟨t, ht⟩)) ∧
        (∀ z ∈ V,
          (∀ᵐ t ∂aeL T, ∀ ht : t ∈ Icc (0 : ℝ) T,
            z.2 t =
              M (G (t, avR lambda z.1 hT.le z.2 ⟨t, ht⟩))
                (aII lambda z.1 t + awD hT.le lambda z.2 t -
                  aea lambda
                    (avR lambda z.1 hT.le z.2 ⟨t, ht⟩)) +
                Q (t, avR lambda z.1 hT.le z.2 ⟨t, ht⟩)) ↔ u z.1 = z.2) ∧
        ∀ t : Icc (0 : ℝ) T,
          ‖avR lambda w hT.le F t - aKK lambda (t : ℝ).toNNReal w‖ < c9a := by
  obtain ⟨hXw, ck8, tF5, kYs, kYt, _hTdom1, hdomain⟩ :=
    ogp lambda w
      (ContinuousMap.const Unit) ContinuousMap.continuous_const' hO (fun _ => hw) bLs
  let r0 := min c9a hXw
  have hr0 : 0 < r0 := lt_min eLs ck8
  have kYu : r0 ≤ c9a := min_le_left _ _
  have tF6 : r0 ≤ hXw := min_le_right _ _
  obtain ⟨KG, KQ, hcoeff⟩ := zO (‖w‖ + r0) (by positivity)
  obtain ⟨T1, hT1, hXy, N, _hepsEq, _hprincipal, _hlower, oQ, hsource⟩ :=
    ogq lambda w kYs hr0 M
      (fun t u => G (t, u)) (fun t u => Q (t, u)) hG.continuous hQ.continuous KG KQ
      (fun t _ u v hu hv => (hcoeff t u v hu hv).1)
      (fun t _ u v hu hv => (hcoeff t u v hu hv).2) hzero
  have hXH := hsource.mono (fun _ ht x hx => (ht x).2 hx)
  obtain ⟨r, hr, cPZ, T, hT, eLt, dzh, aaS, cZu⟩ :=
    N.ogr hT1 oQ (show 0 < r0 / 2 by positivity)
  let Nt := N.restrict eLt
  let kappa : ℝ := 2 * Nt.bV9 + 8 * Nt.aI9 * r +
    2 * Nt.aI9 *
      ‖(czp lambda w hT.le).1.toLp (aII lambda w)‖ +
    2 * Nt.aOp * Real.sqrt T
  have kYv : 0 ≤ kappa := by dsimp [kappa]; positivity
  have c9b : kappa < 1 := aaS
  have hz : ‖Nt.czq.toLp (fun t => Nt.toFun t 0)‖ < (1 - kappa) * r / 2 :=
    cZu
  have aaj : ‖Nt.czq.toLp (fun t => Nt.toFun t 0)‖ ≤ (1 - kappa) * r := by
    have hpos := mul_pos (sub_pos.mpr c9b) hr
    linarith only [hz, hpos]
  obtain ⟨F, _U, _D, _E, hF, _hU, _hD, _hE, hfix, _hrest⟩ :=
    Nt.ogt hT.le dzh hr.le c9b aaj
  have d5r := Nt.ogu hT.le dzh hr c9b hz F hF hfix
  have bxR : ‖F‖ < r0 / 2 := by linarith only [d5r, cPZ, hr]
  have lU (t : Icc (0 : ℝ) T) :
      ((t : ℝ), avR lambda w hT.le F t) ∈ O :=
    hdomain T hT.le (eLt.trans hXy) F
      (bxR.trans_le (by gcongr)) t ()
  have hXM := ae_mono
    (Measure.restrict_mono (Ioc_subset_Ioc le_rfl eLt) le_rfl) hXH
  obtain ⟨R, hR, hrep, hagree⟩ := Nt.ogv hT.le dzh hr.le
    (show 2 * r ≤ r0 by linarith only [cPZ]) M G Q hG hQ hXM
  have bfi : R (w, F) = F := (hagree F hF).trans hfix
  have d5s : ‖F‖ < r := by linarith only [d5r, hr]
  have kYx (A B : aiB iota T) (hA : ‖A‖ ≤ r) (hB : ‖B‖ ≤ r) :
      ‖R (w, A) - R (w, B)‖ ≤ kappa * ‖A - B‖ := by
    rw [hagree A hA, hagree B hB]
    exact Nt.grA hT.le dzh hr.le A B hA hB
  have hpartial : ‖(fderiv ℝ R (w, F)).comp
      (ContinuousLinearMap.inr ℝ (State iota) (aiB iota T))‖ < 1 := by
    have hprod : (0 : aiB iota T →L[ℝ] State iota).prod
        (ContinuousLinearMap.id ℝ (aiB iota T)) =
          ContinuousLinearMap.inr ℝ (State iota) (aiB iota T) := by
      ext y <;> rfl
    have sO : HasFDerivAt (fun y : aiB iota T => R (w, y))
        ((fderiv ℝ R (w, F)).comp
          (ContinuousLinearMap.inr ℝ (State iota) (aiB iota T))) F := by
      simpa only [Function.comp_def, hprod, id_eq] using
        (hR.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt.comp F
          ((hasFDerivAt_const w F).prodMk (hasFDerivAt_id F))
    apply (sO.le_of_lip' kYv ?_).trans_lt c9b
    filter_upwards [Metric.closedBall_mem_nhds_of_mem
      (show F ∈ Metric.ball (0 : aiB iota T) r by simpa using d5s)] with y hy
    exact kYx y F (by simpa using hy) d5s.le
  obtain ⟨V0, _, hV0⟩ := jpN lambda hT.le
  let X := State iota × aiB iota T
  let W : X →L[ℝ] bLr iota T :=
    V0.comp (ContinuousLinearMap.fst ℝ (State iota) (aiB iota T)) +
      (c89 hT.le lambda).comp
        (ContinuousLinearMap.snd ℝ (State iota) (aiB iota T))
  have hW (z : X) (t : Icc (0 : ℝ) T) :
      W z t = avR lambda z.1 hT.le z.2 t := by
    change V0 z.1 t + bSt hT.le lambda z.2 t = _
    rw [hV0]
    rfl
  let Z : X × Icc (0 : ℝ) T → ℝ × State iota :=
    fun p => ((p.2 : ℝ), W p.1 p.2)
  have hZ : Qc Z :=
    (continuous_subtype_val.comp continuous_snd).prodMk
      (continuous_eval.comp ((W.continuous.comp continuous_fst).prodMk continuous_snd))
  let Omega : Set X := {z | ∀ t : Icc (0 : ℝ) T,
    ((t : ℝ), avR lambda z.1 hT.le z.2 t) ∈ O}
  have aoV : IsOpen Omega := by
    apply Metric.isOpen_iff.mpr
    intro z hzO
    obtain ⟨eps, oQ, iJ⟩ := jp7 (x0 := z) hZ hO
      (fun t => by simpa only [Z, hW] using hzO t)
    refine ⟨eps, oQ, ?_⟩
    intro y hy t
    simpa only [Z, hW] using iJ y hy t
  have kYw : Qt ℝ ∞ R Omega := by
    intro z hzO
    exact (ogw lambda hT.le M G Q R
      hrep z.1 z.2 hO hzO hext).contDiffWithinAt
  obtain ⟨U, V, u, hU, hwU, hV, hwV, huw, hu, hueq, hunique⟩ :=
    tII R aoV lU kYw bfi hpartial
  refine ⟨T, hT, eLt.trans (hXy.trans kYt), dzh, F, u, U, V,
    bxR.trans_le (by gcongr), hU, hwU, hV, hwV, huw, hu, ?_, ?_, ?_, ?_, ?_⟩
  · have abf : (fun w' => avR lambda w' hT.le (u w')) =
        fun w' => V0 w' + c89 hT.le lambda (u w') := by
      funext w'
      apply ContinuousMap.ext
      intro t
      change aKK lambda (t : ℝ).toNNReal w' + bSt hT.le lambda (u w') t = _
      rw [ContinuousMap.add_apply, hV0]
      rfl
    rw [abf]
    exact V0.contDiff.contDiffOn.add
      ((c89 hT.le lambda).contDiff.comp_contDiffOn hu)
  · intro w' hw' t
    exact (hueq w' hw').1 t
  · intro w' hw'
    have h := hrep w' (u w')
    rw [(hueq w' hw').2] at h
    exact h
  · intro z hzV
    refine Iff.trans ⟨?_, ?_⟩ (hunique z hzV)
    · intro heq
      apply Lp.ext
      filter_upwards [hrep z.1 z.2, heq, ae_restrict_mem measurableSet_Ioc] with t h1 h2 ht
      exact (h1 ⟨ht.1.le, ht.2⟩).trans (h2 ⟨ht.1.le, ht.2⟩).symm
    · intro heq
      have h := hrep z.1 z.2
      rw [heq] at h
      exact h
  · intro t
    have yT : Real.sqrt T ≤ 1 := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt dzh
    apply ((dOA lambda w hT.le F).2.2.1 t).trans_lt
    calc
      (Real.sqrt T + 1) * ‖F‖ ≤ 2 * ‖F‖ := by gcongr; linarith only [yT]
      _ < c9a := by linarith only [bxR, kYu]
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter PoincareMT.amv
open scoped Manifold ContDiff Topology
universe u v w
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b L : ℝ} [Fact (0 < L)]
  {Z : Type w} [Qb Z] [CompactSpace Z]
local notation "W" => EuclideanSpace ℝ ι
local notation "S" => State ((ℤ × Fin 2) × ι)
theorem oe3
    (F : bY n M (Icc a b))
    {e : M → W} (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) {ρ : W → M}
    (hρ : ContMDiffOn 𝓘(ℝ, W) (𝓡 n) ∞ ρ U)
    (Vn : ℕ → C(Z, S)) (V : C(Z, S))
    (hV : Tendsto Vn atTop (𝓝 V)) :
    let E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm
    let jet := fun (v : S) (x : AddCircle L) =>
      (E (akB (L := L) 1 0 (by omega) v x),
        E (akB (L := L) 1 1 (by omega) v x))
    let Ω : Set (W × W) :=
      {z | z.1 ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1 z.2 ≠ 0}
    (∀ j z x, jet (Vn j z) x ∈ Ω) →
    (∀ z x, jet (V z) x ∈ Ω) →
    ∃ K : Set (W × W), IsCompact K ∧ K ⊆ Ω ∧
      (∀ z x, jet (V z) x ∈ K) ∧
      (∀ j z x, jet (Vn j z) x ∈ K) ∧
      ∃ mu Lambda : ℝ, 0 < mu ∧ 0 < Lambda ∧
        ∃ L_A L_B L_D : NNReal,
          (∀ t ∈ Icc a b, ∀ z ∈ K,
            mu ≤ awC F ρ t z.1 z.2 ∧
              awC F ρ t z.1 z.2 ≤ Lambda) ∧
          (∀ t ∈ Icc a b, LipschitzOnWith L_A
            (fun z : W × W => awC F ρ t z.1 z.2) K) ∧
          (∀ t ∈ Icc a b, LipschitzOnWith L_B
            (fun z : W × W => aHn F e ρ t z.1 z.2) K) ∧
          (∀ t ∈ Icc a b, LipschitzOnWith L_D (fun z : W × W =>
            epE (e ∘ ρ) (awC F ρ)
              (aHn F e ρ) t z.1 z.2) K) := by
  classical
  dsimp only
  let E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm
  let jet := fun (v : S) (x : AddCircle L) =>
    (E (akB (L := L) 1 0 (by omega) v x),
      E (akB (L := L) 1 1 (by omega) v x))
  let Ω : Set (W × W) :=
    {z | z.1 ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1 z.2 ≠ 0}
  intro kXH anG
  let P : Set C(Z, S) := insert V (range Vn)
  let A : Set ((C(Z, S) × Z) × AddCircle L) := (P ×ˢ univ) ×ˢ univ
  let J : (C(Z, S) × Z) × AddCircle L → W × W :=
    fun z => jet (z.1.1 z.1.2) z.2
  have heval : Continuous (fun z : (C(Z, S) × Z) × AddCircle L => z.1.1 z.1.2) :=
    continuous_eval.comp continuous_fst
  have hD0 : Continuous (fun z : (C(Z, S) × Z) × AddCircle L =>
      akB (L := L) 1 0 (by omega) (z.1.1 z.1.2)) :=
    (akB                    (L := L) 1 0 (by omega)).continuous.comp heval
  have hD1 : Continuous (fun z : (C(Z, S) × Z) × AddCircle L =>
      akB (L := L) 1 1 (by omega) (z.1.1 z.1.2)) :=
    (akB                    (L := L) 1 1 (by omega)).continuous.comp heval
  have hJ : Continuous J :=
    (E.continuous.comp (continuous_eval.comp (hD0.prodMk continuous_snd))).prodMk
      (E.continuous.comp (continuous_eval.comp (hD1.prodMk continuous_snd)))
  have hA : IsCompact A := (hV.isCompact_insert_range.prod isCompact_univ).prod isCompact_univ
  let K := J '' A
  have hK : IsCompact K := hA.image hJ
  have hsub : K ⊆ Ω := by
    rintro q ⟨⟨⟨v, z⟩, x⟩, hv, rfl⟩
    rcases hv.1.1 with rfl | ⟨j, rfl⟩
    · exact anG z x
    · exact kXH j z x
  refine ⟨K, hK, hsub, ?_, ?_, oe4 F he hU hρ hK hsub⟩
  · intro z x
    exact ⟨((V, z), x), ⟨⟨mem_insert _ _, mem_univ _⟩, mem_univ _⟩, rfl⟩
  · intro j z x
    exact ⟨((Vn j, z), x),
      ⟨⟨mem_insert_of_mem _ (mem_range_self j), mem_univ _⟩, mem_univ _⟩, rfl⟩
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped ContDiff
namespace PoincareMT.u9
open amv
theorem ofa
    {L : ℝ} [Fact (0 < L)] {ι : Type*} [Fintype ι] {T : ℝ} (hT : 0 ≤ T)
    (w : State ((ℤ × Fin 2) × ι)) (F : aiB ((ℤ × Fin 2) × ι) T) :
    let lambda := fun p : (ℤ × Fin 2) × ι => aTn L p.1
    let V := avR lambda w hT F
    ContDiffAt ℝ ∞ (fun s : ℝ => avR lambda
      (arK (L := L) s w) hT
      ((arK (L := L) s).compLpL 2 (aeL T) F)) 0 →
    (∀ t : Icc (0 : ℝ) T, ContDiff ℝ ∞ (fun x : ℝ =>
      akB (L := L) 1 0 (by omega) (V t) (x : AddCircle L))) ∧
      ∀ k : ℕ, ∃ J : C(Icc (0 : ℝ) T, C(AddCircle L, ι → ℝ)),
        ∀ (t : Icc (0 : ℝ) T) (x : ℝ),
          iteratedDeriv k (fun y : ℝ =>
            akB (L := L) 1 0 (by omega) (V t) (y : AddCircle L)) x =
              J t (x : AddCircle L) := by
  dsimp only
  intro amZ
  let lambda := fun p : (ℤ × Fin 2) × ι => aTn L p.1
  let V := avR lambda w hT F
  let U := fun s : ℝ => avR lambda
    (arK (L := L) s w) hT
    ((arK (L := L) s).compLpL 2 (aeL T) F)
  let D := akB (L := L) (ι := ι) 1 0 (by omega)
  let P : C(Icc (0 : ℝ) T, State ((ℤ × Fin 2) × ι)) →L[ℝ]
      C(Icc (0 : ℝ) T, C(AddCircle L, ι → ℝ)) :=
    D.compLeftContinuous ℝ (Icc (0 : ℝ) T)
  have hP : ContDiff ℝ ∞
      (fun v : C(Icc (0 : ℝ) T, State ((ℤ × Fin 2) × ι)) => P v) := by
    exact hV6 (Icc (0 : ℝ) T)
      ⟨D, D.continuous⟩ D.contDiff
  have tEc : ContDiffAt ℝ ∞ U 0 := amZ
  have hcomp := hP.contDiffAt.comp 0 tEc
  have hU : ContDiffAt ℝ ∞ (fun s : ℝ => P (U s)) 0 := hcomp
  apply tEd (P V) (fun s => P (U s)) hU
  intro s t x
  have htrace : U s t = arK (L := L) s (V t) :=
    kXP (L := L) hT w F s t
  change D (U s t) x = D (V t) (x - (s : AddCircle L))
  rw [htrace]
  change akB (L := L) 1 0 (by omega)
    (arK (L := L) s (V t)) x = _
  rw [ofr]
  rfl
end PoincareMT.u9
end
section
open Set
open scoped Manifold ContDiff RealInnerProductSpace
universe u v
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
local notation "G" => ℝ × (W × W)
theorem tKm (F : bY n M (Icc a b))
    {V : Set W} (hV : IsOpen V) {ρ : W → M}
    (hρ : Qe 𝓘(ℝ, W) (𝓡 n) ∞ ρ V)
    {r : ℝ → W} (hr : Qj ℝ ∞ r) :
    IsOpen {z : G | r z.1 + z.2.1 ∈ V ∧
      mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (r z.1 + z.2.1) (deriv r z.1 + z.2.2) ≠ 0 ∧
      ⟪deriv r z.1 + z.2.2, deriv r z.1⟫ ≠ 0} := by
  have hr₁ := (contDiff_infty_iff_deriv.mp hr).2
  have hC : Qc (fun z : G => r z.1 + z.2.1) :=
    (hr.continuous.comp continuous_fst).add continuous_snd.fst
  have hX : Qc (fun z : G => deriv r z.1 + z.2.2) :=
    (hr₁.continuous.comp continuous_fst).add continuous_snd.snd
  have hd : Qc (fun z : G => ⟪deriv r z.1 + z.2.2, deriv r z.1⟫) :=
    hX.inner (hr₁.continuous.comp continuous_fst)
  have hopen := ((fcN F hV hρ).preimage (hC.prodMk hX)).inter
    (isOpen_ne_fun (g := fun _ => (0 : ℝ)) hd continuous_const)
  convert hopen using 1
  ext z
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, and_assoc]
theorem oiC (F : bY n M (Icc a b))
    {e : M → W} (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {V : Set W} (hV : IsOpen V) {ρ : W → M}
    (hρ : ContMDiffOn 𝓘(ℝ, W) (𝓡 n) ∞ ρ V)
    {r : ℝ → W} (hr : ContDiff ℝ ∞ r) :
    let Ω : Set G := {z | r z.1 + z.2.1 ∈ V ∧
      mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (r z.1 + z.2.1) (deriv r z.1 + z.2.2) ≠ 0 ∧
      ⟪deriv r z.1 + z.2.2, deriv r z.1⟫ ≠ 0}
    let A : ℝ × G → ℝ := fun z => awC F ρ z.1
      (r z.2.1 + z.2.2.1) (deriv r z.2.1 + z.2.2.2)
    let B : ℝ × G → W := fun z => dzq (A z)
      (aHn F e ρ z.1 (r z.2.1 + z.2.2.1) (deriv r z.2.1 + z.2.2.2))
      (deriv r z.2.1) (deriv (deriv r) z.2.1) (deriv (deriv (deriv r)) z.2.1)
      z.2.2.1 z.2.2.2
    ContDiffOn ℝ ∞ A (Icc a b ×ˢ Ω) ∧ ContDiffOn ℝ ∞ B (Icc a b ×ˢ Ω) ∧
      ∀ t z, z ∈ Ω → 0 < A (t, z) := by
  let Ω : Set G := {z | r z.1 + z.2.1 ∈ V ∧
    mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (r z.1 + z.2.1) (deriv r z.1 + z.2.2) ≠ 0 ∧
    ⟪deriv r z.1 + z.2.2, deriv r z.1⟫ ≠ 0}
  let A : ℝ × G → ℝ := fun z => awC F ρ z.1
    (r z.2.1 + z.2.2.1) (deriv r z.2.1 + z.2.2.2)
  let B₀ : ℝ × G → W := fun z => aHn F e ρ z.1
    (r z.2.1 + z.2.2.1) (deriv r z.2.1 + z.2.2.2)
  let B : ℝ × G → W := fun z => dzq (A z) (B₀ z)
    (deriv r z.2.1) (deriv (deriv r) z.2.1) (deriv (deriv (deriv r)) z.2.1)
    z.2.2.1 z.2.2.2
  change ContDiffOn ℝ ∞ A (Icc a b ×ˢ Ω) ∧ ContDiffOn ℝ ∞ B (Icc a b ×ˢ Ω) ∧
    ∀ t z, z ∈ Ω → 0 < A (t, z)
  have hr₁ := (contDiff_infty_iff_deriv.mp hr).2
  have hr₂ := (contDiff_infty_iff_deriv.mp hr₁).2
  have hr₃ := (contDiff_infty_iff_deriv.mp hr₂).2
  have hy : ContDiff ℝ ∞ (fun z : ℝ × G => z.2.1) := contDiff_snd.fst
  have hu : ContDiff ℝ ∞ (fun z : ℝ × G => z.2.2.1) := contDiff_snd.snd.fst
  have hp : ContDiff ℝ ∞ (fun z : ℝ × G => z.2.2.2) := contDiff_snd.snd.snd
  have hC : ContDiff ℝ ∞ (fun z : ℝ × G => r z.2.1 + z.2.2.1) :=
    (hr.comp hy).add hu
  have hX : ContDiff ℝ ∞ (fun z : ℝ × G => deriv r z.2.1 + z.2.2.2) :=
    (hr₁.comp hy).add hp
  have u7 : ContDiff ℝ ∞ (fun z : ℝ × G =>
      ((z.1, r z.2.1 + z.2.2.1), deriv r z.2.1 + z.2.2.2)) :=
    (contDiff_fst.prodMk hC).prodMk hX
  obtain ⟨d5m, dzf, hpos⟩ := d5k F he hV hρ
  have fc4 := d5m.comp (s := Icc a b ×ˢ Ω) u7.contDiffOn
    (fun _ hz => ⟨hz.1, hz.2.1, hz.2.2.1⟩)
  have hA : ContDiffOn ℝ ∞ A (Icc a b ×ˢ Ω) := fc4
  have fIp := dzf.comp (s := Icc a b ×ˢ Ω) u7.contDiffOn
    (fun _ hz => ⟨hz.1, hz.2.1, hz.2.2.1⟩)
  have hB₀ : ContDiffOn ℝ ∞ B₀ (Icc a b ×ˢ Ω) := fIp
  have kZW : ContDiffOn ℝ ∞ (fun z : ℝ × G => deriv r z.2.1) (Icc a b ×ˢ Ω) :=
    (hr₁.comp hy).contDiffOn
  have kZX : ContDiffOn ℝ ∞ (fun z : ℝ × G => deriv (deriv r) z.2.1)
      (Icc a b ×ˢ Ω) := (hr₂.comp hy).contDiffOn
  have tKn : ContDiffOn ℝ ∞ (fun z : ℝ × G => deriv (deriv (deriv r)) z.2.1)
      (Icc a b ×ˢ Ω) := (hr₃.comp hy).contDiffOn
  have hu' := hu.contDiffOn (s := Icc a b ×ˢ Ω)
  have hp' := hp.contDiffOn (s := Icc a b ×ˢ Ω)
  have hX' := hX.contDiffOn (s := Icc a b ×ˢ Ω)
  have hnum : ContDiffOn ℝ ∞ (fun z : ℝ × G =>
      -(A z * (⟪deriv (deriv r) z.2.1, deriv r z.2.1⟫ -
        2 * ⟪z.2.2.2, deriv (deriv r) z.2.1⟫ -
        ⟪z.2.2.1, deriv (deriv (deriv r)) z.2.1⟫) + ⟪B₀ z, deriv r z.2.1⟫))
      (Icc a b ×ˢ Ω) :=
    ((hA.mul (((kZX.inner ℝ kZW).sub (contDiffOn_const.mul (hp'.inner ℝ kZX))).sub
      (hu'.inner ℝ tKn))).add (hB₀.inner ℝ kZW)).neg
  have hquot := hnum.div (hX'.inner ℝ kZW) (fun z hz => hz.2.2.2)
  have hB : ContDiffOn ℝ ∞ B (Icc a b ×ˢ Ω) :=
    ((hA.smul kZX).add hB₀).add (hquot.smul hX')
  exact ⟨hA, hB, fun t z hz => hpos t _ hz.1 _ hz.2.1⟩
theorem tKo (F : bY n M (Icc a b))
    {e : M → W} (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {V : Set W} (hV : IsOpen V) {ρ : W → M}
    (hρ : ContMDiffOn 𝓘(ℝ, W) (𝓡 n) ∞ ρ V)
    {r : ℝ → W} (hr : ContDiff ℝ ∞ r) {K : Set G} (hK : IsCompact K)
    (hsub : K ⊆ {z : G | r z.1 + z.2.1 ∈ V ∧
      mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (r z.1 + z.2.1) (deriv r z.1 + z.2.2) ≠ 0 ∧
      ⟪deriv r z.1 + z.2.2, deriv r z.1⟫ ≠ 0}) :
    let A : ℝ × G → ℝ := fun z => awC F ρ z.1
      (r z.2.1 + z.2.2.1) (deriv r z.2.1 + z.2.2.2)
    let B : ℝ × G → W := fun z => dzq (A z)
      (aHn F e ρ z.1 (r z.2.1 + z.2.2.1) (deriv r z.2.1 + z.2.2.2))
      (deriv r z.2.1) (deriv (deriv r) z.2.1) (deriv (deriv (deriv r)) z.2.1)
      z.2.2.1 z.2.2.2
    ∃ mu Lambda : ℝ, 0 < mu ∧ 0 < Lambda ∧ ∃ L_A L_B : NNReal,
      (∀ t ∈ Icc a b, ∀ z ∈ K, mu ≤ A (t, z) ∧ A (t, z) ≤ Lambda) ∧
      (∀ t ∈ Icc a b, LipschitzOnWith L_A (fun z => A (t, z)) K) ∧
      (∀ t ∈ Icc a b, LipschitzOnWith L_B (fun z => B (t, z)) K) := by
  let Ω : Set G := {z | r z.1 + z.2.1 ∈ V ∧
    mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (r z.1 + z.2.1) (deriv r z.1 + z.2.2) ≠ 0 ∧
    ⟪deriv r z.1 + z.2.2, deriv r z.1⟫ ≠ 0}
  let A : ℝ × G → ℝ := fun z => awC F ρ z.1
    (r z.2.1 + z.2.2.1) (deriv r z.2.1 + z.2.2.2)
  let B : ℝ × G → W := fun z => dzq (A z)
    (aHn F e ρ z.1 (r z.2.1 + z.2.2.1) (deriv r z.2.1 + z.2.2.2))
    (deriv r z.2.1) (deriv (deriv r) z.2.1) (deriv (deriv (deriv r)) z.2.1)
    z.2.2.1 z.2.2.2
  change ∃ mu Lambda : ℝ, 0 < mu ∧ 0 < Lambda ∧ ∃ L_A L_B : NNReal,
    (∀ t ∈ Icc a b, ∀ z ∈ K, mu ≤ A (t, z) ∧ A (t, z) ≤ Lambda) ∧
    (∀ t ∈ Icc a b, LipschitzOnWith L_A (fun z => A (t, z)) K) ∧
    (∀ t ∈ Icc a b, LipschitzOnWith L_B (fun z => B (t, z)) K)
  have hΩ : IsOpen Ω := tKm F hV hρ hr
  obtain ⟨hA, hB, hpos⟩ := oiC F he hV hρ hr
  have hcompact : IsCompact (Icc a b ×ˢ K) := isCompact_Icc.prod hK
  have hKU : Icc a b ×ˢ K ⊆ Icc a b ×ˢ Ω := fun _ hz => ⟨hz.1, hsub hz.2⟩
  obtain ⟨L_A, hLA⟩ := hZ3 (convex_Icc a b) hΩ
    (hA.of_le (by simp)) hcompact hKU
  obtain ⟨L_B, hLB⟩ := hZ3 (convex_Icc a b) hΩ
    (hB.of_le (by simp)) hcompact hKU
  have hbounds : ∃ mu Lambda : ℝ, 0 < mu ∧ 0 < Lambda ∧
      ∀ z ∈ Icc a b ×ˢ K, mu ≤ A z ∧ A z ≤ Lambda := by
    by_cases hne : (Icc a b ×ˢ K).Nonempty
    · obtain ⟨jqm, hA7, hmin⟩ := hcompact.exists_isMinOn hne (hA.mono hKU).continuousOn
      obtain ⟨fIq, dkw, hmax⟩ := hcompact.exists_isMaxOn hne (hA.mono hKU).continuousOn
      exact ⟨A jqm, A fIq, hpos _ _ (hsub hA7.2), hpos _ _ (hsub dkw.2),
        fun _ hz => ⟨hmin hz, hmax hz⟩⟩
    · exact ⟨1, 1, zero_lt_one, zero_lt_one, fun z hz => (hne ⟨z, hz⟩).elim⟩
  obtain ⟨mu, Lambda, hmu, aA9, hbounds⟩ := hbounds
  have hdist (t : ℝ) (z w : G) : dist (t, z) (t, w) = dist z w := by
    change max (dist t t) (dist z w) = dist z w
    simp only [dist_self, max_eq_right dist_nonneg]
  refine ⟨mu, Lambda, hmu, aA9, L_A, L_B,
    (fun t ht z hz => hbounds (t, z) ⟨ht, hz⟩), ?_, ?_⟩
  · intro t ht
    apply LipschitzOnWith.of_dist_le_mul
    intro z hz w hw
    simpa only [hdist] using hLA.dist_le_mul (t, z) ⟨ht, hz⟩ (t, w) ⟨ht, hw⟩
  · intro t ht
    apply LipschitzOnWith.of_dist_le_mul
    intro z hz w hw
    simpa only [hdist] using hLB.dist_le_mul (t, z) ⟨ht, hz⟩ (t, w) ⟨ht, hw⟩
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b T : ℝ}
theorem tM3 (F : bY n M (Icc a b))
    (hlocal : b46 F) (c : ℝ → ℝ → M)
    (hc : akG F c (Icc a T)) (hT : a < T) {K0 K1 K2 : ℝ}
    (af6 : awg F K0 K1 K2) :
    ∃ L : ℝ, ∀ t ∈ Ioo a T, ∀ x,
      -K2 ≤ abB F c t x + ajm F c t x ∧
        abB F c t x + ajm F c t x ≤ L := by
  have hcompact : Qs (Icc (0 : ℝ) c9 ×ˢ Icc a T) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨Q, hQ⟩ := hcompact.bddAbove_image
    ((h1Y F c hc hT).mono
      (Set.prod_mono (subset_univ _) Subset.rfl))
  refine ⟨Q + K2, fun t ht x => ?_⟩
  have ht' := Ioo_subset_Icc_self ht
  have hS := (k0B F c hc ht' x).le
  have m5 := abs_le.mp
    (af6.e4 t (hc.aIH ht') (c x t) _ _ hS hS)
  change -K2 ≤ ajm F c t x ∧ ajm F c t x ≤ K2 at m5
  have acn : abB F c t x ≤ Q := by
    obtain ⟨y, hy, hxy⟩ :=
      (k0C F c hc hlocal hT ht').exists_mem_Ico₀
        (by unfold c9; positivity) x
    rw [hxy]
    exact hQ ⟨(y, t), ⟨Ico_subset_Icc_self hy, ht'⟩, rfl⟩
  have hnonneg := oY.bOJ F c t x
  constructor <;> linarith
theorem jq4 {F : bY n M (Icc a b)} {circumference : ℝ}
    (P : oY.ac5 F circumference) (hlocal : b46 P.flow)
    (c : ℝ → ℝ → P.charts.Point) (hc : akG P.flow c (Icc a T))
    (hT : a < T) {K0 K1 K2 : ℝ}
    (af6 : awg P.flow K0 K1 K2)
    {m : ℝ} (hm : 0 ≤ m) (oC : ∀ x, m ≤ aoD P c a x) :
    ∀ t ∈ Icc a T, ∀ x,
      m * Real.exp (-K2 * (t - a)) ≤ aoD P c t x := by
  let := P.charts.chartedSpace
  obtain ⟨L, hL⟩ := tM3 P.flow hlocal c hc hT af6
  have hEq := h1X P hlocal af6 c hc hT
  have hw (t : ℝ) (ht : t ∈ Ioo a T) :
      Qj ℝ 1 (fun x => (oc P.flow c t x)⁻¹) :=
    ((jq3 P.flow c hc hlocal ht).1).inv
      (fun x => (h1W P.flow c hc (Ioo_subset_Icc_self ht) x).ne')
  have hu' (t : ℝ) (ht : t ∈ Ioo a T) : Qj ℝ 1 (deriv (aoD P c t)) :=
    (k0A P hlocal c hc ht).deriv'
  have h := Poincare.acI.tMF
    (F := fun x t => aoD P c t x)
    (w := fun x t => (oc P.flow c t x)⁻¹) (B := fun _ _ => 0)
    (C := fun x t => abB P.flow c t x + ajm P.flow c t x)
    (p := c9) (K := K2) (L := L) (m := m)
    (by unfold c9; positivity) hT hm (jq5 P c hc hT)
    (fun t ht => jq2 P c hc ht)
    (fun x t ht => hEq.evolution t ht x)
    (fun x t ht => (hw t ht).differentiable (by norm_num) x)
    (fun x t ht => (hu' t ht).differentiable (by norm_num) x)
    (fun x t ht => (hL t ht x).1) (fun x t ht => (hL t ht x).2)
    (fun x t _ => by
      simp only [am2, ab4, zero_mul, add_zero]
      exact le_rfl) oC
  exact fun t ht x => h x t ht
theorem ojv {F : bY n M (Icc a b)} {circumference : ℝ}
    (P : oY.ac5 F circumference) (hlocal : b46 P.flow)
    (c : ℝ → ℝ → P.charts.Point) (hc : akG P.flow c (Icc a T))
    (hT : a < T) {K0 K1 K2 : ℝ}
    (af6 : awg P.flow K0 K1 K2)
    (a0y : aKM P (fun x => c x a) a) :
    ∀ t ∈ Icc a T, aKM P (fun x => c x t) t := by
  have hp : 0 < c9 := by unfold c9; positivity
  have hcont : Qc (aoD P c a) :=
    (jq5 P c hc hT).comp_continuous
      (continuous_id.prodMk continuous_const) (fun _ => ⟨mem_univ _, le_rfl, hT.le⟩)
  obtain ⟨x0, _, hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc (0 : ℝ) c9).Nonempty from ⟨0, le_rfl, hp.le⟩)
    hcont.continuousOn
  have hm : 0 < aoD P c a x0 := (jq6 P c a).mp a0y x0
  have oC : ∀ x, aoD P c a x0 ≤ aoD P c a x := by
    intro x
    obtain ⟨y, hy, hxy⟩ := (jq2 P c hc ⟨le_rfl, hT.le⟩).exists_mem_Ico₀ hp x
    rw [hxy]
    exact hmin (Ico_subset_Icc_self hy)
  have jG := jq4 P hlocal c hc hT af6 hm.le oC
  intro t ht
  rw [jq6]
  intro x
  exact (mul_pos hm (Real.exp_pos _)).trans_le (jG t ht x)
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle
universe u
theorem PoincareMT.bY.lHw
    {n : ℕ} {M : Type u} [Qb M] [T3Space M]
    [SecondCountableTopology M] [ConnectedSpace M] [NoncompactSpace M]
    [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
    (hC : PoincareMT.ai0.{u})
    (F : PoincareMT.bY n M (Iic 0))
    (hcomplete : ∀ t ≤ 0, PoincareMT.mC (F.metric t))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (_hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K) :
    ∀ t ≤ 0, ∀ x : M, ∀ v : Qf (𝓡 n) x,
      ∃ dR : ℝ,
        HasDerivWithinAt (fun s => (F.connection s).aF x) dR (Iic 0) t ∧
        0 ≤ dR + 2 * mvfderiv (𝓡 n) (F.connection t).aF x v +
          2 * (F.connection t).e4 x v v := by
  exact Poincare.bY.ad8.wmL
    hC F hcomplete yZ hbound
end
