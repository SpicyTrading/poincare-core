/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import PoincareCore.Part284
import PoincareCore.Part285
import PoincareCore.Part286
local notation:max "Qa" => TopologicalSpace
local notation:max "Qb" => EuclideanSpace
local notation:max "Qc" => TangentSpace
local notation:max "Qd" => ContDiffAt
local notation:max "Qe" => ChartedSpace
local notation:max "Qf" => ContMDiffOn
local notation:max "Qg" => IsManifold
local notation:max "Qh" => NormedAddCommGroup
local notation:max "Qi" => ContinuousOn
local notation:max "Qj" => IsCompact
local notation:max "Qk" => ConnectedSpace
local notation:max "Ql" => ContDiffOn
local notation:max "Qm" => NormedSpace
local notation:max "Qn" => ContDiff
local notation:max "Qo" => ContMDiff
local notation:max "Qp" => HasDerivWithinAt
local notation:max "Qq" => MeasurableSpace
local notation:max "Qr" => OpenPartialHomeomorph
local notation:max "Qs" => Diffeomorph
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set Filter Metric
open scoped Manifold ContDiff Bundle BigOperators Topology
universe u
namespace PoincareMT.nF.iG
open PoincareMT.aaI
open PoincareMT.abq
open PoincareMT.aO
abbrev aLo := Qb ℝ (Fin 3)
variable {M : Type u} [Qa M]
  [Qe (Qb ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M]
private theorem viB
    {g : RiemannianMetric 3 M} {epsilon : ℝ}
    (N : amn g epsilon)
    {e : aLo → N.model.carrier} {R : ℝ}
    (_hR : 0 < R)
    (he : Qf (𝓡 3) (𝓡 3) ∞ e (ball 0 R)) :
    Ql ℝ ∞ (N.afY.c7 e) (ball 0 R) := by
  intro y hy
  exact (N.afY.aii
    (he.contMDiffAt (isOpen_ball.mem_nhds hy))).contDiffWithinAt
private theorem viC
    {g : RiemannianMetric 3 M} {epsilon : ℝ}
    (N : amn g epsilon)
    {e : aLo → N.model.carrier} {R : ℝ}
    (_he : Qf (𝓡 3) (𝓡 3) ∞ e (ball 0 R))
    (hi : ∀ x ∈ ball 0 R,
      (mfderiv (𝓡 3) (𝓡 3) e x).IsInvertible) :
    ∀ y ∈ ball 0 R, ∀ v, v ≠ 0 →
      0 < N.afY.c7 e y v v := by
  intro y hy v hv
  apply N.afY.pos (e y)
  intro hz
  apply hv
  apply (hi y hy).injective
  rw [map_zero]
  convert! hz using 1
private theorem viD
    {g : RiemannianMetric 3 M} {epsilon : ℝ}
    (N : amn g epsilon)
    (e : aLo → N.model.carrier) :
    ∀ y v w, N.afY.c7 e y v w =
      N.afY.c7 e y w v := by
  intro y v w
  change N.afY.inner (e y)
      (mfderiv (𝓡 3) (𝓡 3) e y v)
      (mfderiv (𝓡 3) (𝓡 3) e y w) =
    N.afY.inner (e y)
      (mfderiv (𝓡 3) (𝓡 3) e y w)
      (mfderiv (𝓡 3) (𝓡 3) e y v)
  exact N.afY.symm (e y) _ _
private theorem oTF
    {g : RiemannianMetric 3 M} {epsilon : ℝ}
    (N : amn g epsilon)
    {r s R : ℝ} (hr : 0 < r) (hrs : r < s) (hsR : s < R)
    (e : aLo → N.model.carrier)
    (he : Qf (𝓡 3) (𝓡 3) ∞ e (ball 0 R))
    (hi : ∀ x ∈ ball 0 R,
      (mfderiv (𝓡 3) (𝓡 3) e x).IsInvertible)
    (afr : ∀ x ∈ ball 0 R, ∀ w,
      N.afY.c7 e x x w = inner ℝ x w) :
    ∃ (gE : RiemannianMetric 3 aLo),
      (∀ y ∈ closedBall (0 : aLo) r,
        gE.jd y = N.afY.c7 e y) ∧
      (∀ y w, gE.jd y y w = inner ℝ y w) := by
  have hR : 0 < R := hr.trans (hrs.trans hsR)
  have hB := viB N hR he
  have hsymm : ∀ x ∈ ball (0 : aLo) R, ∀ v w,
      N.afY.c7 e x v w =
        N.afY.c7 e x w v := by
    intro x _hx v w
    exact viD N e x v w
  have hpos := viC N he hi
  obtain ⟨gE, _DE, ⟨heq, ePS⟩⟩ :=
    fa2 hr hrs hsR
      (N.afY.c7 e) hB hsymm hpos afr
  exact ⟨gE, heq, ePS⟩
private theorem viE
    {g : RiemannianMetric 3 M} {epsilon : ℝ}
    (N : amn g epsilon)
    {r : ℝ} (hr : 0 < r)
    (e : aLo → N.model.carrier)
    {gE : RiemannianMetric 3 aLo} (DE : aO gE)
    (heq : ∀ y ∈ closedBall (0 : aLo) r,
      gE.jd y = N.afY.c7 e y) :
    (fun y => DE.gqG 0 y 2) =ᶠ[𝓝 (0 : aLo)]
      fhl (N.afY.c7 e) := by
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with y hy
  have hlocal : gE.jd =ᶠ[𝓝 y]
      N.afY.c7 e := by
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    exact heq z (mem_closedBall.mpr (le_of_lt (mem_ball.mp hz)))
  have hder : fderiv ℝ gE.jd y =
      fderiv ℝ (N.afY.c7 e) y :=
    hlocal.fderiv_eq
  have hcoeff : gE.jd y =
      N.afY.c7 e y := hlocal.self_of_nhds
  have hΓ : DE.bZ4 0 y =
      aaZ (N.afY.c7 e) y := by
    rw [DE.gog]
    unfold aaZ
    rw [hcoeff, hder]
  apply ContinuousLinearMap.ext
  intro T
  apply ContinuousLinearMap.ext
  intro U
  apply aei.ext
  intro a
  simp only [hOh,
    oTG,
    fhm, hΓ,
    PoincareMT.aei.eKZ]
theorem viF
    {g : RiemannianMetric 3 M} {epsilon : ℝ}
    (N : amn g epsilon)
    {r s R : ℝ} (hr : 0 < r) (hrs : r < s) (hsR : s < R)
    (e : aLo → N.model.carrier)
    (he : Qf (𝓡 3) (𝓡 3) ∞ e (ball 0 R))
    (hi : ∀ x ∈ ball 0 R,
      (mfderiv (𝓡 3) (𝓡 3) e x).IsInvertible)
    (hcenter : ∀ v w,
      N.afY.c7 e 0 v w = inner ℝ v w)
    (afr : ∀ x ∈ ball 0 R, ∀ w,
      N.afY.c7 e x x w = inner ℝ x w)
    (horder : 2 ≤ ⌊epsilon⁻¹⌋₊) :
    ∃ (B : aLo → aaT 3)
      (gE : RiemannianMetric 3 aLo) (DE : aO gE),
      Qn ℝ ∞ B ∧
      (B =ᶠ[𝓝 (0 : aLo)] c08 N e) ∧
      vX
        (fun (y : aLo)
          (v : Fin 2 → Qc (𝓡 3) y) => B y (v 0) (v 1)) ∧
      (∀ y ∈ closedBall (0 : aLo) r,
        gE.jd y = N.afY.c7 e y) ∧
      (∀ y w, gE.jd y y w = inner ℝ y w) ∧
      (∀ j ≤ 2,
        gE.acp
          (DE.aaC
            (fun (y : aLo)
              (v : Fin 2 → Qc (𝓡 3) y) => B y (v 0) (v 1)) j)
            (0 : aLo) ≤ epsilon) := by
  obtain ⟨B, hB, _hcompact, bnV, _hEq, _hEval, _hGerm⟩ :=
    oTE N hr hrs hsR e he
  obtain ⟨gE, ⟨heq, _hEgauss⟩⟩ :=
    oTF N hr hrs hsR e he hi afr
  let DE : aO gE := gE.a6k
  let S : r6 3 aLo 2 :=
    fun y v => B y (v 0) (v 1)
  have hU : IsOpen (ball (0 : aLo) r) := isOpen_ball
  have he' : Qf (𝓡 3) (𝓡 3) ∞ e (ball 0 r) :=
    he.mono (ball_subset_ball (le_of_lt (hrs.trans hsR)))
  have hi' : ∀ x ∈ ball 0 r,
      (mfderiv (𝓡 3) (𝓡 3) e x).IsInvertible := by
    intro x hx
    exact hi x (ball_subset_ball (le_of_lt (hrs.trans hsR)) hx)
  have d7 : ∀ y ∈ ball (0 : aLo) r, ∀ u v,
      gE.inner y u v = N.afY.inner (e y)
        (mfderiv (𝓡 3) (𝓡 3) e y u)
        (mfderiv (𝓡 3) (𝓡 3) e y v) := by
    intro y hy u v
    have hclosed : y ∈ closedBall (0 : aLo) r :=
      mem_closedBall.mpr (le_of_lt (mem_ball.mp hy))
    have hc := congrArg (fun K : aaT 3 => K u v) (heq y hclosed)
    change gE.inner y u v = N.afY.inner (e y)
      (mfderiv (𝓡 3) (𝓡 3) e y u)
      (mfderiv (𝓡 3) (𝓡 3) e y v) at hc
    exact hc
  have hST : ∀ y ∈ ball (0 : aLo) r, ∀ v,
      S y v = cRF N (e y)
        (fun i => mfderiv (𝓡 3) (𝓡 3) e y (v i)) := by
    intro y hy v
    exact _hEval y hy v
  have h0 : ∀ v w, gE.inner 0 v w = inner ℝ v w := by
    intro v w
    have hc := d7 0 (mem_ball_self hr) v w
    change gE.inner 0 v w = N.afY.c7 e 0 v w at hc
    rw [hcenter] at hc
    exact hc
  have cAn : B =ᶠ[𝓝 (0 : aLo)] c08 N e := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with y hy
    exact _hEq y (ball_subset_closedBall hy)
  refine ⟨B, gE, DE, hB, cAn, bnV, heq, _hEgauss, ?_⟩
  intro j hj
  have hj' : j ≤ 2 := hj
  have g76 :
      gE.acp (DE.aaC S j) 0 =
        N.afY.acp
          (N.aCP.aaC
            (cRF N) j) (e 0) := by
    obtain ⟨e0, he0⟩ := hi' 0 (mem_ball_self hr)
    have dbo (v : Qc (𝓡 3) 0) :
        e0 v = mfderiv (𝓡 3) (𝓡 3) e 0 v :=
      congrArg (fun L => L v) he0
    obtain ⟨A, hA⟩ :=
      (N.aCP.bdw
        (ifM N) j).1 (e 0)
    apply RiemannianMetric.fFh gE N.afY
      (DE.aaC S j)
      (N.aCP.aaC
        (cRF N) j) 0 (e 0) e0.toLinearEquiv
    · intro u v
      simpa only [S, ContinuousLinearEquiv.coe_toLinearEquiv,
        ContinuousLinearEquiv.coe_coe, dbo] using
        (d7 0 (mem_ball_self hr) u v).symm
    · intro v
      simpa only [S, ContinuousLinearEquiv.coe_toLinearEquiv,
        ContinuousLinearEquiv.coe_coe, dbo] using
        (aO.fFg
          DE N.aCP hU he' hi' d7 bnV
          (ifM N) hST j
          (mem_ball_self hr) v)
    · exact hA
  have hlt := lpp N horder (e 0) j hj'
  exact g76 ▸ hlt.le
theorem viG
    {g : RiemannianMetric 3 M} {epsilon : ℝ}
    (N : amn g epsilon)
    {r s R : ℝ} (hr : 0 < r) (hrs : r < s) (hsR : s < R)
    (e : aLo → N.model.carrier)
    (he : Qf (𝓡 3) (𝓡 3) ∞ e (ball 0 R))
    (hi : ∀ x ∈ ball 0 R,
      (mfderiv (𝓡 3) (𝓡 3) e x).IsInvertible)
    (hcenter : ∀ v w,
      N.afY.c7 e 0 v w = inner ℝ v w)
    (afr : ∀ x ∈ ball 0 R, ∀ w,
      N.afY.c7 e x x w = inner ℝ x w)
    (horder : 2 ≤ ⌊epsilon⁻¹⌋₊) :
    ∃ (B : aLo → aaT 3),
      Qn ℝ ∞ B ∧
      (B =ᶠ[𝓝 (0 : aLo)] c08 N e) ∧
      (∀ u v w : aLo,
        |fderiv ℝ (fun y => B y v w) 0 u| ≤
          epsilon * ‖u‖ * ‖v‖ * ‖w‖) := by
  obtain ⟨B, hB, _hcompact, bnV, _hEq, _hEval, _hGerm⟩ :=
    oTE N hr hrs hsR e he
  obtain ⟨gE, ⟨heq, ePS⟩⟩ :=
    oTF N hr hrs hsR e he hi afr
  let DE : aO gE := gE.a6k
  let S : r6 3 aLo 2 :=
    fun y v => B y (v 0) (v 1)
  have he' : Qf (𝓡 3) (𝓡 3) ∞ e (ball 0 r) :=
    he.mono (ball_subset_ball (le_of_lt (hrs.trans hsR)))
  have hi' : ∀ x ∈ ball 0 r,
      (mfderiv (𝓡 3) (𝓡 3) e x).IsInvertible := by
    intro x hx
    exact hi x (ball_subset_ball (le_of_lt (hrs.trans hsR)) hx)
  have d7 : ∀ y ∈ ball (0 : aLo) r, ∀ u v,
      gE.inner y u v = N.afY.inner (e y)
        (mfderiv (𝓡 3) (𝓡 3) e y u)
        (mfderiv (𝓡 3) (𝓡 3) e y v) := by
    intro y hy u v
    have hclosed : y ∈ closedBall (0 : aLo) r :=
      mem_closedBall.mpr (le_of_lt (mem_ball.mp hy))
    have hc := congrArg (fun K : aaT 3 => K u v) (heq y hclosed)
    change gE.inner y u v = N.afY.inner (e y)
      (mfderiv (𝓡 3) (𝓡 3) e y u)
      (mfderiv (𝓡 3) (𝓡 3) e y v) at hc
    exact hc
  have hST : ∀ y ∈ ball (0 : aLo) r, ∀ v,
      S y v = cRF N (e y)
        (fun i => mfderiv (𝓡 3) (𝓡 3) e y (v i)) := by
    intro y hy v
    exact _hEval y hy v
  have h0 : ∀ v w, gE.inner 0 v w = inner ℝ v w := by
    intro v w
    have hc := d7 0 (mem_ball_self hr) v w
    change gE.inner 0 v w = N.afY.c7 e 0 v w at hc
    rw [hcenter] at hc
    exact hc
  have g76 :
      gE.acp (DE.j7 S) 0 =
        N.afY.acp
          (N.aCP.aaC
            (cRF N) 1) (e 0) := by
    change gE.acp (DE.aaC S 1) 0 =
      N.afY.acp
        (N.aCP.aaC
          (cRF N) 1) (e 0)
    obtain ⟨e0, he0⟩ := hi' 0 (mem_ball_self hr)
    have dbo (v : Qc (𝓡 3) 0) :
        e0 v = mfderiv (𝓡 3) (𝓡 3) e 0 v :=
      congrArg (fun L => L v) he0
    obtain ⟨A, hA⟩ :=
      (N.aCP.bdw
        (ifM N) 1).1 (e 0)
    apply RiemannianMetric.fFh gE N.afY
      (DE.aaC S 1)
      (N.aCP.aaC
        (cRF N) 1) 0 (e 0) e0.toLinearEquiv
    · intro u v
      simpa [S, aO.aaC,
        ContinuousLinearEquiv.coe_toLinearEquiv,
        ContinuousLinearEquiv.coe_coe, dbo] using
        (d7 0 (mem_ball_self hr) u v).symm
    · intro v
      simpa [S, aO.aaC,
        ContinuousLinearEquiv.coe_toLinearEquiv,
        ContinuousLinearEquiv.coe_coe, dbo] using
        (aO.fFg
          DE N.aCP isOpen_ball he' hi' d7 bnV
          (ifM N) hST 1
          (mem_ball_self hr) v)
    · exact hA
  have hlt := lpp N horder (e 0) 1 (by omega)
  have hnorm : gE.acp (DE.aaC S 1) 0 ≤ epsilon :=
    g76 ▸ hlt.le
  have hzero : DE.bZ4 0 0 = 0 :=
    jCY DE ePS
  have cAn : B =ᶠ[𝓝 (0 : aLo)] c08 N e := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with y hy
    exact _hEq y (ball_subset_closedBall hy)
  refine ⟨B, hB, cAn, ?_⟩
  intro u v w
  obtain ⟨A, hA⟩ :=
    (DE.a3P bnV).1 0
  have hev := bSa gE
    (DE.j7 S) 0 A hA ![u, v, w]
  have hconv := viH DE
    bnV 0 0 (by simp) u ![v, w] (by
      intro i
      rw [hzero]
      simp)
  have c68 :
      DE.j7 S 0 ![u, v, w] =
        fderiv ℝ (fun y => B y v w) 0 u := by
    convert hconv using 1 <;>
      simp [S, PartialEquiv.refl_symm,
        PartialEquiv.refl_coe, id_eq, dNm]
  rw [c68] at hev
  have ht (z : aLo) : 0 ≤ gE.cV 0 z := by
    exact Real.sqrt_nonneg _
  have hprod : 0 ≤ gE.cV 0 u * gE.cV 0 v *
      gE.cV 0 w :=
    mul_nonneg (mul_nonneg (ht u) (ht v)) (ht w)
  calc
    |fderiv ℝ (fun y => B y v w) 0 u| ≤
        gE.acp (DE.j7 S) 0 *
          (gE.cV 0 u * gE.cV 0 v * gE.cV 0 w) := by
      simpa [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_assoc] using hev
    _ ≤ epsilon * (gE.cV 0 u * gE.cV 0 v *
        gE.cV 0 w) := mul_le_mul_of_nonneg_right hnorm hprod
    _ = epsilon * ‖u‖ * ‖v‖ * ‖w‖ := by
      simp only [jjN h0]
      ring
private theorem viI
    (T : aei aLo 2) (v w : aLo) :
    |T ![v, w]| ≤ ‖T‖ * ‖v‖ * ‖w‖ := by
  have h := fFe
    (aei.toMultilinear T) (stdOrthonormalBasis ℝ aLo) ![v, w]
  simpa only [aei.toMultilinear_apply,
    aei.odn (stdOrthonormalBasis ℝ aLo),
    Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Matrix.cons_val_one, mul_one, mul_assoc] using h
private theorem viJ
    {gE : RiemannianMetric 3 aLo} {k : ℕ}
    {T : r6 3 aLo k}
    (hT : vX T)
    (h0 : ∀ v w : aLo, gE.inner 0 v w = inner ℝ v w) :
    ‖c75 hT 0 0‖ = gE.acp T 0 := by
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : aLo → Type _) :=
    ⟨gE.toRiemannianMetric⟩
  let b := gE.orthonormalBasis 0
  have hon : Orthonormal ℝ (E := aLo) (fun i => b i) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [← h0]
    exact b.inner_eq_ite i j
  let bb : Module.Basis
      (Fin (Module.finrank ℝ (Qc (𝓡 3) (0 : aLo)))) ℝ aLo :=
    b.toBasis
  let b0 : OrthonormalBasis
      (Fin (Module.finrank ℝ (Qc (𝓡 3) (0 : aLo)))) ℝ aLo :=
    bb.toOrthonormalBasis hon
  rw [aei.odn b0]
  unfold RiemannianMetric.acp
  congr 1
  apply Finset.sum_congr rfl
  intro a _ha
  congr 1
  simp only [b0, Module.Basis.coe_toOrthonormalBasis, bb,
    cYG, dNm]
  rfl
theorem viK
    {g : RiemannianMetric 3 M} {epsilon : ℝ}
    (N : amn g epsilon)
    {r s R : ℝ} (hr : 0 < r) (hrs : r < s) (hsR : s < R)
    (e : aLo → N.model.carrier)
    (he : Qf (𝓡 3) (𝓡 3) ∞ e (ball 0 R))
    (hi : ∀ x ∈ ball 0 R,
      (mfderiv (𝓡 3) (𝓡 3) e x).IsInvertible)
    (hcenter : ∀ v w,
      N.afY.c7 e 0 v w = inner ℝ v w)
    (afr : ∀ x ∈ ball 0 R, ∀ w,
      N.afY.c7 e x x w = inner ℝ x w)
    (horder : 2 ≤ ⌊epsilon⁻¹⌋₊) :
    ∃ B : aLo → aaT 3,
      Qn ℝ ∞ B ∧
      (B =ᶠ[𝓝 (0 : aLo)] c08 N e) ∧
      ∀ u v w z : aLo,
          |fderiv ℝ (fun y =>
              fderiv ℝ (fun x => B x w z) y v) 0 u| ≤
            epsilon * ‖u‖ * ‖v‖ * ‖w‖ * ‖z‖ +
              ((‖cl9‖ * 2) * ‖u‖) *
                ‖v‖ * epsilon * ‖w‖ * ‖z‖ := by
  obtain ⟨B, gE, DE, hB, cAn, bnV, heq, ePS, hcov⟩ :=
    viF N hr hrs hsR e he hi
      hcenter afr horder
  let S : r6 3 aLo 2 :=
    fun y v => B y (v 0) (v 1)
  let Γ := fun y => DE.gqG 0 y 2
  let ctU := fun y => c75 bnV 0 y
  have hg7 : Γ = fhl gE.jd := by
    funext y
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro T
    apply aei.ext
    intro a
    simp only [Γ, hOh,
      oTG, fhm,
      PoincareMT.aei.eKZ,
      DE.gog]
  have jCZ : Qd ℝ ∞ Γ 0 := by
    rw [hg7]
    exact viL
      (gE.afL 0) (gE.akx 0)
  have bsF : Γ 0 = 0 := by
    have hz := jCY DE ePS
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro T
    apply aei.ext
    intro a
    simp [Γ, hOh, hz]
  have h0 : ∀ v w, gE.inner 0 v w = inner ℝ v w := by
    intro v w
    have hc := congrArg (fun K : aaT 3 => K v w)
      (heq 0 (mem_closedBall.mpr (by simpa using hr.le)))
    change gE.inner 0 v w = N.afY.c7 e 0 v w at hc
    rw [hcenter] at hc
    exact hc
  let C : ℝ := ‖cl9‖ * 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have viM := viE N hr e DE heq
  have viN := viM.fderiv_eq (𝕜 := ℝ)
  have hG (u : aLo) : ‖fderiv ℝ Γ 0 u‖ ≤ C * ‖u‖ := by
    rw [viN]
    exact viO N
      (hr.trans (hrs.trans hsR)) e he hi hcenter afr u
  have etA : Qd ℝ ∞ ctU 0 :=
    dx8 bnV 0 (by simp)
  have ae2Y : ‖ctU 0‖ ≤ epsilon := by
    have hn := hcov 0 (by omega)
    change ‖c75 bnV 0 0‖ ≤ epsilon
    rw [viJ bnV h0]
    exact hn
  refine ⟨B, hB, cAn, ?_⟩
  intro u v w z
  have fON := DE.bdw bnV 2
  obtain ⟨AQ, hAQ⟩ := fON.1 0
  have hQ (a : Fin 2 → aLo) :
      |DE.aaC S 2 0
          (Fin.cons u (Fin.cons v a))| ≤
        epsilon * ‖u‖ * ‖v‖ * ∏ i, ‖a i‖ := by
    have h := bSa gE
      (DE.aaC S 2) 0 AQ hAQ
      (Fin.cons u (Fin.cons v a))
    have hn := hcov 2 (by omega)
    calc
      _ ≤ gE.acp (DE.aaC S 2) 0 *
          (gE.cV 0 u * (gE.cV 0 v * ∏ i,
            gE.cV 0 (a i))) := by
            simpa [Fin.prod_univ_succ, mul_assoc] using h
      _ ≤ epsilon * (gE.cV 0 u * (gE.cV 0 v * ∏ i,
            gE.cV 0 (a i))) :=
            mul_le_mul_of_nonneg_right hn (by
              apply mul_nonneg (Real.sqrt_nonneg _)
              apply mul_nonneg (Real.sqrt_nonneg _)
              exact Finset.prod_nonneg (fun _ _ => Real.sqrt_nonneg _))
      _ = epsilon * ‖u‖ * ‖v‖ * ∏ i, ‖a i‖ := by
            simp only [jjN h0]
            ring
  have viP :
      Poincare.Riemannian.aVo.awb Γ
          (fun y => Poincare.Riemannian.aVo.awb
            Γ ctU y v) 0 u ![w, z] =
        DE.aaC S 2 0 ![u, v, w, z] := by
    have h := tAi DE
      bnV 0 (z := 0) (by simp) u v ![w, z]
    have hz := jCY DE ePS
    simpa [Γ, ctU, hz, dNm,
      Poincare.Riemannian.aVo.awb] using h
  have dzz :
      |Poincare.Riemannian.aVo.awb Γ
          (fun y => Poincare.Riemannian.aVo.awb
            Γ ctU y v) 0 u ![w, z]| ≤
        epsilon * ‖u‖ * ‖v‖ * ‖w‖ * ‖z‖ := by
    rw [viP]
    simpa [mul_assoc] using hQ ![w, z]
  have kJ := viQ
    jCZ etA bsF u v
  have viR := congrArg (fun T => T ![w, z]) kJ
  have htarget :
      fderiv ℝ (fun y => fderiv ℝ (fun x => B x w z) y v) 0 u =
        Poincare.Riemannian.aVo.awb Γ
            (fun y => Poincare.Riemannian.aVo.awb
              Γ ctU y v) 0 u ![w, z] -
          ((fderiv ℝ Γ 0 u) v (ctU 0)) ![w, z] := by
    have oTH : Qn ℝ ∞ ctU := by
      apply contDiff_iff_contDiffAt.mpr
      intro y
      exact dx8 bnV 0 (z := y) (by simp)
    have aZA (y : aLo) :
        fderiv ℝ (fun x => B x w z) y v =
          (fderiv ℝ ctU y v) ![w, z] := by
      have h := aei.gom
        (oTH.differentiable (by simp) y) ![w, z] v
      simpa [ctU, cYG,
        dNm] using h
    simp_rw [aZA]
    have fL0 : Qd ℝ ∞ (fun y => fderiv ℝ ctU y v) 0 :=
      (oTH.contDiffAt.fderiv_right (by simp)).clm_apply contDiffAt_const
    rw [aei.gom
      (fL0.differentiableAt (by simp))]
    exact viR
  rw [htarget]
  calc
    |Poincare.Riemannian.aVo.awb Γ
          (fun y => Poincare.Riemannian.aVo.awb
            Γ ctU y v) 0 u ![w, z] -
        ((fderiv ℝ Γ 0 u) v (ctU 0)) ![w, z]| ≤
      epsilon * ‖u‖ * ‖v‖ * ‖w‖ * ‖z‖ +
        |((fderiv ℝ Γ 0 u) v (ctU 0)) ![w, z]| :=
          (abs_sub _ _).trans (add_le_add dzz le_rfl)
    _ ≤ epsilon * ‖u‖ * ‖v‖ * ‖w‖ * ‖z‖ +
        (C * ‖u‖) * ‖v‖ * epsilon * ‖w‖ * ‖z‖ := by
      gcongr
      have hT := viI
        ((fderiv ℝ Γ 0 u) v (ctU 0)) w z
      calc
        |((fderiv ℝ Γ 0 u) v (ctU 0)) ![w, z]| ≤
            ‖(fderiv ℝ Γ 0 u) v (ctU 0)‖ * ‖w‖ * ‖z‖ := hT
        _ ≤ ((C * ‖u‖) * ‖v‖) * ‖ctU 0‖ * ‖w‖ * ‖z‖ := by
          gcongr
          exact (ContinuousLinearMap.le_opNorm ((fderiv ℝ Γ 0 u) v)
            (ctU 0)).trans (mul_le_mul_of_nonneg_right
              ((ContinuousLinearMap.le_opNorm (fderiv ℝ Γ 0 u) v).trans
                (mul_le_mul_of_nonneg_right (hG u) (norm_nonneg v)))
              (norm_nonneg (ctU 0)))
        _ ≤ (C * ‖u‖) * ‖v‖ * epsilon * ‖w‖ * ‖z‖ := by
          gcongr
end PoincareMT.nF.iG
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qa X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {C : Type u} [Qa C]
  [Qe (Qb ℝ (Fin n)) C] [Qg (𝓡 n) ∞ C]
  [T3Space C] [Qk C] [SecondCountableTopology C]
  [Qq C] [BorelSpace C] {K : mO}
  {e : auf G.e9 (G.oZ.interval K) C}
  {g : aPa e} {F : bY n C K.domain} {iE : ℝ}
  (t₀ : (G.oZ.interval K).Point) (c₀ : C)
  (D : ctB G C K e g F t₀.val iE)
  (v8 : aR5.{u, u} G.wC G.oZ)
include v8
theorem vJ9
    (bPC : d8V G)
    (E : acB G t₀.val (e.tol9 (t₀, c₀)))
    (A : alj F t₀.val iE c₀)
    {τ : ℝ} (hτ : 0 < τ) (hmax : τ < iE)
    (Z : G.Horizontal (e.tol9 (t₀, c₀)))
    (hZ : caV G t₀.val τ (e.tol9 (t₀, c₀)) E Z) :
    ∃ W : Qc (𝓡 n) c₀,
      Z = g.abS t₀ c₀ W ∧
      A.toapa.dCG W τ ∧
      E.gamma Z (Real.sqrt τ) ∈ range e.tol9 ∧
      D.point_map (E.gamma Z (Real.sqrt τ)) = A.gamma W τ := by
  obtain ⟨hZD, p, d7R, hp, hunique⟩ := hZ
  have hx : e.tol9 (t₀, c₀) ∈ range e.tol9 := mem_range_self _
  let hc := D.eOW 0 τ _ _ hmax.le hx p
  let q := D.bqN 0 τ _ _ p hc
  have aKC := (gAH D v8 hmax.le hx p hc).mp hp
  have ijU : q.curve 0 = c₀ :=
    (D.esP 0 τ _ _ p hc).trans (D.cIc t₀ c₀)
  obtain ⟨W, hW, _⟩ := A.fQP τ hτ hmax q ijU aKC
  obtain ⟨hWD, ajQ⟩ := o2a t₀ c₀ D
    bPC E A.toapa W p hp hmax hc hW
  have hZW : Z = g.abS t₀ c₀ W := by
    apply lt5 E hZD hWD (Real.sqrt_pos.mpr hτ)
    simpa only [Real.sq_sqrt hτ.le] using d7R.symm.trans ajQ
  have hy : E.gamma Z (Real.sqrt τ) ∈ range e.tol9 := by
    simpa only [p.aQy] using hc τ ⟨hτ.le, le_rfl⟩
  have hpoint : D.point_map (E.gamma Z (Real.sqrt τ)) = A.gamma W τ :=
    (D.dRb 0 τ _ _ p hc).symm.trans (hW ⟨hτ.le, le_rfl⟩)
  refine ⟨W, hZW, ⟨hτ, hmax, ?_, ?_⟩, hy, hpoint⟩
  · apply M10.eQ0 aKC
    simpa only [A.aFA] using hW
  · intro r vKa fQQ bhb
    obtain ⟨r', hrc, hrq⟩ := lxP D hx hy
      p.a0H p.bhl r
      (vKa.trans (D.cIc t₀ c₀).symm) (fQQ.trans hpoint.symm)
    have vKb := (gAH D v8 hmax.le hx r' hrc).mpr
      (M10.eQ0 bhb hrq.symm)
    have vKc := hunique r' vKb
    intro s hs
    exact (hrq hs).symm.trans ((D.fgp 0 τ _ _ r' hrc s hs).symm.trans
      ((congrArg D.point_map (vKc hs)).trans
        ((D.fgp 0 τ _ _ p hc s hs).trans (hW hs))))
theorem o16
    (bPC : d8V G)
    (E : acB G t₀.val (e.tol9 (t₀, c₀)))
    (A : alj F t₀.val iE c₀)
    {τ : ℝ} (hτ : 0 < τ) (hmax : τ < iE)
    (Z : G.Horizontal (e.tol9 (t₀, c₀)))
    (hZ : caV G t₀.val τ (e.tol9 (t₀, c₀)) E Z) :
    A.toapa.dCG ((g.abS t₀ c₀).symm Z) τ ∧
      E.gamma Z (Real.sqrt τ) ∈ range e.tol9 ∧
      D.point_map (E.gamma Z (Real.sqrt τ)) =
        A.gamma ((g.abS t₀ c₀).symm Z) τ := by
  obtain ⟨W, hW, huniq, w7, hpoint⟩ :=
    vJ9 t₀ c₀ D v8 bPC E A hτ hmax Z hZ
  have vKd : (g.abS t₀ c₀).symm Z = W := by
    rw [hW, ContinuousLinearEquiv.symm_apply_apply]
  rw [vKd]
  exact ⟨huniq, w7, hpoint⟩
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qa X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ c : ℝ} {x y : G.Point}
noncomputable def lwP (j5 : aaM.{u} n)
    (q : zH G T τ₁ τ₂ x y)
    (p : zH G T τ₁ c x (q.curve c)) (D : cIR q p)
    (d : ℝ) (hd : 0 < d) (cQ : 2 * d < D.radius) :
    zH G T τ₁ τ₂ x y := by
  let γ := cmF D.index D.lift p.curve q.curve c D.radius d
  have hc : c < τ₂ := by linarith [D.radius_pos, D.eQ4]
  have aMf (s : ℝ) (hs : s ∈ Icc (c - D.radius) c) :
      s ∈ Icc (c - D.radius) (c + D.radius) :=
    ⟨hs.1, by linarith [hs.2, D.radius_pos]⟩
  have jGn (s : ℝ) (hs : s ∈ Icc (c - D.radius) c) :
      (G.jN.cylinder D.index).tol9 (D.lift (p.curve s)) = p.curve s :=
    D.fQI _ (D.fiG s hs)
  have ijO (s : ℝ) (hs : s ∈ Icc (c - D.radius) c) :
      (G.jN.cylinder D.index).tol9 (D.lift (q.curve s)) = q.curve s :=
    D.fQI _ (D.d9j s (aMf s hs))
  have vIv : Qf (𝓘(ℝ, ℝ)) (gI n) 1 q.curve
      (Ioo (c - D.radius) τ₂) :=
    q.a2Y.mono (Ioo_subset_Ioo D.c1x.le le_rfl)
  have hreg : Qf (𝓘(ℝ, ℝ)) (gI n) 1 γ (Ioo τ₁ τ₂) :=
    vIw D.index D.lift p.curve q.curve D.lxA D.et9
      (by simp) hd cQ p.a2Y vIv D.fiG
      (fun s hs => D.d9j s (aMf s hs)) jGn ijO
      (fun _ hs => D.lxx hs)
      (fun s hs => D.dnt (D.o1A _ _ (Ioo_subset_Icc_self hs)))
  have hcont : Qi γ (Icc τ₁ τ₂) :=
    vIx D.index D.lift p.curve q.curve D.radius_pos D.c1x hc
      p.bqM (q.bqM.mono (Icc_subset_Icc D.c1x.le le_rfl))
      hreg.continuousOn
  have lB (s : ℝ) (hs : s ∈ Icc τ₁ τ₂) : G.e9.rW (γ s) = T - s :=
    vIy D.index D.lift p.curve q.curve D.radius_pos (fun t => T - t)
      p.ay6 (fun t ht => q.ay6 t ⟨D.c1x.le.trans ht.1, ht.2⟩) ijO hs
  exact vIz j5 p (lwt q c p.ad4.le hc) γ (a := c - 2 * d) (b := c + d)
    (by linarith [D.c1x]) (by linarith) (by linarith)
    (by linarith [D.eQ4]) hcont hreg lB
    (fun t ht => lxB D.index D.lift p.curve q.curve hd jGn
      (fun _ hs => D.lxx hs) ht)
    (fun t ht => lxC D.index D.lift p.curve q.curve hd cQ ijO
      (by linarith))
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qa X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  {R : agU G p}
theorem gz0
    (v8 : ao8.{0} n)
    (j5 : aaM.{u} n)
    (V : aoo G p R) (D : a0L V)
    {s : ℝ} (hs : s ∈ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) :
    M08.a2O (nU τ₁ τ₂) V.afZ
        (aME V) (s, 0) =
      derivWithin (cA7 V) (nU τ₁ τ₂) s -
        aCy G R D.bXf s (axO V s) := by
  have hP : IsOpen V.afZ := V.afZ_eq ▸ isOpen_Ioo
  have hsC : s ∈ nU τ₁ τ₂ := Ioo_subset_Icc_self hs
  have hzero : (0 : ℝ) ∈ V.afZ := by
    rw [V.afZ_eq]
    exact ⟨neg_neg_of_pos V.radius_pos, V.radius_pos⟩
  have z8 := M08.czC hP (aME V)
    (b6e j5 V) hsC hzero
  have hvalue := z8.unique (vCV v8 j5 V D hs)
  have hB := (vCR V D hsC).derivWithin
    (uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.akW p.ad4) s hsC)
  rw [hvalue, hB]
  unfold aCy cAy
  ring
theorem jFC
    (v8 : ao8.{0} n)
    (j5 : aaM.{u} n)
    (V : aoo G p R) (D : a0L V) :
    jE0 V D := by
  let a := Real.sqrt τ₁
  let b := Real.sqrt τ₂
  let C := nU τ₁ τ₂
  let raw := fun s => M08.a2O C V.afZ
    (aME V) (s, 0)
  let B := cA7 V
  let dB := derivWithin B C
  let Res := fun s => aCy G R D.bXf s (axO V s)
  have hab : a < b := Real.sqrt_lt_sqrt p.akW p.ad4
  have hC : UniqueDiffOn ℝ C := uniqueDiffOn_Icc hab
  have hP : IsOpen V.afZ := V.afZ_eq ▸ isOpen_Ioo
  have hzero : (0 : ℝ) ∈ V.afZ := by
    rw [V.afZ_eq]
    exact ⟨neg_neg_of_pos V.radius_pos, V.radius_pos⟩
  have z8 : Qi raw C :=
    (M08.b0C hC hP (aME V)
      (b6e j5 V)).continuousOn.comp
        (continuousOn_id.prodMk continuousOn_const) (fun _ hs => ⟨hs, hzero⟩)
  have hB : Ql ℝ ∞ B C := gzZ V
  have hdB : ContinuousOn dB C := (hB.derivWithin hC (m := ∞) (by simp)).continuousOn
  have dCu : IntervalIntegrable raw volume a b := z8.intervalIntegrable_of_Icc hab.le
  have b1E : IntervalIntegrable dB volume a b := hdB.intervalIntegrable_of_Icc hab.le
  have hid (s : ℝ) (hs : s ∈ Ioo a b) : raw s = dB s - Res s :=
    gz0 v8 j5 V D hs
  have vCW : IntervalIntegrable Res volume a b := by
    apply (b1E.sub dCu).congr_uIoo
    intro s hs
    rw [uIoo_of_le hab.le] at hs
    have h := hid s hs
    linarith
  have avp : (∫ s in a..b, dB s) = B b - B a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hB.continuousOn
      (fun s hs => (((hB s (Ioo_subset_Icc_self hs)).differentiableWithinAt
        (by simp)).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds hs.1 hs.2)) b1E
  have hvalue : (∫ s in a..b, raw s) =
      gzM V + fP5 V D := by
    calc
      (∫ s in a..b, raw s) = ∫ s in a..b, dB s + -Res s :=
        intervalIntegral.integral_congr_Ioo_of_le hab.le (fun s hs => by
          simpa only [sub_eq_add_neg] using hid s hs)
      _ = (∫ s in a..b, dB s) + ∫ s in a..b, -Res s :=
        intervalIntegral.integral_add b1E vCW.neg
      _ = _ := by rw [avp]; rfl
  have h := oZK j5 V hzero
  change HasDerivAt (a5G V) (∫ s in a..b, raw s) 0 at h
  rwa [hvalue] at h
theorem vzl
    (v8 : ao8.{0} n)
    (j5 : aaM.{u} n) : oYh G := by
  intro T τ₁ τ₂ x y p R V
  obtain ⟨D⟩ := cgG V
  exact ⟨D, jFC v8 j5 V D⟩
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qa X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  {R : agU G p}
noncomputable def b6f
    (V : aoo G p R) (D : a0L V) (s : ℝ) :
    G.Horizontal (R.curve s) := by
  classical
  exact if hs : s ∈ nU τ₁ τ₂ then
    d8Z V D s hs else 0
theorem c1q
    (V : aoo G p R) (D : a0L V)
    {s : ℝ} (hs : s ∈ nU τ₁ τ₂) :
    b6f V D s = d8Z V D s hs := by
  simp only [b6f, dif_pos hs]
noncomputable def bC0
    (V : aoo G p R) (D : a0L V) (s : ℝ) : ℝ :=
  G.e9.q8.inner (R.curve s)
    (R.zP s) (b6f V D s)
private theorem vAw {q r : G.Point} (h : q = r)
    (v : G.Horizontal q) : HEq (h.symm ▸ v : G.Horizontal r) v := by
  cases h
  rfl
private theorem vAx {q r : G.Point} (h : q = r)
    {a z : G.Horizontal q} {a' z' : G.Horizontal r} (ha : HEq a a') (hz : HEq z z') :
    G.e9.q8.inner q a z = G.e9.q8.inner r a' z' := by
  cases h
  cases ha
  cases hz
  rfl
theorem oYH
    (V : aoo G p R) (D : a0L V)
    (b : G.jN.index)
    (v8 : aR5.{u, 0} G.wC G.oZ)
    (W : aZN G.wC (G.jN.cylinder b) (G.jN.metric b))
    (x₀ : G.jN.wA b) {N P : Set ℝ}
    (hN : IsOpen N) (hP : IsOpen P) (hzero : (0 : ℝ) ∈ P) (aFO : P ⊆ V.afZ)
    {β : ℝ × ℝ → (G.oZ.interval (G.jN.interval b)).Point ×
      G.jN.wA b}
    (hβ : Qf ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞ β
      ((nU τ₁ τ₂ ∩ N) ×ˢ P))
    (hrec : ∀ r ∈ nU τ₁ τ₂ ∩ N, ∀ u ∈ P,
      (G.jN.cylinder b).tol9 (β (r, u)) = V.wJ r u)
    (lB : ∀ r ∈ nU τ₁ τ₂ ∩ N, ∀ u ∈ P,
      (β (r, u)).1.val = T - r ^ 2)
    {s : ℝ} (hs : s ∈ nU τ₁ τ₂ ∩ N) :
    bC0 V D s =
      M08.ac9 W.flow T x₀ (s, (β (s, 0)).2.val)
        (derivWithin (fun r => (β (r, 0)).2.val) (nU τ₁ τ₂ ∩ N) s)
        (deriv (deriv (fun v => (β (s, v)).2.val)) 0 +
          M08.aEa W.flow T x₀ (nU τ₁ τ₂ ∩ N)
            (s, (β (s, 0)).2.val) (deriv (fun v => (β (s, v)).2.val) 0)
            (deriv (fun v => (β (s, v)).2.val) 0)) := by
  have hA₀ : HEq (R.zP s) (b6d V s 0) := by
    rw [oYr V hs.1]
    exact (vAw (V.a0M s).symm _).symm
  have hA := hA₀.trans (oYI V b hN hβ hrec hs hzero)
  have hZ := luA V D b v8 W x₀
    inter_subset_left hP hzero aFO hβ hrec lB hs
  unfold bC0
  rw [c1q V D hs.1]
  exact (vAx
    ((hrec s hs 0 hzero).trans (V.a0M s)).symm hA hZ).trans
      (eua b W T x₀ (β (s, 0)).2 s (β (s, 0)).1
        (lB s hs 0 hzero).symm _ _).symm
theorem gzS
    (V : aoo G p R) (D : a0L V)
    (v8 : aR5.{u, 0} G.wC G.oZ) :
    Ql ℝ ∞ (bC0 V D) (nU τ₁ τ₂) := by
  intro s hs
  obtain ⟨b, N, P, β, hN, hsN, hP, hzero, aFO, hβ, hrec, lB⟩ :=
    luz V hs
  obtain ⟨W⟩ := cmy b v8
  let S := nU τ₁ τ₂ ∩ N
  let x₀ := (β (s, 0)).2
  let q := fun z : ℝ × ℝ => (β z).2.val
  let a := fun r => derivWithin (fun v => q (v, 0)) S r
  let y := fun r => deriv (fun v => q (r, v)) 0
  let z := fun r => deriv (deriv (fun v => q (r, v))) 0 +
    M08.aEa W.flow T x₀ S (r, q (r, 0)) (y r) (y r)
  have hS : UniqueDiffOn ℝ S :=
    (uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.akW p.ad4)).inter hN
  have hq : Ql ℝ ∞ q (S ×ˢ P) := gzT b hβ
  have hmap : MapsTo (fun r : ℝ => (r, (0 : ℝ))) S (S ×ˢ P) := fun _ hr => ⟨hr, hzero⟩
  have hq₀ := hq.comp (contDiffOn_id.prodMk contDiffOn_const) hmap
  have hy₀ := hq.oYJ hS hP (k := ∞) (by simp)
  have hy : Ql ℝ ∞ y S := hy₀.comp (contDiffOn_id.prodMk contDiffOn_const) hmap
  have hyy : Ql ℝ ∞ (fun r => deriv (deriv (fun v => q (r, v))) 0) S :=
    (hy₀.oYJ hS hP (k := ∞) (by simp)).comp
      (contDiffOn_id.prodMk contDiffOn_const) hmap
  have ha : Ql ℝ ∞ a S :=
    (hq.vAy hS hP.uniqueDiffOn (k := ∞) (by simp)).comp
      (contDiffOn_id.prodMk contDiffOn_const) hmap
  have htime (r : ℝ) (hr : r ∈ S) : T - r ^ 2 ∈ (G.jN.interval b).domain := by
    rw [← lB r hr 0 hzero]
    exact (β (r, 0)).1.property
  have hpoint : Ql ℝ ∞ (fun r => (r, q (r, 0))) S := contDiffOn_id.prodMk hq₀
  have htarget : MapsTo (fun r => (r, q (r, 0))) S
      (S ×ˢ (extChartAt (𝓡 n) x₀).target) := by
    intro r hr
    refine ⟨hr, ?_⟩
    have hsrc : (β (r, 0)).2 ∈ (extChartAt (𝓡 n) x₀).source := by
      rw [extChartAt_source, (G.jN.wA b).bAE]
      exact mem_univ _
    have heq : extChartAt (𝓡 n) x₀ (β (r, 0)).2 = q (r, 0) := by
      rw [extChartAt_coe]
      rfl
    change q (r, 0) ∈ (extChartAt (𝓡 n) x₀).target
    rw [← heq]
    exact (extChartAt (𝓡 n) x₀).map_source hsrc
  have hΓ := (M08.d88 W.flow T x₀ hS htime).comp hpoint htarget
  have hz : Ql ℝ ∞ z S := hyy.add ((hΓ.clm_apply hy).clm_apply hy)
  have d7 := (M08.btE W.flow T x₀ htime).comp hpoint htarget
  have hpair := (d7.clm_apply ha).clm_apply hz
  have adD : Ql ℝ ∞ (bC0 V D) S := by
    apply hpair.congr
    intro r hr
    exact oYH V D b v8 W x₀
      hN hP hzero aFO hβ hrec lB hr
  exact (contDiffWithinAt_inter (hN.mem_nhds hsN)).mp (adD s ⟨hs, hsN⟩)
theorem iiC
    (V : aoo G p R) (D : a0L V) :
    eQz V D =
      bC0 V D (Real.sqrt τ₂) -
        bC0 V D (Real.sqrt τ₁) := by
  have hleft : Real.sqrt τ₁ ∈ nU τ₁ τ₂ :=
    ⟨le_rfl, Real.sqrt_le_sqrt p.ad4.le⟩
  have hright : Real.sqrt τ₂ ∈ nU τ₁ τ₂ :=
    ⟨Real.sqrt_le_sqrt p.ad4.le, le_rfl⟩
  simp only [eQz, bC0,
    c1q V D hleft, c1q V D hright,
    cAy]
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qa X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
theorem ltU (q : G.Point) (v : Fin n → G.Horizontal q)
    (hv : ∀ i j, G.e9.q8.inner q (v i) (v j) = if i = j then 1 else 0) :
    ∃ b : Module.Basis (Fin n) ℝ (G.Horizontal q), ∀ i, b i = v i := by
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
    ⟨G.e9.q8.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (G.Horizontal q) :=
    VectorBundle.finiteDimensional ℝ (Qb ℝ (Fin n)) G.Horizontal q
  have ho : Orthonormal ℝ v := orthonormal_iff_ite.mpr hv
  have hdim : Fintype.card (Fin n) = Module.finrank ℝ (G.Horizontal q) := by
    rw [VectorBundle.finrank_eq ℝ (EuclideanSpace ℝ (Fin n)) G.Horizontal q]
    simp
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' v ho.linearIndependent hdim, ?_⟩
  intro i
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' v ho.linearIndependent hdim) i
variable {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  (R : agU G p)
theorem jEJ
    (jo : kD.{0}) (j5 : aaM.{u} n) :
    ∃ P : Fin n → ∀ s, G.Horizontal (R.curve s),
      (∀ i, bFV R (Real.sqrt τ₁) (Real.sqrt τ₂) (P i)) ∧
      (∀ s ∈ nU τ₁ τ₂, ∀ i j,
        G.e9.q8.inner (R.curve s) (P i s) (P j s) =
          if i = j then 1 else 0) ∧
      ∀ s ∈ nU τ₁ τ₂,
        ∃ b : Module.Basis (Fin n) ℝ (G.Horizontal (R.curve s)), ∀ i, b i = P i s := by
  classical
  obtain ⟨b₀, hb₀⟩ := fh7 G (R.curve (Real.sqrt τ₁))
  choose P hP hP₀ using fun i => vAl R jo j5 (b₀ i)
  have hpair (s : ℝ) (hs : s ∈ nU τ₁ τ₂) (i j : Fin n) :
      G.e9.q8.inner (R.curve s) (P i s) (P j s) =
        if i = j then 1 else 0 := by
    rw [jFb j5 (hP i) (hP j)
      (left_mem_Icc.mpr (Real.sqrt_lt_sqrt p.akW p.ad4).le) hs, hP₀ i, hP₀ j]
    exact hb₀ i j
  exact ⟨P, hP, hpair, fun s hs => ltU (R.curve s)
    (fun i => P i s) (hpair s hs)⟩
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qa X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
theorem vAZ
    (jo : kD.{0}) (j5 : aaM.{u} n)
    {T τ₁ τ₂ σ₁ σ₂ : ℝ} {x₁ y₁ x₂ y₂ : G.Point}
    {p₁ : zH G T τ₁ τ₂ x₁ y₁} {p₂ : zH G T σ₁ σ₂ x₂ y₂}
    (R₁ : agU G p₁) (R₂ : agU G p₂)
    {a c s₀ : ℝ} (hac : a < c)
    (hsub₁ : Icc a c ⊆ nU τ₁ τ₂)
    (cmA : Icc a c ⊆ nU σ₁ σ₂)
    (E₁ : ahK G R₁.curve (nU τ₁ τ₂)
      R₁.zP)
    (E₂ : ahK G R₂.curve (nU σ₁ σ₂)
      R₂.zP)
    (iiF : ∀ s ∈ Icc a c, ∀ Z : G.Horizontal (R₁.curve s),
      aCy G R₁ E₁ s Z = 0)
    (iiG : ∀ s ∈ Icc a c, ∀ Z : G.Horizontal (R₂.curve s),
      aCy G R₂ E₂ s Z = 0)
    (hs₀ : s₀ ∈ Icc a c) (heq : R₁.curve s₀ = R₂.curve s₀)
    (abx : HEq (R₁.zP s₀) (R₂.zP s₀)) :
    ∀ᶠ s in 𝓝[Icc a c] s₀,
      R₁.curve s = R₂.curve s ∧ HEq (R₁.zP s) (R₂.zP s) := by
  classical
  have v8 := j5.bjb X time I G.e9 G.slices
    G.oZ G.jN G.wC
  have hscalar := ((j5.a1E X time I G.e9 G.slices
    G.oZ G.jN).2 G.wC).bdO
  obtain ⟨b, U, lift, hU, hsU, hlift, hright, lB⟩ :=
    cbj G (R₁.curve s₀)
  have hR₁ := (R₁.smooth.mono R₁.adn).mono hsub₁
  have hR₂ := (R₂.smooth.mono R₂.adn).mono cmA
  have vA0 : R₁.curve ⁻¹' U ∈ 𝓝[Icc a c] s₀ :=
    (hR₁.continuousOn s₀ hs₀).preimage_mem_nhdsWithin (hU.mem_nhds hsU)
  have vA1 : R₂.curve ⁻¹' U ∈ 𝓝[Icc a c] s₀ :=
    (hR₂.continuousOn s₀ hs₀).preimage_mem_nhdsWithin (hU.mem_nhds (heq ▸ hsU))
  obtain ⟨N, hN, hsN, bqs⟩ := mem_nhdsWithin.mp (inter_mem vA0 vA1)
  have lP : Icc s₀ s₀ ⊆ N := by simpa only [Icc_self, singleton_subset_iff] using hsN
  obtain ⟨l, r, hal, hlr, hrc, hls, hsr, hJN, iJ⟩ :=
    M08.eue hac hs₀.1 le_rfl hs₀.2 hN lP
  have hJC : Icc l r ⊆ Icc a c := Icc_subset_Icc hal hrc
  have g9G : MapsTo R₁.curve (Icc l r) U := fun s hs => (bqs ⟨hJN hs, hJC hs⟩).1
  have g9H : MapsTo R₂.curve (Icc l r) U := fun s hs => (bqs ⟨hJN hs, hJC hs⟩).2
  let W := Classical.choice (cmy b v8)
  have hlocal := vAX b v8 hscalar W jo
    (lift (R₁.curve s₀)).2 R₁ R₂ hlr (hJC.trans hsub₁) (hJC.trans cmA)
    (hlift.comp (hR₁.mono hJC) g9G) (hlift.comp (hR₂.mono hJC) g9H)
    (fun s hs => hright _ (g9G hs)) (fun s hs => hright _ (g9H hs))
    (fun s hs => (lB _ (g9G hs)).trans (R₁.ay6 s (hsub₁ (hJC hs))))
    (fun s hs => (lB _ (g9H hs)).trans (R₂.ay6 s (cmA (hJC hs))))
    E₁ E₂ (fun s hs => iiF s (hJC hs)) (fun s hs => iiG s (hJC hs))
    ⟨hls, hsr⟩ heq abx
  filter_upwards [iJ s₀ ⟨le_rfl, le_rfl⟩] with s hs
  exact ⟨hlocal hs, jFo R₁ R₂
    (hJC.trans hsub₁) (hJC.trans cmA) hlocal hs (uniqueDiffOn_Icc hlr s hs)⟩
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qa X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  {R : agU G p} (V : aoo G p R) (b : G.jN.index)
  (lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
    G.jN.wA b) (η : ℝ → Qb ℝ (Fin n)) (c : ℝ)
theorem oYy {U : Set G.Point} (hU : IsOpen U)
    (hlift : Qf (gI n) (gI n) ∞ lift U)
    (hη : Ql ℝ ∞ η (nU τ₁ τ₂))
    (hsrc : ∀ s ∈ nU τ₁ τ₂ ∩ tsupport η, R.curve s ∈ U) :
    ∃ r : ℝ, 0 < r ∧ r ≤ V.radius ∧
      ∀ s ∈ nU τ₁ τ₂ ∩ tsupport η, ∀ v ∈ Ioo (-r) r,
        V.wJ s v ∈ U ∧
          (lift (V.wJ s v)).2.val + (c * v) • η s ∈ G.jN.wA b := by
  let K := nU τ₁ τ₂ ∩ tsupport η
  let α : ℝ × ℝ → G.Point := fun z => V.wJ z.1 z.2
  have hK : Qj K := isCompact_Icc.inter_right (isClosed_tsupport η)
  have hP : IsOpen V.afZ := V.afZ_eq ▸ isOpen_Ioo
  have hzero : (0 : ℝ) ∈ V.afZ := by
    rw [V.afZ_eq]
    exact ⟨neg_lt_zero.mpr V.radius_pos, V.radius_pos⟩
  have hα : Qi α (K ×ˢ V.afZ) := V.azM.continuousOn.mono
    (fun _ hz => V.aA2 ⟨hz.1.1, hz.2⟩)
  obtain ⟨N, hN, h0N, hNP, hNU⟩ := luH hK hP hα hU hzero
    (fun s hs => by
      change V.wJ s 0 ∈ U
      rw [V.a0M]
      exact hsrc s hs)
  have hL : Qi (lift ∘ α) (K ×ˢ N) := hlift.continuousOn.comp
    (hα.mono (fun _ hz => ⟨hz.1, hNP hz.2⟩)) (fun _ hz => hNU _ hz.1 _ hz.2)
  let shift := fun z : ℝ × ℝ => (lift (α z)).2.val + (c * z.2) • η z.1
  have hshift : Qi shift (K ×ˢ N) :=
    (continuous_subtype_val.comp_continuousOn hL.snd).add
      ((continuousOn_const.mul continuousOn_snd).smul
        (hη.continuousOn.comp continuousOn_fst (fun _ hz => hz.1.1)))
  obtain ⟨O, hO, h0O, hON, hOS⟩ := luH hK hN hshift
    (G.jN.wA b).isOpen h0N (fun s _ => by
      change (lift (V.wJ s 0)).2.val + (c * 0) • η s ∈
        G.jN.wA b
      simpa only [mul_zero, zero_smul, add_zero] using
        (lift (V.wJ s 0)).2.property)
  obtain ⟨ε, hε, hεO⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds h0O)
  refine ⟨min ε V.radius, lt_min hε V.radius_pos, min_le_right _ _, ?_⟩
  intro s hs v hv
  have hvO : v ∈ O := hεO (by
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_left ε V.radius)) hv.1,
      hv.2.trans_le (min_le_left ε V.radius)⟩)
  exact ⟨hNU s hs v (hON hvO), hOS s hs v hvO⟩
theorem vz3
    (j5 : aaM.{u} n) {U : Set G.Point} (hU : IsOpen U)
    (hlift : Qf (gI n) (gI n) ∞ lift U)
    (hright : ∀ q ∈ U, (G.jN.cylinder b).tol9 (lift q) = q)
    (hη : Ql ℝ ∞ η (nU τ₁ τ₂))
    (hsrc : ∀ s ∈ nU τ₁ τ₂ ∩ tsupport η, R.curve s ∈ U) :
    ∃ W : aoo G p R, W.afZ ⊆ V.afZ ∧
      ∀ s ∈ nU τ₁ τ₂, ∀ v,
        W.wJ s v = bPy V b lift η c (s, v) := by
  obtain ⟨r, hr, hrv, hshift⟩ := oYy V b lift η c
    hU hlift hη hsrc
  have u7 : Ioo (-r) r ⊆ V.afZ := by
    rw [V.afZ_eq]
    exact Ioo_subset_Ioo (neg_le_neg hrv) hrv
  have hH := vz4 V b lift η c hU hlift hright hη
    u7 (fun s hs v hv => (hshift s hs v hv).1) (fun s hs v hv => (hshift s hs v hv).2)
  have lB : ∀ s ∈ nU τ₁ τ₂, ∀ v ∈ Ioo (-r) r,
      G.e9.rW (bPy V b lift η c (s, v)) = T - s ^ 2 :=
    fun s hs v hv => vz5 V b lift η c u7
      (fun t ht u hu => hright _ (hshift t ht u hu).1) hs hv
  have hzero : ∀ s ∈ nU τ₁ τ₂,
      bPy V b lift η c (s, 0) = R.curve s :=
    fun s hs => vz6 V b lift η c
      (fun t ht => hright _ (hsrc t ht)) hs
  obtain ⟨W, vz7, hW⟩ := iix j5 R
    (bPy V b lift η c) hr hH lB hzero
  exact ⟨W, vz7 ▸ u7, hW⟩
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qa X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  (R : agU G p)
  (Q : cbg G R.curve (nU τ₁ τ₂))
  {Z : ∀ s, G.Horizontal (R.curve s)}
  (EZ : ahK G R.curve (nU τ₁ τ₂) Z)
include EZ
theorem oZi :
    Ql ℝ ∞ (cA2 R Q.extension Z)
      (nU τ₁ τ₂) := by
  intro s hs
  have hR := R.smooth.mono R.adn
  have hpair := lvj Q.bCX EZ hs
  have h := hpair.comp_contMDiffWithinAt s (contMDiffWithinAt_id.prodMk (hR s hs))
  apply h.contDiffWithinAt.congr_of_mem _ hs
  intro r hr
  dsimp only [Function.comp_def, id_eq]
  rw [Q.bCX.agrees r hr, EZ.agrees r hr]
  rfl
theorem gz4
    (jo : kD.{0}) (j5 : aaM.{u} n) :
    Ql ℝ ∞ (fun s => bAC G R Q s (Z s))
      (nU τ₁ τ₂) := by
  have hR := R.smooth.mono R.adn
  have v8 := j5.bjb X time I G.e9 G.slices
    G.oZ G.jN G.wC
  exact vBk R jo j5
    (dR1 Q.extension hR)
    (dR1 Q.bCX hR)
    (oZe R v8 Q.bCX)
    (dR1 EZ hR)
theorem oZj {s : ℝ}
    (hs : s ∈ nU τ₁ τ₂) :
    Qp (cA2 R Q.extension Z)
      (aIn R Q.extension EZ s + bAC G R Q s (Z s))
      (nU τ₁ τ₂) s := by
  have hid : aIn R Q.extension EZ s +
      bAC G R Q s (Z s) =
        G.e9.q8.inner (R.curve s) (gzy Q s) (Z s) +
          G.e9.q8.inner (R.curve s) (bjg Q s)
            (as7 G R.curve
              (nU τ₁ τ₂) Z EZ s) +
          4 * s * arB G.wC (R.curve s) (bjg Q s) (Z s) :=
    lvd R s (Q.field s) (Z s)
      (bjg Q s) _ (gzy Q s)
  rw [hid]
  exact jFB R Q.bCX EZ hs
theorem fPQ
    (jo : kD.{0}) (j5 : aaM.{u} n) :
    Ql ℝ ∞ (aIn R Q.extension EZ)
      (nU τ₁ τ₂) := by
  have hC := uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.akW p.ad4)
  have hB := oZi R Q EZ
  have hJ := gz4 R Q EZ jo j5
  apply ((hB.derivWithin hC (m := ∞) (by simp)).sub hJ).congr
  intro s hs
  have h := (oZj R Q EZ hs).derivWithin (hC s hs)
  linarith
theorem fh3
    (jo : kD.{0}) (j5 : aaM.{u} n) :
    (∫ s in Real.sqrt τ₁..Real.sqrt τ₂, aIn R Q.extension EZ s) =
      cA2 R Q.extension Z (Real.sqrt τ₂) -
        cA2 R Q.extension Z (Real.sqrt τ₁) -
        ∫ s in Real.sqrt τ₁..Real.sqrt τ₂, bAC G R Q s (Z s) := by
  have hab := Real.sqrt_lt_sqrt p.akW p.ad4
  have hB := oZi R Q EZ
  have hI := (fPQ R Q EZ
    jo j5).continuousOn.intervalIntegrable_of_Icc (μ := volume) hab.le
  have hJ := (gz4 R Q EZ
    jo j5).continuousOn.intervalIntegrable_of_Icc (μ := volume) hab.le
  have avp := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hB.continuousOn
    (fun s hs => (oZj R Q EZ
      (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)) (hI.add hJ)
  rw [intervalIntegral.integral_add hI hJ] at avp
  linarith
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qa X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  (R : agU G p)
private noncomputable def oZ3 (s : ℝ) :
    (Qb ℝ (Fin n) × Qb ℝ (Fin n)) ≃
      G.Horizontal (R.curve s) × G.Horizontal (R.curve s) :=
  let e := (VectorBundle.continuousLinearEquivAt ℝ (Qb ℝ (Fin n))
    G.Horizontal (R.curve s)).symm.toEquiv
  e.prodCongr e
theorem vDm
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (z₀ : G.Horizontal (R.curve (Real.sqrt τ₁)) × G.Horizontal (R.curve (Real.sqrt τ₁))) :
    ∃ z : ∀ s, G.Horizontal (R.curve s) × G.Horizontal (R.curve s),
      bC1 R (Real.sqrt τ₁) (Real.sqrt τ₂) z ∧
        z (Real.sqrt τ₁) = z₀ := by
  classical
  have v8 := j5.bjb X time I G.e9 G.slices
    G.oZ G.jN G.wC
  have hscalar := ((j5.a1E X time I G.e9 G.slices
    G.oZ G.jN).2 G.wC).bdO
  obtain ⟨m, t, b, l, r, β, hm, ht, hta, htb, hp⟩ := luO R
  let W := fun i => Classical.choice (cmy (b i) v8)
  apply oYF (bC1 R)
    (oZ2 R) (oZ3 R)
    (Real.sqrt_lt_sqrt p.akW p.ad4) hm t l r ht hta htb ?_ ?_ ?_ z₀
  · intro i
    obtain ⟨hal, hlr, hrb, hlt, htr, hβ, hrec, lB, iJ⟩ := hp i
    exact ⟨hal, hlr, hrb, hlt, htr, iJ⟩
  · intro i s hs z
    obtain ⟨hal, hlr, hrb, hlt, htr, hβ, hrec, lB, iJ⟩ := hp i
    exact vDs R (b i) v8 hscalar (W i) jo (β i s).2
      hlr (Icc_subset_Icc hal hrb) hβ hrec lB hs z
  · intro i c d hlc hcd hdr f g hf hg s hs oC
    obtain ⟨hal, hlr, hrb, hlt, htr, hβ, hrec, lB, iJ⟩ := hp i
    have hsub : Icc c d ⊆ Icc (l i) (r i) := Icc_subset_Icc hlc hdr
    exact lvQ (b i) v8 hscalar (W i) jo (β i s).2
      (hβ.mono hsub) (fun v hv => hrec v (hsub hv)) (fun v hv => lB v (hsub hv))
      hf hg hs oC
theorem vDo
    (jo : kD.{0}) (j5 : aaM.{u} n)
    {f g : ∀ s, G.Horizontal (R.curve s) × G.Horizontal (R.curve s)}
    (hf : bC1 R (Real.sqrt τ₁) (Real.sqrt τ₂) f)
    (hg : bC1 R (Real.sqrt τ₁) (Real.sqrt τ₂) g)
    (oC : f (Real.sqrt τ₁) = g (Real.sqrt τ₁)) :
    ∀ s ∈ nU τ₁ τ₂, f s = g s := by
  classical
  have v8 := j5.bjb X time I G.e9 G.slices
    G.oZ G.jN G.wC
  have hscalar := ((j5.a1E X time I G.e9 G.slices
    G.oZ G.jN).2 G.wC).bdO
  obtain ⟨m, t, b, l, r, β, hm, ht, hta, htb, hp⟩ := luO R
  let W := fun i => Classical.choice (cmy (b i) v8)
  apply vDt (bC1 R)
    (oZ2 R) (oZ3 R)
    hm t l r ht hta htb ?_ ?_ hf hg oC
  · intro i
    obtain ⟨hal, hlr, hrb, hlt, htr, hβ, hrec, lB, iJ⟩ := hp i
    exact ⟨hal, hlr, hrb, hlt, htr⟩
  · intro i f' g' hf' hg' s hs heq
    obtain ⟨hal, hlr, hrb, hlt, htr, hβ, hrec, lB, iJ⟩ := hp i
    exact lvQ (b i) v8 hscalar (W i) jo (β i s).2
      hβ hrec lB hf' hg' hs heq
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qa X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T a b : ℝ} {x y : G.Point} {p : zH G T a b x y}
theorem oZH (j5 : aaM.{u} n)
    (R : agU G p) (j : G.jN.index)
    (lift : G.Point → (G.oZ.interval (G.jN.interval j)).Point ×
      G.jN.wA j) {U : Set G.Point} (hU : IsOpen U)
    (hlift : Qf (gI n) (gI n) ∞ lift U)
    (hright : ∀ q ∈ U, (G.jN.cylinder j).tol9 (lift q) = q)
    {s : ℝ} (hs : s ∈ nU a b) (hsU : R.curve s ∈ U)
    {J : Set ℝ} (hJ : IsOpen J) (hsJ : s ∈ J) (w : Qb ℝ (Fin n)) :
    ∃ V : aoo G p R,
      (∀ r ∈ nU a b, r ∉ J → ∀ v, V.wJ r v = R.curve r) ∧
      (∀ v, V.wJ s v = (G.jN.cylinder j).tol9
        ((lift (R.curve s)).1,
          (G.jN.wA j).bCZ (lift (R.curve s)).2 (v • w))) ∧
      (axO V s).val = ((G.jN.metric j).abS
        (lift (R.curve s)).1 (lift (R.curve s)).2 w).val := by
  have hpre : R.curve ⁻¹' U ∈ 𝓝[nU a b] s :=
    (R.smooth.continuousOn.mono R.adn s hs).preimage_mem_nhdsWithin
      (hU.mem_nhds hsU)
  obtain ⟨K, hK, hsK, hKsub⟩ := mem_nhdsWithin.mp hpre
  obtain ⟨ζ, vCB, _, hζ, _, hζone⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) ((hK.inter hJ).mem_nhds ⟨hsK, hsJ⟩)
  let η := fun r => ζ r • w
  have hη : Qn ℝ ∞ η := hζ.smul contDiff_const
  have dN1 : tsupport η ⊆ K ∩ J :=
    (tsupport_smul_subset_left ζ (fun _ => w)).trans vCB
  have hsrc : ∀ r ∈ nU a b ∩ tsupport η, R.curve r ∈ U :=
    fun _ hr => hKsub ⟨(dN1 hr.2).1, hr.1⟩
  obtain ⟨V, hV⟩ := vCC R j lift η j5 hU hlift
    hright hη hsrc
  refine ⟨V, ?_, ?_, ?_⟩
  · intro r hr hnot v
    rw [hV r hr v]
    exact d83 R j lift η
      (fun ht => hnot (dN1 ht).2)
  · intro v
    rw [hV s hs v, eQI R j lift η (hright _ hsU)]
    simp only [c1p, η, hζone, one_smul]
  · simpa only [η, hζone, one_smul] using
      vAb R j lift η V hs (hV s hs) (hright _ hsU)
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qa X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  {R : agU G p}
private theorem vCQ {q r : G.Point} (h : q = r)
    (v : G.Horizontal q) : HEq (h.symm ▸ v : G.Horizontal r) v := by
  cases h
  rfl
theorem fP6 (V : aoo G p R)
    (b : G.jN.index) {S P : Set ℝ} (hP : IsOpen P) (hzero : (0 : ℝ) ∈ P)
    {β : ℝ × ℝ → (G.oZ.interval (G.jN.interval b)).Point ×
      G.jN.wA b}
    (hβ : Qf ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞ β (S ×ˢ P))
    (hrec : ∀ r ∈ S, ∀ u ∈ P,
      (G.jN.cylinder b).tol9 (β (r, u)) = V.wJ r u)
    {s : ℝ} (hs : s ∈ S) :
    HEq (axO V s)
      ((G.jN.metric b).abS (β (s, 0)).1 (β (s, 0)).2
        (deriv (fun v => (β (s, v)).2.val) 0)) :=
  (vCQ (V.a0M s) _).trans
    (oZI V b hP hβ hrec hs hzero)
theorem vCK
    (V : aoo G p R) (D : a0L V)
    (b : G.jN.index)
    (v8 : aR5.{u, 0} G.wC G.oZ)
    (W : aZN G.wC (G.jN.cylinder b) (G.jN.metric b))
    (x₀ : G.jN.wA b) {N P : Set ℝ}
    (hN : IsOpen N) (hP : IsOpen P) (hzero : (0 : ℝ) ∈ P)
    {β : ℝ × ℝ → (G.oZ.interval (G.jN.interval b)).Point ×
      G.jN.wA b}
    (hβ : Qf ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞ β
      ((nU τ₁ τ₂ ∩ N) ×ˢ P))
    (hrec : ∀ r ∈ nU τ₁ τ₂ ∩ N, ∀ u ∈ P,
      (G.jN.cylinder b).tol9 (β (r, u)) = V.wJ r u)
    (lB : ∀ r ∈ nU τ₁ τ₂ ∩ N, ∀ u ∈ P,
      (β (r, u)).1.val = T - r ^ 2)
    {s : ℝ} (hs : s ∈ nU τ₁ τ₂ ∩ N) :
    HEq (as7 G R.curve (nU τ₁ τ₂)
        (axO V) D.aD9 s)
      ((G.jN.metric b).abS (β (s, 0)).1 (β (s, 0)).2
        (derivWithin (fun r => deriv (fun v => (β (r, v)).2.val) 0)
            (nU τ₁ τ₂ ∩ N) s +
          M08.aEa W.flow T x₀ (nU τ₁ τ₂ ∩ N)
            (s, (β (s, 0)).2.val)
            (derivWithin (fun r => (β (r, 0)).2.val) (nU τ₁ τ₂ ∩ N) s)
            (deriv (fun v => (β (s, v)).2.val) 0))) := by
  let S := nU τ₁ τ₂ ∩ N
  let γ := fun r => (G.jN.cylinder b).tol9 (β (r, 0))
  let Y : ∀ r, G.Horizontal (γ r) := fun r =>
    (G.jN.metric b).abS (β (r, 0)).1 (β (r, 0)).2
      (deriv (fun v => (β (r, v)).2.val) 0)
  let E := bXg D.aD9 (K := S) inter_subset_left
  have hγ : EqOn R.curve γ S := fun r hr =>
    ((hrec r hr 0 hzero).trans (V.a0M r)).symm
  have hY : ∀ r ∈ S, HEq (axO V r) (Y r) :=
    fun r hr => fP6 V b hP hzero hβ hrec hr
  let E' := d89 E hγ hY
  have aak := hβ.comp (contMDiff_id.prodMk (contMDiff_const (c := (0 : ℝ)))).contMDiffOn
    (fun _ hr => ⟨hr, hzero⟩)
  have hS : UniqueDiffOn ℝ S :=
    (uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.akW p.ad4)).inter hN
  have hc := lvr b v8 W T x₀
    (β := fun r => β (r, 0)) (fun r hr => lB r hr 0 hzero) E' hs (hS s hs)
    ((aak s hs).mdifferentiableWithinAt (by simp))
  have zF : as7 G γ S Y E' s =
      (G.jN.metric b).abS (β (s, 0)).1 (β (s, 0)).2
        (derivWithin (fun r => deriv (fun v => (β (r, v)).2.val) 0) S s +
          M08.aEa W.flow T x₀ S (s, (β (s, 0)).2.val)
            (derivWithin (fun r => (β (r, 0)).2.val) S s)
            (deriv (fun v => (β (s, v)).2.val) 0)) := by
    apply ((G.jN.metric b).abS (β (s, 0)).1 (β (s, 0)).2).symm.injective
    simpa only [Y, ContinuousLinearEquiv.symm_apply_apply] using hc
  exact (heq_of_eq (oZA D.aD9
    (hN.mem_nhds hs.2))).trans
      ((eQO E hγ hY hs).trans (heq_of_eq zF))
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators Topology
universe u
namespace Poincare.bY.ad8
open PoincareMT
variable {n : ℕ} {M : Type u} [Qa M]
  [Qe (Qb ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  [T2Space M] {J : Set ℝ} {F : bY n M J} {O : M}
theorem wzo
    (hC : ai0.{u}) (S : bY.bd4 F O)
    {t K T ε δ A : ℝ} (ht : t ∈ interior J) (htpos : 0 < t)
    (hT : t ≤ T) (hK : 0 ≤ K) (x : M)
    (hbound : ∀ j ≤ 2, (F.connection t).aah j x ≤ K)
    (hε : 0 < ε) (hδ : 0 < δ)
    (hA : dTH n K T + (n : ℝ) * S.bound < A)
    (cQ : dTH n K T * δ ≤ ε)
    (bbH : δ * Real.exp (A * t) ≤ 1)
    (U : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) →
      Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) → ℝ)
    (W : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) → ℝ)
    (hU : ∀ a c, U a c = -U c a)
    (hnonzero : Real.sqrt (∑ a, ∑ c, (U a c) ^ 2) ≠ 0 ∨
      Real.sqrt (∑ a, (W a) ^ 2) ≠ 0)
    (hQ : ∀ᶠ y in 𝓝 x, let b := (F.metric t).orthonormalBasis y
      (Matrix.fromBlocks
        (fun ac de : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) y)) ×
            Fin (Module.finrank ℝ (TangentSpace (𝓡 n) y)) =>
          (F.connection t).jW y (b ac.1) (b ac.2) (b de.1) (b de.2) +
            (δ * Real.exp (A * t)) * aNX ac.1 ac.2 de.1 de.2)
        (fun ac d => akR (F.connection t) y (b ac.1) (b ac.2) (b d))
        (fun c de => akR (F.connection t) y (b de.1) (b de.2) (b c))
        (fun a c => aLs (F.connection t) t y (b a) (b c) +
          (ε * Real.exp (A * t) * S.toFun y / t) * (if a = c then 1 else 0))).PosSemidef)
    (aag : cSJ F 0 t x
      (fun s y => ε * Real.exp (A * s) * S.toFun y / s)
      (fun s => δ * Real.exp (A * s)) U W t = 0) :
    0 < deriv (cSJ F 0 t x
      (fun s y => ε * Real.exp (A * s) * S.toFun y / s)
      (fun s => δ * Real.exp (A * s)) U W) t := by
  have ipy := ((S.fTu ε A t x).div
    (hasDerivAt_id t) htpos.ne').differentiableAt
  have eaN := (((hasDerivAt_id t).const_mul A).exp.const_mul δ).differentiableAt
  have ipz : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => ε * Real.exp (A * t) * S.toFun y / t) := by
    simpa only [mul_div_right_comm, Pi.mul_apply] using!
      (contMDiff_const.mul S.smooth : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞
        (fun y => (ε * Real.exp (A * t) / t) * S.toFun y))
  have hα : 0 ≤ ε * Real.exp (A * t) * S.toFun x / t :=
    div_nonneg (mul_nonneg (mul_nonneg hε.le (Real.exp_nonneg _))
      (zero_le_one.trans (S.one_le x))) htpos.le
  have hd := wyV hC F 0
    ht (by simpa using htpos) (by simpa using hT) hK x hbound
    (fun s y => ε * Real.exp (A * s) * S.toFun y / s)
    (fun s => δ * Real.exp (A * s)) ipy eaN ipz
    hα (mul_nonneg hδ.le (Real.exp_nonneg _)) bbH U W hU
    (by simpa only [sub_zero] using hQ) aag
  have hs := S.wmP hε hδ hA
    (interior_subset ht) htpos cQ hnonzero x
  simp only [Real.sq_sqrt (Finset.sum_nonneg (fun a _ => sq_nonneg (W a))),
    Real.sq_sqrt (Finset.sum_nonneg (fun a _ =>
      Finset.sum_nonneg (fun c _ => sq_nonneg (U a c))))] at hs
  exact hs.trans_le (by simpa only [sub_zero] using hd)
end Poincare.bY.ad8
end
section
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} [Qa M]
  [Qe (Qb ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M] {J : Set ℝ}
  {F : bY n M J} {O : M}
theorem bd4.phN
    (S : bd4 F O)
    (kZ : ∀ r : ℝ, Qj {x | S.toFun x ≤ r})
    {u du : M → ℝ → ℝ} {C B T : ℝ}
    (hC : 0 ≤ C) (hT : Icc 0 T ⊆ J)
    (hu : Qi (Function.uncurry u) (univ ×ˢ Icc 0 T))
    (hsmooth : ∀ t ∈ Icc 0 T,
      Qo (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => u x t))
    (hderiv : ∀ x t, t ∈ Ioc 0 T →
      Qp (u x) (du x t) (Icc 0 T) t)
    (hbound : ∀ x t, t ∈ Icc 0 T → u x t ≤ B)
    (alz : ∀ x t, t ∈ Ioc 0 T →
      du x t - (F.connection t).laplacian (fun y => u y t) x ≤ C * u x t)
    (oC : ∀ x, u x 0 ≤ 0) :
    ∀ x t, t ∈ Icc 0 T → u x t ≤ 0 := by
  intro x t ht
  by_contra hnot
  have hpos : 0 < u x t := lt_of_not_ge hnot
  let A := C + (n : ℝ) * S.bound + 1
  have hL : 0 ≤ (n : ℝ) * S.bound := mul_nonneg (Nat.cast_nonneg _) S.bound_nonneg
  have hA : 0 < A := by dsimp [A]; linarith
  have apU : C + (n : ℝ) * S.bound < A := by dsimp [A]; linarith
  obtain ⟨ε, hε, cQ⟩ := S.wmN
    (isCompact_singleton : Qj {x}) (half_pos hpos) A T hA.le
  let φ : M → ℝ → ℝ := fun y s => ε * Real.exp (A * s) * S.toFun y
  let v : M → ℝ → ℝ := fun y s => u y s - φ y s
  let dv : M → ℝ → ℝ := fun y s => du y s - A * φ y s
  have c8G (s : ℝ) : Qo (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => φ y s) :=
    contMDiff_const.mul S.smooth
  have wna : Continuous (Function.uncurry φ) :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_snd))).mul
      (S.smooth.continuous.comp continuous_fst)
  have hv : Qi (Function.uncurry v) (univ ×ˢ Icc 0 T) :=
    hu.sub wna.continuousOn
  have hdv : ∀ y s, s ∈ Ioc 0 T →
      Qp (v y) (dv y s) (Icc 0 T) s := by
    intro y s hs
    exact (hderiv y s hs).sub (S.fTu ε A s y).hasDerivWithinAt
  have wnb : ∃ K : Set M, Qj K ∧
      ∀ y ∉ K, ∀ s ∈ Icc 0 T, v y s ≤ 0 := by
    have jG (y : M) (s : Icc 0 T) : ε * S.toFun y ≤ φ y s := by
      have he : 1 ≤ Real.exp (A * (s : ℝ)) :=
        Real.one_le_exp (mul_nonneg hA.le s.property.1)
      have hh : 0 ≤ S.toFun y := by linarith [S.one_le y]
      dsimp [φ]
      exact mul_le_mul_of_nonneg_right (by nlinarith) hh
    obtain ⟨K, hK, hout⟩ := Poincare.acI.wnc
      (I := Icc 0 T) kZ hε (u := fun y s => u y s) (φ := fun y s => φ y s)
      (fun y s => hbound y s s.property) jG
    exact ⟨K, hK, fun y hy s hs => hout y hy ⟨s, hs⟩⟩
  obtain ⟨K, hK, hout⟩ := wnb
  have bE7 (y) : v y 0 ≤ 0 := by
    have hp := S.phB hε.le hA.le (le_refl (0 : ℝ)) y
    dsimp [v, φ]
    linarith [oC y]
  have gtK : ∀ y s, s ∈ Ioc 0 T → 0 < v y s →
      (∀ z, v z s ≤ v y s) → dv y s ≤ C * v y s := by
    intro y s hs _ hmax
    have hs' : s ∈ Icc 0 T := ⟨hs.1.le, hs.2⟩
    have hvs : Qo (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun z => v z s) :=
      (hsmooth s hs').sub (c8G s)
    have ab7 := (F.connection s).laplacian_nonpos_of_isLocalMax hvs
      (Filter.Eventually.of_forall hmax)
    have phO := S.phG hε apU (hT hs') y
    rw [(S.fTu ε A s y).deriv] at phO
    have hsub := (F.connection s).laplacian_sub (hsmooth s hs') (c8G s) y
    change (F.connection s).laplacian (fun z => v z s) y =
      (F.connection s).laplacian (fun z => u z s) y -
        (F.connection s).laplacian (fun z => φ z s) y at hsub
    rw [hsub] at ab7
    change C * φ y s < A * φ y s -
      (F.connection s).laplacian (fun z => φ z s) y at phO
    dsimp only [dv, v]
    nlinarith [alz y s hs]
  have wnd := Poincare.acI.jmQ
    hK hv hdv gtK bE7 hout x t ht
  have aEn := cQ t ht x rfl
  change u x t - ε * Real.exp (A * t) * S.toFun x ≤ 0 at wnd
  linarith
theorem bd4.phP
    [T3Space M] [PreconnectedSpace M] (S : bd4 F O)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) (hcomplete : mC (F.metric t₀))
    {u du : M → ℝ → ℝ} {C B T : ℝ}
    (hC : 0 ≤ C) (hT : Icc 0 T ⊆ J)
    (hu : Qi (Function.uncurry u) (univ ×ˢ Icc 0 T))
    (hsmooth : ∀ t ∈ Icc 0 T,
      Qo (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => u x t))
    (hderiv : ∀ x t, t ∈ Ioc 0 T →
      Qp (u x) (du x t) (Icc 0 T) t)
    (hbound : ∀ x t, t ∈ Icc 0 T → u x t ≤ B)
    (alz : ∀ x t, t ∈ Ioc 0 T →
      du x t - (F.connection t).laplacian (fun y => u y t) x ≤ C * u x t)
    (oC : ∀ x, u x 0 ≤ 0) :
    ∀ x t, t ∈ Icc 0 T → u x t ≤ 0 :=
  S.phN (S.lGW ht₀ hcomplete)
    hC hT hu hsmooth hderiv hbound alz oC
end PoincareMT.bY
end
section
open Set
open scoped Manifold ContDiff Bundle
open scoped BigOperators
universe u
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} [Qa M]
  [Qe (Qb ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {O : M}
lemma bd4.wmC
    (S : bd4 F O) (V : Set M)
    (kZ : ∀ r : ℝ, Qj {x | S.toFun x ≤ r ∧ x ∈ V})
    {C ε δ A T : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (hδ : 0 < δ) (hA : 0 ≤ A) :
    ∃ K : Set M, Qj K ∧ K ⊆ V ∧ ∀ t ∈ Ioc 0 T, ∀ x ∈ V, x ∉ K →
      ∀ q u w : ℝ, -C * w ^ 2 - C * u * w ≤ q → u ≠ 0 ∨ w ≠ 0 →
        0 < q + (ε * Real.exp (A * t) * S.toFun x / t) * w ^ 2 +
          (δ * Real.exp (A * t)) * u ^ 2 := by
  let B := C + C ^ 2 / (2 * δ) + 1
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨{x | S.toFun x ≤ T * B / ε ∧ x ∈ V}, kZ _, fun _ hx => hx.2, ?_⟩
  intro t ht x hxV hx q u w jG hnonzero
  have hx' : T * B < S.toFun x * ε :=
    (div_lt_iff₀ hε).mp (lt_of_not_ge (fun h => hx ⟨h, hxV⟩))
  have he : 1 ≤ Real.exp (A * t) := Real.one_le_exp (mul_nonneg hA ht.1.le)
  have jg : S.toFun x * ε ≤ ε * Real.exp (A * t) * S.toFun x := by
    have hh : 0 ≤ S.toFun x := (le_of_lt zero_lt_one).trans (S.one_le x)
    nlinarith [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he hε.le) hh]
  have hα : B < ε * Real.exp (A * t) * S.toFun x / t :=
    (lt_div_iff₀ ht.1).mpr
      ((by nlinarith only [mul_le_mul_of_nonneg_right ht.2 hB.le] : B * t ≤ T * B)
        |>.trans_lt (hx'.trans_le jg))
  have hp := Poincare.bY.ad8.phA hδ
    (show C + C ^ 2 / (2 * δ) < ε * Real.exp (A * t) * S.toFun x / t by
      dsimp [B] at hα
      linarith only [hα]) jG hnonzero
  have hψ : δ ≤ δ * Real.exp (A * t) := by nlinarith only [he, hδ]
  have hψu := mul_le_mul_of_nonneg_right hψ (sq_nonneg u)
  linarith only [hp, hψu]
lemma bd4.lGV
    (S : bd4 F O)
    {C ε δ A : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (hδ : 0 < δ) (hA : 0 ≤ A) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioc 0 t₀, ∀ x,
      ∀ q u w : ℝ, -C * w ^ 2 - C * u * w ≤ q → u ≠ 0 ∨ w ≠ 0 →
        0 < q + (ε * Real.exp (A * t) * S.toFun x / t) * w ^ 2 +
          (δ * Real.exp (A * t)) * u ^ 2 := by
  obtain ⟨t₀, ht₀, hpos⟩ :=
    Poincare.bY.ad8.lGV hC hε hδ
  refine ⟨t₀, ht₀, ?_⟩
  intro t ht x q u w jG hnonzero
  apply hpos t ht q u w _ _ jG hnonzero
  · exact div_le_div_of_nonneg_right (S.phB hε.le hA ht.1.le x) ht.1.le
  · have he := Real.one_le_exp (mul_nonneg hA ht.1.le)
    nlinarith only [he, hδ]
end PoincareMT.bY
namespace Poincare.bY.ad8
open PoincareMT
end Poincare.bY.ad8
end
section
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qa M]
  [Qe (Qb ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
  {A : apa F T iE p} {Z W : Qc (𝓡 n) p} {c b : ℝ}
local notation "Q" => EuclideanSpace ℝ (Fin n)
namespace cKG
noncomputable def iFp (D : cKG A Z W c b) (r : ℝ) : Q →L[ℝ] ℝ :=
  mlB A Z W c r + fderiv ℝ D.cmC (cct A Z W c r)
theorem lwn [Qk M]
    (D : cKG A Z W c b)
    (jo : kD.{u}) (hL : an6 F T iE)
    (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (hc : 0 < c) (hcb : c < b) (hmax : b < iE) :
    ∀ᶠ r in 𝓝 (0 : ℝ),
      fderiv ℝ D.cost (r, 0) (1, 0) = D.iFp r (deriv (cct A Z W c) r) ∧
      ∀ v : Q, fderiv ℝ D.cost (r, 0) (0, v) = D.iFp r v := by
  let a := cct A Z W c
  have ha : ∀ᶠ r in 𝓝 (0 : ℝ), DifferentiableAt ℝ a r :=
    ((D.av5.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono
      (fun _ h ↦ h.differentiableAt (by simp))
  have nT : ∀ᶠ r in 𝓝 (0 : ℝ), (0, a r) ∈ D.parameters :=
    (continuousAt_const.prodMk D.av5.continuousAt).preimage_mem_nhds
      (D.cgK.mem_nhds D.aCc)
  filter_upwards [D.qfY, nT, ha] with r hr hrf hra
  have hprefix := (D.fQx jo aaJ ko hc hcb hmax (r, a r) hr).differentiableAt
    (by simp)
  have htail := (D.fQy jo aaJ ko hc hcb hmax (a r) hrf).differentiableAt
    (by simp)
  have zF (w : ℝ × Q) : fderiv ℝ D.cost (r, 0) w =
      D.iFp r (fderiv ℝ a r w.1 + w.2) :=
    lwo D.cue D.cmC a (mlB A Z W c r) r
      hprefix htail hra (D.y74 jo hL aaJ ko hc hcb hmax r hr) w
  refine ⟨?_, ?_⟩
  · simpa only [add_zero, fderiv_apply_one_eq_deriv, a] using zF (1, 0)
  · intro v
    simpa only [map_zero, zero_add] using zF (0, v)
end cKG
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology BigOperators
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qa M]
  [Qe (Qb ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M] [Qk M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "V" => Fin n → ℝ
set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
theorem y7Q
    (jo : kD.{u}) (hL : an6 F T iE)
    (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (A : apa F T iE p) (Z : Qc (𝓡 n) p)
    (b : ℝ) (hb : 0 < b) (hmax : b < iE)
    (hmin : aEx F T 0 b (A.path Z b hb hmax))
    (P : Fin n → ∀ s, Qc (𝓡 n) (A.wJ Z s))
    (U : Set ℝ) (hU : IsOpen U) (hKU : Set.Icc 0 (Real.sqrt b) ⊆ U)
    (htime : U ⊆ Set.Ioo (-Real.sqrt iE) (Real.sqrt iE))
    (hα : Qf (𝓘(ℝ, ℝ)) (𝓡 n) ∞ (A.wJ Z) U)
    (hP : ∀ i, aL5 F T (A.wJ Z) (P i) U)
    (hpair : ∀ s ∈ U, ∀ i j, (F.metric (T - s ^ 2)).inner (A.wJ Z s)
      (P i s) (P j s) = if i = j then 1 else 0)
    (f : V × ℝ → M) (Ω : Set (V × ℝ)) (hΩ : IsOpen Ω)
    (hf : Qf (𝓘(ℝ, V × ℝ)) (𝓡 n) ∞ f Ω)
    (ahG : ∀ s ∈ Set.Icc 0 (Real.sqrt b), ((0 : V), s) ∈ Ω)
    (hbase : ∀ s, f (0, s) = A.wJ Z s)
    (nT : ∀ x, f (x, 0) = p)
    (aKL : ∀ s ∈ Set.Icc 0 (Real.sqrt b), ∀ x : V,
      (jV (n := n) (fun r : ℝ ↦ f (r • x, s)) 0 : E) =
        ∑ i, x i • ((s / Real.sqrt b) • P i s))
    (B : M × ℝ → ℝ) (O : Set M) (hO : IsOpen O) (hqO : A.gamma Z b ∈ O)
    (hB : Qf (𝓡 n) (𝓘(ℝ, ℝ)) ∞ (fun q ↦ B (q, b)) O)
    (hdf : ∀ v : Qc (𝓡 n) (A.gamma Z b),
      mvfderiv (𝓡 n) (fun q ↦ B (q, b)) (A.gamma Z b) v =
        (F.metric (T - b)).inner (A.gamma Z b) (jV (A.gamma Z) b) v)
    (hpull : (fun z : V × ℝ ↦ B (f (z.1, Real.sqrt z.2), z.2)) =ᶠ[𝓝 (0, b)]
      (fun z ↦ ag4 F T 0 z.2 (fun t ↦ f (z.1, Real.sqrt t)) /
        (2 * Real.sqrt z.2))) :
    cic F T B b (A.gamma Z b) =
      (n : ℝ) / (2 * b) - (F.connection (T - b)).aF (A.gamma Z b) -
        bwq F T (A.gamma Z)
          (cvH F T (A.gamma Z)) b / (2 * b * Real.sqrt b) := by
  classical
  let c := Real.sqrt b
  let K := abF 0 b
  have hc : 0 < c := Real.sqrt_pos.mpr hb
  have hc2 : c ^ 2 = b := Real.sq_sqrt hb.le
  have hcK : c ∈ K := ⟨Real.sqrt_le_sqrt hb.le, le_rfl⟩
  have b1U : K ⊆ U := by simpa only [K, abF, Real.sqrt_zero] using hKU
  have j6 : A.wJ Z c = A.gamma Z b := by
    rw [A.azL Z c ⟨hc.le, Real.sqrt_lt_sqrt hb.le hmax⟩, hc2]
  let Y : Fin n → ∀ s, Qc (𝓡 n) (A.wJ Z s) :=
    fun i s ↦ (s / c) • P i s
  have hY (i : Fin n) : Qf (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ (⟨A.wJ Z s, Y i s⟩ : TangentBundle (𝓡 n) M)) U :=
    f1U (A.wJ Z) (P i) (fun s ↦ s / c) U hU hα
      (contDiffOn_id.div_const c) (hP i).smooth
  let HP (i : Fin n) := Classical.choice (eem
    (A.wJ Z) (P i) U K hU b1U isCompact_Icc hα (hP i).smooth)
  let HY (i : Fin n) := Classical.choice (eem
    (A.wJ Z) (Y i) U K hU b1U isCompact_Icc hα (hY i))
  choose W cUa hWf hWa using fun i : Fin n ↦
    y7P jo aaJ ko A Z b hb hmax
      f Ω hΩ hf ahG hbase nT (Pi.single i (1 : ℝ))
  have aaL (i : Fin n) (s : ℝ) (hs : s ∈ K) :
      (atq (W i).toaqx s : E) = (s / c) • P i s := by
    have w8 : (fun u ↦ (W i).wJ s u) =
        (fun u : ℝ ↦ f (u • Pi.single i (1 : ℝ), s)) := funext (hWf i s)
    change (jV (fun u ↦ (W i).wJ s u) 0 : E) = _
    rw [w8]
    have hs' : s ∈ Set.Icc 0 (Real.sqrt b) := by
      simpa only [K, abF, Real.sqrt_zero] using hs
    simpa [Pi.single_apply] using aKL s hs' (Pi.single i (1 : ℝ))
  have y7R (i : Fin n) : (fun u ↦ B ((W i).wJ c u, b)) =ᶠ[𝓝 (0 : ℝ)]
      (fun u ↦ brw (W i).toaqx u / (2 * c)) := by
    have htend : Tendsto (fun u : ℝ ↦ (u • Pi.single i (1 : ℝ), b)) (𝓝 0) (𝓝 (0, b)) := by
      have hcont : Continuous (fun u : ℝ ↦ (u • Pi.single i (1 : ℝ), b)) :=
        (continuous_id.smul continuous_const).prodMk continuous_const
      simpa only [zero_smul] using hcont.tendsto (0 : ℝ)
    have h := hpull.comp_tendsto htend
    filter_upwards [h] with u hu
    rw [hWf i c u, hWa i u]
    exact hu
  choose D hH using fun i : Fin n ↦ y7S
    jo hL aaJ ko A Z b hb hmax hmin (fun q ↦ B (q, b)) O hO hqO hB
      hdf (W i) (cUa i) (y7R i)
  have yP (i : Fin n) : (atq (W i).toaqx c : E) = P i c := by
    rw [aaL i c hcK, div_self hc.ne', one_smul]
  have hdiag (i : Fin n) :
      (F.connection (T - b)).k8 (fun q ↦ B (q, b)) (A.gamma Z b) (P i c) (P i c) =
        by1 (W i).toaqx (D i) / (2 * c) := by
    have h := hH i
    change (F.connection (T - b)).k8 (fun q ↦ B (q, b)) (A.gamma Z b)
      (atq (W i).toaqx c) (atq (W i).toaqx c) =
        by1 (W i).toaqx (D i) / (2 * c) at h
    rw [yP i] at h
    exact h
  have htrace : (∑ i, (F.connection (T - b)).k8 (fun q ↦ B (q, b))
      (A.gamma Z b) (P i c) (P i c)) = cic F T B b (A.gamma Z b) := by
    letI : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
      ⟨(F.metric (T - c ^ 2)).toRiemannianMetric⟩
    have iFh (i j : Fin n) : (F.metric (T - c ^ 2)).inner (A.gamma Z b) (P i c) (P j c) =
        if i = j then 1 else 0 := by
      rw [← j6]
      exact hpair c (b1U hcK) i j
    obtain ⟨e, he⟩ := iFf (F.metric (T - c ^ 2))
      (A.gamma Z b) (fun i ↦ (P i c : E)) iFh
    have h := mkg F T iE aaJ ko
      (A.gamma Z b) c (htime (b1U hcK)) (fun q ↦ B (q, b)) O hO hqO hB e
    have h' : (∑ i, (F.connection (T - c ^ 2)).k8 (fun q ↦ B (q, b))
        (A.gamma Z b) (P i c) (P i c)) =
        (F.connection (T - c ^ 2)).laplacian (fun q ↦ B (q, b)) (A.gamma Z b) := by
      simpa only [he] using h
    rw [hc2] at h'
    exact h'
  have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun i _ ↦ hdiag i)
  rw [htrace, ← Finset.sum_div,
    mka jo aaJ ko A Z b hb hmax P U hU b1U
      htime hα hP hpair HP HY W cUa aaL D] at hsum
  change cic F T B b (A.gamma Z b) =
    ((n : ℝ) / c - 2 * c * (F.connection (T - c ^ 2)).aF (A.wJ Z c) -
      bwq F T (A.gamma Z)
        (cvH F T (A.gamma Z)) b / c ^ 2) / (2 * c) at hsum
  rw [hc2, j6] at hsum
  have cOt (R Q : ℝ) : ((n : ℝ) / c - 2 * c * R - Q / b) / (2 * c) =
      (n : ℝ) / (2 * b) - R - Q / (2 * b * c) := by
    rw [← hc2]
    field_simp [hc.ne'] <;> ring
  exact hsum.trans (cOt _ _)
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology BigOperators
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qa M]
  [Qe (Qb ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M] [Qk M] [T2Space M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
local notation "E" => EuclideanSpace ℝ (Fin n)
set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
theorem y6A
    (jo : kD.{u}) (hL : an6 F T iE)
    (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (A : apa F T iE p) (Z : Qc (𝓡 n) p)
    (b : ℝ) (hb : 0 < b) (hmax : b < iE)
    (hmin : aEx F T 0 b (A.path Z b hb hmax))
    (f : M → ℝ) (O : Set M) (hO : IsOpen O) (hqO : A.gamma Z b ∈ O)
    (hf : Qf (𝓡 n) (𝓘(ℝ, ℝ)) ∞ f O)
    (hvalue : f (A.gamma Z b) = A.action Z b / (2 * Real.sqrt b))
    (jG : ∀ᶠ q in 𝓝 (A.gamma Z b), f q ≤ aat F T p q b) :
    (F.connection (T - b)).laplacian f (A.gamma Z b) ≤
      (n : ℝ) / (2 * b) - (F.connection (T - b)).aF (A.gamma Z b) -
        bwq F T (A.gamma Z)
          (cvH F T (A.gamma Z)) b / (2 * b * Real.sqrt b) := by
  classical
  let c := Real.sqrt b
  let K := abF 0 b
  have hc : 0 < c := Real.sqrt_pos.mpr hb
  have hc2 : c ^ 2 = b := Real.sq_sqrt hb.le
  have hcK : c ∈ K := by simp only [K, abF, Real.sqrt_zero, Set.mem_Icc]; exact ⟨hc.le, le_rfl⟩
  have j6 : A.wJ Z c = A.gamma Z b :=
    (A.azL Z c ⟨hc.le, Real.sqrt_lt_sqrt hb.le hmax⟩).trans (congrArg (A.gamma Z) hc2)
  obtain ⟨U, P, hU, _, b1U, htime, hα, hP, hpair⟩ :=
    mkH aaJ ko A Z b hb hmax
  have hKU : K ⊆ U := by simpa only [K, abF, Real.sqrt_zero] using b1U
  let Y : Fin n → ∀ s, Qc (𝓡 n) (A.wJ Z s) :=
    fun i s ↦ (s / c) • P i s
  have hY (i : Fin n) : Qf (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ (⟨A.wJ Z s, Y i s⟩ : TangentBundle (𝓡 n) M)) U :=
    f1U (A.wJ Z) (P i) (fun s ↦ s / c) U hU hα
      (contDiffOn_id.div_const c) (hP i).smooth
  let HP (i : Fin n) := Classical.choice (eem
    (A.wJ Z) (P i) U K hU hKU isCompact_Icc hα (hP i).smooth)
  let HY (i : Fin n) := Classical.choice (eem
    (A.wJ Z) (Y i) U K hU hKU isCompact_Icc hα (hY i))
  choose V hbase aaL using fun i : Fin n ↦
    gME jo aaJ ko A Z b hb hmax
      (Y i) U hU b1U hα (hY i) (by simp [Y])
  choose D hH using fun i : Fin n ↦ mkf
    jo hL aaJ ko A Z b hb hmax hmin f O hO hqO hf hvalue jG (V i) (hbase i)
  have f1V (i : Fin n) : ∀ s ∈ K,
      (atq (V i).toaqx s : E) = (s / c) • P i s := by
    simpa only [K, abF, Real.sqrt_zero, Y] using aaL i
  have yP (i : Fin n) : (atq (V i).toaqx c : E) = P i c := by
    rw [f1V i c hcK, div_self hc.ne', one_smul]
  have hdiag (i : Fin n) : (F.connection (T - b)).k8 f (A.gamma Z b) (P i c) (P i c) ≤
      by1 (V i).toaqx (D i) / (2 * c) := by
    have h := hH i
    change (F.connection (T - b)).k8 f (A.gamma Z b)
      (atq (V i).toaqx c) (atq (V i).toaqx c) ≤
        by1 (V i).toaqx (D i) / (2 * c) at h
    rw [yP i] at h
    exact h
  have htrace : (∑ i, (F.connection (T - b)).k8 f (A.gamma Z b) (P i c) (P i c)) =
      (F.connection (T - b)).laplacian f (A.gamma Z b) := by
    letI : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
      ⟨(F.metric (T - c ^ 2)).toRiemannianMetric⟩
    have iFh (i j : Fin n) : (F.metric (T - c ^ 2)).inner (A.gamma Z b) (P i c) (P j c) =
        if i = j then 1 else 0 := by
      rw [← j6]
      exact hpair c (hKU hcK) i j
    obtain ⟨e, he⟩ := iFf (F.metric (T - c ^ 2))
      (A.gamma Z b) (fun i ↦ (P i c : E)) iFh
    have h := mkg F T iE aaJ ko
      (A.gamma Z b) c (htime (hKU hcK)) f O hO hqO hf e
    have h' : (∑ i, (F.connection (T - c ^ 2)).k8 f (A.gamma Z b) (P i c) (P i c)) =
        (F.connection (T - c ^ 2)).laplacian f (A.gamma Z b) := by
      simpa only [he] using h
    rw [hc2] at h'
    exact h'
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hdiag i)
  rw [htrace, ← Finset.sum_div,
    mka jo aaJ ko A Z b hb hmax P U hU hKU
      htime hα hP hpair HP HY V hbase f1V D] at hsum
  change (F.connection (T - b)).laplacian f (A.gamma Z b) ≤
    ((n : ℝ) / c - 2 * c * (F.connection (T - c ^ 2)).aF (A.wJ Z c) -
      bwq F T (A.gamma Z)
        (cvH F T (A.gamma Z)) b / c ^ 2) / (2 * c) at hsum
  rw [hc2, j6] at hsum
  have cOt (R Q : ℝ) : ((n : ℝ) / c - 2 * c * R - Q / b) / (2 * c) =
      (n : ℝ) / (2 * b) - R - Q / (2 * b * c) := by
    rw [← hc2]
    field_simp [hc.ne'] <;> ring
  exact hsum.trans_eq (cOt _ _)
end PoincareMT.xT
end
section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
namespace PoincareMT.aaE
theorem za2 {τ R m : ℝ} (hτ : 0 < τ)
    (acn : τ * R + m ≤ 2) :
    R / 2 - m / (2 * τ) ≤ (1 - m) / τ := by
  apply (mul_le_mul_iff_right₀ hτ).mp
  have hleft : τ * (R / 2 - m / (2 * τ)) = (τ * R - m) / 2 := by
    field_simp [hτ.ne']
    <;> ring
  have hright : τ * ((1 - m) / τ) = 1 - m := by
    field_simp [hτ.ne']
  rw [hleft, hright]
  linarith
end PoincareMT.aaE
namespace PoincareMT.oz
open aaE aaE.aun
variable {M : Type*} [Qa M]
  [Qe (Qb ℝ (Fin 2)) M] [Qg (𝓡 2) ∞ M]
  [Qq M] [BorelSpace M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qk M]
theorem za3 (K : oz 2 M)
    (p : M) {τ : ℝ} (hτ : 0 < τ) :
    ∃ (b : ℝ → ℝ) (d : ℝ), b τ = K.aZ9 p τ ∧
      HasDerivAt b d τ ∧
      (∀ u : ℝ, τ ≤ u → K.aZ9 p u ≤ b u) ∧
      d ≤ (1 - K.aZ9 p τ) / τ := by
  obtain ⟨q, S, E, hq0, afT, hmin, atM, yP⟩ :=
    K.zad p hτ
  have acn := K.mlZ hτ q S E
    (fun r hr => hmin r (hr.trans hq0)) atM yP afT
  obtain ⟨b, hb, hd, hsupport⟩ :=
    K.za4 p hτ q S hq0 afT
  exact ⟨b, _, hb, hd, hsupport, za2 hτ acn⟩
theorem y94 (K : oz 2 M)
    (p : M) {τ : ℝ} (hτ : 0 < τ) : K.aZ9 p τ ≤ 1 := by
  apply zaa
    (K.y91 p) ?_ ?_ hτ
  · intro ε hε
    have hopen : (0 : ℝ) ∈ Iio (1 + ε) := by
      change 0 < 1 + ε
      linarith
    filter_upwards [(K.za5 p).eventually
      (Iio_mem_nhds hopen)] with s hs
    exact hs.le
  · intro t ht ε hε
    obtain ⟨b, d, hb, hd, hsupport, hbound⟩ :=
      K.za3 p ht
    refine ⟨b, d, hb, hd, ?_, by linarith⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact hsupport s (le_of_lt hs)
end PoincareMT.oz
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qa M]
  [Qe (Qb ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M] [Qk M] [T3Space M] [SecondCountableTopology M]
theorem qfn {J : Set ℝ}
    (F : bY n M J) (jo : kD.{u})
    (T iE : ℝ) (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (acn : azg F (Set.Icc (T - iE) T))
    (hL : an6 F T iE) (p : M) (A : apa F T iE p) :
    IsOpen A.ahS := by
  letI : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let Φ : Qc (𝓡 n) p × ℝ → M × ℝ := fun z ↦ (A.gamma z.1 z.2, z.2)
  have hΦ : Qi Φ (Set.univ ×ˢ Set.Ioo 0 iE) :=
    A.bwt.continuousOn.prodMk continuous_snd.continuousOn
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hu := hz.1
  have hb := hz.2
  have ht : 0 < z.2 := by obtain ⟨ht, _, _⟩ := hu; exact ht
  have hm : z.2 < iE := by obtain ⟨_, hm, _⟩ := hu; exact hm
  obtain ⟨e, hze, hsub, he, _, hderiv⟩ := mk6 A z ht hm hb
  obtain ⟨N, hN, hzN, _, aBd⟩ := y6p F jo T iE
    aaJ ko acn hL p A z.1 z.2 hu e.source e.open_source hze
  let V := e.source ∩ Φ ⁻¹' N
  have hV : IsOpen V := (hΦ.mono hsub).isOpen_inter_preimage e.open_source hN
  have hzV : z ∈ V := ⟨hze, hzN⟩
  apply Filter.mem_of_superset (hV.mem_nhds hzV)
  intro w hw
  have hwt := (hsub hw.1).2
  have hvec (Y : Qc (𝓡 n) p) (j6 : A.gamma Y w.2 = A.gamma w.1 w.2)
      (hmin : aEx F T 0 w.2 (A.path Y w.2 hwt.1 hwt.2)) : Y = w.1 := by
    have hYN : (A.gamma Y w.2, w.2) ∈ N := by rw [j6]; exact hw.2
    have hYe : (Y, w.2) ∈ e.source := aBd Y w.2 hwt.1 hwt.2 hYN hmin
    have heq : e (Y, w.2) = e w := by
      rw [he hYe, he hw.1]
      exact Prod.ext j6 rfl
    exact congrArg Prod.fst (e.injOn hYe hw.1 heq)
  obtain ⟨Y, j6, jtx⟩ := gMI jo hL
    aaJ ko A w.2 hwt.1 hwt.2 (A.gamma w.1 w.2)
  have hmin : aEx F T 0 w.2 (A.path w.1 w.2 hwt.1 hwt.2) := by
    simpa only [hvec Y j6 jtx] using jtx
  exact ⟨(mkU jo hL aaJ ko A w.1 w.2
    hwt.1 hwt.2).mpr ⟨hmin, hvec⟩, hderiv w hw.1⟩
theorem y6h {J : Set ℝ}
    (F : bY n M J) (jo : kD.{u})
    (T iE : ℝ) (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (acn : azg F (Set.Icc (T - iE) T))
    (hL : an6 F T iE) (p : M) (A : apa F T iE p) :
    A.ahS = A.lxO := by
  have hopen := qfn F jo T iE aaJ ko
    acn hL p A
  ext z
  constructor
  · intro hz
    obtain ⟨ht, hm, _⟩ := hz.1
    refine ⟨ht, hm, hz.2, (fun W : Qc (𝓡 n) p ↦ (W, z.2)) ⁻¹' A.ahS,
      hopen.preimage (continuous_id.prodMk continuous_const), hz, ?_⟩
    intro W hW
    exact hW.1
  · rintro ⟨_, _, hb, N, _, hzN, hN⟩
    exact ⟨hN z.1 hzN, hb⟩
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qa M]
  [Qe (Qb ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
set_option backward.isDefEq.respectTransparency false in
theorem y59 (g : RiemannianMetric n M) (p : M)
    (v : Qc (𝓡 n) p) (hv : g.inner p v v = 1) :
    ∃ (e : Fin n → Qc (𝓡 n) p) (i : Fin n), e i = v ∧
      ∀ j k, g.inner p (e j) (e k) = if j = k then 1 else 0 := by
  classical
  letI : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  letI : FiniteDimensional ℝ (Qc (𝓡 n) p) :=
    inferInstanceAs (FiniteDimensional ℝ (Qb ℝ (Fin n)))
  have hdim : Module.finrank ℝ (Qc (𝓡 n) p) = n := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n
    simp
  have hon : Orthonormal ℝ ((↑) : ({v} : Set (Qc (𝓡 n) p)) → Qc (𝓡 n) p) := by
    apply orthonormal_iff_ite.mpr
    intro x y
    have hx : (x : Qc (𝓡 n) p) = v := Set.mem_singleton_iff.mp x.property
    have hy : (y : Qc (𝓡 n) p) = v := Set.mem_singleton_iff.mp y.property
    have hxy : x = y := Subtype.ext (hx.trans hy.symm)
    simp only [hxy, if_true, hx, hy]
    exact hv
  obtain ⟨S, b, hS, hb⟩ := hon.exists_orthonormalBasis_extension
  have hcard : Fintype.card S = n := by
    rw [← Module.finrank_eq_card_basis b.toBasis, hdim]
  let σ : S ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let e := b.reindex σ
  let j : S := ⟨v, hS (Set.mem_singleton v)⟩
  refine ⟨e, σ j, ?_, orthonormal_iff_ite.mp e.orthonormal⟩
  simp only [e, OrthonormalBasis.coe_reindex, Function.comp_apply, σ.symm_apply_apply, hb]
  rfl
theorem y6a {J : Set ℝ} [T2Space M]
    {F : bY n M J} {T iE : ℝ} {p : M}
    (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (A : apa F T iE p) (Z : Qc (𝓡 n) p)
    (b : ℝ) (hb : 0 < b) (hmax : b < iE)
    (e : Fin n → Qc (𝓡 n) (A.wJ Z (Real.sqrt b)))
    (he : ∀ i j, (F.metric (T - (Real.sqrt b) ^ 2)).inner (A.wJ Z (Real.sqrt b))
      (e i) (e j) = if i = j then 1 else 0) :
    ∃ (D : Set ℝ) (P : Fin n → ∀ s, Qc (𝓡 n) (A.wJ Z s)),
      IsOpen D ∧ IsPreconnected D ∧ Set.Icc 0 (Real.sqrt b) ⊆ D ∧
        D ⊆ Set.Ioo (-Real.sqrt iE) (Real.sqrt iE) ∧
        Qf (𝓘(ℝ, ℝ)) (𝓡 n) ∞ (A.wJ Z) D ∧
        (∀ i, P i (Real.sqrt b) = e i) ∧
        (∀ i, aL5 F T (A.wJ Z) (P i) D) ∧
        ∀ s ∈ D, ∀ i j, (F.metric (T - s ^ 2)).inner (A.wJ Z s)
          (P i s) (P j s) = if i = j then 1 else 0 := by
  obtain ⟨U, _, hU, hconn, hKU, htime, hα, _⟩ :=
    mkH aaJ ko A Z b hb hmax
  obtain ⟨D, P, hD, mkI, hKD, hDU, hPe, hP, hpair⟩ :=
    qfa F T iE aaJ ko (A.wJ Z) U hU
      hconn htime hα 0 (Real.sqrt b) (Real.sqrt b) hKU ⟨Real.sqrt_nonneg b, le_rfl⟩ e he
  exact ⟨D, P, hD, mkI, hKD, hDU.trans htime, hα.mono hDU, hPe, hP, hpair⟩
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology BigOperators
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qa M]
  [Qe (Qb ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  [Qk M] {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
local notation "E" => EuclideanSpace ℝ (Fin n)
set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
theorem y45
    (jo : kD.{u}) (hL : an6 F T iE)
    (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (A : apa F T iE p) (Z : Qc (𝓡 n) p)
    (b : ℝ) (hb : 0 < b) (hmax : b < iE)
    (hmin : aEx F T 0 b (A.path Z b hb hmax))
    (f : M → ℝ) (O : Set M) (hO : IsOpen O) (hqO : A.gamma Z b ∈ O)
    (hf : Qf (𝓡 n) (𝓘(ℝ, ℝ)) ∞ f O)
    (hvalue : f (A.gamma Z b) = A.action Z b / (2 * Real.sqrt b))
    (jG : ∀ᶠ q in 𝓝 (A.gamma Z b), f q ≤ aat F T p q b)
    (cAc : (F.connection (T - b)).laplacian f (A.gamma Z b) =
      (n : ℝ) / (2 * b) - (F.connection (T - b)).aF (A.gamma Z b) -
        bwq F T (A.gamma Z)
          (cvH F T (A.gamma Z)) b / (2 * b * Real.sqrt b))
    (P : Fin n → ∀ s, Qc (𝓡 n) (A.wJ Z s))
    (U : Set ℝ) (hU : IsOpen U) (hKU : Set.Icc 0 (Real.sqrt b) ⊆ U)
    (htime : U ⊆ Set.Ioo (-Real.sqrt iE) (Real.sqrt iE))
    (hα : Qf (𝓘(ℝ, ℝ)) (𝓡 n) ∞ (A.wJ Z) U)
    (hP : ∀ i, aL5 F T (A.wJ Z) (P i) U)
    (hpair : ∀ s ∈ U, ∀ i j, (F.metric (T - s ^ 2)).inner (A.wJ Z s)
      (P i s) (P j s) = if i = j then 1 else 0) :
    ∀ i, (F.connection (T - b)).e4 (A.gamma Z b) (P i (Real.sqrt b)) (P i (Real.sqrt b)) +
      (F.connection (T - b)).k8 f (A.gamma Z b) (P i (Real.sqrt b)) (P i (Real.sqrt b)) =
        1 / (2 * b) := by
  classical
  let c := Real.sqrt b
  let K := abF 0 b
  have hc : 0 < c := Real.sqrt_pos.mpr hb
  have hc2 : c ^ 2 = b := Real.sq_sqrt hb.le
  have hcI : c ∈ Set.Icc 0 c := ⟨hc.le, le_rfl⟩
  have b1U : K ⊆ U := by simpa only [K, abF, Real.sqrt_zero] using hKU
  have hcK : c ∈ K := by simpa only [K, abF, Real.sqrt_zero] using hcI
  have j6 : A.wJ Z c = A.gamma Z b :=
    (A.azL Z c ⟨hc.le, Real.sqrt_lt_sqrt hb.le hmax⟩).trans (congrArg (A.gamma Z) hc2)
  let Y : Fin n → ∀ s, Qc (𝓡 n) (A.wJ Z s) := fun i s ↦ (s / c) • P i s
  have hY (i : Fin n) := f1U (A.wJ Z) (P i) (fun s ↦ s / c) U
    hU hα (contDiffOn_id.div_const c) (hP i).smooth
  let HP (i : Fin n) := Classical.choice (eem
    (A.wJ Z) (P i) U K hU b1U isCompact_Icc hα (hP i).smooth)
  let HY (i : Fin n) := Classical.choice (eem
    (A.wJ Z) (Y i) U K hU b1U isCompact_Icc hα (hY i))
  choose V hbase aaL using fun i : Fin n ↦
    gME jo aaJ ko A Z b hb hmax
      (Y i) U hU hKU hα (hY i) (by simp [Y])
  choose D hH using fun i : Fin n ↦ mkf jo hL
    aaJ ko A Z b hb hmax hmin f O hO hqO hf hvalue jG (V i) (hbase i)
  have f1V (i : Fin n) : ∀ s ∈ K,
      (atq (V i).toaqx s : E) = (s / c) • P i s := by
    simpa only [K, abF, Real.sqrt_zero, Y] using aaL i
  have yP (i : Fin n) : (atq (V i).toaqx c : E) = P i c := by
    rw [f1V i c hcK, div_self hc.ne', one_smul]
  have hdiag (i : Fin n) : (F.connection (T - b)).k8 f (A.gamma Z b) (P i c) (P i c) ≤
      by1 (V i).toaqx (D i) / (2 * c) := by
    have h := hH i
    change (F.connection (T - b)).k8 f (A.gamma Z b)
      (atq (V i).toaqx c) (atq (V i).toaqx c) ≤
        by1 (V i).toaqx (D i) / (2 * c) at h
    rwa [yP i] at h
  have htrace : (∑ i, (F.connection (T - b)).k8 f (A.gamma Z b) (P i c) (P i c)) =
      (F.connection (T - b)).laplacian f (A.gamma Z b) := by
    letI : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
      ⟨(F.metric (T - c ^ 2)).toRiemannianMetric⟩
    have iFh (i j : Fin n) : (F.metric (T - c ^ 2)).inner (A.gamma Z b) (P i c) (P j c) =
        if i = j then 1 else 0 := by
      rw [← j6]
      exact hpair c (hKU hcI) i j
    obtain ⟨e, he⟩ := iFf (F.metric (T - c ^ 2))
      (A.gamma Z b) (fun i ↦ (P i c : E)) iFh
    have h := mkg F T iE aaJ ko
      (A.gamma Z b) c (htime (hKU hcI)) f O hO hqO hf e
    have h' : (∑ i, (F.connection (T - c ^ 2)).k8 f (A.gamma Z b) (P i c) (P i c)) =
        (F.connection (T - c ^ 2)).laplacian f (A.gamma Z b) := by
      simpa only [he] using h
    rwa [hc2] at h'
  have cOt (R Q : ℝ) : ((n : ℝ) / c - 2 * c * R - Q / b) / (2 * c) =
      (n : ℝ) / (2 * b) - R - Q / (2 * b * c) := by
    rw [← hc2]
    field_simp [hc.ne'] <;> ring
  have jxT : (∑ i, (F.connection (T - b)).k8 f (A.gamma Z b) (P i c) (P i c)) =
      ∑ i, by1 (V i).toaqx (D i) / (2 * c) := by
    rw [htrace, ← Finset.sum_div,
      mka jo aaJ ko A Z b hb hmax P U hU b1U
        htime hα hP hpair HP HY V hbase f1V D]
    change (F.connection (T - b)).laplacian f (A.gamma Z b) =
      ((n : ℝ) / c - 2 * c * (F.connection (T - c ^ 2)).aF (A.wJ Z c) -
        bwq F T (A.gamma Z)
          (cvH F T (A.gamma Z)) b / c ^ 2) / (2 * c)
    rw [hc2, j6, cOt, cAc]
  have eJ2 := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun i _ ↦ hdiag i)).mp jxT
  intro i
  obtain ⟨W, B, C, hW, hKW, hWU, hB, hC, hcoeff⟩ := y46
    F jo T iE aaJ ko (A.wJ Z) (P i) c hc U hU hKU htime hα (hP i)
      (fun s hs ↦ by simpa using hpair s hs i i)
  have hindex := qeJ jo aaJ ko A Z b hb hmax (P i) W hW hKW
    (hWU.trans htime) (hα.mono hWU) ((hP i).mono hWU) B C (fun s hs ↦ (hcoeff s hs).2)
      (fun s ↦ s / c) (contDiffOn_id.div_const c) (V i).toaqx (hbase i) (aaL i) (D i)
  have heq : dGn B C c (fun s ↦ s / c) =
      2 * c * (F.connection (T - b)).k8 f (A.gamma Z b) (P i c) (P i c) := by
    have h := eJ2 i (Finset.mem_univ i)
    rw [hindex] at h
    have h' := (eq_div_iff (by positivity : (2 * c) ≠ 0)).mp h
    nlinarith
  have acM := y47 jo hL aaJ ko A Z b hb hmax
    hmin f O hO hqO hf hvalue jG (P i) W hW hKW (hWU.trans htime) (hα.mono hWU)
      ((hP i).mono hWU) B C (fun s hs ↦ (hcoeff s hs).2)
  have f1W := y48 B C c hc W hW hKW hB hC _ acM heq
  change 2 * c * (F.connection (T - b)).k8 f (A.gamma Z b) (P i c) (P i c) =
    1 / c + B c / 2 at f1W
  rw [(hcoeff c hcI).1, hc2, j6] at f1W
  field_simp [hc.ne'] at f1W
  change (F.connection (T - b)).e4 (A.gamma Z b) (P i c) (P i c) +
    (F.connection (T - b)).k8 f (A.gamma Z b) (P i c) (P i c) = 1 / (2 * b)
  conv_rhs => rw [← hc2]
  field_simp [hc.ne']
  nlinarith
end PoincareMT.xT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Manifold
open scoped Manifold ContDiff Bundle ENNReal NNReal Topology
universe u
namespace PoincareMT.je
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {M : Type u} [Qa M]
  [Qe (Qb ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
private theorem xmW
    (g : RiemannianMetric 3 M) (D : aO g)
    (hreg : Qo (𝓡 3) (𝓘(ℝ, ℝ)) ∞ D.aF)
    {a b K : ℝ} (hab : a ≤ b) (hK : 0 ≤ K)
    {gamma : ℝ → M} (kN : Qf (𝓘(ℝ, ℝ)) (𝓡 3) 1 gamma (Icc a b))
    (oR : ∀ s ∈ Icc a b, ∀ v : Qc (𝓡 3) (gamma s),
      g.inner (gamma s) v v = 1 →
        |mvfderiv (𝓡 3) D.aF (gamma s) v| ≤ K) :
    edist (D.aF (gamma a)) (D.aF (gamma b)) ≤
      ENNReal.ofReal K * g.pathELength gamma a b := by
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let r : ℝ →ᴬ[ℝ] ℝ := ContinuousAffineMap.lineMap a b
  have hrange : MapsTo r (Icc 0 1) (Icc a b) := by
    rw [mapsTo_iff_image_subset, show (r : ℝ → ℝ) = AffineMap.lineMap a b from rfl,
      ← segment_eq_image_lineMap, segment_eq_Icc hab]
  have hcomp : Qf (𝓘(ℝ, ℝ)) (𝓡 3) 1 (gamma ∘ r) (Icc 0 1) :=
    kN.comp r.contDiff.contMDiff.contMDiffOn hrange
  have uj : g.pathELength (gamma ∘ r) 0 1 = g.pathELength gamma a b := by
    change Manifold.pathELength (𝓡 3) (gamma ∘ r) 0 1 =
      Manifold.pathELength (𝓡 3) gamma a b
    have h := Manifold.pathELength_comp_of_monotoneOn (I := 𝓡 3) (M := M)
      (γ := gamma) (f := r) zero_le_one
      ((AffineMap.lineMap_mono hab).monotoneOn (Icc 0 1)) r.differentiableOn
      (by simpa [r, ContinuousAffineMap.coe_lineMap_eq] using
        kN.mdifferentiableOn one_ne_zero)
    simpa [r, ContinuousAffineMap.coe_lineMap_eq] using h
  have hnorm (z : M) (hz : z ∈ gamma '' Icc a b) :
      ‖mfderiv (𝓡 3) (𝓘(ℝ, ℝ)) D.aF z‖ ≤ K := by
    obtain ⟨s, hs, rfl⟩ := hz
    apply ContinuousLinearMap.opNorm_le_bound _ hK
    intro v
    have h := D.lRg (gamma s) (oR s hs) v
    have hv : g.cV (gamma s) v = ‖v‖ := by
      rw [norm_eq_sqrt_real_inner]
      rfl
    have hn : ‖mfderiv (𝓡 3) (𝓘(ℝ, ℝ)) D.aF (gamma s) v‖ =
        |mvfderiv (𝓡 3) D.aF (gamma s) v| := by
      change ‖mvfderiv (𝓡 3) D.aF (gamma s) v‖ = _
      exact Real.norm_eq_abs _
    rw [hn]
    simpa only [hv] using h
  let K' : ℝ≥0 := ⟨K, hK⟩
  have iuU : (K' : ℝ≥0∞) = ENNReal.ofReal K := ENNReal.coe_nnreal_eq K'
  have hbound (z : M) (hz : z ∈ gamma '' Icc a b) :
      ‖mfderiv (𝓡 3) (𝓘(ℝ, ℝ)) D.aF z‖ₑ ≤ (K' : ℝ≥0∞) := by
    rw [iuU, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hnorm z hz)
  have h := Poincare.eKT
    (fun z (_hz : z ∈ gamma '' Icc a b) => (hreg z).of_le (by simp)) hbound hcomp
    (fun s hs => ⟨r s, hrange hs, rfl⟩)
  change edist (D.aF (gamma (r 0))) (D.aF (gamma (r 1))) ≤
    (K' : ℝ≥0∞) * g.pathELength (gamma ∘ r) 0 1 at h
  rw [uj, iuU] at h
  simpa only [r, ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply_zero,
    AffineMap.lineMap_apply_one] using h
theorem xmV
    (g : RiemannianMetric 3 M) (D : aO g)
    (hreg : Qo (𝓡 3) (𝓘(ℝ, ℝ)) ∞ D.aF)
    {B H : ℝ} (hB : 0 < B) (hH : 0 < H) (x : M)
    (hcenter : D.aF x = H)
    (j4 : ∀ z ∈ connectedComponent x, D.aF z ≤ H)
    (oR : ∀ z ∈ connectedComponent x, 3 * H / 4 ≤ D.aF z →
      ∀ v : Qc (𝓡 3) z, g.inner z v v = 1 →
        |mvfderiv (𝓡 3) D.aF z v| ≤
          B * D.aF z ^ (3 / 2 : ℝ)) :
    ∀ y ∈ g.ball x ((Real.sqrt H)⁻¹ / (8 * B)),
      3 * H / 4 ≤ D.aF y := by
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro y hy
  by_contra hbad
  have nW : D.aF y < 3 * H / 4 := lt_of_not_ge hbad
  obtain ⟨gamma, hzero, hone, kN, uj⟩ :=
    Manifold.exists_lt_of_riemannianEDist_lt hy
  let f (s : ℝ) := D.aF (gamma s)
  have hfzero : f 0 = H := by simp only [f, hzero, hcenter]
  have hcont : Qi f (Icc 0 1) :=
    hreg.continuous.comp_continuousOn kN.continuousOn
  have xO (s : ℝ) (hs : s ∈ Icc 0 1) : gamma s ∈ connectedComponent x :=
    (isPreconnected_Icc.image gamma kN.continuousOn).subset_connectedComponent
      ⟨0, ⟨le_rfl, zero_le_one⟩, hzero⟩ ⟨s, hs, rfl⟩
  have iuV : IsClosed (Icc (0 : ℝ) 1 ∩ f ⁻¹' Iic (3 * H / 4)) :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  obtain ⟨b, hb, fO⟩ :=
    (isCompact_Icc.of_isClosed_subset iuV inter_subset_left).exists_isLeast
      ⟨1, ⟨⟨zero_le_one, le_rfl⟩, by
        change f 1 ≤ 3 * H / 4
        simpa only [f, hone] using nW.le⟩⟩
  have hbpos : 0 < b := by
    apply lt_of_le_of_ne hb.1.1
    intro heq
    have h : f b ≤ 3 * H / 4 := hb.2
    rw [← heq, hfzero] at h
    linarith
  have ecd : f b = 3 * H / 4 := by
    obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' hbpos.le
      (hcont.mono (Icc_subset_Icc le_rfl hb.1.2))
      ⟨hb.2, by rw [hfzero]; linarith⟩
    have hbs : b ≤ s := fO ⟨⟨hs.1, hs.2.trans hb.1.2⟩, hfs.le⟩
    simpa only [le_antisymm hbs hs.2] using hfs
  have sW (s : ℝ) (hs : s ∈ Icc 0 b) :
      3 * H / 4 ≤ f s ∧ f s ≤ H := by
    constructor
    · by_cases hsb : s = b
      · simp only [hsb, ecd, le_refl]
      have gHd : s < b := lt_of_le_of_ne hs.2 hsb
      by_contra hlo
      exact not_le_of_gt gHd
        (fO ⟨⟨hs.1, hs.2.trans hb.1.2⟩, (lt_of_not_ge hlo).le⟩)
    · exact j4 (gamma s) (xO s ⟨hs.1, hs.2.trans hb.1.2⟩)
  have hdiff (s : ℝ) (hs : s ∈ Icc 0 b)
      (v : Qc (𝓡 3) (gamma s)) (hv : g.inner (gamma s) v v = 1) :
      |mvfderiv (𝓡 3) D.aF (gamma s) v| ≤ B * H ^ (3 / 2 : ℝ) := by
    obtain ⟨hlo, hhi⟩ := sW s hs
    have hfpos : 0 < f s := (by positivity : 0 < 3 * H / 4).trans_le hlo
    exact (oR (gamma s) (xO s ⟨hs.1, hs.2.trans hb.1.2⟩) hlo v hv).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hfpos.le hhi (by norm_num)) hB.le)
  have hK : 0 < B * H ^ (3 / 2 : ℝ) := mul_pos hB (Real.rpow_pos_of_pos hH _)
  have hdist := xmW g D hreg hbpos.le hK.le
    (kN.mono (Icc_subset_Icc le_rfl hb.1.2)) hdiff
  change edist (f 0) (f b) ≤ _ at hdist
  rw [hfzero, ecd] at hdist
  have hmono : g.pathELength gamma 0 b ≤ g.pathELength gamma 0 1 :=
    Manifold.pathELength_mono le_rfl hb.1.2
  have hstrict := ENNReal.mul_lt_mul_right
    (ne_of_gt (ENNReal.ofReal_pos.mpr hK)) ENNReal.ofReal_ne_top uj
  have heq : ENNReal.ofReal (B * H ^ (3 / 2 : ℝ)) *
      ENNReal.ofReal ((Real.sqrt H)⁻¹ / (8 * B)) = ENNReal.ofReal (H / 8) := by
    rw [← ENNReal.ofReal_mul hK.le]
    congr 1
    rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num,
      Real.rpow_add hH, Real.rpow_one, ← Real.sqrt_eq_rpow]
    field_simp [hB.ne', (Real.sqrt_pos.mpr hH).ne']
  have cQ := (hdist.trans (mul_le_mul_right hmono _)).trans_lt (hstrict.trans_eq heq)
  rw [edist_dist, Real.dist_eq, show H - 3 * H / 4 = H / 4 by ring,
    abs_of_pos (by positivity : 0 < H / 4)] at cQ
  have xmX := (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < H / 8)).mp cQ
  linarith
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.je
theorem gG7
    {n : ℕ} {M : Type u} {X : Type v} [Qa M] [Qa X]
    [Qe (Qb ℝ (Fin n)) M]
    [Qe (Qb ℝ (Fin n)) X]
    [Qg (𝓡 n) ∞ M] [Qg (𝓡 n) ∞ X]
    {g : RiemannianMetric n M} {h : RiemannianMetric n X}
    (f : Qs (𝓡 n) (𝓡 n) M X ∞) (hf : ame g h f 1) :
    ame h g f.symm 1 := by
  intro y v w
  have hd := f.pxB (I₁ := 𝓡 n) (by simp) (id : X → X) y
  simp only [Function.comp_id, id_eq, mfderiv_id] at hd
  have d7 := hf (f.symm y) (mfderiv (𝓡 n) (𝓡 n) f.symm y v)
    (mfderiv (𝓡 n) (𝓡 n) f.symm y w)
  change h.inner (f (f.symm y))
    (((mfderiv (𝓡 n) (𝓡 n) f (f.symm y)).comp (mfderiv (𝓡 n) (𝓡 n) f.symm y)) v)
    (((mfderiv (𝓡 n) (𝓡 n) f (f.symm y)).comp (mfderiv (𝓡 n) (𝓡 n) f.symm y)) w) = _ at d7
  rw [hd] at d7
  change h.inner (f (f.symm y)) v w = 1 * g.inner (f.symm y)
    (mfderiv (𝓡 n) (𝓡 n) f.symm y v) (mfderiv (𝓡 n) (𝓡 n) f.symm y w) at d7
  rw [f.apply_symm_apply, one_mul] at d7
  simpa only [one_mul] using d7.symm
variable {F : kW.{u}} {W : al9 F}
  (H : apc W) {t : ℝ} (ht : t ∈ H.generalized.interval)
  (l7 : t ∉ F.lG)
theorem xlx :
    ame (F.metric t) (H.generalized.metric t)
      (jSN H t ht l7).symm 1 := by
  apply gG7
  intro x v w
  change (F.metric t).inner (H.history.forward t ht x)
    (mfderiv (𝓡 3) (𝓡 3) (H.history.forward t ht) x v)
    (mfderiv (𝓡 3) (𝓡 3) (H.history.forward t ht) x w) =
      1 * (H.generalized.metric t).inner x v w
  rw [one_mul]
  exact H.history.amg t ht x v w
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
theorem jUG
    {M : Type u} [Qa M]
    [Qe (Qb ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
    [T3Space M] [CompactSpace M] {b t : ℝ}
    (F : bY 3 M (Icc b t)) : azg F (Icc b t) := by
  constructor
  · intro s _hs
    rw [RiemannianMetric.lRv]
    let : EMetricSpace M := (F.metric s).toEMetricSpace
    infer_instance
  · have hcompact : Qj (Icc b t ×ˢ (univ : Set M)) := isCompact_Icc.prod isCompact_univ
    obtain ⟨K, hK⟩ := hcompact.bddAbove_image (nD.lQs F)
    refine ⟨max 0 K, le_max_left _ _, ?_⟩
    intro s hs x
    have hnorm : 0 ≤ (F.connection s).iQ x := Real.sqrt_nonneg _
    rw [abs_of_nonneg hnorm]
    exact (hK ⟨(s, x), ⟨hs, mem_univ x⟩, rfl⟩).trans (le_max_right _ _)
theorem xMi
    (P : b1b.{u} 3)
    {M : Type u} [Qa M]
    [Qe (Qb ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
    [Qk M] [T3Space M] [SecondCountableTopology M] [CompactSpace M]
    {b t eta : ℝ} (hbt : b < t) (jh : 0 < eta) (xMj : eta < t - b)
    (F : bY 3 M (Icc b t)) (x : M) :
    ∃ _hL : an6 F t (t - b),
      ∃ path : adA F t 0 (t - b - eta),
        path.curve 0 = x ∧ aEx F t 0 (t - b - eta) path ∧
        ag4 F t 0 (t - b - eta) path.curve ≤ 3 * Real.sqrt (t - b) := by
  let : Qq M := borel M
  let : BorelSpace M := ⟨rfl⟩
  have hd : 0 < t - b := sub_pos.mpr hbt
  have ht : t ∈ Icc b t := ⟨hbt.le, le_rfl⟩
  have ko : Icc (t - (t - b)) t ⊆ Icc b t := by
    rw [sub_sub_cancel]
  have hbounded : azg F (Icc (t - (t - b)) t) := by
    simpa only [sub_sub_cancel] using jUG F
  obtain ⟨hL⟩ := P.m08 M (Icc b t) F t (t - b) ht hd ko hbounded
  obtain ⟨hD⟩ := P.m09 M (Icc b t) F t (t - b) ht hd ko hbounded hL
  obtain ⟨hV⟩ := P.m10 M (Icc b t) F t (t - b) ht hd ko hbounded hL hD
  have kB : 0 < t - b - eta := sub_pos.mpr xMj
  have fX4 : t - b - eta < t - b := sub_lt_self _ jh
  obtain ⟨q, _hqmin, hq⟩ := hV.idu x (t - b - eta) kB fX4
  obtain ⟨path, hstart, _hend, hmin, hvalue⟩ :=
    hL.c0N (t - b - eta) kB fX4.le x q
  refine ⟨hL, path, hstart, hmin, ?_⟩
  rw [hvalue] at hq
  have hden : 0 < 2 * Real.sqrt (t - b - eta) := by positivity
  have ha := (div_le_iff₀ hden).1 hq
  have yT := Real.sqrt_le_sqrt fX4.le
  norm_num only [Nat.cast_ofNat] at ha
  nlinarith
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u v
namespace PoincareMT.je
variable {M : Type u} [Qa M] [T3Space M]
  [Qe (Qb ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
theorem pGN
    (g : RiemannianMetric 3 M) (p : M) (R : ℝ) :
    closure (g.ball p R) ⊆ {z | g.edist p z ≤ ENNReal.ofReal R} := by
  let : EMetricSpace M := g.toEMetricSpace
  have hclosed : IsClosed {z | g.edist p z ≤ ENNReal.ofReal R} :=
    isClosed_le (continuous_const.edist continuous_id) continuous_const
  apply closure_minimal ?_ hclosed
  intro z hz
  exact (show g.edist p z < ENNReal.ofReal R from hz).le
theorem lWk
    (g : RiemannianMetric 3 M) (hg : mC g) (p : M) (R : ℝ) :
    Qj (closure (g.ball p R)) :=
  (g.aEl hg p R).of_isClosed_subset
    isClosed_closure (pGN g p R)
variable {N : Type v} [Qa N] [T2Space N]
  [Qe (Qb ℝ (Fin 3)) N] [Qg (𝓡 3) ∞ N]
theorem xpm
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 N)
    (hg : mC g) (e : Qr M N)
    (hf : Qf (𝓡 3) (𝓡 3) 1 e e.source)
    (hi : Qf (𝓡 3) (𝓡 3) 1 e.symm e.target)
    (p : M) {R r C : ℝ} (hR : 0 < R) (hC : 0 < C) (hCr : C * r < R)
    (hsource : {z | g.edist p z ≤ ENNReal.ofReal R} ⊆ e.source)
    (hbound : ∀ z, g.edist p z ≤ ENNReal.ofReal R →
      ∀ v : Qc (𝓡 3) z,
        g.cV z v ≤ C * h.cV (e z) (mfderiv (𝓡 3) (𝓡 3) e z v)) :
    h.ball (e p) r ⊆ e '' g.ball p (C * r) := by
  have hclosed := pGN g p R
  apply pGO g h e p hR hC hCr
    (lWk g hg p R) (hclosed.trans hsource)
    (fun y hy => (hi y hy).contMDiffAt (e.open_target.mem_nhds hy))
  rintro _ ⟨z, hz, rfl⟩ v
  have hzs : z ∈ e.source := hsource (hclosed hz)
  apply g.flU h e hf hi (e.map_source hzs)
  intro w
  rw [e.left_inv hzs]
  exact hbound z (hclosed hz) w
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u v
namespace PoincareMT.je
theorem xrZ
    {M : Type u} [Qa M]
    {N : ℕ → Type v} [∀ k, Qa (N k)] [∀ k, T2Space (N k)]
    [∀ k, Qe (Qb ℝ (Fin 3)) (N k)]
    [∀ k, Qg (𝓡 3) ∞ (N k)]
    (h : ∀ k, RiemannianMetric 3 (N k))
    (E : ℕ → Set M) (hE : ∀ j, IsOpen (E j))
    (hcompact : ∀ j, Qj (closure (E j)))
    (hstep : ∀ j, closure (E j) ⊆ E (j + 1)) (hmono : Monotone E)
    (p : M) (hp : ∀ j, p ∈ E j) (f : ∀ k, M → N k)
    (hf : ∀ k, Topology.IsOpenEmbedding (fun x : E k => f k x))
    (alQ : ∀ A : ℝ, 0 < A → ∃ j, ∀ᶠ k in atTop,
      ∀ x ∈ frontier (E j), ENNReal.ofReal A ≤ (h k).edist (f k p) (f k x)) :
    ∀ A : ℝ, 0 < A → ∃ j, ∀ᶠ k in atTop,
      (h k).ball (f k p) A ⊆ f k '' E j := by
  intro A hA
  obtain ⟨j, hj⟩ := alQ A hA
  refine ⟨j, ?_⟩
  filter_upwards [hj, eventually_ge_atTop (j + 1)] with k hk hjk
  exact xr0 (h k) (hf k) (hE j) (hcompact j)
    ((hstep j).trans (hmono hjk)) (hp j) hA hk
theorem xr1
    {M : Type u} [Qa M]
    [Qe (Qb ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
    {N : ℕ → Type v} [∀ k, Qa (N k)]
    [∀ k, Qe (Qb ℝ (Fin 3)) (N k)]
    [∀ k, Qg (𝓡 3) ∞ (N k)]
    (g : RiemannianMetric 3 M) (h : ∀ k, RiemannianMetric 3 (N k))
    (E : ℕ → Set M) (hE : ∀ j, IsOpen (E j)) (hmono : Monotone E)
    (hcompact : ∀ j, Qj (closure (E j))) (hcover : (⋃ j, E j) = univ)
    (p : M) (f : ∀ k, M → N k)
    (hf : ∀ k, Topology.IsOpenEmbedding (fun x : E k => f k x))
    (hsmooth : ∀ k, IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ (f k) (E k))
    (afR : ∀ K : Set M, Qj K → ∀ᶠ k in atTop,
      ∀ x ∈ K, ∀ v : Qc (𝓡 3) x,
        (h k).inner (f k x) (mfderiv (𝓡 3) (𝓡 3) (f k) x v)
          (mfderiv (𝓡 3) (𝓡 3) (f k) x v) ≤ 4 * g.inner x v v)
    (hsource : ∀ A : ℝ, 0 < A → ∃ j, ∀ᶠ k in atTop,
      (h k).ball (f k p) A ⊆ f k '' E j)
    {A : ℝ} (hA : 0 < A) : Qj (closure (g.ball p A)) := by
  obtain ⟨j, hj⟩ := hsource (2 * A) (by positivity)
  have hsub : g.ball p A ⊆ E j := by
    intro x hx
    obtain ⟨jx, hjx⟩ : ∃ jx, x ∈ E jx := by
      apply mem_iUnion.mp
      rw [hcover]
      trivial
    have hball := xrM g h E hE hmono hcover f hsmooth afR hx
    obtain ⟨k, bqR, ddt, hkj, lWE⟩ :=
      (hj.and (hball.and ((eventually_ge_atTop j).and (eventually_ge_atTop jx)))).exists
    obtain ⟨y, hy, heq⟩ := bqR ddt
    have hyx : y = x := congrArg Subtype.val ((hf k).injective
      (a₁ := ⟨y, hmono hkj hy⟩) (a₂ := ⟨x, hmono lWE hjx⟩) heq)
    simpa only [hyx] using hy
  exact (hcompact j).of_isClosed_subset isClosed_closure (closure_mono hsub)
theorem xr2
    {M : Type u} [Qa M]
    [Qe (Qb ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
    [T3Space M] [Qk M]
    (g : RiemannianMetric 3 M) (p : M)
    (hcompact : ∀ R : ℝ, 0 < R → Qj (closure (g.ball p R))) :
    mC g := by
  rw [RiemannianMetric.lRv]
  let : EMetricSpace M := g.toEMetricSpace
  apply EMetric.complete_of_cauchySeq_tendsto
  intro a ha
  obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff'.mp ha 1 zero_lt_one
  let d := edist (a N) p
  have hd : d ≠ ⊤ := Poincare.cOd _ _
  let R : ℝ := d.toReal + 2
  have hR : 0 < R := by dsimp [R]; positivity
  have htail : ∀ᶠ k in atTop, a k ∈ closure (g.ball p R) := by
    filter_upwards [eventually_ge_atTop N] with k hk
    apply subset_closure
    change edist p (a k) < ENNReal.ofReal R
    rw [edist_comm]
    calc
      edist (a k) p ≤ edist (a k) (a N) + d := edist_triangle _ _ _
      _ < 1 + d := ENNReal.add_lt_add_right hd (hN k hk)
      _ ≤ ENNReal.ofReal R := by
        dsimp [R]
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by norm_num),
          ENNReal.ofReal_toReal hd]
        norm_num
        simpa only [add_comm d] using
          add_le_add_left (by norm_num : (1 : ℝ≥0∞) ≤ 2) d
  obtain ⟨x, _, hx⟩ := (hcompact R hR).isComplete (map a atTop) ha
    (le_principal_iff.mpr htail)
  exact ⟨x, hx⟩
theorem xrU
    {M : Type u} [Qa M]
    [Qe (Qb ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
    [T3Space M] [Qk M]
    {N : ℕ → Type v} [∀ k, Qa (N k)] [∀ k, T2Space (N k)]
    [∀ k, Qe (Qb ℝ (Fin 3)) (N k)]
    [∀ k, Qg (𝓡 3) ∞ (N k)]
    (g : RiemannianMetric 3 M) (h : ∀ k, RiemannianMetric 3 (N k))
    (E : ℕ → Set M) (hE : ∀ j, IsOpen (E j))
    (hcompact : ∀ j, Qj (closure (E j)))
    (hstep : ∀ j, closure (E j) ⊆ E (j + 1)) (hmono : Monotone E)
    (hcover : (⋃ j, E j) = univ) (p : M) (hp : ∀ j, p ∈ E j)
    (f : ∀ k, M → N k)
    (hf : ∀ k, Topology.IsOpenEmbedding (fun x : E k => f k x))
    (hsmooth : ∀ k, IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ (f k) (E k))
    (afR : ∀ K : Set M, Qj K → ∀ᶠ k in atTop,
      ∀ x ∈ K, ∀ v : Qc (𝓡 3) x,
        (h k).inner (f k x) (mfderiv (𝓡 3) (𝓡 3) (f k) x v)
          (mfderiv (𝓡 3) (𝓡 3) (f k) x v) ≤ 4 * g.inner x v v)
    (alQ : ∀ A : ℝ, 0 < A → ∃ j, ∀ᶠ k in atTop,
      ∀ x ∈ frontier (E j), ENNReal.ofReal A ≤ (h k).edist (f k p) (f k x)) :
    mC g := by
  apply xr2 g p
  intro R hR
  exact xr1 g h E hE hmono hcompact hcover p f hf
    hsmooth afR
    (xrZ h E hE hcompact hstep hmono p hp f hf alQ) hR
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff
namespace Diffeomorph
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E₁ : Type*} [Qh E₁] [Qm 𝕜 E₁]
  {E₂ : Type*} [Qh E₂] [Qm 𝕜 E₂]
  {E₃ : Type*} [Qh E₃] [Qm 𝕜 E₃]
  {H₁ : Type*} [Qa H₁] {H₂ : Type*} [Qa H₂]
  {H₃ : Type*} [Qa H₃]
  {I₁ : ModelWithCorners 𝕜 E₁ H₁} {I₂ : ModelWithCorners 𝕜 E₂ H₂}
  {I₃ : ModelWithCorners 𝕜 E₃ H₃}
  {M₁ : Type*} [Qa M₁] [Qe H₁ M₁]
  {M₂ : Type*} [Qa M₂] [Qe H₂ M₂]
  {M₃ : Type*} [Qa M₃] [Qe H₃ M₃]
  {n : ℕ∞ω}
theorem lKw (e : Qs I₁ I₂ M₁ M₂ n) (hn : n ≠ 0)
    (f : M₂ → M₃) (x : M₁) :
    mfderiv I₁ I₃ (f ∘ e) x =
      (mfderiv I₂ I₃ f (e x)).comp (mfderiv I₁ I₂ e x) := by
  by_cases hf : MDifferentiableAt I₂ I₃ f (e x)
  · exact _root_.mfderiv_comp x hf (e.contMDiff.mdifferentiable hn x)
  · have hcomp : ¬ MDifferentiableAt I₁ I₃ (f ∘ e) x := by
      intro h
      have wL := h.comp_of_eq (e x) (e.symm.contMDiff.mdifferentiable hn _)
        (e.symm_apply_apply x)
      have heq : (f ∘ e) ∘ e.symm = f := funext (fun y => congrArg f (e.apply_symm_apply y))
      rw [heq] at wL
      exact hf wL
    rw [mfderiv_zero_of_not_mdifferentiableAt hcomp,
      mfderiv_zero_of_not_mdifferentiableAt hf, ContinuousLinearMap.zero_comp]
end Diffeomorph
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
universe u
namespace PoincareMT.bfZ
theorem ys0
    {S : afB.{u}} (A : bfZ S)
    (P : btn.{u})
    {p : afC S.constants} {F : kW.{u}}
    {O : adG F} (hp : S.avL p)
    (old : apF p F O)
    {Q : cbO.{u} p} {N : bMu p Q}
    (controls : dcK p F O Q N)
    (hstart : wO p.i ≤ O.H)
    (j6 : O.H < wO (p.i + 1))
    (hdomain : F.vO = Ico 0 O.H) (L : aRq F O.H) :
    ∃ R : dFO L,
      ∃ reference : edA L R.history,
        ∃ H : zX R.history.generalized O.H (F.slice L.start).carrier,
          ∃ limit : bjx H,
            ∃ horn : btY H,
              H.reference = reference.reference ∧ H.r₀ = A.ch5 N.nO ∧
              H.epsilon = S.setup.epsilon ∧ H.constant = S.setup.C ∧
              H.awW = S.aiz.awW ∧
              H.chU = L.dFP ∧ horn.limit = limit ∧
              ∃ _bridge : aGO H limit horn
                  (A.gKz hp old controls hstart j6 hdomain L
                    (gKA H horn (F.parameters.delta O.H * F.parameters.r O.H))),
                Nonempty (cKg
                  (A.gKz hp old controls hstart j6 hdomain L
                    (gKA H horn (F.parameters.delta O.H * F.parameters.r O.H)))) := by
  obtain ⟨R⟩ := P.jUF L
  obtain ⟨reference, H, href, hr, he, hC, hA, avE, limit, horn, abE, _haccuracy⟩ :=
    A.aBF P hp old controls R
  let bridge := A.ys5 hp old controls hstart j6 hdomain
    reference H href hr he hC hA limit horn abE
  exact ⟨R, reference, H, limit, horn, href, hr, he, hC, hA, avE, abE,
    bridge, P.m33.continuation _ H limit horn bridge⟩
end PoincareMT.bfZ
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal intervalIntegral
universe u
namespace PoincareMT.Proofs.M12
end PoincareMT.Proofs.M12
open PoincareMT.aDq.l9
namespace PoincareMT.Proofs.wI
open PoincareMT.Proofs.M12
structure cvd {F : uO.{u}}
    (G : boH F) (C : l5.{u})
    (aMI : RiemannianMetric 3 C.carrier) (center : C.carrier)
    (origin T A h c mu theta : ℝ) where
  top : ℝ
  ixn : origin < top
  pMe : top ≤ T
  gIo : top ≤ origin + theta * h ^ 2
  source : TopologicalSpace.Opens C.carrier
  source_eq : (source : Set C.carrier) = aMI.ball center (A * h)
  interval : mO
  cylinder : abI F C origin (h⁻¹ ^ 2) interval.domain source
  dUQ : (ap5 origin (h⁻¹ ^ 2)
    cylinder.iO interval).domain = Ioo origin top
  afN : (ap5 origin (h⁻¹ ^ 2)
    cylinder.iO interval).domain ⊆ F.interval
  exo : ∀ (s : ℝ) (hs : s ∈ interval.domain) (z : source)
    (v : Qc (𝓡 3) z.val),
    (h⁻¹ ^ 2) * (mu * aMI.inner z.val v v) ≤ cylinder.abL s hs z.val v v
  dBA : ∀ w : (G.realization.oZ.interval
      (ap5 origin (h⁻¹ ^ 2) cylinder.iO interval)).Point × source,
    c / (2 * (1 - (w.1.val - origin) / h ^ 2) * h ^ 2) ≤
      afA G.toacL.wC (ato G.realization cylinder w)
  jUM : top = T ∨ top = origin + theta * h ^ 2 ∨
    ∀ v : G.toacL.Point, G.realization.e9.rW v = top →
      v ∉ closure (Set.range (ato G.realization cylinder))
structure ddF
    {F : kW.{u}} {W : al9 F}
    (H : apc W) {G : boH H.generalized}
    {origin T A h c mu theta : ℝ} {center : (F.slice origin).carrier}
    (Q : cvd G (F.slice origin) (F.metric origin) center
      origin T A h c mu theta) where
  originalTop : ℝ
  jUN : Q.top ≤ originalTop
  original : rJ F (F.slice origin) origin (h⁻¹ ^ 2)
    (Ico 0 ((originalTop - origin) / h ^ 2)) Q.source
  based : ∀ hzero x, x ∈ Q.source → HEq (original.forward 0 hzero x) x
  aPg : Q.interval.domain = Ioo 0 ((Q.top - origin) / h ^ 2)
  adn : Q.interval.domain ⊆ Ico 0 ((originalTop - origin) / h ^ 2)
  agF : ∀ s ∈ Q.interval.domain, origin + s / (h⁻¹ ^ 2) ∈ H.generalized.interval
  forward : ∀ s hs x, x ∈ Q.source →
    H.history.forward (origin + s / (h⁻¹ ^ 2)) (agF s hs)
      (Q.cylinder.forward s hs x) = original.forward s (adn hs) x
theorem yi1
    {F : kW.{u}} {W : al9 F}
    (H : apc W) (G : boH H.generalized)
    (acC : avd.{u} 3) (O : adG F)
    {t T A eta theta c mu : ℝ} (hT : t ∈ F.lG)
    [Nonempty (F.slice t).carrier] (i : Fin (F.event t hT).w6)
    (htT : t < T) (hTH : T < O.H) (lX : 0 < theta)
    (ko : Icc 0 T ⊆ H.generalized.interval)
    (d7 : ∀ (I : Set ℝ) (U : Set (F.slice t).carrier)
      (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) I U)
      (initial : asT F t hT i A),
      atT F O.anT A eta e initial.chart →
      ∀ hzero : (0 : ℝ) ∈ I, ∀ (s : ℝ) (hs : s ∈ I), s ≤ theta →
      ∀ x ∈ F.n5.metric.ball 0 A, ∀ v : cZ,
        mu * a6Z e initial.chart 0 hzero x v v ≤
          a6Z e initial.chart s hs x v v)
    (hscalar : ∀ (I : Set ℝ) (U : Set (F.slice t).carrier)
      (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) I U)
      (initial : asT F t hT i A),
      atT F O.anT A eta e initial.chart →
      ∀ (s : ℝ) (hs : s ∈ I), s ≤ theta →
      ∀ x ∈ F.n5.metric.ball 0 A,
        c / (2 * (1 - s) * (F.parameters.h t) ^ 2) ≤
          (F.connection (t + s / ((F.parameters.h t)⁻¹ ^ 2))).aF
            (e.forward s hs (initial.chart x)))
    (control : bJn F O t hT i A eta theta) :
    ∃ Q : cvd G (F.slice t) (F.metric t) ((F.event t hT).caps i).tip
      t T A (F.parameters.h t) c mu theta, Nonempty (ddF H Q) := by
  have ht0 : 0 ≤ t := F.ao7 (F.aiI hT)
  have hh : 0 < F.parameters.h t := F.parameters.h_pos t ht0
  have hsq : 0 < (F.parameters.h t) ^ 2 := sq_pos_of_pos hh
  obtain ⟨top, cCu, l0C, e, initial, comparison, based, kind⟩ :=
    pMc O i hh (htT.trans hTH) lX control
  have hU : IsOpen ((F.metric t).ball ((F.event t hT).caps i).tip
      (A * F.parameters.h t)) := by
    rw [← comparison.choose_spec.2.2.2.1]
    exact (aVT initial).open_target
  let U : TopologicalSpace.Opens (F.slice t).carrier :=
    ⟨(F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t), hU⟩
  let J := ixk t (min T top) (F.parameters.h t) (lt_min htT cCu) hh
  have ixl : Ioo t (min T top) ⊆ H.generalized.interval := by
    intro s hs
    exact ko ⟨ht0.trans hs.1.le, hs.2.le.trans (min_le_left _ _)⟩
  obtain ⟨hJI, htime, d, forward, metric⟩ :=
    pMd H hU hh cCu htT ixl e
  have aar : (ap5 t ((F.parameters.h t)⁻¹ ^ 2)
      d.iO J).domain = Ioo t (min T top) :=
    l0D t (min T top) (F.parameters.h t) (lt_min htT cCu) hh d.iO
  have hzero : (0 : ℝ) ∈ Ico 0 ((top - t) / (F.parameters.h t) ^ 2) :=
    ⟨le_rfl, div_pos (sub_pos.mpr cCu) hsq⟩
  have ixm (s : ℝ) (hs : s ∈ J.domain) : s ≤ theta := by
    apply (hJI hs).2.le.trans
    exact (div_le_iff₀ hsq).mpr (by linarith)
  refine ⟨{
    top := min T top
    ixn := lt_min htT cCu
    pMe := min_le_left _ _
    gIo := (min_le_right _ _).trans l0C
    source := U
    source_eq := rfl
    interval := J
    cylinder := d
    dUQ := aar
    afN := aar ▸ ixl
    exo := ?_
    dBA := ?_
    jUM := ?_
  }, ?_⟩
  · intro s hs z v
    rw [metric s hs z.val z.property v v]
    exact pMf e initial comparison hzero
      (based hzero) (hJI hs)
      (d7 _ _ e initial comparison hzero s (hJI hs) (ixm s hs)) z.property v
  · intro w
    let s := bCH t ((F.parameters.h t)⁻¹ ^ 2) d.iO J w.1
    have yA := jUD H G acC e d hJI htime forward
      s.property w.2.property
    change c / (2 * (1 - (w.1.val - t) / (F.parameters.h t) ^ 2) *
      (F.parameters.h t) ^ 2) ≤
        afA G.toacL.wC (d.aaF s.val s.property w.2.val)
    rw [yA]
    have lB : (w.1.val - t) / (F.parameters.h t) ^ 2 = s.val := by
      change (w.1.val - t) / (F.parameters.h t) ^ 2 =
        afw ((F.parameters.h t)⁻¹ ^ 2) t w.1.val
      unfold afw
      simp only [inv_pow, div_eq_mul_inv, mul_comm]
    rw [lB]
    exact pMg e initial comparison (hJI s.property)
      (hscalar _ _ e initial comparison s.val (hJI s.property) (ixm s.val s.property))
        w.2.property
  · by_cases af3 : T ≤ top
    · exact Or.inl (min_eq_left af3)
    have hmin : min T top = top := min_eq_right (le_of_not_ge af3)
    rcases kind with auN | kL | ecC
    · have : T ≤ top := by rw [auN]; exact hTH.le
      exact (af3 this).elim
    · exact Or.inr (Or.inl (hmin.trans kL))
    · right
      right
      intro v hv
      apply pMh (U := U) (J := J)
        G.realization H.history e d hJI htime forward ecC _ v (hv.trans hmin)
      intro s hs
      rw [inv_pow, div_inv_eq_mul]
      have h := (lt_div_iff₀ hsq).mp hs.2
      linarith
  · exact ⟨{
      originalTop := top
      jUN := min_le_right _ _
      original := e
      based := based
      aPg := rfl
      adn := hJI
      agF := htime
      forward := forward
    }⟩
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Manifold
open scoped Manifold ContDiff Bundle ENNReal NNReal Topology
universe u
namespace PoincareMT.Proofs.wI
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {M : Type u} [Qa M]
  [Qe (Qb ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
private theorem ylF
    (g : RiemannianMetric 3 M) (D : aO g)
    (hreg : Qo (𝓡 3) (𝓘(ℝ, ℝ)) ∞ D.aF)
    {a b K : ℝ} (hab : a ≤ b) (hK : 0 ≤ K)
    {gamma : ℝ → M} (kN : Qf (𝓘(ℝ, ℝ)) (𝓡 3) 1 gamma (Icc a b))
    (oR : ∀ s ∈ Icc a b, ∀ v : Qc (𝓡 3) (gamma s),
      g.inner (gamma s) v v = 1 →
        |mvfderiv (𝓡 3) D.aF (gamma s) v| ≤ K) :
    edist (D.aF (gamma a)) (D.aF (gamma b)) ≤
      ENNReal.ofReal K * g.pathELength gamma a b := by
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let r : ℝ →ᴬ[ℝ] ℝ := ContinuousAffineMap.lineMap a b
  have hrange : MapsTo r (Icc 0 1) (Icc a b) := by
    rw [mapsTo_iff_image_subset, show (r : ℝ → ℝ) = AffineMap.lineMap a b from rfl,
      ← segment_eq_image_lineMap, segment_eq_Icc hab]
  have hcomp : Qf (𝓘(ℝ, ℝ)) (𝓡 3) 1 (gamma ∘ r) (Icc 0 1) :=
    kN.comp r.contDiff.contMDiff.contMDiffOn hrange
  have uj : g.pathELength (gamma ∘ r) 0 1 = g.pathELength gamma a b := by
    change Manifold.pathELength (𝓡 3) (gamma ∘ r) 0 1 =
      Manifold.pathELength (𝓡 3) gamma a b
    have h := Manifold.pathELength_comp_of_monotoneOn (I := 𝓡 3) (M := M)
      (γ := gamma) (f := r) zero_le_one
      ((AffineMap.lineMap_mono hab).monotoneOn (Icc 0 1)) r.differentiableOn
      (by simpa [r, ContinuousAffineMap.coe_lineMap_eq] using
        kN.mdifferentiableOn one_ne_zero)
    simpa [r, ContinuousAffineMap.coe_lineMap_eq] using h
  have hnorm (z : M) (hz : z ∈ gamma '' Icc a b) :
      ‖mfderiv (𝓡 3) (𝓘(ℝ, ℝ)) D.aF z‖ ≤ K := by
    obtain ⟨s, hs, rfl⟩ := hz
    apply ContinuousLinearMap.opNorm_le_bound _ hK
    intro v
    have h := D.lRg (gamma s) (oR s hs) v
    have hv : g.cV (gamma s) v = ‖v‖ := by
      rw [norm_eq_sqrt_real_inner]
      rfl
    have hn : ‖mfderiv (𝓡 3) (𝓘(ℝ, ℝ)) D.aF (gamma s) v‖ =
        |mvfderiv (𝓡 3) D.aF (gamma s) v| := by
      change ‖mvfderiv (𝓡 3) D.aF (gamma s) v‖ = _
      exact Real.norm_eq_abs _
    rw [hn]
    simpa only [hv] using h
  let K' : ℝ≥0 := ⟨K, hK⟩
  have iuU : (K' : ℝ≥0∞) = ENNReal.ofReal K := ENNReal.coe_nnreal_eq K'
  have hbound (z : M) (hz : z ∈ gamma '' Icc a b) :
      ‖mfderiv (𝓡 3) (𝓘(ℝ, ℝ)) D.aF z‖ₑ ≤ (K' : ℝ≥0∞) := by
    rw [iuU, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hnorm z hz)
  have h := Poincare.eKT
    (fun z (_hz : z ∈ gamma '' Icc a b) => (hreg z).of_le (by simp)) hbound hcomp
    (fun s hs => ⟨r s, hrange hs, rfl⟩)
  change edist (D.aF (gamma (r 0))) (D.aF (gamma (r 1))) ≤
    (K' : ℝ≥0∞) * g.pathELength (gamma ∘ r) 0 1 at h
  rw [uj, iuU] at h
  simpa only [r, ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply_zero,
    AffineMap.lineMap_apply_one] using h
theorem l1J
    (g : RiemannianMetric 3 M) (D : aO g)
    (hreg : Qo (𝓡 3) (𝓘(ℝ, ℝ)) ∞ D.aF)
    {B r : ℝ} (hB : 0 < B) (hr : 0 < r) (x : M)
    (hcenter : D.aF x ≤ r⁻¹ ^ 2)
    (oR : ∀ z ∈ g.ball x (r / (8 * B)), r⁻¹ ^ 2 ≤ D.aF z →
      ∀ v : Qc (𝓡 3) z, g.inner z v v = 1 →
        |mvfderiv (𝓡 3) D.aF z v| ≤
          B * D.aF z ^ (3 / 2 : ℝ)) :
    ∀ y ∈ g.ball x (r / (8 * B)), D.aF y ≤ 2 * r⁻¹ ^ 2 := by
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro y hy
  by_contra hbad
  have tW : 2 * r⁻¹ ^ 2 < D.aF y := lt_of_not_ge hbad
  have hq : 0 < r⁻¹ := inv_pos.mpr hr
  have hq2 : 0 < r⁻¹ ^ 2 := sq_pos_of_pos hq
  obtain ⟨gamma, hzero, hone, kN, uj⟩ :=
    Manifold.exists_lt_of_riemannianEDist_lt hy
  let f (s : ℝ) := D.aF (gamma s)
  have hcont : Qi f (Icc 0 1) :=
    hreg.continuous.comp_continuousOn kN.continuousOn
  have hball (s : ℝ) (hs : s ∈ Icc 0 1) : gamma s ∈ g.ball x (r / (8 * B)) := by
    exact ((Manifold.riemannianEDist_le_pathELength
      (kN.mono (Icc_subset_Icc le_rfl hs.2)) hzero rfl hs.1).trans
        (Manifold.pathELength_mono le_rfl hs.2)).trans_lt uj
  have l9E : IsClosed (Icc (0 : ℝ) 1 ∩ f ⁻¹' Ici (2 * r⁻¹ ^ 2)) :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  obtain ⟨b, hb, fO⟩ :=
    (isCompact_Icc.of_isClosed_subset l9E inter_subset_left).exists_isLeast
      ⟨1, ⟨⟨zero_le_one, le_rfl⟩, by
        change 2 * r⁻¹ ^ 2 ≤ f 1
        simpa only [f, hone] using tW.le⟩⟩
  have hbpos : 0 < b := by
    apply lt_of_le_of_ne hb.1.1
    intro heq
    have h : 2 * r⁻¹ ^ 2 ≤ f b := hb.2
    rw [← heq, show f 0 = D.aF x by simp only [f, hzero]] at h
    linarith
  have ecd : f b = 2 * r⁻¹ ^ 2 := by
    obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc hbpos.le
      (hcont.mono (Icc_subset_Icc le_rfl hb.1.2))
      ⟨by simpa only [f, hzero] using hcenter.trans (by linarith : r⁻¹ ^ 2 ≤ 2 * r⁻¹ ^ 2),
        hb.2⟩
    have hbs : b ≤ s := fO ⟨⟨hs.1, hs.2.trans hb.1.2⟩, hfs.ge⟩
    simpa only [le_antisymm hbs hs.2] using hfs
  have iuV : IsClosed (Icc (0 : ℝ) b ∩ f ⁻¹' Iic (r⁻¹ ^ 2)) :=
    (hcont.mono (Icc_subset_Icc le_rfl hb.1.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  obtain ⟨a, ha, hlast⟩ :=
    (isCompact_Icc.of_isClosed_subset iuV inter_subset_left).exists_isGreatest
      ⟨0, ⟨⟨le_rfl, hbpos.le⟩, by
        change f 0 ≤ r⁻¹ ^ 2
        simpa only [f, hzero] using hcenter⟩⟩
  have hab : a < b := by
    apply lt_of_le_of_ne ha.1.2
    intro heq
    have h : f a ≤ r⁻¹ ^ 2 := ha.2
    rw [heq, ecd] at h
    linarith
  have foU : f a = r⁻¹ ^ 2 := by
    obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc hab.le
      (hcont.mono (Icc_subset_Icc ha.1.1 hb.1.2))
      ⟨ha.2, by rw [ecd]; linarith⟩
    have hsa : s ≤ a := hlast ⟨⟨ha.1.1.trans hs.1, hs.2⟩, hfs.le⟩
    simpa only [le_antisymm hsa hs.1] using hfs
  have sW (s : ℝ) (hs : s ∈ Icc a b) : r⁻¹ ^ 2 ≤ f s ∧ f s ≤ 2 * r⁻¹ ^ 2 := by
    constructor
    · by_cases hsa : s = a
      · simp only [hsa, foU, le_refl]
      have has : a < s := lt_of_le_of_ne hs.1 (Ne.symm hsa)
      by_contra hlo
      exact not_le_of_gt has (hlast ⟨⟨ha.1.1.trans hs.1, hs.2⟩, (lt_of_not_ge hlo).le⟩)
    · by_cases hsb : s = b
      · simp only [hsb, ecd, le_refl]
      have gHd : s < b := lt_of_le_of_ne hs.2 hsb
      by_contra hhi
      exact not_le_of_gt gHd
        (fO ⟨⟨ha.1.1.trans hs.1, hs.2.trans hb.1.2⟩, (lt_of_not_ge hhi).le⟩)
  have hdiff (s : ℝ) (hs : s ∈ Icc a b)
      (v : Qc (𝓡 3) (gamma s)) (hv : g.inner (gamma s) v v = 1) :
      |mvfderiv (𝓡 3) D.aF (gamma s) v| ≤ 4 * B * r⁻¹ ^ 3 := by
    obtain ⟨hlo, hhi⟩ := sW s hs
    have hfpos : 0 < f s := hq2.trans_le hlo
    have yT : Real.sqrt (f s) ≤ 2 * r⁻¹ :=
      (Real.sqrt_le_iff).mpr ⟨by positivity, by nlinarith [sq_nonneg r⁻¹]⟩
    have hp : f s ^ (3 / 2 : ℝ) ≤ 4 * r⁻¹ ^ 3 := by
      rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num,
        Real.rpow_add hfpos, Real.rpow_one, ← Real.sqrt_eq_rpow]
      have h := mul_le_mul hhi yT (Real.sqrt_nonneg _) (by positivity : 0 ≤ 2 * r⁻¹ ^ 2)
      nlinarith
    have h := (oR (gamma s) (hball s ⟨ha.1.1.trans hs.1, hs.2.trans hb.1.2⟩)
      hlo v hv).trans (mul_le_mul_of_nonneg_left hp hB.le)
    nlinarith
  have hdist := ylF g D hreg hab.le (by positivity : 0 ≤ 4 * B * r⁻¹ ^ 3)
    (kN.mono (Icc_subset_Icc ha.1.1 hb.1.2)) hdiff
  change edist (f a) (f b) ≤ _ at hdist
  rw [foU, ecd] at hdist
  have hmono : g.pathELength gamma a b ≤ g.pathELength gamma 0 1 :=
    Manifold.pathELength_mono ha.1.1 hb.1.2
  have hstrict := ENNReal.mul_lt_mul_right
    (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity : 0 < 4 * B * r⁻¹ ^ 3)))
    ENNReal.ofReal_ne_top uj
  have heq : ENNReal.ofReal (4 * B * r⁻¹ ^ 3) * ENNReal.ofReal (r / (8 * B)) =
      ENNReal.ofReal (r⁻¹ ^ 2 / 2) := by
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * B * r⁻¹ ^ 3)]
    congr 1
    field_simp
    ring
  have cQ := (hdist.trans (mul_le_mul_right hmono _)).trans_lt (hstrict.trans_eq heq)
  rw [edist_dist, Real.dist_eq, show r⁻¹ ^ 2 - 2 * r⁻¹ ^ 2 = -(r⁻¹ ^ 2) by ring,
    abs_neg, abs_of_pos hq2] at cQ
  have xmX := (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < r⁻¹ ^ 2 / 2)).mp cQ
  linarith
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped PoincareMT.dFs
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M32
section Extension
variable {F : uO.{u}} {T : ℝ} (E : awo F T)
theorem xX1 (t : ℝ) (ht : t ∈ F.interval) :
    ame (F.metric t) (E.extended.metric t)
      (fn3 E t ht) 1 := by
  intro x v w
  change (E.extended.metric t).inner (E.forward t ht x)
    (mfderiv (𝓡 3) (𝓡 3) (E.forward t ht) x v)
    (mfderiv (𝓡 3) (𝓡 3) (E.forward t ht) x w) = 1 * (F.metric t).inner x v w
  simpa only [one_mul] using E.amg t ht x v w
theorem pRj (t : ℝ) (ht : t ∈ F.interval) :
    ame (E.extended.metric t) (F.metric t)
      (fn3 E t ht).symm 1 := by
  let e := fn3 E t ht
  intro y v w
  have hcomp : e ∘ e.symm = id := by
    funext z
    exact e.apply_symm_apply z
  have hd := mfderiv_comp y (e.contMDiff.mdifferentiable (by simp) (e.symm y))
    (e.symm.contMDiff.mdifferentiable (by simp) y)
  rw [hcomp, mfderiv_id] at hd
  have hv (z : Qc (𝓡 3) y) :
      mfderiv (𝓡 3) (𝓡 3) e (e.symm y)
        (mfderiv (𝓡 3) (𝓡 3) e.symm y z) = z :=
    (congrArg (fun A => A z) hd).symm
  have hm := xX1 E t ht (e.symm y)
    (mfderiv (𝓡 3) (𝓡 3) e.symm y v) (mfderiv (𝓡 3) (𝓡 3) e.symm y w)
  change (E.extended.metric t).inner (e (e.symm y))
    (mfderiv (𝓡 3) (𝓡 3) e (e.symm y) (mfderiv (𝓡 3) (𝓡 3) e.symm y v))
    (mfderiv (𝓡 3) (𝓡 3) e (e.symm y) (mfderiv (𝓡 3) (𝓡 3) e.symm y w)) = _ at hm
  rw [hv v, hv w, e.apply_symm_apply] at hm
  simpa only [one_mul] using hm.symm
theorem xX2 (t : ℝ) (ht : t ∈ F.interval) :
    aI5 (E.extended.metric t) (F.metric t)
      (fn3 E t ht).symm 1 :=
  Homothety.b4U _ _ _ 1 (by norm_num)
    (pRj E t ht)
theorem xX3 (t : ℝ) (ht : t ∈ F.interval)
    (x : (F.slice t).carrier) (epsilon C : ℝ)
    (h : aRg t x epsilon C) :
    aRg t (E.forward t ht x) epsilon C := by
  let e := (fn3 E t ht).symm
  have he : ame (E.extended.metric t) (F.metric t) e 1 :=
    pRj E t ht
  have a9k : aI5 (E.extended.metric t) (F.metric t) e 1 :=
    xX2 E t ht
  cases h with
  | b9 N hcenter =>
    exact .b9 (l32 E t ht N)
      ((xXU E t ht N).trans (congrArg (E.forward t ht) hcenter))
  | cap N hepsilon hconstant _ lP =>
    refine .cap (xX4 N he a9k (E.extended.connection t))
      hepsilon hconstant rfl ?_
    change E.inverse t ht (E.forward t ht x) ∈ N.core
    simpa only [E.tA t ht x] using lP
  | component N hmem =>
    refine .component (xXM N he a9k (E.extended.connection t)) ?_
    change E.inverse t ht (E.forward t ht x) ∈ N.carrier
    simpa only [E.tA t ht x] using hmem
  | round N hmem =>
    refine .round (xXO N he) ?_
    change E.inverse t ht (E.forward t ht x) ∈ N.carrier
    simpa only [E.tA t ht x] using hmem
theorem pQo (s : ℝ) (hs : s ∈ F.interval) (epsilon C cutoff : ℝ)
    (h : cIf F epsilon C cutoff s) :
    cIf E.extended epsilon C cutoff s := by
  intro y hy
  have hscalar : F.scalar ⟨s, E.inverse s hs y⟩ = E.extended.scalar ⟨s, y⟩ := by
    change (F.connection s).aF _ = (E.extended.connection s).aF y
    rw [← E.aBH s hs (E.inverse s hs y), E.z7 s hs y]
  obtain ⟨adh⟩ := h (E.inverse s hs y) (hscalar.symm ▸ hy)
  have hc := xX3 E s hs (E.inverse s hs y) epsilon C adh
  rw [E.z7 s hs y] at hc
  exact ⟨hc⟩
variable {M : Type u} [Qa M]
  [Qe (Qb ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] [Qq M] [BorelSpace M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
theorem xX5 (H : zX F T M)
    {t : ℝ} (htT : t ≤ T) (x : (E.extended.slice t).carrier)
    (aix : H.r₀⁻¹ ^ 2 ≤ 4 * E.extended.scalar ⟨t, x⟩) :
    c0I E.extended
      H.epsilon H.constant t x := by
  intro s hs hst a has
  have hs0 : 0 ≤ s := by
    rcases E.eVy hs with cA8 | eui
    · exact H.dU2 cA8
    · have hsT : s = T := mem_singleton_iff.mp eui
      rw [hsT]
      exact (fY5 H).le
  obtain ⟨r, hr, har, hrs, l7⟩ :=
    xXr H hs0 (hst.trans htT) has
  refine ⟨r, E.bhC hr, har, hrs, ?_⟩
  apply pQo E r hr
  intro y hy
  exact ⟨H.dpF r hr l7 y (aix.trans hy)⟩
end Extension
section Sequence
variable {M : ℕ → Type u} [∀ k, Qa (M k)]
  [∀ k, Qe (Qb ℝ (Fin 3)) (M k)]
  [∀ k, Qg (𝓡 3) ∞ (M k)] [∀ k, Qq (M k)]
  [∀ k, BorelSpace (M k)] [∀ k, T2Space (M k)] [∀ k, T3Space (M k)]
  [∀ k, SecondCountableTopology (M k)]
  {F : ℕ → uO.{u}} {T : ℕ → ℝ}
theorem xXt
    (H : ∀ k, zX (F k) (T k) (M k))
    (Q : ∀ k, arM (H k))
    (x : ∀ k, ((Q k).extension.extended.slice (T k)).carrier)
    (hpos : ∀ k, 0 < ((Q k).extension.extended.connection (T k)).aF (x k))
    (hdiv : Tendsto (fun k =>
      ((Q k).extension.extended.connection (T k)).aF (x k)) atTop atTop)
    (jo : kD.{u}) {epsilon C : ℝ}
    (hepsilon : ∀ k, (H k).epsilon = epsilon) (hC : ∀ k, (H k).constant = C)
    (aix : ∀ k, (H k).r₀⁻¹ ^ 2 ≤
      4 * (a10 H Q x hpos hdiv).scale k) :
    GeneralizedBoundedDistanceHypotheses
      (a10 H Q x hpos hdiv) epsilon C := by
  constructor
  · intro k
    exact l3I jo (H k) (Q k).extension
  · intro k
    simpa only [a10, hepsilon k, hC k] using
      xX5 (Q k).extension (H k) le_rfl (x k) (aix k)
end Sequence
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
theorem wU5 (N : ℕ) {s : ℝ} (hs : (N : ℝ) + 9 / 2 < s) :
    ∃ k : ℕ, N ≤ k ∧ s - (k + 1 : ℕ) ∈ Icc (17 / 5 : ℝ) (23 / 5) := by
  let k : ℕ := ⌊s - 9 / 2⌋₊
  have hs0 : 0 ≤ s - 9 / 2 := by have := Nat.cast_nonneg (α := ℝ) N; linarith
  have hk : N ≤ k := (Nat.le_floor_iff hs0).mpr (by linarith)
  have hlo := Nat.floor_le hs0
  have hhi := Nat.lt_floor_add_one (s - 9 / 2)
  refine ⟨k, hk, ?_⟩
  change (17 / 5 : ℝ) ≤ s - (k + 1 : ℕ) ∧ s - (k + 1 : ℕ) ≤ 23 / 5
  simp only [Nat.cast_add, Nat.cast_one]
  dsimp [k]
  constructor <;> linarith
theorem wU2
    {g0 : RiemannianMetric 3 cZ} (e : ahQ g0)
    (G : ℝ → RiemannianMetric 3 cZ) (I : Set ℝ)
    {ε : ℝ} (hε : 0 < ε) {N : ℕ}
    (htail : ∀ k ≥ N, ∀ t ∈ I, ∀ q : aZ,
      ∀ r ∈ Icc (17 / 5 : ℝ) (23 / 5),
        ah1 t
          (oP (G t) (amH e (k + 1 : ℕ) ∘ e.coordinate))
          ⌊ε⁻¹⌋₊ (q, r) ≤ ε ^ 2 / 4)
    {H : ℝ} (hH : (N : ℝ) + 9 / 2 < H - ε⁻¹) :
    aiP ε I
      (fun t => oP (G t) (ebE e H)) := by
  have hHL : ε⁻¹ < H := by have := Nat.cast_nonneg (α := ℝ) N; linarith
  refine ⟨?_, ε ^ 2 / 4, by nlinarith [sq_pos_of_pos hε], ?_⟩
  · intro t _
    apply wU6 (G t)
    intro z hz
    exact (pu9 e H (by linarith [hz.2.1])).contMDiffWithinAt
  · intro t ht z hz
    obtain ⟨k, hk, hr⟩ := wU5 N
      (s := H + z.2) (by linarith [hz.1])
    have hpos : 0 < z.2 + (H - (k + 1 : ℕ)) := by linarith [hr.1]
    rw [wU7 e (k + 1) H (G t) t ⌊ε⁻¹⌋₊ hpos]
    have hpoint : bk9 (H - (k + 1 : ℕ)) z =
        (z.1, H + z.2 - (k + 1 : ℕ)) := by
      apply Prod.ext
      · rfl
      · dsimp [bk9]
        ring
    rw [hpoint]
    exact htail k hk t ht z.1 _ hr
end PoincareMT.nD
end
section
open Set MeasureTheory
open scoped Manifold ContDiff intervalIntegral
universe u
namespace PoincareMT.nD
open Proofs.M09
variable {n : ℕ} {M : Type u} [Qa M]
  [Qe (Qb ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  [Qk M]
theorem wSp {J : Set ℝ} (F : bY n M J)
    (P : kD.{u}) (T aUx : ℝ) (hmax : 0 < aUx)
    (ko : Icc (T - aUx) T ⊆ J) (L : an6 F T aUx)
    {biY aGF B : ℝ} (btj : 0 < biY) (a0z : biY < aGF)
    (bSO : aGF < aUx) (p q y : M)
    (A : alj F T aUx p)
    (hq : aat F T p q biY ≤ (n : ℝ) / 2)
    (beta : ℝ → M) (aam : Qo (𝓘(ℝ, ℝ)) (𝓡 n) ∞ beta)
    (hstart : beta (Real.sqrt biY) = q) (j6 : beta (Real.sqrt aGF) = y)
    (afT : (∫ s in Real.sqrt biY..Real.sqrt aGF,
      aM7 F T beta s) ≤ B) :
    aat F T p y aGF ≤ ((n : ℝ) * Real.sqrt biY + B) /
      (2 * Real.sqrt aGF) := by
  have lOl := btj.trans a0z
  have jPG := a0z.trans bSO
  obtain ⟨Q, hQ0, hQ1, flV, dOR⟩ :=
    L.c0N biY btj jPG.le p q
  obtain ⟨Z, hZ, _⟩ := A.fQP biY btj jPG Q hQ0 flV
  let alpha := A.wJ Z
  let D := (fun s : ℝ => (Z, s)) ⁻¹' A.awH
  have hD : IsOpen D := A.aKW.preimage (continuous_const.prodMk continuous_id)
  have hID : Icc 0 (Real.sqrt aGF) ⊆ D := by
    intro s hs
    exact A.aA2 ⟨mem_univ _, hs.1,
      hs.2.trans_lt (Real.sqrt_lt_sqrt lOl.le bSO)⟩
  have aal : Qf (𝓘(ℝ, ℝ)) (𝓡 n) ∞ alpha D :=
    eTZ A.toapa Z
  have hprefix : (∫ s in 0..Real.sqrt biY,
      aM7 F T alpha s) = ag4 F T 0 biY Q.curve := by
    rw [← ir2 F T biY btj alpha D hD
      ((Icc_subset_Icc le_rfl (Real.sqrt_le_sqrt a0z.le)).trans hID) aal]
    rw [gFN A.toapa Z
      biY btj jPG alpha (fun _ _ => rfl)]
    apply dEu F T 0 biY btj.le
    intro s hs
    exact (hZ (Ioo_subset_Icc_self hs)).symm
  have puf : ag4 F T 0 biY Q.curve ≤
      (n : ℝ) * Real.sqrt biY := by
    rw [dOR] at hq
    have h := (div_le_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.mpr btj))).mp hq
    nlinarith
  have hjoin : alpha (Real.sqrt biY) = beta (Real.sqrt biY) := by
    rw [hstart]
    have hsq := A.azL Z (Real.sqrt biY)
      ⟨Real.sqrt_nonneg _, Real.sqrt_lt_sqrt btj.le jPG⟩
    have hz1 := hZ (show biY ∈ Icc 0 biY from ⟨btj.le, le_rfl⟩)
    simpa only [Real.sq_sqrt btj.le, ← hz1, hQ1] using hsq
  obtain ⟨Q0, lOm, wSq, wSr, wSs⟩ :=
    L.c0N aGF lOl bSO.le p y
  have hcomp := lOn F P T aUx hmax ko
    aGF lOl bSO Q0 wSr alpha beta D hD hID aal aam.contMDiffOn
    (Real.sqrt biY) ⟨Real.sqrt_pos.mpr btj, Real.sqrt_lt_sqrt btj.le a0z⟩
    hjoin ((A.bFX Z).trans lOm.symm) (j6.trans wSq.symm)
  rw [hprefix] at hcomp
  rw [wSs]
  exact div_le_div_of_nonneg_right (hcomp.trans (add_le_add puf afT))
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.nD
variable {g0 : k5} (F : anL g0)
  (P : byI)
  (R : asF F.base.flow.metric (aST F.base))
local notation "G" => aza
  (I := aST F.base) (F := F.base.flow) R
include P
theorem wNB (E0 : aHV g0)
    (H : cSS F) {oB epsilon C A dpV : ℝ}
    (long : eTw.{0} oB) (hepsilon : 0 < epsilon)
    (aQs : epsilon ≤ oB) (hC : 0 < C) (hA : 0 < A)
    (adX : ∀ p : (G).point, dpV ≤ (G).scalar p →
      dT3 (G) epsilon C A p) :
    1 ≤ F.base.lifetime := by
  by_contra hnot
  have hL : F.base.lifetime < 1 := lt_of_not_ge hnot
  obtain ⟨B, hB, _hRB, T0, hT0, X, hX, abY⟩ :=
    wNC F.base P E0 R hA hL adX
  have kq : ∀ t ∈ Ico T0 F.base.lifetime, ∀ x ∉ X,
      (F.base.flow.connection t).iQ x ≤ 2 * B :=
    fun t ht x hx => (abY t ht x hx).2.2
  obtain ⟨Omega, _hopen, _hne, hcompact, _hOmegaX, v, hv, z9⟩ :=
    wND F.base P.curvature hT0 hB hX kq
  obtain ⟨D, hD, hball⟩ :=
    wNE F.base P.curvature E0 hX hcompact
  obtain ⟨p, hp, aG4⟩ :=
    wNF F P R E0 hT0 kq dpV
  have mo (k : ℕ) : 0 < (G).scalar (p k) :=
    lt_trans (by positivity) (hp k).2.2.2
  let r0 := min H.radius (Real.sqrt (F.base.lifetime / 4))
  have htail : 0 < F.base.lifetime / 4 := div_pos F.base.ayl (by norm_num)
  have hr0 : 0 < r0 := lt_min H.radius_pos (Real.sqrt_pos.mpr htail)
  have aao : r0 ≤ H.radius := min_le_left _ _
  have hrtime : r0 ^ 2 ≤ F.base.lifetime / 4 := calc
    r0 ^ 2 ≤ (Real.sqrt (F.base.lifetime / 4)) ^ 2 :=
      pow_le_pow_left₀ hr0.le (min_le_right _ _) _
    _ = F.base.lifetime / 4 := Real.sq_sqrt htail.le
  obtain ⟨controls⟩ := prI F P R E0
    p mo aG4 H hr0 aao hrtime hepsilon hC hA (by
      intro k q _ tW
      apply adX q
      linarith [(hp k).2.2.1, mo k])
  let S := bo4 (G) p mo aG4
  obtain ⟨L⟩ := long S epsilon C H.kappa r0 1 ⊤ aQs controls
  let Conv := L.convergence
  let : Qa Conv.limit.carrier.carrier := Conv.limit.carrier.topologicalSpace
  let : Qe (Qb ℝ (Fin 3)) Conv.limit.carrier.carrier :=
    Conv.limit.carrier.chartedSpace
  let : Qg (𝓡 3) ∞ Conv.limit.carrier.carrier := Conv.limit.carrier.isManifold
  let : Qq Conv.limit.carrier.carrier := Conv.limit.carrier.measurableSpace
  let : BorelSpace Conv.limit.carrier.carrier := Conv.limit.carrier.borelSpace
  let : T2Space Conv.limit.carrier.carrier := Conv.limit.carrier.t2Space
  let : T3Space Conv.limit.carrier.carrier := Conv.limit.carrier.t3Space
  let : SecondCountableTopology Conv.limit.carrier.carrier := Conv.limit.carrier.abd
  let : Qk Conv.limit.carrier.carrier := Conv.limit.connectedSpace
  obtain ⟨Id⟩ := L.fU1 rfl
  have hzero : aEt (Conv.limit.flow.metric 0) Conv.limit.base = 0 := by
    have hz := P.iqf Id.certificate.solution 0 le_rfl Conv.limit.base
    rwa [Id.certificate.ahN 0 le_rfl] at hz
  have hBG : ∀ᶠ k : ℕ in atTop, flB
      ((S.flow (Conv.subsequence k)).metric (S.base (Conv.subsequence k)).1)
        (S.base (Conv.subsequence k)).2 := Eventually.of_forall fun k =>
    wNG F.base P R E0 (p (Conv.subsequence k))
  obtain ⟨k, hk⟩ := (Conv.wNH hzero hBG hD hv).exists
  let j := Conv.subsequence k
  change m7 ((G).metric (p j).1)
    (((G).metric (p j).1).ball (p j).2 D) < ENNReal.ofReal v at hk
  rw [lMQ F.base P R (p j) D] at hk
  have htime := bPX R (p j)
  have jG := (z9 (p j).1 ⟨(hp j).1.le, htime.2⟩).trans
    (measure_mono (hball (p j).1 htime (bwa R (p j)) (hp j).2.1))
  exact (not_lt_of_ge jG) hk
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
open aaI
local notation "E" => cZ
noncomputable local instance afax :
    Qh (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afay :
    Qm ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
variable {g0 : k5} {F : ℕ → kW.{u}}
  {a : ℕ → ℝ} {ha : ∀ k, a k ∈ (F k).lG}
  [∀ k, Nonempty ((F k).slice (a k)).carrier]
  {i : ∀ k, Fin ((F k).event (a k) (ha k)).w6}
theorem wJk
    (P : aqZ.{u})
    (standard : agj g0)
    (unique : cuK g0 standard)
    (D : ∀ k, aSi g0 (F k) (a k) (ha k) (i k))
    (hR : Tendsto (fun k => (D k).radius) atTop atTop)
    (jh : Tendsto (fun k => (D k).eta) atTop (𝓝 0))
    {c K : ℝ} (hc1 : c ≤ 1)
    (hlim : Tendsto (fun k => (D k).lifetime) atTop (𝓝 c)) (hK : 0 < K)
    (kq : ∀ᶠ k in atTop, ∀ t ∈ Ico (0 : ℝ) (D k).lifetime, ∀ y,
      ((D k).ordinary.flow.connection t).iQ y ≤ K)
    {b : ℝ} (hb : 0 ≤ b) (hbc : b < c) (m : ℕ) {C : Set E} (hC : Qj C) :
    TendstoUniformlyOn
      (fun k p => iteratedFDeriv ℝ m (fun y => (D k).coefficients (p.1, y)) p.2)
      (fun p => iteratedFDeriv ℝ m (standard.flow.metric p.1).jd p.2)
      atTop (Icc (0 : ℝ) b ×ˢ C) := by
  obtain ⟨T, hbT, hTc⟩ := exists_between hbc
  have hT : 0 < T := hb.trans_lt hbT
  apply wJd
  intro sigma oO
  have hRs := hR.comp oO.tendsto_atTop
  have erJ := jh.comp oO.tendsto_atTop
  have lL8 : ∀ᶠ k in atTop, T < (D (sigma k)).lifetime :=
    (hlim.comp oO.tendsto_atTop).eventually (lt_mem_nhds hTc)
  have pqm : ∀ᶠ k in atTop, ∀ t ∈ Icc (0 : ℝ) T, ∀ y,
      ((D (sigma k)).ordinary.flow.connection t).iQ y ≤ K := by
    filter_upwards [oO.tendsto_atTop.eventually kq, lL8] with k hk fUS
    intro t ht y
    exact hk t ⟨ht.1, ht.2.trans_lt fUS⟩ y
  obtain ⟨tau, kB, G, hG, hconv⟩ := wJl
    P (fun k => D (sigma k)) hRs erJ hT hK lL8 pqm
  have hclosed := wJm P (fun k => D (sigma k))
    hRs erJ hT hK lL8 pqm kB G hconv hb hbT m hC
  refine ⟨tau, kB, ?_⟩
  apply wJe unique G standard.flow m ?_ hclosed
  intro p hp
  exact ⟨⟨hp.1.1, hp.1.2.trans_lt (hbc.trans_le hc1)⟩,
    by rw [hG]; exact hp.1.2.trans_lt hbT⟩
theorem wFs
    (P : aqZ.{u})
    (standard : agj g0)
    (unique : cuK g0 standard)
    (D : ∀ k, aSi g0 (F k) (a k) (ha k) (i k))
    (hR : Tendsto (fun k => (D k).radius) atTop atTop)
    (jh : Tendsto (fun k => (D k).eta) atTop (𝓝 0))
    {H c K : ℝ} (hH : 0 < H) (hH1 : H < 1) (hc : 0 ≤ c) (hcH : c ≤ H)
    (bcr : ∀ k, (D k).lifetime ≤ H)
    (hlim : Tendsto (fun k => (D k).lifetime) atTop (𝓝 c)) (hK : 0 < K)
    (kq : ∀ᶠ k in atTop, ∀ t ∈ Ico (0 : ℝ) (D k).lifetime, ∀ y,
      ((D k).ordinary.flow.connection t).iQ y ≤ K)
    (m : ℕ) {C : Set E} (hC : Qj C) :
    ∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ k in atTop,
      ∀ t ∈ Ico (0 : ℝ) (D k).lifetime, ∀ x ∈ C,
        ‖iteratedFDeriv ℝ m (fun y => (D k).coefficients (t, y)) x -
          iteratedFDeriv ℝ m (standard.flow.metric t).jd x‖ < epsilon :=
  wI9 P standard D hR jh hH hH1 hc hcH
    bcr hlim hK kq m hC (fun _ hb hbc =>
      wJk P standard unique D hR jh
        (hcH.trans hH1.le) hlim hK kq hb hbc m hC)
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.rH
open aaI
local notation "E" => cZ
noncomputable local instance ae8F :
    Qh (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance ae8G :
    Qm ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
theorem c2y.wFG
    {constants : agd} {setup : a76 constants}
    {start nO A eta theta cutoff delta : ℝ}
    (X : c2y.{u} setup start nO A eta theta cutoff)
    (h : cutoff ≤ delta) :
    cbR setup X.flow X.observation start nO delta :=
  { X.cBO with bcC := fun t ht => (X.cBO.bcC t ht).trans h }
theorem wE8
    (P : aqZ.{u})
    {constants : agd} (setup : a76 constants)
    (standard : agj setup.n5)
    {nO cbS : ℝ} (hr : 0 < nO) (hinner : 0 < cbS) :
    ∃ R0 tau K : ℝ, cbS < R0 ∧ 2 < R0 ∧ 0 < tau ∧ 0 < K ∧
      ∀ start A eta theta : ℝ, ∀ {aA4 : ℕ → ℝ},
      ∀ X : ∀ n, dEc.{u}
        setup start nO A eta theta (aA4 n) cbS,
      Tendsto aA4 atTop (𝓝 0) →
      Tendsto (fun n => (X n).sample.eta) atTop (𝓝 0) →
        cnh X R0 tau K := by
  obtain ⟨RS, gEM, poB, hRS, b18, iqs⟩ :=
    wFH P standard constants
      setup.epsilon_pos setup.C_pos hr hinner
  obtain ⟨x, u, v, _hcompact, ad6⟩ :=
    jNP standard setup.C_pos (theta := 0) le_rfl zero_lt_one
  have hJ := ad6 0 ⟨le_rfl, le_rfl⟩
  change aax (standard.flow.base.flow.metric 0).jd x ∈
    bk6 setup.C u v at hJ
  rw [standard.flow.base.aPW] at hJ
  let R0 := |M36.acJ setup.n5 ‖x‖| + RS + 4
  have gEN : RS ≤ R0 := by
    dsimp [R0]
    linarith only [abs_nonneg (M36.acJ setup.n5 ‖x‖)]
  have hR0 : 2 < R0 := hRS.trans_le gEN
  have hx : x ∈ setup.n5.metric.ball 0 (R0 - 2) := by
    change setup.n5.metric.edist 0 x < ENNReal.ofReal (R0 - 2)
    rw [M36.cht,
      ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < R0 - 2)]
    dsimp only [R0]
    linarith only [le_abs_self (M36.acJ setup.n5 ‖x‖), hRS]
  obtain ⟨dI, iqt, K, hdI, wFI, hK, z5⟩ :=
    wFJ P setup.n5 standard.bf0
      setup.C x u v hJ hR0 hx
  obtain ⟨dh, hdh, ju⟩ := lK5 setup.epsilon_pos hr
  refine ⟨R0, min gEM iqt, K, poB.trans_le gEN, hR0,
    lt_min b18 wFI, hK, ?_⟩
  intro start A eta theta aA4 X cJy jh R hR
  have aja : 0 < R := (by linarith : 0 < R0).trans_le hR
  obtain ⟨dS, hdS, cIb⟩ := iqs R (gEN.trans hR)
  have wFK : 0 < 1 / (R + 1) := by positivity
  filter_upwards [cJy.eventually (gt_mem_nhds hdS),
    cJy.eventually (gt_mem_nhds hdh), jh.eventually (gt_mem_nhds hdI),
    jh.eventually (gt_mem_nhds wFK)] with n dTS flh cSW wFL
  have aSS : R < (X n).sample.eta⁻¹ := by
    rw [inv_eq_one_div, lt_div_iff₀ (X n).sample.comparison.aIP]
    have hmul := (lt_div_iff₀ (by positivity : 0 < R + 1)).mp wFL
    nlinarith [(X n).sample.comparison.aIP]
  have htime (s : ℝ) (hs : s ∈ Ico 0 (X n).data.fld) :
      (X n).data.time + s / (((X n).data.flow.parameters.h (X n).data.time)⁻¹ ^ 2) ∈
        (X n).data.flow.vO :=
    (X n).data.observation.adn ((X n).data.gEI hs).1
  obtain ⟨D, hDR, iqu, jwa⟩ := pov P
    (X n).data.flow (X n).data.time (X n).data.cuL (X n).data.cap
    (X n).data.cBO.alW (X n).data.amQ
    ((X n).sample.ayl.trans_le (X n).sample.cSU)
    aja aSS htime (X n).sample.comparison (X n).sample.image_ball
  have aSb := (X n).data.wFG dTS.le
  have poC := cIb (X n).data.flow
    (X n).data.cBO.alW (X n).data.cBO.aZ0
    (X n).data.cBO.aaX (X n).data.cBO.C_eq
    (X n).data.observation setup aSb (X n).data.time (X n).data.cuL
    ((X n).data.jNN.trans dTS.le) (X n).data.cap
    (X n).data.fld D.lifetime (X n).sample.lifetime
    D.ayl (X n).sample.cSU
    (fun _ hs => (X n).data.gEI hs) (X n).data.canonical (X n).data.amQ
  rw [← hDR, ← D.iqr] at poC
  have iqp : (X n).sample.radius ≤ D.radius := by
    rw [(X n).chf, hDR]
    exact (poB.trans_le gEN).le.trans hR
  have akt : min (X n).sample.lifetime gEM ≤ D.lifetime :=
    poC D.cylinder D.cSV D.maximal
      ((X n).sample.jNO D iqp)
      (X n).sample.pou (X n).sample.cylinder (X n).sample.cSV
  have poD : min (X n).sample.lifetime (min gEM iqt) ≤ D.lifetime :=
    (min_le_min_left _ (min_le_left gEM iqt)).trans akt
  have wFM := (X n).data.flow.ao7
    ((X n).data.flow.aiI (X n).data.cuL)
  obtain ⟨cQ, ap3⟩ := ju (X n).data.flow.parameters
    (X n).data.cBO.aaX (X n).data.time wFM
    ((X n).data.jNN.trans flh.le)
  have hq : (X n).data.flow.parameters.h (X n).data.time ^ 2 * (nO⁻¹ ^ 2) ≤ 1 := by
    simpa only [div_pow, div_eq_mul_inv, mul_pow, inv_pow] using ap3
  have ae8 (s : ℝ) (hs : s ∈ Ico (0 : ℝ) D.lifetime)
      (y : ((X n).data.flow.slice ((X n).data.time +
        s / (((X n).data.flow.parameters.h (X n).data.time)⁻¹ ^ 2))).carrier)
      (hy : nO⁻¹ ^ 2 ≤ ((X n).data.flow.connection ((X n).data.time +
        s / (((X n).data.flow.parameters.h (X n).data.time)⁻¹ ^ 2))).aF y) :
      ajR (X n).data.flow ((X n).data.time +
        s / (((X n).data.flow.parameters.h (X n).data.time)⁻¹ ^ 2)) y
        (X n).data.flow.parameters.epsilon setup.C := by
    rw [← (X n).data.cBO.C_eq]
    exact (X n).data.canonical _
      ((X n).data.gEI ⟨hs.1, hs.2.trans_le D.cSU⟩).1
      (D.cylinder.afN (mem_image_of_mem _ hs)) y hy
  have hbound := z5 (X n).data.flow (X n).data.time (X n).data.cuL
    (X n).data.cap D.toaSi (by simpa only [hDR] using hR)
    (by simpa only [iqu] using cSW.le) D.aKS cQ
    (nO⁻¹ ^ 2) hq ae8 (X n).data.amQ
  refine ⟨⟨D, hDR, iqu, jwa, poD, ?_⟩⟩
  intro t ht y
  apply hbound t ⟨ht.1, lt_min (ht.2.trans_le poD) ?_⟩ y
  exact ht.2.trans_le ((min_le_right (X n).sample.lifetime (min gEM iqt)).trans
    (min_le_right gEM iqt))
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.rH
open aaI
local notation "E" => cZ
noncomputable local instance afaa :
    Qh (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afab :
    Qm ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
noncomputable local instance afac :
    Qh (afh 3) := Prod.normedAddCommGroup
noncomputable local instance afad :
    Qm ℝ (afh 3) := Prod.normedSpace
theorem wFy
    (P : aqZ.{u})
    {g0 : k5} (standard : agj g0)
    {C r A H M cni : ℝ} (hC : 0 < C) (hA : 0 < A)
    (hH : 0 < H) (hH1 : H < 1) (hM : 0 < M) :
    ∃ R0 tau accuracy : ℝ, ∃ compact : Set E,
      A < R0 ∧ 2 < R0 ∧ 0 < tau ∧ 0 < accuracy ∧ Qj compact ∧
      compact ⊆ g0.metric.ball 0 (R0 - 2) ∧
      ∀ R : ℝ, R0 ≤ R → ∃ adu aeY : ℝ, 0 < adu ∧ 0 < aeY ∧
      ∀ (F : kW.{u}) (O : adG F)
        {constants : agd} (setup : a76 constants)
        {start nO aKn : ℝ},
      cbR setup F O start nO aKn → aKn ≤ aeY →
      ∀ (birth : ℝ) (ahL : birth ∈ F.lG)
        [Nonempty (F.slice birth).carrier] (i : Fin (F.event birth ahL).w6)
        {B : ℝ}, B ≤ H →
      (∀ s ∈ Ico 0 B,
        birth + s / ((F.parameters.h birth)⁻¹ ^ 2) ∈ abg O ∩ Ici start) →
      ∀ D : c2w g0 F birth ahL i B,
      D.radius = R → D.eta ≤ adu → F.parameters.h birth ^ 2 ≤ 1 →
      F.parameters.h birth ^ 2 * (r⁻¹ ^ 2) ≤ M → F.parameters.C = C →
      apl F (abg O) r → ai7 F →
      ∀ a : ℝ, 0 ≤ a → a < D.lifetime →
      (∀ y, (D.ordinary.flow.connection a).aF y ≤ M) →
      (∀ s ∈ Icc (0 : ℝ) a, ∀ y,
        (D.ordinary.flow.connection s).iQ y ≤ cni) →
      (∀ x ∈ compact,
        ‖aax (fun y => D.toaSi.coefficients (a, y)) x -
          aax (standard.flow.metric a).jd x‖ ≤ accuracy) →
      ∀ {V : Set (F.slice birth).carrier}, V ⊆ D.region → V.Nonempty →
      ∀ {d : ℝ}, d ≤ B →
      ∀ inner : rJ F (F.slice birth) birth ((F.parameters.h birth)⁻¹ ^ 2)
        (Ico 0 d) V,
      (∀ hs x, x ∈ V → HEq (inner.forward 0 hs x) x) →
        min d (a + tau) ≤ D.lifetime ∧
        ∀ s ∈ Ico (0 : ℝ) (min d (a + tau)), ∀ y,
          (D.ordinary.flow.connection s).iQ y ≤
            max cni (13 * max (2 * M) (Real.exp 4)) := by
  obtain ⟨R1, biY, wIO, wIP, wIQ, hR1, btj, wIR,
    lfV, _hinside1, iqs⟩ :=
    wIA P standard hC hA hH hH1 hM (r := r) (cni := cni)
  obtain ⟨x, u, v, oq, ad6⟩ := jNP standard hC hH.le hH1
  let model := (fun t => aax (standard.flow.metric t).jd x) ''
    Icc (0 : ℝ) H
  have aby : model ⊆ bk6 C u v := by
    rintro _ ⟨t, ht, rfl⟩
    exact ad6 t ht
  let compact := wIP ∪ {x}
  have hcompact : Qj compact := lfV.union isCompact_singleton
  obtain ⟨S, _hS, hR1S, hsub⟩ := iqx g0 hcompact R1
  let R0 := S + 3
  have lL3 : R1 ≤ R0 := by dsimp [R0]; linarith
  have hR0 : 2 < R0 := hR1.trans_le lL3
  have lU : compact ⊆ g0.metric.ball 0 (R0 - 2) := by
    intro y hy
    exact (hsub hy).trans_le (ENNReal.ofReal_le_ofReal (by dsimp [R0]; linarith))
  have hx : x ∈ g0.metric.ball 0 (R0 - 2) := lU (Or.inr (mem_singleton x))
  obtain ⟨d2, dTY, hd2, jOr, bql⟩ :=
    lLZ P g0 C x u v oq aby hR0 hx hM hH
      (cni := cni)
  refine ⟨R0, min biY dTY, min wIO d2, compact, wIQ.trans_le lL3,
    hR0, lt_min btj jOr, lt_min wIR hd2, hcompact, lU, ?_⟩
  intro R hR
  obtain ⟨dmG, awi, a0o, bov, cIb⟩ := iqs R (lL3.trans hR)
  refine ⟨min dmG d2, awi, lt_min a0o hd2, bov, ?_⟩
  intro F O constants setup start nO aKn aSb hdelta birth ahL _ i B hBH
    lB D hDR jh cQ ap3 hconstant ae8 ab5 a ha hac
    hscalar aya iJ V hVU hV d hdB inner iqY
  have wIS := cIb F O setup aSb hdelta birth ahL i hBH lB D hDR
    (jh.trans (min_le_left _ _)) cQ ap3 hconstant ae8 ab5 a ha hac
    hscalar aya (fun y hy => (iJ y (Or.inl hy)).trans (min_le_left _ _))
    hVU hV hdB inner iqY
  have akt : min d (a + min biY dTY) ≤ D.lifetime :=
    (min_le_min_left d (add_le_add le_rfl (min_le_left biY dTY))).trans wIS
  refine ⟨akt, ?_⟩
  intro s hs y
  by_cases hsa : s ≤ a
  · exact (aya s ⟨hs.1, hsa⟩ y).trans (le_max_left _ _)
  · have has : a < s := lt_of_not_ge hsa
    have wIT : s < D.lifetime := hs.2.trans_le akt
    have wIU : s < a + dTY := (hs.2.trans_le (min_le_right _ _)).trans_le
      (add_le_add le_rfl (min_le_right biY dTY))
    obtain ⟨T, hsT, hT⟩ := exists_between (lt_min wIT wIU)
    have pqg : T < D.lifetime := hT.trans_le (min_le_left _ _)
    have tO : T - a ≤ dTY := by
      have hTa : T < a + dTY := hT.trans_le (min_le_right _ _)
      linarith only [hTa]
    have dEg (t : ℝ) (ht : t ∈ Ico (0 : ℝ) D.lifetime)
        (z : (F.slice (birth + t / ((F.parameters.h birth)⁻¹ ^ 2))).carrier)
        (hz : r⁻¹ ^ 2 ≤
          (F.connection (birth + t / ((F.parameters.h birth)⁻¹ ^ 2))).aF z) :
        ajR F (birth + t / ((F.parameters.h birth)⁻¹ ^ 2)) z
          F.parameters.epsilon C := by
      rw [← hconstant]
      exact ae8 _ (lB t ⟨ht.1, ht.2.trans_le D.cSU⟩).1
        (D.cylinder.afN (mem_image_of_mem _ ht)) z hz
    have haH : a ∈ Icc (0 : ℝ) H :=
      ⟨ha, hac.le.trans (D.cSU.trans hBH)⟩
    have hR' : R0 ≤ D.radius := by rwa [hDR]
    have h := bql F birth ahL i D.toaSi hR'
      (jh.trans (min_le_right _ _)) D.aKS cQ (r⁻¹ ^ 2) ap3
      dEg ab5 a T ha (has.trans hsT) pqg
      (pqg.le.trans (D.cSU.trans hBH)) tO hscalar aya
      _ (mem_image_of_mem _ haH)
      ((iJ x (Or.inr (mem_singleton x))).trans (min_le_right _ _))
    exact ((h.2 s ⟨has.le, hsT.le⟩ y).2).trans (le_max_right _ _)
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.lN
local instance : Fact (Module.finrank ℝ (Qb ℝ (Fin 3)) = 2 + 1) :=
  ⟨by simp⟩
theorem lRw (q : aZ)
    (p v w : EuclideanSpace ℝ (Fin 2)) :
    let c := chartAt (EuclideanSpace ℝ (Fin 2)) q
    inner ℝ
      (mfderiv (𝓡 2) (𝓡 3) (fun z : aZ => z.1) (c.symm p)
        (mfderiv (𝓡 2) (𝓡 2) c.symm p v))
      (mfderiv (𝓡 2) (𝓡 3) (fun z : aZ => z.1) (c.symm p)
        (mfderiv (𝓡 2) (𝓡 2) c.symm p w)) =
      16 / (‖p‖ ^ 2 + 4) ^ 2 * inner ℝ v w := by
  let c := chartAt (EuclideanSpace ℝ (Fin 2)) q
  let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ)
    2 (ne_zero_of_mem_unit_sphere (-q))).repr
  let L := (ℝ ∙ (-q : EuclideanSpace ℝ (Fin 3)))ᗮ.subtypeL.comp
    U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hp : p ∈ c.target := by rw [bVK]; trivial
  have hc : ContMDiffAt (𝓡 2) (𝓡 2) ∞ c.symm p :=
    (contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞) p hp).contMDiffAt
      (c.open_target.mem_nhds hp)
  have hinc : MDifferentiableAt (𝓡 2) (𝓡 3)
      (fun z : aZ => z.1) (c.symm p) :=
    (contMDiff_coe_sphere (m := ∞) (c.symm p)).mdifferentiableAt (by simp)
  have hd : DifferentiableAt ℝ (stereoInvFunAux (-q : EuclideanSpace ℝ (Fin 3)))
      (L p) :=
    (contDiff_stereoInvFunAux (m := ∞)).differentiable (by simp) (L p)
  have hfun : (fun p : EuclideanSpace ℝ (Fin 2) => (c.symm p).1) =
      stereoInvFunAux (-q : EuclideanSpace ℝ (Fin 3)) ∘ L := by
    funext p
    rfl
  have hmf := mfderiv_comp (I := 𝓡 2) (I' := 𝓡 2) (I'' := 𝓡 3)
    p hinc (hc.mdifferentiableAt (by simp))
  have hderiv : (mfderiv (𝓡 2) (𝓡 3) (fun z : aZ => z.1) (c.symm p)).comp
      (mfderiv (𝓡 2) (𝓡 2) c.symm p) =
        (fderiv ℝ (stereoInvFunAux (-q : EuclideanSpace ℝ (Fin 3))) (L p)).comp L := by
    rw [← hmf, mfderiv_eq_fderiv]
    change fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) => (c.symm p).1) p = _
    rw [hfun]
    exact (hd.hasFDerivAt.comp p L.hasFDerivAt).fderiv
  change inner ℝ
    (((mfderiv (𝓡 2) (𝓡 3) (fun z : aZ => z.1) (c.symm p)).comp
      (mfderiv (𝓡 2) (𝓡 2) c.symm p)) v)
    (((mfderiv (𝓡 2) (𝓡 3) (fun z : aZ => z.1) (c.symm p)).comp
      (mfderiv (𝓡 2) (𝓡 2) c.symm p)) w) = _
  rw [hderiv]
  have horth (a : EuclideanSpace ℝ (Fin 2)) :
      inner ℝ (-q : EuclideanSpace ℝ (Fin 3)) (L a) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (U.symm a).property
  have hnorm : ‖(-q : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (-q).property
  change inner ℝ (fderiv ℝ (stereoInvFunAux _) (L p) (L v))
    (fderiv ℝ (stereoInvFunAux _) (L p) (L w)) = _
  rw [g7G _ _ _ _ hnorm (horth p) (horth v) (horth w)]
  have hLp : ‖L p‖ = ‖p‖ := U.symm.norm_map p
  have w5L : inner ℝ (L v) (L w) = inner ℝ v w := U.symm.inner_map_map v w
  rw [hLp, w5L]
theorem gGt (u : ℝ) (q : aZ)
    (p : n6) :
    ab6 u (chartAt (Qb ℝ (Fin 2)) q) p =
      Matrix.diagonal ![32 * (1 - u) / (‖p.1‖ ^ 2 + 4) ^ 2,
        32 * (1 - u) / (‖p.1‖ ^ 2 + 4) ^ 2, 1] := by
  ext i j
  have hcoeff : ab6 u (chartAt (Qb ℝ (Fin 2)) q) p i j =
      2 * (1 - u) * (16 / (‖p.1‖ ^ 2 + 4) ^ 2 *
        inner ℝ (oK i).1 (oK j).1) +
        (oK i).2 * (oK j).2 :=
    congrArg (fun a : ℝ => 2 * (1 - u) * a +
      (oK i).2 * (oK j).2)
      (lRw q p.1 _ _)
  rw [hcoeff]
  fin_cases i <;> fin_cases j <;>
    simp [oK, Matrix.diagonal, EuclideanSpace.inner_single_left] <;>
    ring
theorem dUl (u : ℝ) (q : aZ)
    (p : n6) (a b : Fin 3) :
    ab6 u (chartAt (Qb ℝ (Fin 2)) q) p a b =
      (32 * (1 - u) / (‖p.1‖ ^ 2 + 4) ^ 2) *
        inner ℝ (oK a).1 (oK b).1 +
        (oK a).2 * (oK b).2 := by
  rw [gGt]
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.diagonal, oK, EuclideanSpace.inner_single_left]
theorem pyO {u : ℝ} (hu : u < 1) (q : aZ)
    (p : n6) :
    (ab6 u (chartAt (Qb ℝ (Fin 2)) q) p)⁻¹ =
      Matrix.diagonal ![(‖p.1‖ ^ 2 + 4) ^ 2 / (32 * (1 - u)),
        (‖p.1‖ ^ 2 + 4) ^ 2 / (32 * (1 - u)), 1] := by
  rw [gGt]
  apply Matrix.inv_eq_right_inv
  rw [Matrix.diagonal_mul_diagonal]
  have h : 1 - u ≠ 0 := by linarith
  have hd : ‖p.1‖ ^ 2 + 4 ≠ 0 := ne_of_gt (by positivity)
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal] <;> field_simp [h, hd]
theorem a22 (u : ℝ) (q : aZ) (a b : Fin 3) :
    Qn ℝ ∞ (fun p : n6 =>
      ab6 u (chartAt (Qb ℝ (Fin 2)) q) p a b) := by
  simp_rw [dUl]
  have hn : Qn ℝ ∞ (fun p : n6 => ‖p.1‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp contDiff_fst
  apply ContDiff.add _ contDiff_const
  apply ContDiff.mul _ contDiff_const
  exact contDiff_const.div ((hn.add contDiff_const).pow 2)
    (fun p => ne_of_gt (by positivity))
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.lN
theorem cuO {u : ℝ} (hu : u < 1)
    (q : aZ) (s : ℝ) {r : ℕ} (T : (Fin r → Fin 3) → ℝ) :
    akP u (chartAt (Qb ℝ (Fin 2)) q)
      (chartAt (Qb ℝ (Fin 2)) q q, s) T =
      ∑ a : Fin r → Fin 3,
        (∏ i, ![(2 * (1 - u))⁻¹, (2 * (1 - u))⁻¹, 1] (a i)) * (T a) ^ 2 := by
  classical
  unfold akP
  rw [jRf hu]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single a]
  · simp only [Matrix.diagonal_apply_eq]
    ring
  · intro b _ hba
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (Ne.symm hba)
    have hz : (∏ j : Fin r,
        Matrix.diagonal ![(2 * (1 - u))⁻¹, (2 * (1 - u))⁻¹, 1] (a j) (b j)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      exact Matrix.diagonal_apply_ne _ hi
    rw [hz]
    simp
  · simp
theorem eUs {u : ℝ} (hu : u < 1) (a : Fin 3) :
    0 < ![(2 * (1 - u))⁻¹, (2 * (1 - u))⁻¹, 1] a := by
  fin_cases a <;> norm_num <;> linarith
theorem cl6 {u : ℝ} (hu : u < 1)
    (q : aZ) (s : ℝ) {r : ℕ} (T : (Fin r → Fin 3) → ℝ) :
    0 ≤ akP u (chartAt (Qb ℝ (Fin 2)) q)
      (chartAt (Qb ℝ (Fin 2)) q q, s) T := by
  rw [cuO hu]
  exact Finset.sum_nonneg (fun a _ => mul_nonneg
    (Finset.prod_nonneg (fun i _ => (eUs hu (a i)).le))
    (sq_nonneg _))
theorem w52 {u : ℝ} (hu : u < 1)
    (q : aZ) (s : ℝ) {r : ℕ} (T : (Fin r → Fin 3) → ℝ)
    (a : Fin r → Fin 3) :
    (∏ i, ![(2 * (1 - u))⁻¹, (2 * (1 - u))⁻¹, 1] (a i)) * (T a) ^ 2 ≤
      akP u (chartAt (Qb ℝ (Fin 2)) q)
        (chartAt (Qb ℝ (Fin 2)) q q, s) T := by
  rw [cuO hu]
  exact Finset.single_le_sum (fun b _ => mul_nonneg
    (Finset.prod_nonneg (fun i _ => (eUs hu (b i)).le))
    (sq_nonneg _)) (Finset.mem_univ a)
theorem fWi {u : ℝ} (hu : u < 1)
    (B : abl) (z : e8) {k order : ℕ}
    (hk : k ≤ order) :
    let c := chartAt (EuclideanSpace ℝ (Fin 2)) z.1
    let p : n6 := (c z.1, z.2)
    akP u c p (abt u c B k p) ≤
      ah1 u B order z := by
  dsimp only [ah1]
  refine Finset.single_le_sum (f := fun j =>
    akP u (chartAt (EuclideanSpace ℝ (Fin 2)) z.1)
      (chartAt (EuclideanSpace ℝ (Fin 2)) z.1 z.1, z.2)
      (abt u (chartAt (EuclideanSpace ℝ (Fin 2)) z.1)
        B j (chartAt (EuclideanSpace ℝ (Fin 2)) z.1 z.1, z.2))) ?_ ?_
  · intro j _
    exact cl6 hu z.1 z.2 _
  · exact Finset.mem_range.mpr (by omega)
end PoincareMT.lN
namespace PoincareMT.acF
theorem lR3 {epsilon u : ℝ} {B : abl}
    (h : acF epsilon u B) (hu : u < 1)
    {z : e8} (hz : z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
    {k : ℕ} (hk : k ≤ ⌊epsilon⁻¹⌋₊) (a : Fin (2 + k) → Fin 3) :
    let c := chartAt (EuclideanSpace ℝ (Fin 2)) z.1
    let p : n6 := (c z.1, z.2)
    (∏ i, ![(2 * (1 - u))⁻¹, (2 * (1 - u))⁻¹, 1] (a i)) *
      (abt u c B k p a) ^ 2 < epsilon ^ 2 := by
  obtain ⟨bound, hbound, nQ⟩ := h.2
  exact (lN.w52 hu z.1 z.2 _ a).trans_lt
    ((lN.fWi hu B z hk).trans_lt
      ((nQ z hz).trans_lt hbound))
end PoincareMT.acF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 5
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.lN
open aF4
variable {E : Type*} [Qh E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem w8b {ι : Type*} {n : ℕ}
    {A : ι → E → E →L[ℝ] E →L[ℝ] ℝ} {p : ι → E}
    (hA : ∀ i, Qd ℝ ∞ (A i) (p i))
    (qO : akd n A p) {a : ℝ} (ha : 0 < a)
    (hell : ∀ i v, a * ‖v‖ ^ 2 ≤ A i (p i) v v) :
    akd n (fun i x => (A i x).inverse) p := by
  obtain ⟨C, hC⟩ := qO 0 (Nat.zero_le _)
  apply qO.pxz hA (kOM a C)
    (fun B hB => (bu6 ha hB.2).contDiffAt_map_inverse)
  intro i
  exact ⟨by simpa only [norm_iteratedFDeriv_zero] using hC i, hell i⟩
theorem lSC {ι : Type*} {n : ℕ}
    {A : ι → E → E →L[ℝ] E →L[ℝ] ℝ} {p : ι → E}
    (hA : ∀ i, Qd ℝ ∞ (A i) (p i))
    (qO : akd (n + 1) A p) {a : ℝ} (ha : 0 < a)
    (hell : ∀ i v, a * ‖v‖ ^ 2 ≤ A i (p i) v v) :
    akd n (fun i => abq.aaZ (A i)) p := by
  have hD : ∀ i, Qd ℝ ∞ (fderiv ℝ (A i)) (p i) :=
    fun i => (hA i).fderiv_right (by simp)
  have hK : ∀ i, Qd ℝ ∞
      (fun x => lSB (fderiv ℝ (A i) x)) (p i) :=
    fun i => lSB.contDiff.contDiffAt.comp (p i) (hD i)
  have hjK := qO.fderiv.clm hD lSB
  have hjI := w8b hA (qO.b4F (Nat.le_succ n)) ha hell
  have hI : ∀ i, Qd ℝ ∞ (fun x => (A i x).inverse) (p i) :=
    fun i => (bu6 ha (hell i)).contDiffAt_map_inverse.comp
      (p i) (hA i)
  exact hjI.bilinear hjK hI hK w79
omit [FiniteDimensional ℝ E] in
theorem w8c {ι : Type*} {r : ℕ}
    {f : ι → E → E} {A B : ι → E → E →L[ℝ] E →L[ℝ] E} {p : ι → E}
    (hf : ∀ i, Qd ℝ ∞ (f i) (p i))
    (hA : ∀ i, Qd ℝ ∞ (A i) (p i))
    (hB : ∀ i, Qd ℝ ∞ (B i) (f i (p i)))
    (hAj : akd r A p)
    (hBj : akd r B (fun i => f i (p i)))
    (hzero : ∃ C : ℝ, ∀ i, ‖f i (p i)‖ ≤ C)
    (fO : ∃ C : ℝ, ∀ i, ‖fderiv ℝ (f i) (p i)‖ ≤ C)
    (hEq : ∀ i, fderiv ℝ (fderiv ℝ (f i)) =ᶠ[𝓝 (p i)]
      (fun x => eop (A i x, (B i (f i x), fderiv ℝ (f i) x)))) :
    akd (r + 2) f p := by
  let D := fun i => fderiv ℝ (f i)
  have hD : ∀ i, Qd ℝ ∞ (D i) (p i) :=
    fun i => (hf i).fderiv_right (by simp)
  have hBc : ∀ i, Qd ℝ ∞ (fun x => B i (f i x)) (p i) :=
    fun i => (hB i).comp (p i) (hf i)
  let flipL := (ContinuousLinearMap.flipₗᵢ ℝ E E E).toLinearIsometry.toContinuousLinearMap
  have hDj : ∀ n ≤ r + 1, akd n D p := by
    intro n
    induction n with
    | zero =>
      intro _ m hm
      have : m = 0 := Nat.eq_zero_of_le_zero hm
      subst m
      simpa only [norm_iteratedFDeriv_zero] using fO
    | succ n ih =>
      intro hn
      have hi := ih (by omega)
      have hfj : akd n f p :=
        (akd.c71 hzero hi).b4F (Nat.le_succ n)
      have fE1 : akd n (fun i x => B i (f i x)) p :=
        hfj.comp (hBj.b4F (by omega)) hf hB
      have hpost := hi.clm hD (ContinuousLinearMap.compL ℝ E E E)
      have faT : ∀ i, Qd ℝ ∞
          (fun x => ContinuousLinearMap.compL ℝ E E E (D i x)) (p i) :=
        fun i => (ContinuousLinearMap.compL ℝ E E E).contDiff.contDiffAt.comp (p i) (hD i)
      have hleft := hpost.clm_comp (hAj.b4F (by omega)) faT hA
      have hpre := fE1.clm_comp hi hBc hD
      have dxf : ∀ i, Qd ℝ ∞ (fun x => (B i (f i x)).comp (D i x)) (p i) :=
        fun i => (hBc i).clm_comp (hD i)
      have aCw := hpre.clm dxf flipL
      have d38 : ∀ i, Qd ℝ ∞
          (fun x => flipL ((B i (f i x)).comp (D i x))) (p i) :=
        fun i => flipL.contDiff.contDiffAt.comp (p i) (dxf i)
      have cyK := aCw.clm_comp hi d38 hD
      have eoh : ∀ i, Qd ℝ ∞
          (fun x => (flipL ((B i (f i x)).comp (D i x))).comp (D i x)) (p i) :=
        fun i => (d38 i).clm_comp (hD i)
      have hright := cyK.clm eoh flipL
      have dNg : ∀ i, Qd ℝ ∞
          (fun x => (ContinuousLinearMap.compL ℝ E E E (D i x)).comp (A i x)) (p i) :=
        fun i => (faT i).clm_comp (hA i)
      have d39 : ∀ i, Qd ℝ ∞
          (fun x => flipL ((flipL ((B i (f i x)).comp (D i x))).comp (D i x))) (p i) :=
        fun i => flipL.contDiff.contDiffAt.comp (p i) (eoh i)
      apply akd.c71 fO
      apply (hleft.sub hright dNg d39).congr
      intro i
      filter_upwards [hEq i] with y hy
      ext u v
      exact congrArg (fun L : E →L[ℝ] E →L[ℝ] E => L u v) hy.symm
  exact akd.c71 hzero (hDj (r + 1) le_rfl)
theorem w8d {ι : Type*} {n : ℕ}
    {A B : ι → E → E →L[ℝ] E →L[ℝ] ℝ} {f : ι → E → E} {p : ι → E}
    (hA : ∀ i x, Qd ℝ ∞ (A i) x)
    (hB : ∀ i x, Qd ℝ ∞ (B i) x)
    (hAi : ∀ i x, (A i x).IsInvertible) (hBi : ∀ i x, (B i x).IsInvertible)
    (hBs : ∀ i x u v, B i x u v = B i x v u)
    (hf : ∀ i, ∀ᶠ x in 𝓝 (p i), Qd ℝ ∞ (f i) x)
    {a : ℝ} (ha : 0 < a)
    (bK8 : ∀ i v, a * ‖v‖ ^ 2 ≤ A i (p i) v v)
    (bp7 : ∀ i v, a * ‖v‖ ^ 2 ≤ B i (f i (p i)) v v)
    (hAj : akd (n + 1) A p)
    (hBj : akd (n + 1) B (fun i => f i (p i)))
    (hzero : ∃ C : ℝ, ∀ i, ‖f i (p i)‖ ≤ C)
    (d7 : ∀ i, ∀ᶠ x in 𝓝 (p i), ∀ u v,
      B i (f i x) (fderiv ℝ (f i) x u) (fderiv ℝ (f i) x v) = A i x u v) :
    akd (n + 2) f p := by
  let GA : ι → E → E →L[ℝ] E →L[ℝ] E :=
    fun i => abq.aaZ (A i)
  let GB : ι → E → E →L[ℝ] E →L[ℝ] E :=
    fun i => abq.aaZ (B i)
  obtain ⟨CA, hCA⟩ := hAj 0 (Nat.zero_le _)
  have fO : ∃ C : ℝ, ∀ i, ‖fderiv ℝ (f i) (p i)‖ ≤ C := by
    refine ⟨Real.sqrt (max CA 0 / a), fun i => ?_⟩
    apply gn5 (A i (p i)) (B i (f i (p i)))
      (fderiv ℝ (f i) (p i)) ha (le_max_right _ _) (fun v => ?_)
      (bp7 i) (d7 i).self_of_nhds
    have hnorm : ‖A i (p i)‖ ≤ max CA 0 :=
      (by simpa only [norm_iteratedFDeriv_zero] using hCA i : ‖A i (p i)‖ ≤ CA).trans
        (le_max_left _ _)
    calc
      A i (p i) v v ≤ ‖A i (p i) v v‖ := le_abs_self _
      _ ≤ ‖A i (p i)‖ * (‖v‖ * ‖v‖) := by
        simpa only [mul_assoc] using (A i (p i)).le_opNorm₂ v v
      _ ≤ max CA 0 * (‖v‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_right hnorm (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = max CA 0 * ‖v‖ ^ 2 := by rw [pow_two]
  have hGA : akd n GA p :=
    lSC (fun i => hA i (p i)) hAj ha bK8
  have hGB : akd n GB (fun i => f i (p i)) :=
    lSC (fun i => hB i (f i (p i))) hBj ha bp7
  have w8e : ∀ i, Qd ℝ ∞ (GA i) (p i) :=
    fun i => abq.aOg (hA i (p i)) (hAi i (p i))
  have w8f : ∀ i, Qd ℝ ∞ (GB i) (f i (p i)) :=
    fun i => abq.aOg
      (hB i (f i (p i))) (hBi i (f i (p i)))
  apply w8c (fun i => (hf i).self_of_nhds)
    w8e w8f hGA hGB hzero fO
  intro i
  filter_upwards [hf i, (d7 i).eventually_nhds] with x hfx pzI
  exact kOH
    ((hA i x).differentiableAt (by simp)) ((hB i (f i x)).differentiableAt (by simp))
    (hAi i x) (hBi i (f i x)) (hBs i (f i x)) hfx
    (faU (hAi i x)
      (fun u v => (pzI.self_of_nhds u v).symm))
    (pzI.mono (fun _ h u v => (h u v).symm))
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.bIN
variable {I : mO} {F : bY 3 cZ I.domain}
  {Q a : ℝ} {hQ : 0 < Q} (R : bIN F Q hQ a)
theorem lSd (s : ℝ) (x : cZ)
    (v : Qc (𝓡 3) x) :
    mvfderiv (𝓡 3) (R.flow.connection s).aF x v =
      mvfderiv (𝓡 3) (F.connection (am6 Q a s)).aF x v / Q := by
  have hf : (R.flow.connection s).aF = fun y =>
      Q⁻¹ * (F.connection (am6 Q a s)).aF y := by
    funext y
    have h := (R.ctA s).scalar_eq
      (F.connection (am6 Q a s)) (R.flow.connection s) y
    change (R.flow.connection s).aF y =
      (F.connection (am6 Q a s)).aF y / Q at h
    simpa only [div_eq_mul_inv, mul_comm] using h
  rw [hf, bsq]
  ring
theorem w64 (P : kD.{0})
    {T : ℝ} (hT : 0 < T)
    (hsub : Icc (0 : ℝ) T ⊆ (alD Q hQ a I).domain)
    (x : cZ) :
    (R.flow.connection T).laplacian (R.flow.connection T).aF x +
        2 * (R.flow.connection T).z6 x =
      ((F.connection (am6 Q a T)).laplacian
          (F.connection (am6 Q a T)).aF x +
        2 * (F.connection (am6 Q a T)).z6 x) / Q ^ 2 := by
  have hmem : T ∈ Icc (0 : ℝ) T := ⟨hT.le, le_rfl⟩
  have hmap : MapsTo (am6 Q a) (Icc (0 : ℝ) T) I.domain := by
    intro s hs
    exact (a4i Q hQ a I s).mp (hsub hs)
  have lB : Qp (am6 Q a) (1 / Q) (Icc (0 : ℝ) T) T :=
    (((hasDerivAt_id T).div_const Q).const_add a).hasDerivWithinAt
  have hold := P.ay4 3 cZ I.domain F
    (am6 Q a T) (hmap hmem) x
  have hcomp := (hold.comp T lB hmap).div_const Q
  have hf : (fun s => (F.connection (am6 Q a s)).aF x / Q) =
      fun s => (R.flow.connection s).aF x := by
    funext s
    exact ((R.ctA s).scalar_eq
      (F.connection (am6 Q a s)) (R.flow.connection s) x).symm
  change HasDerivWithinAt
    (fun s => (F.connection (am6 Q a s)).aF x / Q) _ _ _ at hcomp
  rw [hf] at hcomp
  have hnew := (P.ay4 3 cZ _ R.flow T (hsub hmem) x).mono hsub
  have hud := uniqueDiffOn_Icc hT T hmem
  have heq := (hnew.derivWithin hud).symm.trans (hcomp.derivWithin hud)
  exact heq.trans (by ring)
end PoincareMT.bIN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set TopologicalSpace
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
def lSj (J : Set ℝ) :
    (Σ t : ℝ, (slice J t).carrier) ≃ J × cZ where
  toFun p := (⟨p.1, p.2.property⟩, p.2.val)
  invFun p := ⟨p.1.val, ⟨p.2, p.1.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
@[instance_reducible]
def ebV (J : Set ℝ) : Qa (Σ t : ℝ, (slice J t).carrier) :=
  TopologicalSpace.induced (lSj J) inferInstance
def gGz (J : Set ℝ) :
    letI := ebV J
    (Σ t : ℝ, (slice J t).carrier) ≃ₜ J × cZ :=
  letI := ebV J
  (lSj J).toHomeomorphOfIsInducing ⟨rfl⟩
theorem cf8 (J : Set ℝ) :
    letI := ebV J
    Continuous (Sigma.fst : (Σ t : ℝ, (slice J t).carrier) → ℝ) := by
  let : TopologicalSpace (Σ t : ℝ, (slice J t).carrier) := ebV J
  exact continuous_subtype_val.comp (continuous_fst.comp (gGz J).continuous)
theorem dBs (J : Set ℝ) (t : ℝ) :
    letI := ebV J
    Topology.IsEmbedding
      (fun x : (slice J t).carrier => (⟨t, x⟩ : Σ s : ℝ, (slice J s).carrier)) := by
  let : TopologicalSpace (Σ t : ℝ, (slice J t).carrier) := ebV J
  by_cases ht : t ∈ J
  · apply (gGz J).isEmbedding.of_comp_iff.mp
    exact (isEmbedding_prodMkRight (⟨t, ht⟩ : J)).comp
      (ase ht).toHomeomorph.isEmbedding
  · have : IsEmpty (slice J t).carrier := ⟨fun x => ht x.property⟩
    exact Topology.IsEmbedding.of_subsingleton _
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Metric
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.lN
private theorem w8E {X : Type*} [MetricSpace X]
    [ProperSpace X] (x : X) (f : X → ℝ) (hf : Continuous f)
    (aAt : ∀ (R r e : ℝ), 0 ≤ r → r ≤ R → 0 < e →
      closedBall x R ⊆ thickening (R - r + e) (closedBall x r)) :
    Qi (fun r => sSup (f '' closedBall x r)) (Ici 0) := by
  have hbounded (r : ℝ) : BddAbove (f '' closedBall x r) :=
    (isCompact_closedBall x r).bddAbove_image hf.continuousOn
  have hnonempty (r : ℝ) (hr : 0 ≤ r) : (f '' closedBall x r).Nonempty :=
    (nonempty_closedBall.mpr hr).image f
  intro r hr
  apply Metric.continuousWithinAt_iff.mpr
  intro e he
  obtain ⟨d, hd, lZ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall x (r + 1)).uniformContinuousOn_of_continuous hf.continuousOn)
    (e / 2) (half_pos he)
  let a := min 1 (d / 4)
  have ha : 0 < a := lt_min (by norm_num) (by positivity)
  have ha1 : a ≤ 1 := min_le_left _ _
  have had : a ≤ d / 4 := min_le_right _ _
  refine ⟨a, ha, ?_⟩
  intro s hs hsr
  have hsr' : |s - r| < a := by simpa only [Real.dist_eq] using hsr
  have hsR : s ≤ r + 1 := by linarith [(abs_lt.mp hsr').2]
  have acM (R q : ℝ) (hq : 0 ≤ q) (hqR : q ≤ R)
      (hR : R ≤ r + 1) (o8 : R - q < a) :
      sSup (f '' closedBall x R) ≤ sSup (f '' closedBall x q) + e / 2 := by
    apply csSup_le (hnonempty R (hq.trans hqR))
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hyz⟩ := Metric.mem_thickening_iff.mp
      (aAt R q a hq hqR ha hy)
    have hyK : y ∈ closedBall x (r + 1) := closedBall_subset_closedBall hR hy
    have hzK : z ∈ closedBall x (r + 1) :=
      closedBall_subset_closedBall (hqR.trans hR) hz
    have w8F : dist y z < d := by linarith
    have hfv := lZ y hyK z hzK w8F
    have hvalue : f z ≤ sSup (f '' closedBall x q) :=
      le_csSup (hbounded q) (mem_image_of_mem f hz)
    rw [Real.dist_eq] at hfv
    linarith [(abs_lt.mp hfv).2]
  have hmono (R q : ℝ) (hq : 0 ≤ q) (hqR : q ≤ R) :
      sSup (f '' closedBall x q) ≤ sSup (f '' closedBall x R) :=
    csSup_le_csSup (hbounded R) (hnonempty q hq)
      (image_mono (closedBall_subset_closedBall hqR))
  rw [Real.dist_eq]
  apply abs_lt.mpr
  rcases le_total s r with h | h
  · have hc := acM r s hs h (by linarith) (by linarith [(abs_lt.mp hsr').1])
    have hm := hmono r s hs h
    constructor <;> linarith
  · have hc := acM s r hr h hsR (by linarith [(abs_lt.mp hsr').2])
    have hm := hmono s r hr h
    constructor <;> linarith
private theorem w8G {X : Type*} [MetricSpace X]
    (x : X) {r : ℝ} (hr : 0 < r)
    (aAt : ∀ (R q e : ℝ), 0 ≤ q → q ≤ R → 0 < e →
      closedBall x R ⊆ thickening (R - q + e) (closedBall x q)) :
    closure (ball x r) = closedBall x r := by
  apply Subset.antisymm closure_ball_subset_closedBall
  intro y hy
  apply Metric.mem_closure_iff.mpr
  intro e he
  let a := min (r / 2) (e / 4)
  have ha : 0 < a := lt_min (half_pos hr) (by positivity)
  have har : a ≤ r / 2 := min_le_left _ _
  have hae : a ≤ e / 4 := min_le_right _ _
  obtain ⟨z, hz, hyz⟩ := Metric.mem_thickening_iff.mp
    (aAt r (r - a) a (by linarith) (by linarith) ha hy)
  refine ⟨z, ?_, ?_⟩
  · exact lt_of_le_of_lt (mem_closedBall.mp hz) (by linarith)
  · simpa only [dist_comm] using (show dist y z < e by linarith)
variable {M : Type u} [Qa M]
  [Qe (Qb ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  [T3Space M] [Qk M]
theorem gGH (g : RiemannianMetric 3 M) (x : M)
    {r : ℝ} (hr : 0 < r) :
    letI : MetricSpace M := Proofs.M09.btR g
    closure (g.ball x r) = Metric.closedBall x r := by
  let : MetricSpace M := Proofs.M09.btR g
  have hball : g.ball x r = Metric.ball x r := by
    ext y
    change g.edist x y < ENNReal.ofReal r ↔ dist y x < r
    rw [← Proofs.M09.ebu g, edist_dist, dist_comm]
    exact ENNReal.ofReal_lt_ofReal_iff hr
  rw [hball]
  exact w8G x hr
    (Proofs.M09.gFw g x)
theorem w8H (g : RiemannianMetric 3 M)
    (D : aO g) (hcomplete : mC g)
    (hR : Continuous D.aF) (x : M) :
    letI : MetricSpace M := Proofs.M09.btR g
    ContinuousOn (fun r => sSup (D.aF '' Metric.closedBall x r)) (Ici 0) := by
  let : MetricSpace M := Proofs.M09.btR g
  have : ProperSpace M := Proofs.M09.fVd g hcomplete
  exact w8E x D.aF hR
    (Proofs.M09.gFw g x)
theorem pzS (g : RiemannianMetric 3 M)
    (D : aO g) (hcomplete : mC g)
    (hR : Continuous D.aF) (x : M) {r : ℝ} (hr : 0 < r) :
    letI : MetricSpace M := Proofs.M09.btR g
    aem g D (g.ball x r) =
      sSup (D.aF '' Metric.closedBall x r) := by
  let : MetricSpace M := Proofs.M09.btR g
  have : ProperSpace M := Proofs.M09.fVd g hcomplete
  have hclosure := gGH g x hr
  have hsub : g.ball x r ⊆ Metric.closedBall x r := by
    rw [← hclosure]
    exact subset_closure
  have hclosed : BddAbove (D.aF '' Metric.closedBall x r) :=
    (isCompact_closedBall x r).bddAbove_image hR.continuousOn
  have hbounded : BddAbove (D.aF '' g.ball x r) :=
    hclosed.mono (image_mono hsub)
  have hx : x ∈ g.ball x r := by
    change g.edist x x < ENNReal.ofReal r
    rw [← Proofs.M09.ebu g, edist_self]
    exact ENNReal.ofReal_pos.mpr hr
  have hnonempty : (D.aF '' g.ball x r).Nonempty :=
    (show (g.ball x r).Nonempty from ⟨x, hx⟩).image _
  have hbound : ∀ y ∈ g.ball x r,
      D.aF y ≤ sSup (D.aF '' g.ball x r) :=
    fun y hy => le_csSup hbounded (mem_image_of_mem _ hy)
  have w8I : ∀ y ∈ closure (g.ball x r),
      D.aF y ≤ sSup (D.aF '' g.ball x r) :=
    closure_minimal hbound (isClosed_le hR continuous_const)
  change sSup (range fun z : g.ball x r => D.aF z.1) = _
  rw [← image_eq_range]
  apply le_antisymm (csSup_le_csSup hclosed hnonempty (image_mono hsub))
  apply csSup_le ((nonempty_closedBall.mpr hr.le).image _)
  rintro _ ⟨y, hy, rfl⟩
  exact w8I y (hclosure.symm ▸ hy)
theorem lSI (g : RiemannianMetric 3 M)
    (D : aO g) (hcomplete : mC g)
    (hR : Continuous D.aF) (x : M) {b : ℝ} (hb : 0 < b)
    (mD : 1 ≤ b ^ 2 * aem g D (g.ball x b)) :
    ∃ r : ℝ, 0 < r ∧ r ≤ b ∧
      aem g D (g.ball x r) = r⁻¹ ^ 2 ∧
        Qj (closure (g.ball x r)) := by
  let : MetricSpace M := Proofs.M09.btR g
  let S (r : ℝ) := sSup (D.aF '' Metric.closedBall x r)
  have hS : Qi S (Ici 0) :=
    w8H g D hcomplete hR x
  have hF : Qi (fun r => r ^ 2 * S r) (Icc 0 b) :=
    (continuousOn_id.pow 2).mul (hS.mono Icc_subset_Ici_self)
  have htarget : (1 : ℝ) ∈ Icc ((0 : ℝ) ^ 2 * S 0) (b ^ 2 * S b) := by
    constructor
    · norm_num
    · simpa only [S, ← pzS g D hcomplete hR x hb] using mD
  obtain ⟨r, hr, heq⟩ := intermediate_value_Icc hb.le hF htarget
  have hrpos : 0 < r := by
    apply lt_of_le_of_ne hr.1
    intro h
    simp only [← h, zero_pow (by omega : (2 : ℕ) ≠ 0), zero_mul] at heq
    norm_num at heq
  refine ⟨r, hrpos, hr.2, ?_, Proofs.M09.bri g hcomplete x r⟩
  rw [pzS g D hcomplete hR x hrpos]
  change S r = r⁻¹ ^ 2
  have hmul : r ^ 2 * S r = 1 := heq
  apply (mul_left_cancel₀ (pow_ne_zero 2 hrpos.ne'))
  rw [hmul, ← mul_pow, mul_inv_cancel₀ hrpos.ne', one_pow]
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN
private theorem xac (q₀ q : aZ) {r : ℝ} (hr : 0 < r) :
    aOF q₀ (r • q.val) = (q, r - 1) := by
  have hnorm : ‖r • q.val‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_eq_of_mem_sphere, mul_one]
  have hne : r • q.val ≠ 0 := norm_ne_zero_iff.mp (hnorm.trans_ne hr.ne')
  apply Prod.ext
  · apply Subtype.ext
    simp only [aOF, dif_neg hne, hnorm, smul_smul,
      inv_mul_cancel₀ hr.ne', one_smul]
  · simp only [aOF, dif_neg hne, hnorm]
noncomputable def jRv (q₀ : aZ) (a b length : ℝ)
    (hb : 0 < b) (hl : 0 < length) (hinner : 0 < a - b * length) :
    ah5 length (a • q₀.val) := by
  let : Fact (Module.finrank ℝ cZ = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let f : amy → cZ := fun z => (a + b * z.2) • z.1.val
  let inv : cZ → amy := fun x =>
    ((aOF q₀ x).1, (‖x‖ - a) / b)
  let U : Set cZ := {x | a - b * length < ‖x‖ ∧ ‖x‖ < a + b * length}
  have hpos (z : amy) (hz : z.2 ∈ Ioo (-length) length) :
      0 < a + b * z.2 := by
    have h := mul_lt_mul_of_pos_left hz.1 hb
    linarith
  have hnorm (z : amy) (hz : z.2 ∈ Ioo (-length) length) :
      ‖f z‖ = a + b * z.2 := by
    change ‖(a + b * z.2) • z.1.val‖ = a + b * z.2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hpos z hz),
      norm_eq_of_mem_sphere, mul_one]
  have hinv (x : cZ) (hx : x ∈ U) :
      (inv x).2 ∈ Ioo (-length) length := by
    change -length < (‖x‖ - a) / b ∧ (‖x‖ - a) / b < length
    exact ⟨(lt_div_iff₀ hb).mpr (by linarith [hx.1]),
      (div_lt_iff₀ hb).mpr (by linarith [hx.2])⟩
  have hright (x : cZ) (hx : x ∈ U) : f (inv x) = x := by
    have hn : 0 < ‖x‖ := hinner.trans hx.1
    have hne : x ≠ 0 := norm_pos_iff.mp hn
    have hc : a + b * ((‖x‖ - a) / b) = ‖x‖ := by field_simp [hb.ne']; ring
    simp only [f, inv, aOF, dif_neg hne, hc, smul_smul,
      mul_inv_cancel₀ hn.ne', one_smul]
  refine {
    length_pos := hl
    carrier := U
    rO := (isOpen_Ioo.preimage continuous_norm)
    coordinate := f
    inverse := inv
    baW := ?_
    aZ1 := ?_
    aZ2 := hright
    inverse_domain := hinv
    av5 := ?_
    yF := ?_
    brd := ⟨q₀, by simp [f]⟩
  }
  · apply Subset.antisymm
    · rintro x ⟨z, hz, rfl⟩
      change a - b * length < ‖f z‖ ∧ ‖f z‖ < a + b * length
      rw [hnorm z hz.2]
      constructor
      · have h := mul_lt_mul_of_pos_left hz.2.1 hb
        linarith
      · have h := mul_lt_mul_of_pos_left hz.2.2 hb
        linarith
    · intro x hx
      exact ⟨inv x, ⟨mem_univ _, hinv x hx⟩, hright x hx⟩
  · intro z hz
    apply Prod.ext
    · change (aOF q₀ ((a + b * z.2) • z.1.val)).1 = z.1
      rw [xac q₀ z.1 (hpos z hz.2)]
    · change (‖f z‖ - a) / b = z.2
      rw [hnorm z hz.2]
      field_simp [hb.ne']
      ring
  · have hs : Qo ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun z : amy => a + b * z.2) :=
      ((contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff).comp contMDiff_snd
    exact (hs.smul ((contMDiff_coe_sphere (n := 2) (E := cZ)).comp
      contMDiff_fst)).contMDiffOn
  · intro x hx
    have hn : 0 < ‖x‖ := hinner.trans hx.1
    have hne : x ≠ 0 := norm_pos_iff.mp hn
    have hdir := (itR q₀ hne).fst
    have mJ : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞
        (fun y : cZ => (‖y‖ - a) / b) x :=
      (((contDiffAt_norm ℝ hne).sub contDiffAt_const).div_const b).contMDiffAt
    exact (hdir.prodMk mJ).contMDiffWithinAt
theorem w8y (q₀ : aZ) (a b length : ℝ)
    (hb : 0 < b) (hl : 0 < length) (hinner : 0 < a - b * length) :
    (jRv q₀ a b length hb hl hinner).fUu = Metric.sphere 0 a := by
  have ha : 0 < a := by nlinarith [mul_pos hb hl]
  ext x
  change (∃ z : amy, z ∈ univ ×ˢ ({0} : Set ℝ) ∧
      (a + b * z.2) • z.1.val = x) ↔ x ∈ Metric.sphere 0 a
  simp only [Prod.exists, mem_prod, mem_univ, mem_singleton_iff, true_and,
    exists_eq_left, mul_zero, add_zero, Metric.mem_sphere, dist_zero_right]
  constructor
  · rintro ⟨q, rfl⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, norm_eq_of_mem_sphere, mul_one]
  · intro hx
    let q : aZ := ⟨a⁻¹ • x, by
      simp only [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_pos ha, hx, inv_mul_cancel₀ ha.ne']⟩
    exact ⟨q, by simp only [q, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]⟩
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.lN
local notation "E2" => EuclideanSpace ℝ (Fin 2)
theorem xbi
    {M : Type*} [Qa M] [Qe E2 M]
    [Qg (𝓡 2) ∞ M] {g : RiemannianMetric 2 M}
    (D : aO g) (x : M) (z : Qc (𝓡 2) x)
    (hpos : ∀ u v : Qc (𝓡 2) x,
      g.inner x u u = 1 → g.inner x v v = 1 → g.inner x u v = 0 →
        0 < D.oH x u v)
    (aag : ∀ u v w : Qc (𝓡 2) x, D.jW x u v w z = 0) :
    z = 0 := by
  let : Bundle.RiemannianBundle (Qc (𝓡 2) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hdim : Module.finrank ℝ (Qc (𝓡 2) x) = 2 := finrank_euclideanSpace_fin
  let b := (g.orthonormalBasis x).reindex (finCongr hdim)
  have hinner (i j : Fin 2) : g.inner x (b i) (b j) = if i = j then 1 else 0 :=
    b.inner_eq_ite i j
  have h00 : g.inner x (b 0) (b 0) = 1 := by simp only [hinner, ite_true]
  have h11 : g.inner x (b 1) (b 1) = 1 := by simp only [hinner, ite_true]
  have h01 : g.inner x (b 0) (b 1) = 0 := by simp only [hinner, Fin.zero_ne_one, ite_false]
  have hK : 0 < D.jW x (b 0) (b 1) (b 0) (b 1) := by
    have hp := hpos (b 0) (b 1) h00 h11 h01
    simpa only [aO.oH, h00, h11, h01,
      mul_one, zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero, div_one] using hp
  have azW : (b.repr z) 0 • b 0 + (b.repr z) 1 • b 1 = z := by
    simpa only [Fin.sum_univ_two] using b.sum_repr z
  have hz0 := aag (b 0) (b 1) (b 0)
  have hz1 := aag (b 0) (b 1) (b 1)
  rw [← azW, D.b8Z, D.bst,
    D.bst, D.cGe, mul_zero, zero_add] at hz0
  rw [← azW, D.b8Z, D.bst,
    D.bst, D.cGe, mul_zero, add_zero] at hz1
  have hswap := D.ayW x (b 0) (b 1) (b 1) (b 0)
  have ha : (b.repr z) 0 = 0 := by
    rw [hswap] at hz1
    exact (mul_eq_zero.mp hz1).resolve_right (neg_ne_zero.mpr hK.ne')
  have hb : (b.repr z) 1 = 0 := (mul_eq_zero.mp hz0).resolve_right hK.ne'
  rw [ha, hb, zero_smul, zero_smul, zero_add] at azW
  exact azW.symm
theorem xbj
    {g : RiemannianMetric 2 E2} (D : aO g)
    {Z : E2 → E2} {x : E2} (hZ : Qd ℝ ∞ Z x)
    (aum : ∀ᶠ y in 𝓝 x, ∀ v : E2, D.connection Z y v = 0)
    (hpos : ∀ u v : E2,
      g.inner x u u = 1 → g.inner x v v = 1 → g.inner x u v = 0 →
        0 < D.oH x u v) : Z x = 0 :=
  xbi D x (Z x) hpos
    (xav D hZ aum)
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.lN
variable {E F G H : Type*}
  [Qh E] [Qm ℝ E]
  [Qh F] [Qm ℝ F]
  [Qh G] [Qm ℝ G]
  [Qh H] [Qm ℝ H]
theorem lSO
    {r : ℕ} {f : ℕ → E → F} {g : ℕ → F → G} {p : ℕ → E}
    (hf : akd r f p)
    (hcf : ∀ᶠ k in atTop, Qd ℝ ∞ (f k) (p k))
    (hcg : ∀ᶠ k in atTop, Qd ℝ ∞ (g k) (f k (p k)))
    (hg : ∀ m ≤ r, Tendsto (fun k => iteratedFDeriv ℝ m (g k) (f k (p k)))
      atTop (𝓝 0)) :
    Tendsto (fun k => iteratedFDeriv ℝ r (g k ∘ f k) (p k)) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := hf.bp8
  let B (k : ℕ) := ∑ m ∈ Finset.range (r + 1),
    ‖iteratedFDeriv ℝ m (g k) (f k (p k))‖
  have hB : Tendsto B atTop (𝓝 0) := by
    have hh := tendsto_finsetSum (Finset.range (r + 1)) (fun m hm =>
      (hg m (Nat.le_of_lt_succ (Finset.mem_range.mp hm))).norm)
    simpa only [norm_zero, Finset.sum_const_zero, B] using hh
  have hbound : ∀ᶠ k in atTop,
      ‖iteratedFDeriv ℝ r (g k ∘ f k) (p k)‖ ≤ r.factorial * B k * (max C 1) ^ r := by
    filter_upwards [hcf, hcg] with k hfk hgk
    have hr : (r : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top (a := (r : ℕ∞))
    apply aF4.cyN
      (hgk.of_le hr) (hfk.of_le hr)
    · intro m hm
      exact Finset.single_le_sum
        (f := fun j => ‖iteratedFDeriv ℝ j (g k) (f k (p k))‖)
        (fun _ _ => norm_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
    · intro m hm hmr
      exact (hC m hmr k).trans ((le_max_left _ _).trans
        (le_self_pow₀ (le_max_right _ _) (Nat.ne_of_gt hm)))
  apply squeeze_zero_norm' hbound
  simpa only [mul_zero, zero_mul] using (tendsto_const_nhds.mul hB).mul
    (tendsto_const_nhds (x := (max C 1) ^ r))
private theorem xdD (B : F →L[ℝ] G →L[ℝ] H)
    {f : E → F} {g : E → G} {p : E} (r : ℕ)
    (hf : Qd ℝ ∞ f p) (hg : Qd ℝ ∞ g p) :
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
theorem it7
    {r : ℕ} {f : ℕ → E → F} {g : ℕ → E → G} {p : ℕ → E}
    (B : F →L[ℝ] G →L[ℝ] H)
    (hf : ∀ m ≤ r, Tendsto (fun k => iteratedFDeriv ℝ m (f k) (p k)) atTop (𝓝 0))
    (hg : akd r g p)
    (hcf : ∀ᶠ k in atTop, Qd ℝ ∞ (f k) (p k))
    (hcg : ∀ᶠ k in atTop, Qd ℝ ∞ (g k) (p k)) :
    Tendsto (fun k => iteratedFDeriv ℝ r (fun y => B (f k y) (g k y)) (p k))
      atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := hg.bp8
  let A (k : ℕ) := ‖B‖ * ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) *
    ‖iteratedFDeriv ℝ j (f k) (p k)‖ * C
  have hA : Tendsto A atTop (𝓝 0) := by
    have hh := tendsto_finsetSum (Finset.range (r + 1)) (fun j hj =>
      ((tendsto_const_nhds (x := (r.choose j : ℝ))).mul
        (hf j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).norm).mul
          (tendsto_const_nhds (x := C)))
    simpa only [norm_zero, mul_zero, zero_mul, Finset.sum_const_zero, A] using
      (tendsto_const_nhds (x := ‖B‖)).mul hh
  apply squeeze_zero_norm' _ hA
  filter_upwards [hcf, hcg] with k hfk hgk
  apply (xdD B r hfk hgk).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg B)
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (hC (r - j) (Nat.sub_le _ _) k)
    (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Filter
open scoped ContDiff Topology
namespace PoincareMT.lN
variable {E F G : Type*} [Qh E] [Qm ℝ E]
  [Qh F] [Qm ℝ F]
  [Qh G] [Qm ℝ G]
theorem jQQ
    {fseq : ℕ → E → F} {f : E → F} {phi : F → G}
    {adQ : ℕ → E} {p : E} (r : ℕ)
    (hf : Qd ℝ ∞ f p) (hs : ∀ k, Qd ℝ ∞ (fseq k) (adQ k))
    (jw : Qd ℝ ∞ phi (f p))
    (bK0 : ∀ k, Qd ℝ ∞ phi (fseq k (adQ k)))
    (nQ : ∀ m ≤ r, Tendsto (fun k => iteratedFDeriv ℝ m (fseq k) (adQ k)) atTop
      (𝓝 (iteratedFDeriv ℝ m f p))) :
    Tendsto (fun k => iteratedFDeriv ℝ r (phi ∘ fseq k) (adQ k)) atTop
      (𝓝 (iteratedFDeriv ℝ r (phi ∘ f) p)) := by
  have hval : Tendsto (fun k => fseq k (adQ k)) atTop (𝓝 (f p)) := by
    have h := ((continuousMultilinearCurryFin0 ℝ E F).continuous.tendsto _).comp
      (nQ 0 (Nat.zero_le _))
    simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def,
      LinearIsometryEquiv.apply_symm_apply] using h
  apply itu r hf jw
    (Eventually.of_forall hs) (Eventually.of_forall bK0) nQ
  intro m _
  exact (jw.continuousAt_iteratedFDeriv (by
    exact_mod_cast le_top (a := (m : ℕ∞)))).tendsto.comp hval
theorem pxA
    {f : ℕ → E → F} {f₀ : E → F} {p : ℕ → E} {p₀ : E} (r : ℕ) (L : F →L[ℝ] G)
    (hf₀ : Qd ℝ ∞ f₀ p₀)
    (hf : ∀ᶠ k in atTop, Qd ℝ ∞ (f k) (p k))
    (nQ : Tendsto (fun k => iteratedFDeriv ℝ r (f k) (p k)) atTop
      (𝓝 (iteratedFDeriv ℝ r f₀ p₀))) :
    Tendsto (fun k => iteratedFDeriv ℝ r (L ∘ f k) (p k)) atTop
      (𝓝 (iteratedFDeriv ℝ r (L ∘ f₀) p₀)) := by
  have hr : (r : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top (a := (r : ℕ∞))
  rw [L.iteratedFDeriv_comp_left hf₀ hr]
  have h := ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ
    (fun _ : Fin r => E) F G L).continuous.tendsto _).comp nQ
  exact h.congr' (hf.mono fun k hk => (L.iteratedFDeriv_comp_left hk hr).symm)
theorem itv
    {f : ℕ → E → F} {g : ℕ → E → G} {f₀ : E → F} {g₀ : E → G}
    {p : ℕ → E} {p₀ : E} (r : ℕ)
    (hf₀ : Qd ℝ ∞ f₀ p₀) (hg₀ : Qd ℝ ∞ g₀ p₀)
    (hf : ∀ᶠ k in atTop, Qd ℝ ∞ (f k) (p k))
    (hg : ∀ᶠ k in atTop, Qd ℝ ∞ (g k) (p k))
    (aO6 : Tendsto (fun k => iteratedFDeriv ℝ r (f k) (p k)) atTop
      (𝓝 (iteratedFDeriv ℝ r f₀ p₀)))
    (bq4 : Tendsto (fun k => iteratedFDeriv ℝ r (g k) (p k)) atTop
      (𝓝 (iteratedFDeriv ℝ r g₀ p₀))) :
    Tendsto (fun k => iteratedFDeriv ℝ r (fun x => (f k x, g k x)) (p k)) atTop
      (𝓝 (iteratedFDeriv ℝ r (fun x => (f₀ x, g₀ x)) p₀)) := by
  have hr : (r : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top (a := (r : ℕ∞))
  rw [iteratedFDeriv_prodMk hf₀ hg₀ hr]
  have h := ((ContinuousMultilinearMap.prodL ℝ (fun _ : Fin r => E) F G).continuous.tendsto
    (iteratedFDeriv ℝ r f₀ p₀, iteratedFDeriv ℝ r g₀ p₀)).comp
      (aO6.prodMk_nhds bq4)
  apply h.congr'
  filter_upwards [hf, hg] with k hfk hgk
  exact (iteratedFDeriv_prodMk hfk hgk hr).symm
theorem fmc
    {f g : ℕ → E → ℝ} {f₀ g₀ : E → ℝ} {p : ℕ → E} {p₀ : E} (r : ℕ)
    (hf₀ : Qd ℝ ∞ f₀ p₀) (hg₀ : Qd ℝ ∞ g₀ p₀)
    (hf : ∀ᶠ k in atTop, Qd ℝ ∞ (f k) (p k))
    (hg : ∀ᶠ k in atTop, Qd ℝ ∞ (g k) (p k))
    (aO6 : ∀ m ≤ r, Tendsto (fun k => iteratedFDeriv ℝ m (f k) (p k)) atTop
      (𝓝 (iteratedFDeriv ℝ m f₀ p₀)))
    (bq4 : ∀ m ≤ r, Tendsto (fun k => iteratedFDeriv ℝ m (g k) (p k)) atTop
      (𝓝 (iteratedFDeriv ℝ m g₀ p₀))) :
    Tendsto (fun k => iteratedFDeriv ℝ r (fun x => f k x * g k x) (p k)) atTop
      (𝓝 (iteratedFDeriv ℝ r (fun x => f₀ x * g₀ x) p₀)) := by
  let mul : ℝ × ℝ → ℝ := fun z => z.1 * z.2
  have hmul : Qn ℝ ∞ mul := contDiff_fst.mul contDiff_snd
  have hpair (m : ℕ) (hm : m ≤ r) := itv
    m hf₀ hg₀ hf hg (aO6 m hm) (bq4 m hm)
  have hval : Tendsto (fun k => (f k (p k), g k (p k))) atTop (𝓝 (f₀ p₀, g₀ p₀)) := by
    have h := ((continuousMultilinearCurryFin0 ℝ E (ℝ × ℝ)).continuous.tendsto _).comp
      (hpair 0 (Nat.zero_le _))
    simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def,
      LinearIsometryEquiv.apply_symm_apply] using h
  apply itu r (hf₀.prodMk hg₀) hmul.contDiffAt
    (hf.and hg |>.mono fun _ h => h.1.prodMk h.2) (Eventually.of_forall fun _ => hmul.contDiffAt)
    hpair
  intro m _
  exact (hmul.contDiffAt.continuousAt_iteratedFDeriv (by
    exact_mod_cast le_top (a := (m : ℕ∞)))).tendsto.comp hval
theorem lQ8
    {f : ℕ → E → F} {f₀ : E → F} {p : ℕ → E} {p₀ : E} (r : ℕ) (v : E)
    (hf₀ : Qd ℝ ∞ f₀ p₀)
    (hf : ∀ᶠ k in atTop, Qd ℝ ∞ (f k) (p k))
    (nQ : Tendsto (fun k => iteratedFDeriv ℝ (r + 1) (f k) (p k)) atTop
      (𝓝 (iteratedFDeriv ℝ (r + 1) f₀ p₀))) :
    Tendsto (fun k => iteratedFDeriv ℝ r (fun x => fderiv ℝ (f k) x v) (p k)) atTop
      (𝓝 (iteratedFDeriv ℝ r (fun x => fderiv ℝ f₀ x v) p₀)) := by
  let C := continuousMultilinearCurryRightEquiv' ℝ r E F
  have hc (f : E → F) (x : E) :
      iteratedFDeriv ℝ r (fderiv ℝ f) x = C (iteratedFDeriv ℝ (r + 1) f x) := by
    rw [iteratedFDeriv_succ_eq_comp_right]
    exact (C.apply_symm_apply _).symm
  have hderiv : Tendsto (fun k => iteratedFDeriv ℝ r (fderiv ℝ (f k)) (p k)) atTop
      (𝓝 (iteratedFDeriv ℝ r (fderiv ℝ f₀) p₀)) := by
    simp_rw [hc]
    exact (C.continuous.tendsto _).comp nQ
  let ev := ContinuousLinearMap.apply ℝ F v
  have hr : (r : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top (a := (r : ℕ∞))
  have hs (f : E → F) (x : E) (hf : Qd ℝ ∞ f x) :
      iteratedFDeriv ℝ r (fun y => fderiv ℝ f y v) x =
        ev.compContinuousMultilinearMap (iteratedFDeriv ℝ r (fderiv ℝ f) x) :=
    ev.iteratedFDeriv_comp_left (hf.fderiv_right (by simp)) hr
  rw [hs f₀ p₀ hf₀]
  have h := ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ
    (fun _ : Fin r => E) (E →L[ℝ] F) F ev).continuous.tendsto _).comp hderiv
  exact h.congr' (hf.mono fun k hk => (hs (f k) (p k) hk).symm)
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Filter Set
open scoped Topology
theorem w2N
    {f : ℝ → ℝ} {a b H s : ℝ} (hcont : Qi f (Ico a b))
    (aBT : Tendsto f (𝓝[<] b) atTop) (hs : s ∈ Ico a b) (hfs : f s ≤ H) :
    ∃ c ∈ Ico s b, f c = H ∧ ∀ u ∈ Ioo c b, H < f u := by
  obtain ⟨r₀, hr₀, htail⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (aBT.eventually_gt_atTop H)
  obtain ⟨r, hr, hrb⟩ := exists_between (max_lt hs.2 hr₀)
  have hsr : s ≤ r := (lt_of_le_of_lt (le_max_left s r₀) hr).le
  have hr₀r : r₀ < r := lt_of_le_of_lt (le_max_right s r₀) hr
  have hfr : H < f r := htail ⟨hr₀r, hrb⟩
  have hsub : Icc s r ⊆ Ico a b := fun u hu =>
    ⟨hs.1.trans hu.1, hu.2.trans_lt hrb⟩
  have hclosed : IsClosed (Icc s r ∩ f ⁻¹' Iic H) :=
    (hcont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  obtain ⟨c, hc, hlast⟩ :=
    (isCompact_Icc.of_isClosed_subset hclosed inter_subset_left).exists_isGreatest
      ⟨s, ⟨⟨le_rfl, hsr⟩, hfs⟩⟩
  have d8O : c ∈ Ico s b := ⟨hc.1.1, hc.1.2.trans_lt hrb⟩
  have hfc : f c = H := by
    obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc hc.1.2
      (hcont.mono (fun u hu => hsub ⟨hc.1.1.trans hu.1, hu.2⟩)) ⟨hc.2, hfr.le⟩
    have hzc : z ≤ c := hlast ⟨⟨hc.1.1.trans hz.1, hz.2⟩, hfz.le⟩
    simpa only [le_antisymm hzc hz.1] using hfz
  refine ⟨c, d8O, hfc, ?_⟩
  intro u hu
  by_cases hur : u ≤ r
  · by_contra hfu
    exact (not_le_of_gt hu.1) (hlast ⟨⟨hc.1.1.trans hu.1.le, hur⟩, not_lt.mp hfu⟩)
  · exact htail ⟨hr₀r.trans (lt_of_not_ge hur), hu.2⟩
theorem w2O
    {f f' : ℝ → ℝ} {a b A H t : ℝ} (hA : 0 < A) (hH : 0 < H)
    (hpos : ∀ u ∈ Ico a b, 0 < f u)
    (hderiv : ∀ u ∈ Ico a b, Qp f (f' u) (Ico a b) u)
    (hbound : ∀ u ∈ Ico a b, H ≤ f u → f' u ≤ A * (f u) ^ 2)
    (aBT : Tendsto f (𝓝[<] b) atTop) (ht : t ∈ Ico a b)
    (iJ : A * H * (b - t) < 1) : (A * (b - t))⁻¹ ≤ f t := by
  have hcont : Qi f (Ico a b) := fun u hu => (hderiv u hu).continuousWithinAt
  have tW : ∀ s ∈ Ico t b, H < f s := by
    intro s hs
    by_contra hfs
    obtain ⟨c, hc, hfc, htail⟩ := w2N hcont aBT
      ⟨ht.1.trans hs.1, hs.2⟩ (not_lt.mp hfs)
    have hsub : Ico c b ⊆ Ico a b := fun u hu =>
      ⟨ht.1.trans (hs.1.trans (hc.1.trans hu.1)), hu.2⟩
    have hge : ∀ u ∈ Ico c b, H ≤ f u := by
      intro u hu
      rcases hu.1.eq_or_lt with hcu | hcu
      · simpa only [← hcu, hfc] using (le_refl H)
      · exact (htail u ⟨hcu, hu.2⟩).le
    have apU := pxE hA
      (fun u hu => hpos u (hsub hu))
      (fun u hu => (hderiv u (hsub hu)).mono hsub)
      (fun u hu => hbound u (hsub hu) (hge u hu)) aBT c ⟨le_rfl, hc.2⟩
    rw [hfc] at apU
    have hone : 1 ≤ A * H * (b - c) := by
      have := mul_le_mul_of_nonneg_left apU (mul_pos hA (sub_pos.mpr hc.2)).le
      rw [mul_inv_cancel₀ (mul_pos hA (sub_pos.mpr hc.2)).ne'] at this
      nlinarith
    have htime : A * H * (b - c) ≤ A * H * (b - t) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left (hs.1.trans hc.1) b) (mul_pos hA hH).le
    exact (not_lt_of_ge (hone.trans htime)) iJ
  have hsub : Ico t b ⊆ Ico a b := fun u hu => ⟨ht.1.trans hu.1, hu.2⟩
  exact pxE hA
    (fun u hu => hpos u (hsub hu))
    (fun u hu => (hderiv u (hsub hu)).mono hsub)
    (fun u hu => hbound u (hsub hu) (tW u hu).le) aBT t ⟨le_rfl, ht.2⟩
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Filter Asymptotics
open scoped ContDiff Topology
namespace PoincareMT.lN.fmd
variable {E : Type*} [Qh E] [InnerProductSpace ℝ E]
private theorem w2K {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hn := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  convert! hn using 1
  · funext y
    simp only [Real.sqrt_sq_eq_abs, abs_norm]
  · ext v
    simp only [smul_apply, two_smul, add_apply, smul_eq_mul, Real.sqrt_sq_eq_abs, abs_norm]
    field_simp [norm_ne_zero_iff.mpr hx]
    ring
theorem w2L {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (he : Function.Even f) :
    HasFDerivAt (fun x : E => f ‖x‖) (0 : E →L[ℝ] ℝ) 0 := by
  have hd : HasDerivAt f 0 0 := by
    simpa only [pxH hf he] using (hf 0).hasDerivAt
  have ho : (fun r : ℝ => f r - f 0) =o[𝓝 0] (fun r => r) := by
    simpa only [sub_zero, smul_zero] using hd.isLittleO
  have hn : Tendsto (fun x : E => ‖x‖) (𝓝 0) (𝓝 0) := by
    simpa only [norm_zero] using (continuous_norm : Continuous (fun x : E => ‖x‖)).tendsto 0
  have hh : (fun x : E => f ‖x‖ - f 0) =o[𝓝 0] (fun x => ‖x‖) := ho.comp_tendsto hn
  have hh' : (fun x : E => f ‖x‖ - f 0) =o[𝓝 0] (fun x => x) := hh.of_norm_right
  rw [hasFDerivAt_iff_isLittleO]
  simpa only [norm_zero, zero_apply, sub_zero] using hh'
theorem lRb {f : ℝ → ℝ} (hf : Qn ℝ ∞ f)
    (he : Function.Even f) (x : E) :
    HasFDerivAt (fun y : E => f ‖y‖) (byQ (deriv f) ‖x‖ • innerSL ℝ x) x := by
  by_cases hx : x = 0
  · subst x
    simpa only [map_zero, smul_zero] using
      (w2L (E := E) (hf.differentiable (by simp)) he)
  · have hd := (hf.differentiable (by simp) ‖x‖).hasDerivAt.comp_hasFDerivAt x
      (w2K hx)
    convert! hd using 1
    ext v
    simp only [smul_apply, smul_eq_mul]
    rw [← pxI hf he ‖x‖]
    field_simp [norm_ne_zero_iff.mpr hx]
theorem w2M {f : ℝ → ℝ} (hf : Qn ℝ ∞ f)
    (he : Function.Even f) : Qn ℝ ∞ (fun x : E => f ‖x‖) := by
  have hfinite : ∀ k : ℕ, ∀ f : ℝ → ℝ,
      Qn ℝ ∞ f → Function.Even f → Qn ℝ k (fun x : E => f ‖x‖) := by
    intro k
    induction k with
    | zero =>
      intro f hf _
      exact contDiff_zero.mpr (hf.continuous.comp continuous_norm)
    | succ k ih =>
      intro f hf he
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
      refine ⟨fun x => (lRb hf he x).differentiableAt, by simp, ?_⟩
      have hq := ih (byQ (deriv f))
        (itw (contDiff_infty_iff_deriv.mp hf).2)
        (w2I hf he)
      have hd : fderiv ℝ (fun x : E => f ‖x‖) =
          fun x => byQ (deriv f) ‖x‖ • innerSL ℝ x :=
        funext (fun x => (lRb hf he x).fderiv)
      rw [hd]
      let B : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
      exact hq.smul B.contDiff
  exact contDiff_infty.mpr (fun k => hfinite k f hf he)
end PoincareMT.lN.fmd
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Bundle
namespace PoincareMT.lN.Uniqueness
variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
theorem w3q (g : RiemannianMetric n V)
    (Φ : Qs (𝓡 n) (𝓡 n) V V ∞) :
    Qo (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V →L[ℝ] V →L[ℝ] ℝ)) ∞
      (fun x : V => Bundle.TotalSpace.mk' (V →L[ℝ] V →L[ℝ] ℝ) x (cgQ g Φ x)) := by
  have hΦ : Qn ℝ ∞ (Φ : V → V) := contMDiff_iff_contDiff.mp Φ.contMDiff
  have hdΦ := hΦ.fderiv_right (m := ∞) (by simp)
  have hg : Qn ℝ ∞ g.jd :=
    contDiff_iff_contDiffAt.mpr g.afL
  let C : V → V →L[ℝ] V →L[ℝ] ℝ := fun x =>
    (g.jd (Φ x)).bilinearComp (fderiv ℝ (Φ : V → V) x)
      (fderiv ℝ (Φ : V → V) x)
  have hC : Qn ℝ ∞ C := by
    apply contDiff_clm_apply_iff.mpr
    intro v
    apply contDiff_clm_apply_iff.mpr
    intro w
    exact ((hg.comp hΦ).clm_apply (hdΦ.clm_apply contDiff_const)).clm_apply
      (hdΦ.clm_apply contDiff_const)
  intro x
  rw [Bundle.contMDiffAt_section]
  convert! hC.contDiffAt.contMDiffAt using 1
  ext y v w
  suffices he : cgQ g Φ y v w = g.inner (Φ y)
      (fderiv ℝ (Φ : V → V) y v) (fderiv ℝ (Φ : V → V) y w) by
    simpa [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, TangentSpace,
      C, RiemannianMetric.jd] using he
  have he := ikW g Φ y v w
  simp only [mfderiv_eq_fderiv] at he
  exact he
def lRl (g : RiemannianMetric n V)
    (Φ : Qs (𝓡 n) (𝓡 n) V V ∞) : RiemannianMetric n V :=
  aOU g Φ (w3q g Φ)
theorem w3r (g : RiemannianMetric n V)
    (Φ : Qs (𝓡 n) (𝓡 n) V V ∞) (x u v : V) :
    (lRl g Φ).inner x u v =
      g.inner (Φ x) (fderiv ℝ (Φ : V → V) x u) (fderiv ℝ (Φ : V → V) x v) := by
  rw [lRl, eRu, mfderiv_eq_fderiv]
  rfl
end PoincareMT.lN.Uniqueness
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle
namespace PoincareMT.anL
theorem pxT
    {g₀ : k5} (F : anL g₀)
    (G : ao0 g₀)
    (d7 : Set.EqOn F.metric G.flow.metric
      (Set.Ico 0 F.base.lifetime ∩ Set.Ico 0 G.lifetime)) :
    G.lifetime ≤ F.base.lifetime := by
  by_contra hle
  have hlt : F.base.lifetime < G.lifetime := lt_of_not_ge hle
  have hagree : Set.EqOn F.base.flow.metric G.flow.metric
      (Set.Ico 0 F.base.lifetime) := by
    intro t ht
    exact d7 ⟨ht, ht.1, ht.2.trans hlt⟩
  exact F.maximal G.lifetime ⟨F.base.w3s G hlt hagree⟩
theorem w2F
    {g₀ : k5} (F G : anL g₀)
    (d7 : Set.EqOn F.metric G.metric
      (Set.Ico 0 F.base.lifetime ∩ Set.Ico 0 G.base.lifetime)) :
    F.base.lifetime = G.base.lifetime := by
  apply le_antisymm
  · apply G.pxT F.base
    intro t ht
    exact (d7 ⟨ht.2, ht.1⟩).symm
  · exact F.pxT G.base d7
end PoincareMT.anL
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped ContDiff
namespace PoincareMT.lN.ebR
noncomputable def btT (N A L t r : ℝ) : ℝ :=
  A * Real.exp (L * t - N * Real.log (1 + r ^ 2))
theorem itN {N A L t r : ℝ} (hA : 0 ≤ A) :
    0 ≤ btT N A L t r := mul_nonneg hA (Real.exp_nonneg _)
theorem pyJ (N A L t : ℝ) :
    Qn ℝ ∞ (btT N A L t) := by
  have hlog : Qn ℝ ∞ (fun r : ℝ => Real.log (1 + r ^ 2)) :=
    (contDiff_const.add (contDiff_id.pow 2)).log (fun r => by positivity)
  exact contDiff_const.mul ((contDiff_const.sub (contDiff_const.mul hlog)).exp)
theorem w5b (N A L t r : ℝ) :
    HasDerivAt (fun s => btT N A L s r)
      (L * btT N A L t r) t := by
  convert! ((((hasDerivAt_id t).const_mul L).sub_const
    (N * Real.log (1 + r ^ 2))).exp.const_mul A) using 1
  simp only [btT, id_eq, mul_one]
  ring
theorem lRP (N A L t r : ℝ) :
    HasDerivAt (btT N A L t)
      ((-2 * N * r / (1 + r ^ 2)) * btT N A L t r) r := by
  have hn : 1 + r ^ 2 ≠ 0 := by positivity
  have hlog := (((hasDerivAt_id r).pow 2).const_add 1).log hn
  have h := ((hlog.const_mul N).const_sub (L * t)).exp.const_mul A
  convert! h using 1
  simp only [btT, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply]
  ring
theorem w5c (N A L t r : ℝ) :
    HasDerivAt (deriv (btT N A L t))
      ((-2 * N / (1 + r ^ 2) + 4 * N * (N + 1) * r ^ 2 / (1 + r ^ 2) ^ 2) *
        btT N A L t r) r := by
  have hn : 1 + r ^ 2 ≠ 0 := by positivity
  have heq : deriv (btT N A L t) = fun s =>
      (-2 * N * s / (1 + s ^ 2)) * btT N A L t s :=
    funext (fun s => (lRP N A L t s).deriv)
  rw [heq]
  have ha := ((hasDerivAt_id r).const_mul (-2 * N)).div
    (((hasDerivAt_id r).pow 2).const_add 1) hn
  have h := ha.mul (lRP N A L t r)
  apply h.congr_deriv
  simp only [id_eq, mul_one, Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply, Pi.div_apply]
  field_simp [hn]
  ring
theorem w5d {N A L t r : ℝ}
    (hN : 0 ≤ N) (hA : 0 ≤ A) (hr : 0 ≤ r) :
    |deriv (btT N A L t) r| ≤ 2 * N * btT N A L t r := by
  have hq := itN (N := N) (L := L) (t := t) (r := r) hA
  have hbase : 0 < 1 + r ^ 2 := by positivity
  have hratio : r / (1 + r ^ 2) ≤ 1 := by
    apply (div_le_one hbase).mpr
    nlinarith only [sq_nonneg (r - 1)]
  have hbound := mul_le_mul_of_nonneg_left hratio (show 0 ≤ 2 * N by positivity)
  rw [(lRP N A L t r).deriv, abs_mul, abs_of_nonneg hq]
  have hcoef : |-2 * N * r / (1 + r ^ 2)| = 2 * N * (r / (1 + r ^ 2)) := by
    have hn : -2 * N * r / (1 + r ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by norm_num : (-2 : ℝ) ≤ 0) hN) hr) hbase.le
    rw [abs_of_nonpos hn]
    ring
  rw [hcoef]
  exact mul_le_mul_of_nonneg_right (by simpa only [mul_one] using hbound) hq
theorem w5e {N A L t r : ℝ}
    (hN : 0 ≤ N) (hA : 0 ≤ A) :
    deriv (deriv (btT N A L t)) r ≤
      (4 * N * (N + 1)) * btT N A L t r := by
  have hq := itN (N := N) (L := L) (t := t) (r := r) hA
  have hbase : 0 < 1 + r ^ 2 := by positivity
  have hratio : r ^ 2 / (1 + r ^ 2) ^ 2 ≤ 1 := by
    apply (div_le_one (sq_pos_of_pos hbase)).mpr
    nlinarith only [sq_nonneg r, sq_nonneg (r ^ 2)]
  have hbound := mul_le_mul_of_nonneg_left hratio
    (show 0 ≤ 4 * N * (N + 1) by positivity)
  have hneg : -2 * N / (1 + r ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num : (-2 : ℝ) ≤ 0) hN) hbase.le
  rw [← mul_div_assoc, mul_one] at hbound
  rw [(w5c N A L t r).deriv]
  apply mul_le_mul_of_nonneg_right _ hq
  nlinarith only [hbound, hneg]
theorem w5f {N A K V t r v c : ℝ}
    (hN : 0 ≤ N) (hA : 0 ≤ A) (hV : 0 ≤ V) (hr : 0 ≤ r)
    (hv : |v| ≤ V) (hc : c ≤ K) :
    deriv (deriv (btT N A (4 * N * (N + 1) + 2 * V * N + K) t)) r -
        v * deriv (btT N A (4 * N * (N + 1) + 2 * V * N + K) t) r +
        c * btT N A (4 * N * (N + 1) + 2 * V * N + K) t r ≤
      (4 * N * (N + 1) + 2 * V * N + K) *
        btT N A (4 * N * (N + 1) + 2 * V * N + K) t r := by
  let L := 4 * N * (N + 1) + 2 * V * N + K
  have hq := itN (N := N) (L := L) (t := t) (r := r) hA
  have fO := w5d (L := L) (t := t) hN hA hr
  have kJ := w5e (L := L) (t := t) (r := r) hN hA
  have aQ9 := mul_le_mul_of_nonneg_right hc hq
  have bFa : -v * deriv (btT N A L t) r ≤
      V * (2 * N * btT N A L t r) := by
    calc
      _ ≤ |-v * deriv (btT N A L t) r| := le_abs_self _
      _ = |v| * |deriv (btT N A L t) r| := by rw [abs_mul, abs_neg]
      _ ≤ V * (2 * N * btT N A L t r) :=
        mul_le_mul hv fO (abs_nonneg _) hV
  change _ ≤ L * btT N A L t r
  dsimp only [L] at *
  nlinarith only [kJ, bFa, aQ9]
end PoincareMT.lN.ebR
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface.awe
variable {S : Type*} [Qa S] [T2Space S]
  [Qe Plane S] [Qg (𝓡 2) ∞ S]
  (T : awe (M := S))
set_option maxHeartbeats 1200000 in
theorem s77
    (g : RiemannianMetric 2 S) (p : T.decomposition.vertices) (hr : T.length < 1)
    (aIF : ∀ (s : Bool × Bool) (e : T.decomposition.ajr),
      Disjoint ((T.caps p).face s).carrier
        ((T.decomposition.edge e.1 e.2).map '' Ioo (T.cut e false) (1 - T.cut e true)))
    (q : Euler.ali T.refinement.coordinates T.refinement.basis)
    (hq : ∃ s, q.1 ∈ ((T.caps p).face s).carrier)
    (htip : T.eoG p q.1 → T.eoH q.1) :
    avo g T.refinement.coordinates T.refinement.basis q.1 =
      2 * Real.pi := by
  rcases T.s78 p aIF hq with hint | s79 | o9 | ahd | hopen | htop
  · exact T.n29 g p q hint
  · obtain ⟨e, terminal, he⟩ := s79
    rw [he]
    exact T.n3a g e terminal
  · exact False.elim (o9.2.1 (htip o9.1))
  · obtain ⟨s, t, ht, he, aQl⟩ := ahd
    exact T.s8a g p s ht
      (fun a => he ▸ aQl a) q he
  · obtain ⟨a, ha⟩ := hopen
    exact ha.elim (T.s7v g a q)
      (T.s7w g a q)
  · obtain ⟨a, terminal, he⟩ := htop
    cases terminal
    · apply T.s8b g a hr q
      simpa only [eJP, Bool.false_eq_true, ite_false] using he.symm
    · apply T.s8c g a hr q
      simpa only [eJP, ite_true] using he.symm
end PoincareMT.Topology.Surface.awe
end
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M25.abJ.aY1
theorem adem
    {W : Type u} [Qa W] [Qe E3 W]
    [Qg (𝓡 3) ∞ W]
    (a3D : Qs (𝓡 3) (𝓡 3) W E3 ∞)
    (e : Qr (aZ × ℝ) W)
    {a b c h δ tl tm tu v : ℝ}
    (S : aY1 (fun p => a3D (e (p.1, c + h * p.2))) δ)
    (D : cgm S.amf)
    (hsource : e.source = univ ×ˢ Ioo a b)
    (he : Qf ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ e e.source)
    (hei : Qf (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ e.symm e.target)
    (j6 : ∀ d ∈ Ioo a b, Qj (e.aJZ b d)ᶜ)
    (fyy : bIR (fun p => a3D (e (p.1, c + h * p.2))))
    (hh : 0 < h) (ha : a < c - h) (hb : c + h < b)
    (hδ : 0 ≤ δ) (hlo : δ < tl) (hlm : tl < tm) (hmu : tm < tu) (hhi : tu < 1)
    (hv : v ∈ Ico (c + h * tu) b) :
    ∃ (dQ : Qs (𝓡 3) (𝓡 3) W E3 ∞)
      (r0 : ℝ) (sigma : Qr ℝ ℝ),
      0 < r0 ∧ sigma.source = Ioo v b ∧ sigma.target = Ioi r0 ∧
      Ql ℝ ∞ (sigma : ℝ → ℝ) sigma.source ∧
      Ql ℝ ∞ sigma.symm sigma.target ∧
      StrictMonoOn (sigma : ℝ → ℝ) sigma.source ∧
      (∀ s ∈ sigma.source, 0 < deriv (sigma : ℝ → ℝ) s) ∧
      (∀ q : aZ, ∀ s ∈ Ioo v b,
        dQ (e (q, s)) = sigma s • (azv D.isometry q).1) := by
  let l := c + h * tl
  let m := c + h * tm
  let u := c + h * tu
  have hLl : c + h * δ < l := by
    dsimp only [l]
    linarith [mul_lt_mul_of_pos_left hlo hh]
  have eFj : l < m := by
    dsimp only [l, m]
    linarith [mul_lt_mul_of_pos_left hlm hh]
  have fzL : m < u := by
    dsimp only [m, u]
    linarith [mul_lt_mul_of_pos_left hmu hh]
  have hlv : l < v := (eFj.trans fzL).trans_le hv.1
  obtain ⟨rho, I, O, bAm, dZB, hRf, hRi, bSl, fe5, aja, fH1,
    _, _, _, _, bE5, _, hIf, hOf, hIi, hOi, hcover, htarget,
    yI, yQ, _, aden⟩ :=
    S.adea a3D e D hsource he hei j6 fyy
      hh ha hb hδ hlo hlm hmu hhi
  obtain ⟨dQ, _, adeo, _, _⟩ :=
    OpenPartialHomeomorph.rQH I O hcover htarget
      hIf hOf hIi hOi yI yQ
  have adep : rho l = S.radial tl := by
    have aC5 : (l - c) / h = tl := by
      dsimp only [l]
      field_simp [hh.ne']
      ring
    exact (bSl ⟨le_rfl, eFj.le⟩).trans (congrArg S.radial aC5)
  have adeq : rho.target = Ioi (rho l) := by
    rw [adep]
    exact dZB
  have hRf' : Ql ℝ ∞ (rho : ℝ → ℝ) rho.source := by
    apply hRf.mono
    rw [bAm]
    exact fun _ hs => ⟨hLl.trans hs.1, hs.2⟩
  have ades : ∀ s ∈ rho.source, 0 < deriv (rho : ℝ → ℝ) s := by
    intro s hs
    rw [bAm] at hs
    exact fH1 s ⟨hs.1.le, hs.2⟩
  obtain ⟨sigma, adeu, dNr, adev, _, hr0, hSf, hSi, kw8, kYa⟩ :=
    rho.adct bAm adeq hRf' hRi fe5
      aja ades ⟨hlv.le, hv.2⟩
  refine ⟨dQ, rho v, sigma, hr0, adeu, dNr, hSf, hSi, kw8, kYa, ?_⟩
  intro q s hs
  have hOs : e (q, s) ∈ O.source := by
    rw [bE5]
    exact ⟨(q, s), ⟨mem_univ _, hlv.trans hs.1, hs.2⟩, rfl⟩
  calc
    dQ (e (q, s)) = O (e (q, s)) := adeo hOs
    _ = rho s • (azv D.isometry q).1 := aden q s ⟨hv.1.trans hs.1.le, hs.2⟩
    _ = sigma s • (azv D.isometry q).1 := by rw [adev]
end PoincareMT.M25.abJ.aY1
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
set_option backward.isDefEq.respectTransparency false
open Set Geometry
open Poincare.Topology.Orientation.ProjectivePlane
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "Q0" => afz.trans ahg
theorem acgF
    {Y : Type} [Qa Y] [T2Space Y] [LocallyCompactSpace Y]
    (f : Y → X0) (hf : IsLocalHomeomorph f)
    {ι : Type*} (e : ι → Qr Y V3)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3) :
    ∃ label : ∀ i, LocallyConstant (e i).source buv,
      ∀ i j (x : Y) (hi : x ∈ (e i).source) (hj : x ∈ (e j).source),
        (label j ⟨x, hj⟩).val =
          a8o e he i j ⟨x, hi, hj⟩ * (label i ⟨x, hi⟩).val := by
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  let : LocallyCompactSpace X0 := (Q0).isOpenEmbedding.locallyCompactSpace
  obtain ⟨O⟩ := nbq
  obtain ⟨O', _⟩ := rwb f hf O
  let a : V3 ≃ᴬ[ℝ] E3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousAffineEquiv
  let q (i : ι) := (e i).transHomeomorph a.toHomeomorph
  have hq := gcZ e he a
  obtain ⟨label, agN⟩ := iZZ
    O' bTC q hq
  refine ⟨label, ?_⟩
  intro i j x hi hj
  have h := agN i j x hi hj
  rw [iZ0 e he a i j ⟨x, hi, hj⟩] at h
  exact h
end PoincareMT.aY
end
