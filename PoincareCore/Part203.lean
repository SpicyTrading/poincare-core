/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Order.LocalExtr
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Order.WellFounded
import Mathlib.Analysis.Convex.Topology
import PoincareCore.Part198
import PoincareCore.Part199
import PoincareCore.Part200
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => OpenPartialHomeomorph
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => TangentSpace
local notation:max "Qe" => NormedAddCommGroup
local notation:max "Qf" => ChartedSpace
local notation:max "Qg" => IsManifold
local notation:max "Qh" => IsCompact
local notation:max "Qi" => NormedSpace
local notation:max "Qj" => ContMDiffOn
local notation:max "Qk" => HasCompactSupport
local notation:max "Ql" => ContDiffOn
local notation:max "Qm" => Continuous
local notation:max "Qn" => ContMDiff
local notation:max "Qo" => AffineBasis
local notation:max "Qp" => ConnectedSpace
local notation:max "Qq" => MeasurableSpace
local notation:max "Qr" => PartialDiffeomorph
local notation:max "Qs" => PreconnectedSpace
local notation:max "Qt" => ContinuousOn
local notation:max "Qu" => BorelSpace
local notation:max "Qv" => HasDerivAt
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u v
namespace PoincareMT.adY
open PoincareMT.aaI
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
section xgR
variable {X : Type u} {Y : Type v} [Qc X] [Qc Y]
  [Qf E₃ X] [Qf E₃ Y]
  [Qg (𝓡 3) ∞ X] [Qg (𝓡 3) ∞ Y]
  {g : RiemannianMetric 3 X} {h : RiemannianMetric 3 Y}
theorem av9 (D : aO g)
    (D' : aO h) {f : X → Y} {U : Set X} (hU : IsOpen U)
    (hf : Qj (𝓡 3) (𝓡 3) ∞ f U)
    (d7 : ∀ x ∈ U, ∀ a b : Qd (𝓡 3) x,
      g.inner x a b = h.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x a)
        (mfderiv (𝓡 3) (𝓡 3) f x b)) {x : X} (hx : x ∈ U) :
    D.aF x = D'.aF (f x) := by
  let e : Qd (𝓡 3) x ≃ₗ[ℝ] Qd (𝓡 3) (f x) :=
    LinearEquiv.ofBijective (mfderiv (𝓡 3) (𝓡 3) f x).toLinearMap
      (g.aXJ h x (fun a b => (d7 x hx a b).symm))
  let : Bundle.RiemannianBundle (Qd (𝓡 3) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (Qd (𝓡 3) : Y → Type _) :=
    ⟨h.toRiemannianMetric⟩
  let e' := e.isometryOfInner (fun a b => (d7 x hx a b).symm)
  rw [lUe D x (g.orthonormalBasis x),
    lUe D' (f x) ((g.orthonormalBasis x).map e')]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact D.bdj D' hU hf d7 hx
    (g.orthonormalBasis x i) (g.orthonormalBasis x j)
    (g.orthonormalBasis x i) (g.orthonormalBasis x j)
structure jSd (D : aO g) (s : X → ℝ) (x : X)
    (B : ℝ) : Prop where
  gradient : 1 / 2 ≤ g.inner x (D.gradient s x) (D.gradient s x) ∧
    g.inner x (D.gradient s x) (D.gradient s x) ≤ 2
  k8 : ∀ a b : Qd (𝓡 3) x,
    |D.k8 s x a b| ≤ B * g.cV x a * g.cV x b
  laplacian : |D.laplacian s x| ≤ B
  scalar : 1 / 2 ≤ D.aF x
  pB1 : ∀ a b : Qd (𝓡 3) x,
    aO.afl g x a b → -B ≤ D.oH x a b
  dqq : ∀ a b : Qd (𝓡 3) x,
    aO.afl g x a b →
    (mvfderiv (𝓡 3) s x a) ^ 2 + (mvfderiv (𝓡 3) s x b) ^ 2 ≤ 1 / 2 →
    1 / 8 ≤ D.oH x a b
end xgR
theorem xgS
    {Y : Type u} [Qc Y] [Qf E₃ Y] [Qg (𝓡 3) ∞ Y]
    {gE : RiemannianMetric 3 E₃} {gY : RiemannianMetric 3 Y}
    (DE : aO gE) (DY : aO gY)
    {f : E₃ → Y} {V : Set E₃} (hV : IsOpen V) (hzero : (0 : E₃) ∈ V)
    (hf : Qj (𝓡 3) (𝓡 3) ∞ f V)
    (hinv : ∀ p ∈ V, (mfderiv (𝓡 3) (𝓡 3) f p).IsInvertible)
    (d7 : ∀ p ∈ V, ∀ a b : E₃, gE.inner p a b =
      gY.inner (f p) (mfderiv (𝓡 3) (𝓡 3) f p a) (mfderiv (𝓡 3) (𝓡 3) f p b))
    {height : Y → ℝ} (ju : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ height (f 0))
    (s : ℝ) (heq : height ∘ f =ᶠ[𝓝 (0 : E₃)] fun p => ahr p + s)
    {B : ℝ} (hb : jSd DE ahr 0 B) :
    jSd DY height (f 0) B := by
  have hf0 := (hf 0 hzero).contMDiffAt (hV.mem_nhds hzero)
  have hi : ∀ᶠ p in 𝓝 (0 : E₃), (mfderiv (𝓡 3) (𝓡 3) f p).IsInvertible := by
    filter_upwards [hV.mem_nhds hzero] with p hp using hinv p hp
  have hm : ∀ᶠ p in 𝓝 (0 : E₃), ∀ a b : Qd (𝓡 3) p,
      gE.inner p a b = gY.inner (f p)
        (mfderiv (𝓡 3) (𝓡 3) f p a) (mfderiv (𝓡 3) (𝓡 3) f p b) := by
    filter_upwards [hV.mem_nhds hzero] with p hp using d7 p hp
  have hd : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ ahr (0 : E₃) :=
    ahr.contDiff.contMDiff.contMDiffAt
  have oR : DE.gradient (height ∘ f) 0 = DE.gradient ahr 0 := by
    have h := jSb DE
      (phi := fun t : ℝ => t + s) (differentiableAt_id.add_const s)
      (hd.mdifferentiableAt (by simp)) heq
    simpa only [deriv_add_const, deriv_id'', one_smul] using h
  have agQ (a b : E₃) : DE.k8 (height ∘ f) 0 a b =
      DE.k8 ahr 0 a b := by
    have h := jSa DE (phi := fun t : ℝ => t + s)
      (contDiff_id.add contDiff_const) hd heq a b
    simpa only [deriv_add_const', deriv_id'', deriv_const', one_mul, zero_mul, add_zero] using h
  have ab7 : DE.laplacian (height ∘ f) 0 = DE.laplacian ahr 0 := by
    unfold aO.laplacian
    simp only [agQ]
  have xgT : gE.inner 0 (DE.gradient ahr 0)
      (DE.gradient ahr 0) =
      gY.inner (f 0) (DY.gradient height (f 0)) (DY.gradient height (f 0)) := by
    rw [← oR, DE.cX1 DY
      (hf0.mdifferentiableAt (by simp)) (ju.mdifferentiableAt (by simp))
      hi.self_of_nhds (d7 0 hzero), d7 0 hzero]
    simp only [VectorField.mpullback, hi.self_of_nhds.self_apply_inverse]
  have ewO (a : E₃) : mvfderiv (𝓡 3) height (f 0)
      (mfderiv (𝓡 3) (𝓡 3) f 0 a) = ahr a := by
    have he := congrArg (fun D => D a)
      (heq.mfderiv_eq (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ)))
    rw [mfderiv_comp 0 (ju.mdifferentiableAt (by simp))
      (hf0.mdifferentiableAt (by simp)), mfderiv_eq_fderiv,
      (ahr.hasFDerivAt.add_const s).fderiv] at he
    exact he
  have hpair (a b : Qd (𝓡 3) (f 0))
      (hab : aO.afl gY (f 0) a b) :
      aO.afl gE 0
        ((mfderiv (𝓡 3) (𝓡 3) f 0).inverse a)
        ((mfderiv (𝓡 3) (𝓡 3) f 0).inverse b) := by
    unfold aO.afl
    rw [d7 0 hzero, d7 0 hzero, d7 0 hzero]
    simpa only [aO.afl,
      hi.self_of_nhds.self_apply_inverse] using hab
  have hsec (a b : Qd (𝓡 3) (f 0)) :
      DE.oH 0 ((mfderiv (𝓡 3) (𝓡 3) f 0).inverse a)
        ((mfderiv (𝓡 3) (𝓡 3) f 0).inverse b) = DY.oH (f 0) a b := by
    rw [cyk DE DY hV hf d7 hzero]
    simp only [hi.self_of_nhds.self_apply_inverse]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [xgT] using hb.gradient
  · apply DE.kKG DY hf0 hi hm ju
    intro a b
    rw [agQ]
    exact hb.k8 a b
  · rw [← DE.b89 DY hf0 hi hm ju, ab7]
    exact hb.laplacian
  · rw [← av9 DE DY hV hf d7 hzero]
    exact hb.scalar
  · intro a b hab
    rw [← hsec]
    exact hb.pB1 _ _ (hpair a b hab)
  · intro a b hab aIm
    rw [← hsec]
    apply hb.dqq _ _ (hpair a b hab)
    have ha := ewO ((mfderiv (𝓡 3) (𝓡 3) f 0).inverse a)
    have hb' := ewO ((mfderiv (𝓡 3) (𝓡 3) f 0).inverse b)
    simp only [hi.self_of_nhds.self_apply_inverse] at ha hb'
    rw [iuu, iuu, ← ha, ← hb']
    exact aIm
variable {M : Type u} [Qc M]
  [Qf E₃ M] [Qg (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
noncomputable def blf (g₀ : k5) (N : d9 g) :
    azR.{u} g₀ (apN g₀ N.epsilon) → ℝ :=
  aGN g₀ ∘ asw g₀ (apN g₀ N.epsilon)
theorem pB2 (g₀ : k5) (N : d9 g) :
    Qm (blf g₀ N) :=
  (fmF g₀).comp (cbZ g₀ _).continuous
theorem lUf (g₀ : k5) (N : d9 g)
    {y : azR.{u} g₀ (apN g₀ N.epsilon)}
    (hy : blf g₀ N y < 2) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (blf g₀ N) y := by
  have hne : asw g₀ (apN g₀ N.epsilon) y ≠ 0 := by
    intro hz
    change aGN g₀ (asw g₀ _ y) < 2 at hy
    rw [hz, fWG] at hy
    linarith [g₀.s9.radius_pos]
  exact (eb6 g₀ hne).contMDiffAt.comp y
    (cbZ g₀ _ y)
noncomputable def cuY (g₀ : k5)
    (N : d9 g) (j8 : aoH g₀ < N.epsilon⁻¹)
    (eta : ℝ) (jh : 0 < eta) :
    RiemannianMetric 3 (azR.{u} g₀ (apN g₀ N.epsilon)) :=
  pB3 (aZW N)
    (aHK (pB4 g₀ N) (fun _ => eta)
      contMDiff_const (fun _ => jh))
    (aHX g₀ N) (chH g₀ N) (fWH g₀ N)
    (pB5 g₀ N) (pB6 g₀ N)
    (fun y => jSe g₀ (asw g₀ _ y))
    (lUg g₀ N)
    (fun _ hy => dUw g₀ N j8
      (iuz g₀ N hy))
    (fun _ hy => lUh g₀ N j8
      (iuz g₀ N hy))
theorem lUi (g₀ : k5)
    (N : d9 g) (j8 : aoH g₀ < N.epsilon⁻¹)
    (eta : ℝ) (jh : 0 < eta)
    (y : azR.{u} g₀ (apN g₀ N.epsilon))
    (v w : Qd (𝓡 3) y) :
    (cuY g₀ N j8 eta jh).inner y v w =
      chH g₀ N y *
        (N.connection.aF N.center *
          aGB g (aHX g₀ N) y v w) +
        (1 - chH g₀ N y) *
          (eta * aGB g₀.metric (asw g₀ _) y v w) := rfl
theorem xgU (g₀ : k5)
    (N : d9 g) (j8 : aoH g₀ < N.epsilon⁻¹)
    (C q eta r : ℝ) (aaY : 0 < N.connection.aF N.center)
    (jh : 0 < eta) (hr : 0 < r)
    (y : azR.{u} g₀ (apN g₀ N.epsilon))
    (v w : Qd (𝓡 3) y) :
    N.connection.aF N.center *
      (a0X g₀ N j8 C q eta r aaY jh hr).inner y v w =
        eb7 g₀ N C q r y *
          (cuY g₀ N j8 eta jh).inner y v w := by
  rw [fWI, lUi]
  field_simp [aaY.ne']
theorem xgV (g₀ : k5)
    (N : d9 g) (j8 : aoH g₀ < N.epsilon⁻¹)
    (jh : 0 < 1 - 6 * N.epsilon) (theta : aZ) (s : ℝ) {p : E₃}
    (hp : p ∈ dqr N s) :
    (cuY g₀ N j8 (1 - 6 * N.epsilon) jh).c7
      (bwc g₀ N theta s) p =
      fmC N.epsilon
        (amj (fun z a b => byE N z a b) theta s) s p := by
  have hL := (jSf g₀ N theta s hp).mdifferentiableAt (by simp)
  have hI := ((cbZ g₀ (apN g₀ N.epsilon))
    (bwc g₀ N theta s p)).mdifferentiableAt (by simp)
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  have hbg := congrArg (fun A : E₃ →L[ℝ] E₃ →L[ℝ] ℝ => A v w)
    (xgW g₀ N theta s hp)
  change g₀.metric.inner
    (asw g₀ (apN g₀ N.epsilon)
      (bwc g₀ N theta s p))
    (mfderiv (𝓡 3) (𝓡 3) (asw g₀ (apN g₀ N.epsilon) ∘
      bwc g₀ N theta s) p v)
    (mfderiv (𝓡 3) (𝓡 3) (asw g₀ (apN g₀ N.epsilon) ∘
      bwc g₀ N theta s) p w) = asv p v w at hbg
  rw [mfderiv_comp p hI hL] at hbg
  change g₀.metric.inner
    (asw g₀ (apN g₀ N.epsilon)
      (bwc g₀ N theta s p))
    (mfderiv (𝓡 3) (𝓡 3) (asw g₀ (apN g₀ N.epsilon))
      (bwc g₀ N theta s p)
      (mfderiv (𝓡 3) (𝓡 3) (bwc g₀ N theta s) p v))
    (mfderiv (𝓡 3) (𝓡 3) (asw g₀ (apN g₀ N.epsilon))
      (bwc g₀ N theta s p)
      (mfderiv (𝓡 3) (𝓡 3) (bwc g₀ N theta s) p w)) =
        asv p v w at hbg
  have ach := congrArg (fun A : E₃ →L[ℝ] E₃ →L[ℝ] ℝ => A v w)
    (evk N theta s hp.1)
  change N.connection.aF N.center * g.inner (aku N theta s p)
    (mfderiv (𝓡 3) (𝓡 3) (aku N theta s) p v)
    (mfderiv (𝓡 3) (𝓡 3) (aku N theta s) p w) =
      amj (fun z a b => byE N z a b) theta s p v w at ach
  change (cuY g₀ N j8 (1 - 6 * N.epsilon) jh).inner
    (bwc g₀ N theta s p)
    (mfderiv (𝓡 3) (𝓡 3) (bwc g₀ N theta s) p v)
    (mfderiv (𝓡 3) (𝓡 3) (bwc g₀ N theta s) p w) = _
  rw [lUi, xgX g₀ N theta s hp]
  simp only [bEG,
    lUj g₀ N j8 theta s hp]
  erw [pB7 g₀ N theta s hp, hbg, ach]
  rfl
theorem xgY :
    ∃ delta : ℝ, 0 < delta ∧ ∃ K : ℝ, 1 ≤ K ∧
      ∀ (g₀ : k5)
        {M : Type u} [Qc M] [Qf E₃ M] [Qg (𝓡 3) ∞ M]
        {g : RiemannianMetric 3 M} (N : d9 g),
        ∀ (j8 : aoH g₀ < N.epsilon⁻¹), N.epsilon ≤ delta →
        ∀ (jh : 0 < 1 - 6 * N.epsilon)
          (D : aO (cuY g₀ N j8 (1 - 6 * N.epsilon) jh))
          (y : azR.{u} g₀ (apN g₀ N.epsilon)),
          0 ≤ blf g₀ N y → blf g₀ N y < 2 →
          jSd D (blf g₀ N) y (K * N.epsilon) := by
  obtain ⟨delta, hd, K, hK, apj⟩ := xfX
  obtain ⟨L, hL, bVT⟩ := xfL
  have hLp : 0 < L := by linarith only [hL]
  refine ⟨min (delta / L) (1 / 4), by positivity, K * L,
    one_le_mul_of_one_le_of_one_le hK hL, ?_⟩
  intro g₀ M _ _ _ g N j8 cQ jh D y hy0 hy2
  obtain ⟨theta, s, hzero, as4, hs⟩ := xgZ g₀ N j8 hy2
  let e := bwc g₀ N theta s
  let J := cuY g₀ N j8 (1 - 6 * N.epsilon) jh
  obtain ⟨gE, DE, V, hV, h0V, hVU, hcoeff⟩ :=
    RiemannianMetric.aIZ (jSg N s) hzero
      (J.c7 e)
      (fun p hp => (J.aii
        (jSf g₀ N theta s hp)).contDiffWithinAt)
      (fun p _ a b => J.symm (e p) _ _)
      (fun p hp a ha => by
        apply J.pos (e p)
        intro heq
        apply ha
        apply (pB8 g₀ N j8 theta s hp).injective
        rw [map_zero]
        exact heq)
  have aaL : gE.jd =ᶠ[𝓝 (0 : E₃)]
      fmC N.epsilon
        (amj (fun z a b => byE N z a b) theta s) s := by
    filter_upwards [hV.mem_nhds h0V] with p hp
    exact (hcoeff p hp).trans
      (xgV g₀ N j8 jh theta s (hVU hp))
  have nQ := show aax gE.jd 0 = aax
      (fmC N.epsilon
        (amj (fun z a b => byE N z a b) theta s) s) 0 by
    simp only [aax, aaL.self_of_nhds, aaL.fderiv_eq,
      (aaL.fderiv (𝕜 := ℝ)).fderiv_eq]
  have horder : 2 ≤ ⌊N.epsilon⁻¹⌋₊ := by
    apply Nat.le_floor
    have hi := (inv_le_inv₀ (by norm_num : (0 : ℝ) < 1 / 4) N.epsilon_pos).mpr
      (cQ.trans (min_le_right _ _))
    norm_num at hi ⊢
    linarith
  have hs0 : 0 ≤ s := by rw [hs]; exact hy0
  have hs2 : s < 2 := by rw [hs]; exact hy2
  have gGT : s ∈ Set.Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    simpa only [aL0, Set.mem_ofPred_eq, map_zero, zero_add] using hzero.1
  have zL : ‖aax gE.jd 0 - b19‖ ≤ L * N.epsilon := by
    rw [nQ]
    exact bVT N.epsilon N.epsilon_pos _ N.aj0.close horder
      (theta, s) ⟨hs0, hs2.le⟩ gGT
  have aZV : L * N.epsilon ≤ delta := by
    have h := (le_div_iff₀ hLp).mp (cQ.trans (min_le_left _ _))
    nlinarith only [h]
  obtain ⟨hG, hH, bgJ, hR, xg0, xg1⟩ := apj gE DE (L * N.epsilon)
    (mul_nonneg hLp.le N.epsilon_pos.le) aZV zL
  have hbounds : jSd DE ahr 0 (K * (L * N.epsilon)) := by
    refine ⟨hG, hH, bgJ, hR, ?_, ?_⟩
    · intro a b hab
      simpa only [neg_mul] using xg0 a b hab
    · intro a b hab aIm
      apply xg1 a b hab
      simpa only [iuu] using aIm
  have heq : blf g₀ N ∘ e =ᶠ[𝓝 (0 : E₃)]
      fun p => ahr p + s := by
    filter_upwards [(jSg N s).mem_nhds hzero] with p hp
    exact pB9 g₀ N theta s hp
  have xg2 : blf g₀ N (e 0) < 2 := by
    change blf g₀ N (bwc g₀ N theta s 0) < 2
    rw [as4]
    exact hy2
  have akj := xgS DE D hV h0V
    (fun p hp => (jSf g₀ N theta s (hVU hp)).contMDiffWithinAt)
    (fun p hp => pB8 g₀ N j8 theta s (hVU hp))
    (fun p hp a b => congrArg (fun A => A a b) (hcoeff p hp))
    (lUf g₀ N xg2)
    s heq hbounds
  simpa only [as4, mul_assoc] using akj
end PoincareMT.adY
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M32
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
private theorem xWd
    {S : aew.{u}} {J : Set ℝ}
    (G : ab9 S J) (k : ℕ)
    (hzero : (0 : ℝ) ∈ Icc (-G.exhaustion.time k) 0)
    (x : G.limit.carrier.carrier) :
    (G.embedding k).aaF 0 hzero x =
      (⟨(S.base (G.subsequence k)).1, aYe G k x⟩ :
        (S.flow (G.subsequence k)).point) := by
  have hcast {F : uO.{u}} {C : Type u}
      [Qc C] {a b : ℝ}
      (e : Qb C (F.slice a).carrier) (h : a = b) (z : C) :
      (⟨a, e z⟩ : F.point) = ⟨b, (h ▸ e) z⟩ := by
    cases h
    rfl
  let e : Qb G.limit.rS.carrier
      ((S.flow (G.subsequence k)).slice
        ((S.base (G.subsequence k)).1 + 0 / S.scale (G.subsequence k))).carrier := {
    toFun := (G.embedding k).forward 0 hzero
    invFun := (G.embedding k).inverse 0 hzero
    source := G.exhaustion.space k
    target := (G.embedding k).forward 0 hzero '' G.exhaustion.space k
    map_source' := fun z hz => mem_image_of_mem _ hz
    map_target' := by
      rintro z ⟨y, hy, rfl⟩
      rw [(G.embedding k).tA 0 hzero hy]
      exact hy
    left_inv' := (G.embedding k).tA 0 hzero
    right_inv' := (G.embedding k).z7 0 hzero
    open_source := G.exhaustion.ak0 k
    open_target := dU5 (G.embedding k)
      (G.exhaustion.ak0 k) 0 hzero
    continuousOn_toFun := ((G.embedding k).aa6 0 hzero).continuousOn
    continuousOn_invFun := ((G.embedding k).yF 0 hzero).continuousOn }
  exact hcast e (by simp) x
theorem xVG
    {S : aew.{u}} {J : Set ℝ}
    (G : ab9 S J) :
    ∃ M : ℝ, 0 < M ∧ ∀ A : ℝ, 0 < A → ∀ᶠ k : ℕ in atTop,
      ∀ x ∈ S.aj2 (G.subsequence k) A,
        (S.flow (G.subsequence k)).scalar ⟨(S.base (G.subsequence k)).1, x⟩ ≤
          M * S.scale (G.subsequence k) := by
  obtain ⟨B₀, hB₀, hbound⟩ := G.limit.c2X
    {0} isCompact_singleton (singleton_subset_iff.mpr G.limit.zero_mem)
  have hscalar (x : G.limit.carrier.carrier) :
      (G.limit.flow.connection 0).aF x ≤ 3 * B₀ := by
    have hnorm := (le_abs_self ((G.limit.flow.connection 0).iQ x)).trans
      (hbound 0 (mem_singleton 0) x)
    exact ((G.limit.flow.connection 0).b82 x).trans
      (mul_le_mul_of_nonneg_left hnorm (by norm_num))
  refine ⟨3 * B₀ + 1, by positivity, ?_⟩
  intro A hA
  let g := G.limit.flow.metric 0
  let K : Set G.limit.carrier.carrier :=
    {z | g.edist G.limit.base z ≤ ENNReal.ofReal (2 * A + 1)}
  have hK : Qh K := g.aEl
    (G.limit.complete 0 G.limit.zero_mem) G.limit.base (2 * A + 1)
  filter_upwards [xTs
    G hA (by norm_num : (1 : ℝ) < 2),
    iyD G G.limit.zero_mem hK
      (by norm_num : (0 : ℝ) < 1)] with k hcover dqV x hx
  obtain ⟨z, hz, rfl⟩ := hcover hx
  have hzK : z ∈ K := (show g.edist G.limit.base z < ENNReal.ofReal (2 * A) from hz).le.trans
    (ENNReal.ofReal_le_ofReal (by linarith))
  obtain ⟨hzero, _hsource, zL⟩ := dqV
  have h := (abs_lt.mp (zL z hzK)).2
  rw [xWd G k hzero z] at h
  have hq : 0 < S.scale (G.subsequence k) := S.aez (G.subsequence k)
  apply (div_le_iff₀ hq).mp
  linarith [hscalar z]
end PoincareMT.M32
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M32
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
private theorem xTm {a b : ℝ}
    (h : |b - a| ≤ (1 / 2 : ℝ) * a) : Real.sqrt a ≤ 2 * Real.sqrt b := by
  have ha : 0 ≤ a := by nlinarith [abs_nonneg (b - a)]
  have hb : 0 ≤ b := by linarith [(abs_le.mp h).1]
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt hb]
  nlinarith [(abs_le.mp h).1]
theorem pPK
    {S : aew.{u}} {J : Set ℝ}
    (G : ab9 S J) {t : ℝ} (ht : t ∈ J)
    {K : Set G.limit.carrier.carrier} (hK : Qh K)
    {r : ℝ} (hr : 0 < r) :
    ∃ bkl : Set G.limit.carrier.carrier, Qh bkl ∧ K ⊆ bkl ∧
      ∀ᶠ k in atTop, ∃ htk : t ∈ Icc (-G.exhaustion.time k) 0,
        bkl ⊆ (bQa G k t htk).source ∧
        ∀ x ∈ K,
          (ac3 ((S.flow (G.subsequence k)).metric
            ((S.base (G.subsequence k)).1 + t / S.scale (G.subsequence k)))
            (S.scale (G.subsequence k)) (S.aez (G.subsequence k))).ball
              (bQa G k t htk x) r ⊆
            bQa G k t htk '' (G.limit.flow.metric t).ball x (2 * r) ∧
          ∀ y ∈ (ac3 ((S.flow (G.subsequence k)).metric
            ((S.base (G.subsequence k)).1 + t / S.scale (G.subsequence k)))
            (S.scale (G.subsequence k)) (S.aez (G.subsequence k))).ball
              (bQa G k t htk x) r,
            y ∈ (bQa G k t htk).target ∧
              (bQa G k t htk).symm y ∈ bkl := by
  let g := G.limit.flow.metric t
  let : Qp G.limit.carrier.carrier := G.limit.connectedSpace
  let : MetricSpace G.limit.carrier.carrier := g.toMetricSpace
  let : ProperSpace G.limit.carrier.carrier := g.a0j (G.limit.complete t ht)
  obtain ⟨A, hA, hKA⟩ := hK.isBounded.subset_ball_lt 0 G.limit.base
  let R := 2 * r + 1
  have hR : 0 < R := by dsimp [R]; positivity
  let bkl := Metric.closedBall G.limit.base (A + R)
  have aeB : Qh bkl := isCompact_closedBall _ _
  have hKK : K ⊆ bkl := by
    apply hKA.trans
    exact Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith))
  have hclosure (x : G.limit.carrier.carrier) (hx : x ∈ K) :
      closure (g.ball x R) ⊆ bkl := by
    rw [← g.toMetricSpace_ball]
    intro y hy
    have hyd : dist y x ≤ R :=
      closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall hy
    have hxd : dist x G.limit.base < A := hKA hx
    change dist y G.limit.base ≤ A + R
    exact (dist_triangle y x G.limit.base).trans (by linarith)
  have cQ (x : G.limit.carrier.carrier) :
      g.ball x (2 * r) ⊆ closure (g.ball x R) := by
    rw [← g.toMetricSpace_ball, ← g.toMetricSpace_ball]
    exact (Metric.ball_subset_ball (by dsimp [R]; linarith)).trans subset_closure
  refine ⟨bkl, aeB, hKK, ?_⟩
  filter_upwards [pPL G ht aeB
    (by norm_num : (0 : ℝ) < 1 / 2)] with k hk
  obtain ⟨htk, hsource, yJ⟩ := hk
  let e := bQa G k t htk
  let h := ac3 ((S.flow (G.subsequence k)).metric
    ((S.base (G.subsequence k)).1 + t / S.scale (G.subsequence k)))
    (S.scale (G.subsequence k)) (S.aez (G.subsequence k))
  have he : Qj (𝓡 3) (𝓡 3) ∞ e e.source :=
    (jVP G k t htk).1
  have hei : ∀ y ∈ e.target, ContMDiffAt (𝓡 3) (𝓡 3) ∞ e.symm y :=
    fun y hy => ((jVP G k t htk).2 y hy).contMDiffAt
      (e.open_target.mem_nhds hy)
  have cy6 : e.MDifferentiable (𝓡 3) (𝓡 3) :=
    ⟨he.mdifferentiableOn (by simp), fun y hy =>
      ((hei                    y hy).mdifferentiableAt (by simp)).mdifferentiableWithinAt⟩
  have hnorm (z : G.limit.carrier.carrier) (hz : z ∈ bkl)
      (v : Qd (𝓡 3) z) :
      g.cV z v ≤ 2 * h.cV (e z)
        (mfderiv (𝓡 3) (𝓡 3) e z v) := by
    apply xTm
    dsimp only [h]
    rw [a0l]
    change |(G.embedding k).abL t htk z v v -
      (G.limit.flow.metric t).inner z v v| ≤ _
    exact yJ z hz v
  refine ⟨htk, hsource, ?_⟩
  intro x hx
  have chN : closure (g.ball x R) ⊆ e.source := (hclosure x hx).trans hsource
  have hbound : ∀ y ∈ e '' closure (g.ball x R), ∀ v : Qd (𝓡 3) y,
      g.cV (e.symm y) (mfderiv (𝓡 3) (𝓡 3) e.symm y v) ≤
        2 * h.cV y v := by
    rintro y ⟨z, hz, rfl⟩ v
    have hleft := e.left_inv (chN hz)
    have wL := congrArg (fun A => A v)
      (cy6.comp_symm_deriv (e.map_source (chN hz)))
    simp only [ContinuousLinearMap.comp_apply] at wL
    rw [hleft] at wL
    have hh := hnorm z (hclosure x hx hz) (mfderiv (𝓡 3) (𝓡 3) e.symm (e z) v)
    erw [wL] at hh
    erw [hleft]
    exact hh
  have hcover := g.dcr h e x
    (r := r) hR (by norm_num : (0 : ℝ) < 2) (by dsimp [R]; linarith)
    (aeB.of_isClosed_subset isClosed_closure (hclosure x hx)) chN
    (fun y hy => (hei y hy).of_le (by simp)) hbound
  refine ⟨hcover, ?_⟩
  intro y hy
  obtain ⟨z, hz, rfl⟩ := hcover hy
  have eVD := hclosure x hx (cQ x hz)
  refine ⟨e.map_source (hsource eVD), ?_⟩
  rw [e.left_inv (hsource eVD)]
  exact eVD
end PoincareMT.M32
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M32
private theorem pPe
    {X : Type*} [Qc X] {f : ℝ → X} {a b : ℝ} {U : Set X}
    (hab : a ≤ b) (hf : Qt f (Icc a b)) (hmap : MapsTo f (Icc a b) U) :
    JoinedIn U (f a) (f b) := by
  have u7 : MapsTo (fun t : ℝ => a + (b - a) * t) (Icc (0 : ℝ) 1) (Icc a b) := by
    intro t ht
    constructor <;> nlinarith [ht.1, ht.2]
  apply JoinedIn.ofLine
    (hf.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn u7)
    (by simp) (by simp)
  rintro _ ⟨t, ht, rfl⟩
  exact hmap (u7 ht)
private theorem pPf
    {X : Type*} [MetricSpace X] [ProperSpace X] [LocallyPathConnectedSpace X]
    {p x : X} {B : ℝ} (hx : B < dist x p) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ IsPathConnected V ∧
      Qh (closure V) ∧ closure V ⊆ (Metric.closedBall p B)ᶜ := by
  let r := (dist x p - B) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  let V := pathComponentIn (Metric.ball x r) x
  have apn : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  have hclosure : closure V ⊆ Metric.closedBall x r :=
    closure_minimal (pathComponentIn_subset.trans Metric.ball_subset_closedBall)
      Metric.isClosed_closedBall
  refine ⟨V, Metric.isOpen_ball.pathComponentIn x, mem_pathComponentIn_self apn,
    isPathConnected_pathComponentIn apn,
    (isCompact_closedBall x r).of_isClosed_subset isClosed_closure hclosure, ?_⟩
  intro y hy hK
  have iJ : dist y x ≤ r := hclosure hy
  have lU : dist y p ≤ B := hK
  have htri := dist_triangle x y p
  rw [dist_comm x y] at htri
  dsimp [r] at iJ
  linarith
private theorem xR9
    {X Y : Type*} [MetricSpace X] [Qc Y]
    (e : Qb X Y) {Sigma : Set Y} {p : X}
    {a b B T : ℝ} {arc : ℝ → X}
    (hc : Qm arc) (hsource : ∀ t, arc t ∈ e.source)
    (hdist : ∀ s ∈ Icc (-a) b, ∀ t ∈ Icc (-a) b,
      dist (arc s) (arc t) = |s - t|)
    (axB : dist (arc 0) p ≤ B)
    (aHl : ∀ x ∈ e.source, e x ∈ Sigma → dist x p ≤ B)
    (hnot : ¬ JoinedIn Sigmaᶜ (e (arc (-a))) (e (arc b)))
    (hB : 0 ≤ B) (hT : 2 * B + 1 < T) (ha : T ≤ a) (hb : T ≤ b) :
    ¬ JoinedIn Sigmaᶜ (e (arc (-T))) (e (arc T)) := by
  have aIi : 0 < T := by linarith
  have hzero : (0 : ℝ) ∈ Icc (-a) b := ⟨by linarith, by linarith⟩
  have afe : Qm (fun t => e (arc t)) :=
    e.continuousOn.comp_continuous hc hsource
  have kO (t : ℝ) (ht : t ∈ Icc (-a) b) (htail : T ≤ |t|) :
      e (arc t) ∉ Sigma := by
    intro h
    have hd := hdist t ht 0 hzero
    rw [sub_zero] at hd
    have htri := dist_triangle (arc t) p (arc 0)
    rw [dist_comm p (arc 0), hd] at htri
    have hbound := aHl (arc t) (hsource t) h
    linarith
  have hleft : JoinedIn Sigmaᶜ (e (arc (-a))) (e (arc (-T))) := by
    apply pPe (by linarith) afe.continuousOn
    intro t ht
    apply kO t ⟨ht.1, by linarith [ht.2]⟩
    rw [abs_of_nonpos (by linarith [ht.2])]
    linarith [ht.2]
  have hright : JoinedIn Sigmaᶜ (e (arc T)) (e (arc b)) := by
    apply pPe hb afe.continuousOn
    intro t ht
    apply kO t ⟨by linarith [ht.1], ht.2⟩
    rw [abs_of_nonneg (by linarith [ht.1])]
    exact ht.1
  exact fun h => hnot ((hleft.trans h).trans hright)
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
theorem pPg
    {S : aew.{u}} {J : Set ℝ}
    (G : ab9 S J)
    (Sigma : ∀ n, Set ((S.flow n).slice (S.base n).1).carrier)
    {D R₀ : ℝ} (hD : 0 < D)
    (aUT : ∀ᶠ n in atTop, Sigma n ⊆ S.aj2 n D) (hR₀ : 0 ≤ R₀)
    (aYz : ∀ R : ℝ, R₀ < R → ∀ᶠ n in atTop, ∃ b63 cb5,
      b63 ∈ S.aj2 n (2 * R) \ S.aj2 n R ∧
      cb5 ∈ S.aj2 n (2 * R) \ S.aj2 n R ∧
      ¬ JoinedIn (Sigma n)ᶜ b63 cb5) :
    let B := 2 * D + 1
    let K := {x : G.limit.carrier.carrier |
      (G.limit.flow.metric 0).edist G.limit.base x ≤ ENNReal.ofReal B}
    IsCompact K ∧ ∃ gamma : ℝ → G.limit.carrier.carrier,
      Continuous gamma ∧
      (∀ s t, (G.limit.flow.metric 0).edist (gamma s) (gamma t) =
        ENNReal.ofReal |s - t|) ∧
      (G.limit.flow.metric 0).edist G.limit.base (gamma 0) ≤ ENNReal.ofReal B ∧
      ∀ T : ℝ, 2 * B + 1 < T →
        gamma (-T) ∈ Kᶜ ∧ gamma T ∈ Kᶜ ∧ ¬ JoinedIn Kᶜ (gamma (-T)) (gamma T) := by
  classical
  let g := G.limit.flow.metric 0
  let p := G.limit.base
  let B := 2 * D + 1
  have hB : 0 < B := by dsimp [B]; linarith
  let : ConnectedSpace G.limit.carrier.carrier := G.limit.connectedSpace
  let : MetricSpace G.limit.carrier.carrier := g.toMetricSpace
  let : ProperSpace G.limit.carrier.carrier :=
    g.a0j (G.limit.complete 0 G.limit.zero_mem)
  let : LocallyPathConnectedSpace G.limit.carrier.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) G.limit.carrier.carrier
  let R (j : ℕ) := 4 * ((j : ℝ) + B + R₀ + 2)
  have hR (j : ℕ) : 2 * (2 * D + 1 + 1) < R j := by
    dsimp [R, B]
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have ddM (j : ℕ) : R₀ < R j := by
    dsimp [R, B]
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have ko (j : ℕ) := xR5
    G Sigma hD aUT (hR j) (aYz (R j) (ddM j))
  choose index hindex using fun j => ((eventually_ge_atTop j).and (ko j)).exists
  choose a b arc ha hb hc hsource hcenter _hcenterS hdist _hleft _hright hnot aHl
    using fun j => (hindex j).2
  have xSa : Tendsto index atTop atTop :=
    tendsto_atTop_mono (fun j => (hindex j).1) tendsto_id
  let radius (j : ℕ) := R j / 2 - B
  have ha' (j : ℕ) : radius j ≤ a j := ha j
  have hb' (j : ℕ) : radius j ≤ b j := hb j
  have aao : Tendsto radius atTop atTop := by
    apply tendsto_atTop_mono (f := fun j : ℕ => (j : ℝ)) _ tendsto_natCast_atTop_atTop
    intro j
    dsimp [radius, R, B]
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have axB (j : ℕ) : dist (arc j 0) p ≤ B := by
    have h := hcenter j
    change arc j 0 ∈ g.ball p (2 * D) at h
    rw [← g.toMetricSpace_ball] at h
    change dist (arc j 0) p < 2 * D at h
    change dist (arc j 0) p ≤ 2 * D + 1
    linarith
  have be0 (j : ℕ) (s : ℝ) (hs : s ∈ Icc (-(a j)) (b j))
      (t : ℝ) (ht : t ∈ Icc (-(a j)) (b j)) :
      dist (arc j s) (arc j t) = |s - t| := by
    have h := hdist j s hs t ht
    change edist (arc j s) (arc j t) = ENNReal.ofReal |s - t| at h
    have h' := congrArg ENNReal.toReal h
    simpa only [edist_dist, ENNReal.toReal_ofReal dist_nonneg,
      ENNReal.toReal_ofReal (abs_nonneg _)] using h'
  obtain ⟨gamma, kN, axj, djy⟩ :=
    xSb axB aao
      (fun j s t hs ht => be0 j s
        ⟨(neg_le_neg (ha' j)).trans (abs_le.mp hs).1, (abs_le.mp hs).2.trans (hb' j)⟩ t
        ⟨(neg_le_neg (ha' j)).trans (abs_le.mp ht).1, (abs_le.mp ht).2.trans (hb' j)⟩)
  have pPh (j : ℕ) (x : G.limit.carrier.carrier)
      (hx : x ∈ (aYe G (index j)).source)
      (hxS : aYe G (index j) x ∈ Sigma (G.subsequence (index j))) :
      dist x p ≤ B := by
    have h := aHl j x hx hxS
    change x ∈ g.ball p (2 * D) at h
    rw [← g.toMetricSpace_ball] at h
    change dist x p < 2 * D at h
    change dist x p ≤ 2 * D + 1
    linarith
  dsimp only
  rw [← g.toMetricSpace_closedBall p (show 0 ≤ 2 * D + 1 from hB.le)]
  let K := Metric.closedBall p B
  refine ⟨isCompact_closedBall p B, gamma, kN.continuous, ?_, ?_, ?_⟩
  · intro s t
    change edist (gamma s) (gamma t) = _
    rw [kN.edist_eq, edist_dist, Real.dist_eq]
  · change edist p (gamma 0) ≤ ENNReal.ofReal B
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (by simpa only [dist_comm] using axj)
  · intro T hT
    have aIi : 0 < T := by linarith
    have acH (t : ℝ) (ht : |t| = T) : B < dist (gamma t) p := by
      have hd : dist (gamma t) (gamma 0) = T := by
        simpa only [Real.dist_eq, sub_zero, ht] using kN.dist_eq t 0
      have htri := dist_triangle (gamma t) p (gamma 0)
      rw [dist_comm p (gamma 0), hd] at htri
      linarith
    have pPi := acH (-T) (by rw [abs_neg, abs_of_pos aIi])
    have pPj := acH T (abs_of_pos aIi)
    refine ⟨not_le.mpr pPi, not_le.mpr pPj, ?_⟩
    intro c21
    obtain ⟨l25, xSc, pPk, xSd, xSe, xSf⟩ :=
      pPf pPi
    obtain ⟨l26, xSg, pPl, xSh, xSi, xSj⟩ :=
      pPf pPj
    let beta := c21.somePath
    let Q := (closure l25 ∪ range beta) ∪ closure l26
    have bGq : IsCompact Q :=
      (xSe.union (isCompact_range beta.continuous)).union xSi
    have iyz : Q ⊆ Kᶜ := by
      rintro x ((hx | ⟨t, rfl⟩) | hx)
      · exact xSf hx
      · exact c21.somePath_mem t
      · exact xSj hx
    obtain ⟨stage, agz⟩ := dFt G bGq
    have hdomain : ∀ᶠ j in atTop, Q ⊆ (aYe G (index j)).source := by
      filter_upwards [xSa.eventually (eventually_ge_atTop stage)] with j hj
      rw [eVB]
      exact agz.trans (G.exhaustion.avu hj)
    have xSk : ∀ᶠ j in (hyperfilter ℕ : Filter ℕ), arc j (-T) ∈ l25 :=
      (djy (-T)).eventually (xSc.mem_nhds pPk)
    have xSl : ∀ᶠ j in (hyperfilter ℕ : Filter ℕ), arc j T ∈ l26 :=
      (djy T).eventually (xSg.mem_nhds pPl)
    have adX : ∀ᶠ j in (hyperfilter ℕ : Filter ℕ),
        Q ⊆ (aYe G (index j)).source ∧
        arc j (-T) ∈ l25 ∧ arc j T ∈ l26 ∧ T ≤ radius j := by
      filter_upwards [hdomain.filter_mono Nat.hyperfilter_le_atTop, xSk, xSl,
        (aao.eventually_ge_atTop T).filter_mono Nat.hyperfilter_le_atTop]
        with j hj hneg hpos hrad
      exact ⟨hj, hneg, hpos, hrad⟩
    obtain ⟨j, pPm, xSm, xSn, gxO⟩ := adX.exists
    let e : OpenPartialHomeomorph G.limit.carrier.carrier
        ((S.flow (G.subsequence (index j))).slice
          (S.base (G.subsequence (index j))).1).carrier :=
      aYe G (index j)
    have xSo := xR9 e (hc j) (hsource j)
      (be0 j) (axB j) (pPh j) (hnot j) hB.le hT
      (gxO.trans (ha' j)) (gxO.trans (hb' j))
    have xSp : JoinedIn Q (arc j (-T)) (gamma (-T)) :=
      (xSd.joinedIn _ xSm _ pPk).mono
        (fun x hx => Or.inl (Or.inl (subset_closure hx)))
    have aam : JoinedIn Q (gamma (-T)) (gamma T) :=
      ⟨beta, fun t => Or.inl (Or.inr (mem_range_self t))⟩
    have xSq : JoinedIn Q (gamma T) (arc j T) :=
      (xSh.joinedIn _ pPl _ xSn).mono (fun x hx => Or.inr (subset_closure hx))
    have abf := ((xSp.trans aam).trans xSq).map_continuousOn
      (e.continuousOn.mono pPm)
    apply xSo
    apply abf.mono
    rintro y ⟨x, hx, rfl⟩ hxS
    exact iyz hx (pPh j x (pPm hx) hxS)
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 8
open Set Filter Manifold
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.zX
variable {M : Type u} [Qc M]
  [Qf (Qa ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] [Qq M] [Qu M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
def jWz (H : zX F T M) (q : M) :
    Set (Qa ℝ (Fin 3)) :=
  (extChartAt (𝓡 3) q).target ∩
    (extChartAt (𝓡 3) q).symm ⁻¹' H.reference.anV
theorem x1q (H : zX F T M)
    (g9 : kD.{u}) (q : M) : IsOpen (H.jWz q) :=
  (continuousOn_extChartAt_symm q).isOpen_inter_preimage (isOpen_extChartAt_target q)
    (H.l4B g9)
theorem x03
    (H : zX F T M) (g9 : kD.{u}) (q : M) :
    Ql ℝ ∞ (H.exX g9 q) (H.jWz q) ∧
      ∀ (m : ℕ) (K : Set (Qa ℝ (Fin 3))),
        Qh K → K ⊆ H.jWz q →
        TendstoUniformlyOn
          (fun t => iteratedFDeriv ℝ m
            ((H.reference.flow.metric t).c7 (extChartAt (𝓡 3) q).symm))
          (iteratedFDeriv ℝ m (H.exX g9 q)) (𝓝[<] T) K := by
  apply aho.pSE
    (H.x1q g9 q)
  · exact fun z hz => H.l42 g9 q hz.2
  · exact Eventually.of_forall fun t =>
      ((H.reference.flow.metric t).apf q).mono inter_subset_left
  · intro K hK hKU m
    have htarget : K ⊆ (extChartAt (𝓡 3) q).target := fun z hz => (hKU hz).1
    have hreg : (extChartAt (𝓡 3) q).symm '' K ⊆ H.reference.anV := by
      rintro _ ⟨z, hz, rfl⟩
      exact (hKU hz).2
    obtain ⟨s, _, hsT, hbound⟩ :=
      H.pSD g9 q hK htarget hreg
    obtain ⟨B, _, hB⟩ := hbound m
    refine ⟨B, ?_⟩
    filter_upwards [Ico_mem_nhdsLT hsT] with t ht
    exact hB t ht
end PoincareMT.zX
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.zX
open aaI aaI.Bootstrap
variable {M : Type u} [Qc M]
  [Qf (Qa ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] [Qq M] [Qu M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem x1j
    (H : zX F T M) (g9 : kD.{u})
    {q : M} (hq : q ∈ H.reference.anV) :
    ∃ s r : ℝ, H.reference.kQ < s ∧ s < T ∧ 0 < r ∧
      let c := extChartAt (𝓡 3) q
      Metric.closedBall (c q) r ⊆ c.target ∧
      c.symm '' Metric.closedBall (c q) r ⊆ H.reference.anV ∧
      ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ioo s T,
        ∀ z ∈ Metric.closedBall (c q) r,
          ‖iteratedFDeriv ℝ m (fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
            (H.reference.flow.metric p.1).c7 c.symm p.2) (t, z)‖ ≤ B := by
  obtain ⟨s₁, r, a, b, hs₁, x1k, hr, ha, _, htarget, hreg, hell, _⟩ :=
    H.pSB g9 hq
  let c := extChartAt (𝓡 3) q
  let A := Metric.closedBall (c q) r
  obtain ⟨s₂, _, x1l, ag1⟩ := H.pSD
    g9 q (isCompact_closedBall (c q) r) htarget hreg
  let s := max s₁ s₂
  have hs : H.reference.kQ < s := hs₁.trans_le (le_max_left _ _)
  have hsT : s < T := max_lt x1k x1l
  have ht₁ {t : ℝ} (ht : t ∈ Ioo s T) : t ∈ Ico s₁ T :=
    ⟨(le_max_left _ _).trans ht.1.le, ht.2⟩
  have ht₂ {t : ℝ} (ht : t ∈ Ioo s T) : t ∈ Ico s₂ T :=
    ⟨(le_max_right _ _).trans ht.1.le, ht.2⟩
  let G := Poincare.Geometry.bY.ad8.asr H.reference.flow
    (Ioo_subset_Ico_self : Ioo H.reference.kQ T ⊆ Ico H.reference.kQ T)
    ordConnected_Ioo ⟨s, ⟨hs, hsT⟩, (s + T) / 2,
      ⟨by linarith, by linarith⟩, by linarith⟩
  let E := EuclideanSpace ℝ (Fin 3)
  let f : ℝ × E → aaT 3 :=
    fun p => (H.reference.flow.metric p.1).c7 c.symm p.2
  let S := Ioo s T ×ˢ A
  have he : ContMDiffOn (𝓡 3) (𝓡 3) ∞ c.symm c.target := contMDiffOn_extChartAt_symm q
  have hi (z : E) (hz : z ∈ c.target) :
      (mfderiv (𝓡 3) (𝓡 3) c.symm z).IsInvertible :=
    Poincare.Manifold.VectorField.b4g hz
  have hf : ContDiffOn ℝ ∞ f (Ioo H.reference.kQ T ×ˢ c.target) :=
    G.cux isOpen_Ioo (isOpen_extChartAt_target q) he
  have hS : S ⊆ Ioo H.reference.kQ T ×ˢ c.target :=
    fun _ hz => ⟨⟨hs.trans hz.1.1, hz.1.2⟩, htarget hz.2⟩
  have hrange (z : ℝ × E) (hz : z ∈ Ioo H.reference.kQ T ×ˢ c.target) :
      ah6 2 f z ∈ boI 3 := by
    change ((aEy 3 (ah6 2 f z)).1).IsInvertible
    rw [aRi]
    exact (H.reference.flow.metric z.1).aVi
      (hi z.2 hz.2).injective
  have aoC (z : ℝ × E) (hz : z ∈ Ioo H.reference.kQ T ×ˢ c.target) :
      deriv (fun t => f (t, z.2)) z.1 = a0J 3 (ah6 2 f z) := by
    rw [a0J, Function.comp_apply, aRi]
    exact dRe G
      isOpen_Ioo (isOpen_extChartAt_target q) he hi hz.1 hz.2
  have hall (k : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ S, ∀ j ≤ k,
      ‖iteratedFDeriv ℝ j (fun x => f (z.1, x)) z.2‖ ≤ B := by
    induction k with
    | zero =>
      obtain ⟨B, hB, hb⟩ := ag1 0
      refine ⟨B, hB, ?_⟩
      intro z hz j hj
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst j
      exact hb z.1 (ht₂ hz.1) z.2 hz.2
    | succ k ih =>
      obtain ⟨B, hB, hb⟩ := ih
      obtain ⟨C, hC, hc⟩ := ag1 (k + 1)
      refine ⟨max B C, le_max_of_le_left hB, ?_⟩
      intro z hz j hj
      rcases Nat.eq_or_lt_of_le hj with rfl | hj
      · exact (hc z.1 (ht₂ hz.1) z.2 hz.2).trans (le_max_right _ _)
      · exact (hb z hz j (by omega)).trans (le_max_left _ _)
  have fCf (j : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ _w : Unit in pure (),
      ∀ z ∈ S, ‖iteratedFDeriv ℝ j (fun x => f (z.1, x)) z.2‖ ≤ B := by
    obtain ⟨B, hB, hb⟩ := hall j
    exact ⟨B, hB, Eventually.of_forall (fun _ z hz => hb z hz j le_rfl)⟩
  have hcompact (j : ℕ) : ∃ K : Set (Jet E (aaT 3) (2 + j)),
      IsCompact K ∧ K ⊆ (aR2 2 j) ⁻¹' boI 3 ∧
      ∀ᶠ _w : Unit in pure (), MapsTo (ah6 (2 + j) f) S K := by
    obtain ⟨B, hB, hb⟩ := hall (2 + j)
    obtain ⟨K, hK, hKU, agg⟩ := da7 3 j ha B
    refine ⟨K, hK, hKU, Eventually.of_forall (fun _ z hz => ?_)⟩
    apply agg
    · exact (pi_norm_le_iff_of_nonneg hB).mpr (fun d => hb z hz d (by omega))
    · intro v
      exact (hell z.1 (ht₁ hz.1) z.2 hz.2 v).1
  refine ⟨s, r, hs, hsT, hr, htarget, hreg, ?_⟩
  intro m
  obtain ⟨B, hB, hb⟩ := eqP (pure ())
    (bAv 3) (bIO 3)
    (fun _ : Unit => f) (fun _ => Ioo H.reference.kQ T)
    (fun _ => c.target) (fun _ => S) (fun _ => hf)
    (fun _ => isOpen_Ioo) (fun _ => isOpen_extChartAt_target q)
    (fun _ => hS) (fun _ => hrange) (fun _ => aoC) fCf hcompact m
  exact ⟨B, hB, fun t ht z hz => (eventually_pure.mp hb) (t, z) ⟨ht, hz⟩⟩
end PoincareMT.zX
end
section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 8
open Set Filter Manifold
open scoped Manifold ContDiff Bundle Topology
universe u
noncomputable section
namespace PoincareMT.zX
variable {M : Type u} [Qc M]
  [Qf (Qa ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] [Qq M] [Qu M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
def aej (H : zX F T M)
    (g9 : kD.{u}) : TopologicalSpace.Opens M :=
  ⟨H.reference.anV, H.l4B g9⟩
def l4Y (H : zX F T M)
    (g9 : kD.{u}) (x : H.aej g9) :
    Qd (𝓡 3) x →L[ℝ] Qd (𝓡 3) x →L[ℝ] ℝ :=
  H.cvf g9 x.property
theorem jWx
    (H : zX F T M) (g9 : kD.{u})
    (q : H.aej g9) :
    (extChartAt (𝓡 3) q).target ⊆ (extChartAt (𝓡 3) (q : M)).target := by
  intro z hz
  exact ⟨hz.1, (chartAt (Qa ℝ (Fin 3)) (q : M)).subtypeRestr_target_subset
    ⟨q⟩ hz.2⟩
theorem izs
    (H : zX F T M) (g9 : kD.{u})
    (q : H.aej g9) {z : Qa ℝ (Fin 3)}
    (hz : z ∈ (extChartAt (𝓡 3) q).target) :
    (extChartAt (𝓡 3) (q : M)).symm z =
      ((extChartAt (𝓡 3) q).symm z : M) :=
  (chartAt (Qa ℝ (Fin 3)) (q : M)).subtypeRestr_symm_eqOn ⟨q⟩ hz.2
theorem jWy
    (H : zX F T M) (g9 : kD.{u})
    (q : H.aej g9) {z : Qa ℝ (Fin 3)}
    (hz : z ∈ (extChartAt (𝓡 3) q).target) :
    mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) (q : M)).symm z =
      mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm z := by
  have iJ : (fun y => (extChartAt (𝓡 3) (q : M)).symm y) =ᶠ[𝓝 z]
      (fun y => ((extChartAt (𝓡 3) q).symm y : M)) :=
    Filter.eventuallyEq_of_mem ((isOpen_extChartAt_target q).mem_nhds hz)
      (fun _ hy => H.izs g9 q hy)
  have hdiff := mfderiv_comp z
    (Poincare.Geometry.Manifold.ahV.gks
      (I := 𝓡 3) (H.aej g9) ((extChartAt (𝓡 3) q).symm z)).mdifferentiableAt
    (((contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
      ((isOpen_extChartAt_target q).mem_nhds hz)).mdifferentiableAt (by simp))
  rw [Poincare.Geometry.Manifold.ahV.a6g] at hdiff
  rw [iJ.mfderiv_eq]
  ext v
  exact congrArg (fun A => A v) hdiff
theorem l4Z
    (H : zX F T M) (g9 : kD.{u})
    (q : H.aej g9) :
    aho.gJb (H.l4Y g9) q
      =ᶠ[𝓟 (extChartAt (𝓡 3) q).target] H.exX g9 q := by
  let c := extChartAt (𝓡 3) (q : M)
  let d := extChartAt (𝓡 3) q
  intro z hzt
  have hz := H.izs g9 q hzt
  have hreg : c.symm z ∈ H.reference.anV := by
    rw [hz]
    exact (d.symm z).property
  have hD := H.jWy g9 q hzt
  ext v w
  rw [H.pSu g9 (q : M) hreg v w]
  change H.cvf g9 (d.symm z).property
      (mfderiv (𝓡 3) (𝓡 3) d.symm z v) (mfderiv (𝓡 3) (𝓡 3) d.symm z w) =
    H.cvf g9 hreg
      (mfderiv (𝓡 3) (𝓡 3) c.symm z v) (mfderiv (𝓡 3) (𝓡 3) c.symm z w)
  rw [hD]
  congr 2
  have aeF {x y : M} (hx : x ∈ H.reference.anV)
      (hy : y ∈ H.reference.anV) (hxy : x = y) :
      HEq (H.cvf g9 hx) (H.cvf g9 hy) := by
    cases hxy
    rfl
  exact eq_of_heq (aeF _ _ hz.symm)
theorem x0S
    (H : zX F T M) (g9 : kD.{u})
    (q : H.aej g9) :
    ContDiffAt ℝ ∞
      (aho.gJb (H.l4Y g9) q)
      (extChartAt (𝓡 3) q q) :=
  (H.x0T g9 q.property).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (extChartAt_target_mem_nhds (I := 𝓡 3) q)
      (H.l4Z g9 q))
def awp (H : zX F T M)
    (g9 : kD.{u}) : RiemannianMetric 3 (H.aej g9) :=
  aho.x0U (H.l4Y g9)
    (fun x => H.xZT g9 x.property)
    (fun x => H.xZU g9 x.property)
    (H.x0S g9)
theorem x0P (H : zX F T M)
    (g9 : kD.{u}) (x : H.aej g9)
    (v w : Qd (𝓡 3) x) :
    (H.awp g9).inner x v w = H.cvf g9 x.property v w := rfl
end PoincareMT.zX
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD.brj
open aaI
variable {g0 : k5} (A : brj g0)
theorem lQC (k : ℕ) (t : ℝ) :
    Ql ℝ ∞ (A.coefficients k t) (bGe g0 k) := by
  intro x hx
  exact (((A.flow k).metric t).aii
    ((is6 g0 k).contMDiffAt
      ((dUg g0 k).mem_nhds hx))).contDiffWithinAt
theorem lQl (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 A.time)
    {x : cZ} (hx : x ∈ bGe g0 k) :
    ∃ (g : RiemannianMetric 3 cZ) (D : aO g),
      aax g.jd x = aax (A.coefficients k t) x ∧
        D.iQ x ≤ A.apC 0 := by
  obtain ⟨g, D, V, hV, hxV, hVU, heq⟩ := RiemannianMetric.aIZ
    (dUg g0 k) hx (A.coefficients k t)
    (A.lQC k t)
    (fun _ _ _ _ => ((A.flow k).metric t).symm _ _ _) (fun y hy v hv => by
      apply ((A.flow k).metric t).pos
      intro hz
      apply hv
      apply (jQv g0 k hy).injective
      rw [map_zero]
      convert! hz using 1)
  refine ⟨g, D, ?_, ?_⟩
  · apply dnM
    filter_upwards [hV.mem_nhds hxV] with y hy
    exact heq y hy
  · have hnorm := D.bj7 ((A.flow k).connection t)
      hV ((is6 g0 k).mono hVU)
      (fun y hy u v => congrArg (fun B => B u v) (heq y hy)) hxV
    rw [hnorm]
    exact A.itf k ht _
end PoincareMT.nD.brj
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD.brj
open aaI aaI.Bootstrap
variable {g0 : k5} (A : brj g0)
set_option synthInstance.maxHeartbeats 400000 in
theorem lQx (P : kD.{0})
    {K : Set cZ} (hK : Qh K) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k : ℕ in atTop, ∀ t ∈ Ioo 0 A.time,
      ∀ x ∈ K, x ∈ bGe g0 k →
        ‖iteratedFDeriv ℝ m
          (fun p : ℝ × cZ => A.coefficients k p.1 p.2) (t, x)‖ ≤ B := by
  let f := fun k (p : ℝ × cZ) => A.coefficients k p.1 p.2
  let S := fun k => Ioo 0 A.time ×ˢ (K ∩ bGe g0 k)
  have ag1 (j : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k : ℕ in atTop,
      ∀ z ∈ S k, ‖iteratedFDeriv ℝ j (fun x => f k (z.1, x)) z.2‖ ≤ B := by
    obtain ⟨B, hB, hbound⟩ := A.is8 P hK j
    exact ⟨B, zero_le_one.trans hB, Eventually.of_forall
      (fun k z hz => hbound j le_rfl k z.1 (Ioo_subset_Icc_self hz.1) z.2 hz.2.1 hz.2.2)⟩
  have hcompact (j : ℕ) :
      ∃ L : Set (Jet cZ (aaT 3) (2 + j)),
        Qh L ∧ L ⊆ (aR2 2 j) ⁻¹' boI 3 ∧
          ∀ᶠ k : ℕ in atTop, MapsTo (ah6 (2 + j) (f k)) (S k) L := by
    obtain ⟨L, hL, hLU, hrange⟩ := A.fVY P hK j
    exact ⟨L, hL, hLU, Eventually.of_forall
      (fun k z hz => hrange k z.1 (Ioo_subset_Icc_self hz.1) z.2 hz.2.1 hz.2.2)⟩
  obtain ⟨B, hB, hbound⟩ := eqP atTop
    (bAv 3) (bIO 3)
    f (fun _ => Ioo 0 A.time) (bGe g0) S
    (A.ebO) (fun _ => isOpen_Ioo)
    (dUg g0) (fun _ _ hz => ⟨hz.1, hz.2.2⟩)
    (fun k z hz => A.dp4 k z.1 hz.2)
    (fun k z hz => A.ebM k hz.1 hz.2) ag1 hcompact m
  refine ⟨B, hB, hbound.mono ?_⟩
  intro k hk t ht x hx hsource
  exact hk (t, x) ⟨ht, hx, hsource⟩
end PoincareMT.nD.brj
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD.brk
open aaI
variable {aEB : RiemannianMetric 3 cZ} {aCD : ℕ → Type}
  [∀ k, Qc (aCD k)] [∀ k, Qf cZ (aCD k)]
  [∀ k, Qg (𝓡 3) ∞ (aCD k)] (A : brk aEB aCD)
def dc6 (i : ℕ) : Set (ℝ × cZ) :=
  Ioo 0 A.time ×ˢ Metric.ball 0 ((i : ℝ) + 1)
theorem iti (i : ℕ) : IsOpen (A.dc6 i) :=
  isOpen_Ioo.prod Metric.isOpen_ball
set_option synthInstance.maxHeartbeats 400000 in
theorem lQD (P : kD.{0}) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ F : ℕ → ℝ × cZ → aaT 3,
        (∀ i, Ql ℝ ∞ (F i) (A.dc6 i)) ∧
          ∀ i m K, Qh K → K ⊆ A.dc6 i →
            TendstoUniformlyOn
              (fun k => iteratedFDeriv ℝ m
                (fun p : ℝ × cZ => A.coefficients (σ k) p.1 p.2))
              (iteratedFDeriv ℝ m (F i)) atTop K := by
  classical
  have htail (i : ℕ) : ∃ N : ℕ, ∀ k ≥ N,
      Metric.closedBall (0 : cZ) ((i : ℝ) + 1) ⊆ A.source k :=
    eventually_atTop.mp (A.ewA _ (isCompact_closedBall _ _))
  choose N hN using htail
  let f : ℕ → ℕ → ℝ × cZ → aaT 3 :=
    fun i k p => A.coefficients (max k (N i)) p.1 p.2
  have hsource (i k : ℕ) {x : cZ}
      (hx : x ∈ Metric.ball 0 ((i : ℝ) + 1)) :
      x ∈ A.source (max k (N i)) :=
    hN i _ (le_max_right _ _) (Metric.ball_subset_closedBall hx)
  have hf (i k : ℕ) : Ql ℝ ∞ (f i k) (A.dc6 i) :=
    (A.ebO (max k (N i))).mono
      (fun _ hp => ⟨hp.1, hsource i k hp.2⟩)
  have hb (i : ℕ) (K : Set (ℝ × cZ)) (hK : Qh K)
      (hKU : K ⊆ A.dc6 i) (m : ℕ) :
      ∃ B : ℝ, ∀ᶠ k : ℕ in atTop, ∀ p ∈ K, ‖iteratedFDeriv ℝ m (f i k) p‖ ≤ B := by
    obtain ⟨B, _hB, hbound⟩ := A.lQx P
      (hK.image continuous_snd) m
    refine ⟨B, ?_⟩
    filter_upwards [hbound, eventually_ge_atTop (N i)] with k hk hki p hp
    have hs : p.2 ∈ A.source k :=
      hN i k hki (Metric.ball_subset_closedBall (hKU hp).2)
    simpa only [f, max_eq_left hki] using
      hk p.1 (hKU hp).1 p.2 (mem_image_of_mem Prod.snd hp) hs
  obtain ⟨σ, hσ, F, hF, hconv⟩ :=
    Poincare.Analysis.Calculus.dPG
      (E := fun _ => ℝ × cZ) (F := fun _ => aaT 3)
      (A.iti) f hf hb
  refine ⟨σ, hσ, F, hF, ?_⟩
  intro i m K hK hKU
  apply (hconv i m K hK hKU).congr
  filter_upwards [hσ.tendsto_atTop.eventually (eventually_ge_atTop (N i))] with k hk
  intro p _hp
  simp only [f, max_eq_left hk]
end PoincareMT.nD.brk
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology NNReal
namespace PoincareMT
theorem RiemannianMetric.irS {n : ℕ}
    (g : RiemannianMetric n (Qa ℝ (Fin n))) :
    g.c7 id = g.jd := by
  ext x u v
  change g.inner x (mfderiv (𝓡 n) (𝓡 n) id x u)
    (mfderiv (𝓡 n) (𝓡 n) id x v) = g.inner x u v
  rw [mfderiv_id]
  rfl
namespace nD
theorem w04
    (P : kD.{0})
    {g0 : k5} (E0 : aHV g0)
    (F : ao0 g0) {S B : ℝ} (hS : 0 < S)
    (hSF : S ≤ F.lifetime) (hB : 0 < B)
    (kL : ∀ t ∈ Ico 0 S, ∀ x : cZ,
      (F.flow.connection t).iQ x ≤ B)
    {K : Set cZ} (hK : Qh K) (m : ℕ) :
    ∃ D : ℝ≥0, ∀ {U : Set cZ}, IsOpen U →
      ∀ {e : cZ → cZ}, Qj (𝓡 3) (𝓡 3) ∞ e U →
      (∀ x ∈ U, (mfderiv (𝓡 3) (𝓡 3) e x).IsInvertible) →
      (∀ x ∈ U, ∀ u v : Qd (𝓡 3) x, g0.metric.inner x u v =
        g0.metric.inner (e x) (mfderiv (𝓡 3) (𝓡 3) e x u)
          (mfderiv (𝓡 3) (𝓡 3) e x v)) →
      ∀ x ∈ K, x ∈ U → LipschitzOnWith D
        (fun t => iteratedFDeriv ℝ m ((F.flow.metric t).c7 e) x)
        (Ico 0 S) := by
  obtain ⟨D, hD, hbound⟩ := w03
    P E0 F hS hSF hB kL hK m
  refine ⟨⟨D, hD⟩, ?_⟩
  intro U hU e he hinv d7 x hx hxU
  have hsub : Ico 0 S ⊆ Ico 0 F.lifetime := fun _ ht => ⟨ht.1, ht.2.trans_le hSF⟩
  have hcoeff := F.flow.smooth.eTW hU he
  have aox : Ql ℝ ∞
      (fun p : ℝ × cZ =>
        iteratedFDeriv ℝ m ((F.flow.metric p.1).c7 e) p.2)
      (Ico 0 S ×ˢ U) :=
    (hcoeff.c2C hU m).mono (prod_mono hsub (Subset.refl U))
  apply wYs hD
  · apply aox.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
    exact fun _ ht => ⟨ht, hxU⟩
  · intro t ht
    have hreg := aox.mono (prod_mono Ioo_subset_Ico_self (Subset.refl U))
    have hat := hreg.contDiffAt (x := (t, x)) ((isOpen_Ioo.prod hU).mem_nhds ⟨ht, hxU⟩)
    exact (hat.comp t (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  · exact fun t ht => hbound hU he hinv d7 t ht x hx hxU
theorem pxc
    (P : kD.{0})
    {g0 : k5} (E0 : aHV g0)
    (F : ao0 g0) {S B : ℝ} (hS : 0 < S)
    (hSF : S ≤ F.lifetime) (hB : 0 < B)
    (kL : ∀ t ∈ Ico 0 S, ∀ x : cZ,
      (F.flow.connection t).iQ x ≤ B)
    {K : Set cZ} (hK : Qh K) (m : ℕ) :
    ∃ D : ℝ≥0, ∀ x ∈ K, LipschitzOnWith D
      (fun t => iteratedFDeriv ℝ m (F.flow.metric t).jd x) (Ico 0 S) := by
  obtain ⟨D, hD⟩ := w04
    P E0 F hS hSF hB kL hK m
  refine ⟨D, ?_⟩
  intro x hx
  have hinv (y : cZ) (_hy : y ∈ (univ : Set cZ)) :
      (mfderiv (𝓡 3) (𝓡 3) id y).IsInvertible := by
    rw [mfderiv_id]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  have d7 (y : cZ) (_hy : y ∈ (univ : Set cZ))
      (u v : Qd (𝓡 3) y) : g0.metric.inner y u v =
      g0.metric.inner (id y) (mfderiv (𝓡 3) (𝓡 3) id y u)
        (mfderiv (𝓡 3) (𝓡 3) id y v) := by
    simp only [id_eq, mfderiv_id, ContinuousLinearMap.id_apply]
  simpa only [RiemannianMetric.irS] using
    hD isOpen_univ contMDiffOn_id hinv d7 x hx (mem_univ x)
theorem w05
    (P : kD.{0})
    {g0 : k5} (E0 : aHV g0)
    (F : ao0 g0) {S B : ℝ} (hS : 0 < S)
    (hSF : S ≤ F.lifetime) (hB : 0 < B)
    (kL : ∀ t ∈ Ico 0 S, ∀ x : cZ,
      (F.flow.connection t).iQ x ≤ B)
    (m : ℕ) (x : cZ) :
    ∃ z : cZ [×m]→L[ℝ] aaI.aaT 3,
      Tendsto (fun t => iteratedFDeriv ℝ m (F.flow.metric t).jd x)
        (𝓝[<] S) (𝓝 z) := by
  obtain ⟨D, hD⟩ := pxc P E0 F
    hS hSF hB kL (isCompact_singleton (x := x)) m
  obtain ⟨z, hz, _hmod⟩ := (hD x (mem_singleton x)).pwe hS
  exact ⟨z, hz⟩
end nD
end PoincareMT
end
section
open Set
namespace PoincareMT.nD
theorem wZU (P : kD.{0})
    {g0 : k5} (E0 : aHV g0)
    (F : ao0 g0) :
    F.lifetime ≤ 3 / (2 * E0.bDf⁻¹) := by
  let a := E0.bDf⁻¹
  have ha : 0 < a := inv_pos.mpr E0.cJv
  let B := 3 / (2 * a)
  have hB : 0 < B := div_pos (by norm_num) (mul_pos (by norm_num) ha)
  by_contra hno
  have hBF : B < F.lifetime := lt_of_not_ge hno
  obtain ⟨K, hK, kL⟩ := F.bf1 B hB.le hBF
  let M := 9 * K
  have hM : 0 ≤ M := mul_nonneg (by norm_num) hK
  have hden : 0 < a + M + 1 := by positivity
  let t := B * (M + 1) / (a + M + 1)
  have ht : 0 < t := div_pos (mul_pos hB (by positivity)) hden
  have htB : t < B := by
    apply (div_lt_iff₀ hden).mpr
    exact mul_lt_mul_of_pos_left (by linarith) hB
  have hcancel : (2 * a / 3) * B = 1 := by
    dsimp [B]
    field_simp
  have cQ : (2 * a / 3) * t < 1 := by
    exact (mul_lt_mul_of_pos_left htB (by positivity)).trans_eq hcancel
  have wZV : 1 - (2 * a / 3) * t = a / (a + M + 1) := by
    dsimp only [t, B]
    field_simp [ne_of_gt ha, ne_of_gt hden]
    ring
  have hvalue : a / (1 - (2 * a / 3) * t) = a + M + 1 := by
    rw [wZV]
    field_simp [ne_of_gt ha]
  have hcomp := wZW P E0 F ha ht (htB.trans hBF)
    cQ (fun x => (E0.fUs x).1) t ⟨ht.le, le_rfl⟩ 0
  rw [hvalue] at hcomp
  have hscalar := M10.cS3 (F.flow.metric t) (F.flow.connection t) 0
  norm_num only [Nat.cast_ofNat, show (3 : ℝ) ^ 2 = 9 by norm_num] at hscalar
  have j4 : (F.flow.connection t).aF 0 ≤ M :=
    (le_abs_self _).trans (hscalar.trans (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (kL t ⟨ht.le, htB.le⟩ 0)) (by norm_num)))
  linarith
end PoincareMT.nD
end
section
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.nD
open M04
theorem wNz (g0 : k5) :
    0 < cuQ g0.connection 0 := by
  let : Bundle.RiemannianBundle (Qd (𝓡 3) : cZ → Type _) :=
    ⟨g0.metric.toRiemannianMetric⟩
  obtain ⟨r, hr, htip⟩ := g0.gEB
  have hball : (0 : cZ) ∈ g0.metric.ball 0 r := by
    change Manifold.riemannianEDist (𝓡 3) (0 : cZ) 0 < ENNReal.ofReal r
    rw [Manifold.riemannianEDist_self]
    exact ENNReal.ofReal_pos.mpr hr
  have hbar (u v : Qd (𝓡 3) (0 : cZ)) :
      (1 / 4 : ℝ) * aj1 g0.metric 0 u v ≤
        g0.connection.jW 0 u v u v := by
    apply lMO g0.connection 0
      (LinearMap.id : Qd (𝓡 3) (0 : cZ) →ₗ[ℝ]
        Qd (𝓡 3) (0 : cZ)) Function.surjective_id
    intro p q hp hq hpq
    have hpp : g0.metric.inner 0 p p = 1 := by
      change inner ℝ p p = 1
      rw [real_inner_self_eq_norm_sq, hp, one_pow]
    have hqq : g0.metric.inner 0 q q = 1 := by
      change inner ℝ q q = 1
      rw [real_inner_self_eq_norm_sq, hq, one_pow]
    have hpq' : g0.metric.inner 0 p q = 0 := hpq
    have ho : aO.afl g0.metric 0 p q := ⟨hpp, hqq, hpq'⟩
    have h := htip 0 hball p q ho
    simp only [aO.oH, hpp, hqq, hpq', one_mul,
      zero_pow (by norm_num : 2 ≠ 0), sub_zero, div_one] at h
    simpa only [LinearMap.id_apply, aj1, hpp, hqq, hpq', one_mul,
      zero_pow (by norm_num : 2 ≠ 0), sub_zero, mul_one] using h.ge
  have asM : (1 / 4 : ℝ) ≤ cuQ g0.connection 0 := by
    apply lMP
    intro p hp
    exact (le_div_iff₀ (cAr g0.metric 0 p.1 p.2
      (gFj hp))).mpr (hbar p.1 p.2)
  exact lt_of_lt_of_le (by norm_num) asM
theorem wNo (P : kD.{0})
    {g0 : k5} (E0 : aHV g0)
    (F : ao0 g0) :
    ∀ t ∈ Ioo 0 F.lifetime, pn1 (F.flow.connection t) := by
  have hpair : (⟨F.flow.metric 0, F.flow.connection 0⟩ :
      Σ g : RiemannianMetric 3 cZ, aO g) =
        ⟨g0.metric, g0.connection⟩ :=
    Sigma.mk.inj_iff.mpr ⟨F.aPW, F.b6J⟩
  have hzero : 0 < cuQ (F.flow.connection 0) 0 := by
    have heq := congrArg (fun p : Σ g : RiemannianMetric 3 cZ,
      aO g => cuQ p.2 0) hpair
    rw [heq]
    exact wNz g0
  intro t ht
  have hJ : Icc 0 t ⊆ Ico 0 F.lifetime := fun _ hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hpos := wNA ht.1 F.flow hJ
    (fun s hs => fU0 P E0 F s (hJ hs)) 0 hzero
  intro x u v ho
  have h := gwP (F.flow.connection t) x
    (cuQ (F.flow.connection t) x)
    (fun p hp => prH (F.flow.connection t) x p hp) u v
  have acN : aj1 (F.flow.metric t) x u v = 1 := by
    simp only [aj1, ho.1, ho.2.1, ho.2.2, one_mul,
      zero_pow (by norm_num : 2 ≠ 0), sub_zero]
  rw [acN, mul_one] at h
  have kq := (hpos x).trans_le h
  simpa only [aO.oH, ho.1, ho.2.1, ho.2.2, one_mul,
    zero_pow (by norm_num : 2 ≠ 0), sub_zero, div_one] using kq
end PoincareMT.nD
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.nJ
variable {M X : Type*} [Qc M] [Qc X]
  [Qf (Qa ℝ (Fin 3)) M]
  [Qf (Qa ℝ (Fin 3)) X]
  [Qg (𝓡 3) ∞ M] [Qg (𝓡 3) ∞ X]
  [Qq M] [Qq X] [Qu M] [Qu X]
  [T3Space M] [T3Space X] [SecondCountableTopology M] [SecondCountableTopology X]
  [Qp M] [Qp X]
  {g : RiemannianMetric 3 M} (N : nJ g)
theorem wTy
    {C : ℝ} (hC1 : 1 ≤ C) (hC : N.aan ≤ C)
    (hcomplete : mC g)
    (m5 : ∀ x, ∀ v : Qd (𝓡 3) x, 0 ≤ N.connection.e4 x v v)
    {o : M} (ho : o ∈ N.carrier) (hnormal : N.connection.aF o = 1)
    (h : RiemannianMetric 3 X) (D : aO h) (fCu : mC h)
    (e : Qb M X)
    (hf : Qj (𝓡 3) (𝓡 3) 1 e e.source)
    (hi : Qj (𝓡 3) (𝓡 3) 1 e.symm e.target)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (cQ : epsilon ≤ 1 / 8)
    (aHs : N.epsilon < epsilon)
    (hsource : N.carrier ⊆ e.source)
    (w7 : closure (N.awn (2 / epsilon - N.epsilon⁻¹)) ⊆ e.source)
    (j4 : ∀ x ∈ e.source, ∀ v : Qd (𝓡 3) x,
      h.cV (e x) (mfderiv (𝓡 3) (𝓡 3) e x v) ≤ 2 * g.cV x v)
    (jG : ∀ x ∈ e.source, ∀ v : Qd (𝓡 3) x,
      g.cV x v ≤ 2 * h.cV (e x) (mfderiv (𝓡 3) (𝓡 3) e x v))
    (hscalar : ∀ x ∈ N.awn (2 / epsilon - N.epsilon⁻¹),
      |D.aF (e x) - N.connection.aF x| ≤ (2 * C)⁻¹)
    (fq : ∀ x ∈ N.aa4,
      (2 * N.j9.scale ^ 2)⁻¹ ≤ D.aF (e x)) :
    ∃ r : X → ℝ, ∀ y ∈ e '' N.core,
      0 < r y ∧ aem h D (h.ball y (r y)) = (r y)⁻¹ ^ 2 ∧
      Qh (closure (h.ball y (r y))) ∧
      closure (h.ball y (r y)) ⊆ e '' N.awn (2 / epsilon - N.epsilon⁻¹) ∧
      ENNReal.ofReal (nD.dpZ C * r y ^ 3) ≤
        m7 h (h.ball y (r y)) := by
  classical
  have hCpos : 0 < C := zero_lt_one.trans_le hC1
  have ae5 := N.pus hC1 hC ho hnormal D e
    (N.dpX (2 / epsilon - N.epsilon⁻¹)) hscalar
  have bLB : ∀ y : X, ∃ r : ℝ, y ∈ e '' N.core →
      0 < r ∧ aem h D (h.ball y r) = r⁻¹ ^ 2 ∧
      Qh (closure (h.ball y r)) ∧
      closure (h.ball y r) ⊆ e '' N.awn (2 / epsilon - N.epsilon⁻¹) ∧
      ENNReal.ofReal (nD.dpZ C * r ^ 3) ≤
        m7 h (h.ball y r) := by
    intro y
    by_cases hy : y ∈ e '' N.core
    · obtain ⟨x, hx, rfl⟩ := hy
      have bty : x ∈ N.vQ :=
        interior_subset (N.ar6 ▸ hx)
      have aIa : e x ∈ e '' N.awn (2 / epsilon - N.epsilon⁻¹) :=
        ⟨x, Or.inl bty, rfl⟩
      have mo : 0 < D.aF (e x) :=
        (inv_pos.mpr (by positivity : 0 < 2 * C)).trans_le (ae5 _ aIa).1
      obtain ⟨r, hr, _, hnorm, hcompact, hsubset⟩ :=
        N.wS8 h fCu e hf hi
          hepsilon cQ aHs w7 (fun z hz => jG z (w7 hz))
          (nD.atH D).continuous fq bty mo
      have a3U : aem h D (h.ball (e x) r) = r⁻¹ ^ 2 := by
        simpa only [aem, image_eq_range] using hnorm
      have z9 := N.wTz hC1 hC hcomplete m5
        ho hnormal h D e hf hi hsource j4 jG hx hr a3U
        (fun z hz => ae5 z (hsubset (subset_closure hz)))
      exact ⟨r, fun _ => ⟨hr, a3U, hcompact, hsubset, z9⟩⟩
    · exact ⟨1, fun hmem => (hy hmem).elim⟩
  choose r hr using bLB
  exact ⟨r, hr⟩
end PoincareMT.nJ
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD
open aaI aaI.Bootstrap
noncomputable def jPy (n m : ℕ)
    (J : Jet (Qa ℝ (Fin n)) (aaT n) (2 + m)) : ℝ :=
  cqX
    (Matrix.of (fun i j => (aEy n (aR2 2 m J)).1
      (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j)))
    (dUc n m J)
set_option synthInstance.maxHeartbeats 400000 in
theorem wRl (n m : ℕ) :
    Qt (jPy n m) (bTS n m) := by
  intro J hJ
  apply ContinuousAt.continuousWithinAt
  have hB : Qm (fun K : Jet (Qa ℝ (Fin n))
      (aaT n) (2 + m) => (aEy n (aR2 2 m K)).1) :=
    continuous_fst.comp ((aEy n).continuous.comp (aR2 2 m).continuous)
  have hC := ((ptz n m).contDiffAt
    ((dEk n m).mem_nhds hJ)).continuousAt
  exact g7M
    (fun i j => ((hB.clm_apply continuous_const).clm_apply continuous_const).tendsto J)
    (fun I => (continuous_apply I).continuousAt.tendsto.comp hC.tendsto)
    (ContinuousLinearMap.IsInvertible.ptA hJ
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
set_option synthInstance.maxHeartbeats 400000 in
theorem wRm {n : ℕ}
    {g : RiemannianMetric n (Qa ℝ (Fin n))} (D : aO g)
    (m : ℕ) (x : Qa ℝ (Fin n)) :
    jPy n m
      (ah6 (2 + m) (fun p : ℝ × Qa ℝ (Fin n) =>
        g.jd p.2) (0, x)) = D.aah m x := by
  simp only [jPy, dAb, aRi]
  rw [funext (wRn D m x)]
  exact g.ptB
    (D.aaC D.wX m) x
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    ((D.bdw D.cYF m).1 x)
theorem wRo (n m : ℕ) {a : ℝ} (ha : 0 < a) (H : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ J : Jet (Qa ℝ (Fin n)) (aaT n) (2 + m),
      ‖J‖ ≤ H →
      (∀ v, a * ‖v‖ ^ 2 ≤
        (continuousMultilinearCurryFin0 ℝ (Qa ℝ (Fin n))
          (aaT n) (J 0)) v v) → jPy n m J ≤ C := by
  obtain ⟨K, hK, hKU, agg⟩ := da7 n m ha H
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    ((wRl n m).mono hKU)
  refine ⟨max C 0, le_max_right _ _, fun J hJ hell => ?_⟩
  exact (le_abs_self _).trans ((hC J (agg J hJ hell)).trans (le_max_left _ _))
theorem wRp
    (n m : ℕ) {a : ℝ} (ha : 0 < a) (H : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : RiemannianMetric n (Qa ℝ (Fin n)))
      (D : aO g) (x : Qa ℝ (Fin n)),
      (∀ j ≤ 2 + m, ‖iteratedFDeriv ℝ j g.jd x‖ ≤ H) →
      (∀ v, a * ‖v‖ ^ 2 ≤ g.jd x v v) →
      D.aah m x ≤ C := by
  obtain ⟨C, hC, hbound⟩ := wRo n m ha H
  refine ⟨C, hC, fun g D x qO hell => ?_⟩
  rw [← wRm D m x]
  apply hbound
  · have hH := (norm_nonneg (iteratedFDeriv ℝ 0 g.jd x)).trans
      (qO 0 (by omega))
    apply (pi_norm_le_iff_of_nonneg hH).mpr
    intro j
    exact qO j (by omega)
  · exact hell
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT
theorem RiemannianMetric.wRW {n : ℕ}
    (g : RiemannianMetric n (Qa ℝ (Fin n)))
    (x : Qa ℝ (Fin n)) (i j : Fin n) :
    g.aJA x i j =
      (Matrix.of (fun a b => g.inner x (EuclideanSpace.basisFun (Fin n) ℝ a)
        (EuclideanSpace.basisFun (Fin n) ℝ b)))⁻¹ i j := by
  let : Bundle.RiemannianBundle
      (Qd (𝓡 n) : Qa ℝ (Fin n) → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have h := congrArg (fun v : Qd (𝓡 n) x => EuclideanSpace.proj j v)
    ((g.orthonormalBasis x).sum_repr' ((g.inner x).inverse (EuclideanSpace.proj i)))
  have hp (k : Fin (Module.finrank ℝ (Qd (𝓡 n) x))) :
      inner ℝ (g.orthonormalBasis x k) ((g.inner x).inverse (EuclideanSpace.proj i)) =
        EuclideanSpace.proj i (g.orthonormalBasis x k) := by
    change g.inner x (g.orthonormalBasis x k) ((g.inner x).inverse (EuclideanSpace.proj i)) = _
    rw [g.symm, (g.akx x).self_apply_inverse]
    rfl
  have hexp : g.aJA x i j =
      ∑ k, EuclideanSpace.proj i (g.orthonormalBasis x k) *
        EuclideanSpace.proj j (g.orthonormalBasis x k) := by
    simpa only [OrthonormalBasis.repr_apply_apply, hp, map_sum, map_smul,
      smul_eq_mul, RiemannianMetric.aJA] using h.symm
  rw [hexp]
  convert! kVG
      (show Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) x) from
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis) (g.orthonormalBasis x) i j using 1
namespace nD
open aaI aaI.Bootstrap
noncomputable def bJf {n : ℕ} (J : afh n) : ℝ :=
  ∑ i, ∑ j, EuclideanSpace.proj j (J.1.inverse (EuclideanSpace.proj i)) *
    byo J (EuclideanSpace.basisFun (Fin n) ℝ i)
      (EuclideanSpace.basisFun (Fin n) ℝ j)
theorem ira {n : ℕ} {J : afh n}
    (hJ : J.1.IsInvertible) : ContDiffAt ℝ ∞ bJf J := by
  have hI : ContDiffAt ℝ ∞ (fun K : afh n => K.1.inverse) J :=
    hJ.contDiffAt_map_inverse.comp J contDiffAt_fst
  unfold bJf
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.sum
  intro j _
  exact ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp J
    (hI.clm_apply contDiffAt_const)).mul (etz hJ _ _)
theorem fTh {n : ℕ}
    {g : RiemannianMetric n (Qa ℝ (Fin n))} (D : aO g)
    (x : Qa ℝ (Fin n)) :
    bJf (aax g.jd x) = D.aF x := by
  rw [(PoincareMT.aO.brh.cSF D) x (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
  simp only [bJf, ePR D]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  exact g.wRW x i j
noncomputable def irV (n m : ℕ) :
    Jet (Qa ℝ (Fin n)) (aaT n) (2 + m) →
      (Qa ℝ (Fin n)) [×m]→L[ℝ] ℝ :=
  operator 2 (bJf ∘ aEy n) m
theorem lN7 (n m : ℕ) :
    Ql ℝ ∞ (irV n m) (bTS n m) := by
  apply eTB (bAv n)
  intro J hJ
  exact ((ira hJ).comp J
    (aEy n).contDiff.contDiffAt).contDiffWithinAt
theorem ptH {n : ℕ}
    {g : RiemannianMetric n (Qa ℝ (Fin n))} (D : aO g)
    (m : ℕ) (x : Qa ℝ (Fin n)) :
    irV n m
      (ah6 (2 + m) (fun p : ℝ × Qa ℝ (Fin n) =>
        g.jd p.2) (0, x)) =
      iteratedFDeriv ℝ m D.aF x := by
  have hQ : Ql ℝ ∞ (bJf ∘ aEy n) (boI n) := by
    intro J hJ
    exact ((ira hJ).comp J
      (aEy n).contDiff.contDiffAt).contDiffWithinAt
  have hB : ContDiff ℝ ∞ g.jd :=
    contDiff_iff_contDiffAt.mpr g.afL
  have h := jNX (bAv n) hQ
    (J := univ) (U := univ) (hB.comp contDiff_snd).contDiffOn isOpen_univ isOpen_univ
    (fun z _ => by
      change ((aEy n (ah6 2
        (fun p : ℝ × Qa ℝ (Fin n) => g.jd p.2) z)).1).IsInvertible
      rw [aRi]
      exact g.akx z.2)
    (t := 0) (mem_univ _) (x := x) (mem_univ _) m
  simp only [Function.comp_apply, aRi,
    fTh D] at h
  convert! h using 1
end nD
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.nD
open aaI aaI.Bootstrap
noncomputable def jPs {n : ℕ} (J : afh n)
    (u v w : Qa ℝ (Fin n)) : Qa ℝ (Fin n) :=
  J.1.inverse (∑ i : Fin n,
    (aY3 J u v (EuclideanSpace.single i 1) w) • EuclideanSpace.proj i)
theorem wQY {n : ℕ} {J : afh n}
    (hJ : J.1.IsInvertible) (u v w : Qa ℝ (Fin n)) :
    ContDiffAt ℝ ∞ (fun K => jPs K u v w) J := by
  have hI : ContDiffAt ℝ ∞ (fun K : afh n => K.1.inverse) J :=
    hJ.contDiffAt_map_inverse.comp J contDiffAt_fst
  apply hI.clm_apply
  apply ContDiffAt.sum
  intro i _
  exact (d8l hJ _ _ _ _).smul contDiffAt_const
noncomputable def lNV (n : ℕ)
    (J : Jet (Qa ℝ (Fin n)) (aaT n) 2)
    (i j : Fin n) : ℝ :=
  EuclideanSpace.proj i ((aEy n J).1.inverse (EuclideanSpace.proj j))
noncomputable def irQ (n : ℕ)
    (J : Jet (Qa ℝ (Fin n)) (aaT n) 2)
    (i j l : Fin n) : ℝ :=
  EuclideanSpace.proj l (aKk (aEy n J)
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
noncomputable def ewn (n : ℕ)
    (J : Jet (Qa ℝ (Fin n)) (aaT n) 2)
    (l j k m : Fin n) : ℝ :=
  EuclideanSpace.proj l (jPs (aEy n J)
    (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) (EuclideanSpace.single m 1))
theorem wQZ (n : ℕ) :
    Ql ℝ ∞ (lNV n) (boI n) := by
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j J hJ
  have hI : ContDiffAt ℝ ∞
      (fun K : Jet (Qa ℝ (Fin n)) (aaT n) 2 =>
        (aEy n K).1.inverse) J :=
    hJ.contDiffAt_map_inverse.comp J
      (contDiffAt_fst.comp J (aEy n).contDiff.contDiffAt)
  exact ((EuclideanSpace.proj i).contDiff.contDiffAt.comp J
    (hI.clm_apply contDiffAt_const)).contDiffWithinAt
theorem wQ0 (n : ℕ) :
    Ql ℝ ∞ (irQ n) (boI n) := by
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  apply contDiffOn_pi.mpr
  intro l J hJ
  have hΓ := (fUK hJ
    (u := fun _ => EuclideanSpace.single i 1)
    (v := fun _ => EuclideanSpace.single j 1) contDiffAt_const contDiffAt_const).comp J
      (aEy n).contDiff.contDiffAt
  exact ((EuclideanSpace.proj l).contDiff.contDiffAt.comp J hΓ).contDiffWithinAt
theorem lNW (n : ℕ) :
    Ql ℝ ∞ (ewn n) (boI n) := by
  apply contDiffOn_pi.mpr
  intro l
  apply contDiffOn_pi.mpr
  intro j
  apply contDiffOn_pi.mpr
  intro k
  apply contDiffOn_pi.mpr
  intro m J hJ
  have hR := (wQY hJ
    (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)
    (EuclideanSpace.single m 1)).comp J (aEy n).contDiff.contDiffAt
  exact ((EuclideanSpace.proj l).contDiff.contDiffAt.comp J hR).contDiffWithinAt
noncomputable def gFB (n : ℕ)
    (J : Jet (Qa ℝ (Fin n)) (aaT n) 3) :=
  ((lNV n (truncate 2 J), irQ n (truncate 2 J)),
    (ewn n (truncate 2 J), bdv 2 (ewn n) J))
theorem jPq (n : ℕ) :
    Ql ℝ ∞ (gFB n) (bTS n 1) := by
  have htr : Ql ℝ ∞
      (truncate (E := Qa ℝ (Fin n)) (V := aaT n) 2)
      (bTS n 1) :=
    (truncate (E := Qa ℝ (Fin n)) (V := aaT n) 2).contDiff.contDiffOn
  have hi := (wQZ n).comp htr (fun _ h => h)
  have hΓ := (wQ0 n).comp htr (fun _ h => h)
  have hR := (lNW n).comp htr (fun _ h => h)
  have hdR := lNX (bAv n)
    (lNW n)
  exact (hi.prodMk hΓ).prodMk (hR.prodMk hdR)
theorem wQ1 (n : ℕ) {a : ℝ} (ha : 0 < a) (H : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ J : Jet (Qa ℝ (Fin n)) (aaT n) 3,
        ‖J‖ ≤ H →
        (∀ v, a * ‖v‖ ^ 2 ≤
          (continuousMultilinearCurryFin0 ℝ (Qa ℝ (Fin n))
            (aaT n) (J 0)) v v) →
        ‖gFB n J‖ ≤ C := by
  obtain ⟨K, hK, hKU, agg⟩ := da7 n 1 ha H
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    ((jPq n).continuousOn.mono hKU)
  exact ⟨max C 1, le_max_right _ _, fun J hJ hell =>
    (hC J (agg J hJ hell)).trans (le_max_left _ _)⟩
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem wQ2 {n : ℕ}
    {g : RiemannianMetric n (Qa ℝ (Fin n))} (D : aO g)
    (x u v w : Qa ℝ (Fin n)) :
    jPs (aax g.jd x) u v w =
      D.curvature x u v w := by
  unfold jPs
  simp_rw [dBT D]
  exact Proofs.M03.lzR (g.akx x) _
theorem wQ3 {n : ℕ}
    {g : RiemannianMetric n (Qa ℝ (Fin n))} (D : aO g)
    (x : Qa ℝ (Fin n)) (i j l : Fin n) :
    irQ n (ah6 2
      (fun p : ℝ × Qa ℝ (Fin n) => g.jd p.2) (0, x)) i j l =
      EuclideanSpace.proj l
        (D.aeZ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) x) := by
  simp only [irQ, aRi, lLC D]
theorem ptk {n : ℕ}
    {g : RiemannianMetric n (Qa ℝ (Fin n))} (D : aO g)
    (x : Qa ℝ (Fin n)) (l j k m : Fin n) :
    ewn n (ah6 2
      (fun p : ℝ × Qa ℝ (Fin n) => g.jd p.2) (0, x)) l j k m =
      EuclideanSpace.proj l (D.curvature x (EuclideanSpace.single j 1)
        (EuclideanSpace.single k 1) (EuclideanSpace.single m 1)) := by
  simp only [ewn, aRi,
    wQ2 D]
theorem ps9 {n : ℕ}
    {g : RiemannianMetric n (Qa ℝ (Fin n))} (D : aO g)
    (x : Qa ℝ (Fin n)) :
    HasFDerivAt (fun y l j k m => EuclideanSpace.proj l
      (D.curvature y (EuclideanSpace.single j 1)
        (EuclideanSpace.single k 1) (EuclideanSpace.single m 1)))
      (bdv 2 (ewn n) (ah6 3
        (fun p : ℝ × Qa ℝ (Fin n) => g.jd p.2) (0, x))) x := by
  let f := fun p : ℝ × Qa ℝ (Fin n) => g.jd p.2
  have hmem : ah6 2 f (0, x) ∈ boI n :=
    fU3 g 0 x
  have hR := (lNW n).contDiffAt
    ((bAv n).mem_nhds hmem)
  have hd := (hR.differentiableAt (by simp)).hasFDerivAt.comp x
    (lNY 2 f 0 x (g.afL x))
  convert! hd using 1
  funext y l j k m
  exact (ptk D y l j k m).symm
noncomputable def jPr {n : ℕ}
    {g : RiemannianMetric n (Qa ℝ (Fin n))} (D : aO g)
    (x : Qa ℝ (Fin n)) :=
  ((fun i j : Fin n => EuclideanSpace.proj i
      ((g.jd x).inverse (EuclideanSpace.proj j)),
    fun i j l : Fin n => EuclideanSpace.proj l
      (D.aeZ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) x)),
    (fun l j k m : Fin n => EuclideanSpace.proj l
      (D.curvature x (EuclideanSpace.single j 1)
        (EuclideanSpace.single k 1) (EuclideanSpace.single m 1)),
      fderiv ℝ (fun y l j k m => EuclideanSpace.proj l
        (D.curvature y (EuclideanSpace.single j 1)
          (EuclideanSpace.single k 1) (EuclideanSpace.single m 1))) x))
theorem ptj {n : ℕ}
    {g : RiemannianMetric n (Qa ℝ (Fin n))} (D : aO g)
    (x : Qa ℝ (Fin n)) :
    gFB n (ah6 3
      (fun p : ℝ × Qa ℝ (Fin n) => g.jd p.2) (0, x)) =
      jPr D x := by
  apply Prod.ext
  · apply Prod.ext
    · funext i j
      simp only [gFB, jPr,
        lNV, jPm, aRi]
      rfl
    · funext i j l
      exact wQ3 D x i j l
  · apply Prod.ext
    · funext l j k m
      exact ptk D x l j k m
    · exact (ps9 D x).fderiv.symm
theorem wQU
    (n : ℕ) {a : ℝ} (ha : 0 < a) (H : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (g : RiemannianMetric n (Qa ℝ (Fin n))) (D : aO g)
        (x : Qa ℝ (Fin n)),
        (∀ j ≤ 3, ‖iteratedFDeriv ℝ j g.jd x‖ ≤ H) →
        (∀ v, a * ‖v‖ ^ 2 ≤ g.jd x v v) →
        ‖jPr D x‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := wQ1 n ha H
  refine ⟨C, hC, fun g D x qO hell => ?_⟩
  rw [← ptj D x]
  apply hbound
  · have hH := (norm_nonneg (iteratedFDeriv ℝ 0 g.jd x)).trans
      (qO 0 (by omega))
    apply (pi_norm_le_iff_of_nonneg hH).mpr
    intro j
    exact qO j (by omega)
  · exact hell
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.nD
theorem flF {g0 : k5}
    (F : ao0 g0) (P : byI)
    (R : asF F.flow.metric (aST F))
    (t : (aST F).domain) :
    aI5 (F.flow.metric t.val) (R.product.slices t.val).abN
      (R.product.ag2 t) 1 :=
  P.bkE cZ (R.product.slices t.val).Point
    (F.flow.metric t.val) (R.product.slices t.val).abN
    (R.product.ag2 t) 1 zero_lt_one
    (irh R.product t)
theorem wPI {g0 : k5}
    (F : ao0 g0) (P : byI)
    (R : asF F.flow.metric (aST F))
    (p : (aza (I := aST F)
      (F := F.flow) R).point) (r : ℝ) :
    Qh (closure (((aza (I := aST F)
      (F := F.flow) R).metric p.1).ball p.2 r)) := by
  let t : (aST F).domain :=
    ⟨p.1, bPX R p⟩
  have h := psT R.product t (flF F P R t)
    (eTQ F P.curvature t.property) p.2.val.2 r
  rw [ebq R t p.2] at h
  exact h
theorem wPG {g0 : k5}
    (F : ao0 g0) (P : byI)
    (E0 : aHV g0)
    (R : asF F.flow.metric (aST F)) :
    da2 (aza
      (I := aST F) (F := F.flow) R) := by
  apply Or.inr
  exact wN1 (I := aST F) (F := F.flow)
    R (flF F P R)
    (fun _ ht => ht.1) (fU0 P.curvature E0 F)
theorem wPR {g0 : k5}
    (F : anL g0) (P : byI)
    (R : asF F.base.flow.metric (aST F.base))
    (H : cSS F) {r0 : ℝ} (hr0 : r0 ≤ H.radius)
    (p : (aza (I := aST F.base)
      (F := F.base.flow) R).point) (htime : r0 ^ 2 ≤ p.1) :
    chx (aza
      (I := aST F.base) (F := F.base.flow) R) p H.kappa r0 := by
  apply wOd (I := aST F.base)
    (F := F.base.flow) R (flF F.base P R) p H.kappa r0
  intro r hr hrr _ kq
  apply H.bound p.1 (bPX R p)
    (bwa R p) r hr (hrr.trans hr0) _ kq
  exact (pow_le_pow_left₀ hr.le hrr 2).trans htime
end PoincareMT.nD
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.nD
theorem wQj {g0 : k5}
    (F : ao0 g0) (P : kD.{0})
    (E0 : aHV g0) {t : ℝ} (ht : t ∈ Ico 0 F.lifetime)
    (x y : cZ) : (F.flow.metric t).edist x y ≤ g0.metric.edist x y := by
  have hnorm (z : cZ) (v : Qd (𝓡 3) z) :
      (F.flow.metric t).cV z v ≤ (1 : ℝ) * g0.metric.cV z v := by
    have hmono := F.flow.irG
      (convex_Ico 0 F.lifetime) (Subset.refl _) z v (fun s hs =>
        M04.c0D (F.flow.connection s) z
          (fU0 P E0 F s hs z) v)
    have hi := hmono ⟨le_rfl, F.ayl⟩ ht ht.1
    dsimp only at hi
    rw [F.aPW] at hi
    change Real.sqrt ((F.flow.metric t).inner z v v) ≤
      1 * Real.sqrt (g0.metric.inner z v v)
    simpa only [one_mul] using Real.sqrt_le_sqrt hi
  simpa only [ENNReal.ofReal_one, one_mul] using
    eo7 g0.metric (F.flow.metric t) zero_lt_one hnorm x y
theorem wNE {g0 : k5}
    (F : ao0 g0) (P : kD.{0})
    (E0 : aHV g0) {X Omega : Set cZ}
    (hX : Qh X) (aoV : Qh (closure Omega)) :
    ∃ D : ℝ, 0 < D ∧ ∀ t ∈ Ico 0 F.lifetime, ∀ x ∈ X,
      Omega ⊆ (F.flow.metric t).ball x D := by
  let d := Proofs.M09.btR g0.metric
  have hcont : Qm (fun z : cZ × cZ => d.dist z.1 z.2) :=
    @continuous_dist cZ d.toPseudoMetricSpace
  obtain ⟨C, hC⟩ := (hX.prod aoV).exists_bound_of_continuousOn
    hcont.continuousOn
  let D := max C 0 + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hCD : C < D := by dsimp [D]; linarith [le_max_left C 0]
  refine ⟨D, hD, ?_⟩
  intro t ht x hx y hy
  have hd : d.dist x y ≤ C :=
    (le_abs_self _).trans (hC (x, y) ⟨hx, subset_closure hy⟩)
  apply (wQj F P E0 ht x y).trans_lt
  have hed : g0.metric.edist x y = ENNReal.ofReal (d.dist x y) :=
    @edist_dist cZ d.toPseudoMetricSpace x y
  rw [hed]
  exact (ENNReal.ofReal_lt_ofReal_iff hD).mpr (hd.trans_lt hCD)
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
namespace PoincareMT.rH
variable {M : Type*} [Qc M]
  [Qf (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
theorem jOD
    (U : Opens M) (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 U)
    (d7 : ∀ x : U, ∀ v : Qd (𝓡 3) x,
      g.inner x.1 (mfderiv (𝓡 3) (𝓡 3) Subtype.val x v)
        (mfderiv (𝓡 3) (𝓡 3) Subtype.val x v) ≤ h.inner x v v)
    (p : U) (r : ℝ) :
    closure (h.ball p r) ⊆ (Subtype.val : U → M) ⁻¹' closure (g.ball p.1 r) := by
  apply closure_minimal _ (isClosed_closure.preimage continuous_subtype_val)
  intro x hx
  exact subset_closure ((h.jOI g contMDiff_subtype_val
    d7 p x).trans_lt hx)
theorem lMm
    (U : Opens M) (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 U)
    (d7 : ∀ x : U, ∀ v : Qd (𝓡 3) x,
      g.inner x.1 (mfderiv (𝓡 3) (𝓡 3) Subtype.val x v)
        (mfderiv (𝓡 3) (𝓡 3) Subtype.val x v) ≤ h.inner x v v)
    (p : U) (r : ℝ) (hcompact : Qh (closure (g.ball p.1 r)))
    (lU : closure (g.ball p.1 r) ⊆ U) :
    Qh (closure (h.ball p r)) := by
  have hc : Qh ((Subtype.val : U → M) ⁻¹' closure (g.ball p.1 r)) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hcompact (by
      rw [Subtype.range_coe]
      exact lU)
  exact hc.of_isClosed_subset isClosed_closure
    (jOD U g h d7 p r)
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
theorem lMe (P : aqZ.{u})
    (m : ℕ) {K H r a b Z : ℝ} (hK : 0 < K) (hH : 0 < H) (hr : 0 < r)
    (ha : 0 < a) (hb : 0 ≤ b) (hZ : 1 ≤ Z) :
    ∃ B L : ℝ, 1 ≤ B ∧ 0 ≤ L ∧
      ∀ (M : Type u) [Qc M]
        [Qf (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
        [T2Space M] [SecondCountableTopology M],
      ∀ {T : ℝ}, 0 < T → T ≤ H → ∀ (F : bY 3 M (Icc 0 T)),
      ∀ e : Qr (𝓡 3) (𝓡 3) (Qa ℝ (Fin 3)) M ∞,
      (∀ t ∈ Icc 0 T, ∀ x ∈ e.target, (F.connection t).iQ x ≤ K) →
      (∀ j ≤ m, ∀ x ∈ e.target, (F.connection 0).aah j x ≤ K) →
      ∀ {V : Set (Qa ℝ (Fin 3))}, IsOpen V → V ⊆ e.source →
      (∀ x ∈ V, Qh (closure ((F.metric 0).ball (e x) r))) →
      (∀ x ∈ V, closure ((F.metric 0).ball (e x) r) ⊆ e.target) →
      (∀ x ∈ V, ∀ v, a * ‖v‖ ^ 2 ≤ (F.metric 0).c7 e x v v) →
      (∀ x ∈ V, ∀ v, (F.metric 0).c7 e x v v ≤ b * ‖v‖ ^ 2) →
      (∀ x ∈ V, ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j ((F.metric 0).c7 e) x‖ ≤ Z) →
      ∀ j ≤ m, ∀ x ∈ V,
        (∀ t ∈ Icc 0 T,
          ‖iteratedFDeriv ℝ j ((F.metric t).c7 e) x‖ ≤ B) ∧
        (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
          ‖iteratedFDeriv ℝ j ((F.metric t).c7 e) x -
            iteratedFDeriv ℝ j ((F.metric s).c7 e) x‖ ≤ L * |t - s|) := by
  obtain ⟨B, L, hB, hL, hbound⟩ := wKv P 3 m
    hK hH hr ha hb hZ
  refine ⟨B, L, hB, hL, ?_⟩
  intro M _ _ _ _ _ T hT hTH F e kq z5 V hV hsub hcompact lU
    jG j4 qO j hj x hx
  let U : Opens M := ⟨e.target, e.open_target⟩
  let p : U := ⟨e x, e.map_source (hsub hx)⟩
  let c := atK e p
  have hc : Qj (𝓡 3) (𝓡 3) ∞ c V :=
    (ebk e p).mono hsub
  have hi : ∀ y ∈ V, (mfderiv (𝓡 3) (𝓡 3) c y).IsInvertible := by
    intro y hy
    have hd := (eTI e p).isLocalDiffeomorphAt
      (𝓡 3) (𝓡 3) ∞ (hsub hy)
    exact ⟨hd.mfderivToContinuousLinearEquiv (by simp), rfl⟩
  have bl8 : ∀ t ∈ Icc 0 T, ∀ y : U,
      ((dTZ F e).connection t).iQ y ≤ K := by
    intro t ht y
    rw [wKw]
    exact kq t ht y.1 y.2
  have wKx : ∀ l ≤ m, ∀ y : U,
      ((dTZ F e).connection 0).aah l y ≤ K := by
    intro l hl y
    rw [pqJ]
    exact z5 l hl y.1 y.2
  have bBP : ∀ y ∈ V,
      Qh (closure (((dTZ F e).metric 0).ball (c y) r)) := by
    intro y hy
    apply wKs F e 0 (c y) r
    · simpa only [c, cBQ e p (hsub hy)] using hcompact y hy
    · simpa only [c, cBQ e p (hsub hy)] using lU y hy
  have akj := hbound U hT hTH (dTZ F e) bl8 wKx
    hV hc hi bBP
    (fun y hy v => by
      rw [lMo F e p 0 (hsub hy)]
      exact jG y hy v)
    (fun y hy v => by
      rw [lMo F e p 0 (hsub hy)]
      exact j4 y hy v)
    (fun y hy l hl => by
      rw [jOJ F e p 0 l (hsub hy)]
      exact qO y hy l hl) j hj x hx
  constructor
  · intro t ht
    simpa only [c, jOJ F e p t j (hsub hx)] using akj.1 t ht
  · intro s hs t ht
    simpa only [c, jOJ F e p t j (hsub hx),
      jOJ F e p s j (hsub hx)] using akj.2 s hs t ht
end PoincareMT.rH
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff BigOperators Topology
namespace PoincareMT.rH
open M36
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "V" => n6
noncomputable def cnn (t : ℝ) : Fin 3 → ℝ :=
  ![(2 * (1 - t))⁻¹, (2 * (1 - t))⁻¹, 1]
theorem wJX {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 1)
    (i : Fin 3) : a3j i ≤ cnn t i := by
  have hpos : 0 < 2 * (1 - t) := by positivity
  have h : (1 / 2 : ℝ) ≤ (2 * (1 - t))⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hpos]
    linarith only [ht0]
  fin_cases i
  · exact h
  · exact h
  · exact le_rfl
theorem dEi {t : ℝ} (ht : t < 1)
    {r : ℕ} (theta : aZ) (s : ℝ) (T : (Fin r → Fin 3) → ℝ) :
    akP t (chartAt E₂ theta)
        (chartAt E₂ theta theta, s) T =
      ∑ a, (∏ i, cnn t (a i)) * (T a) ^ 2 := by
  classical
  have hinv : (ab6 t (chartAt E₂ theta)
      (chartAt E₂ theta theta, s))⁻¹ = Matrix.diagonal (cnn t) := by
    rw [gE5 ht, aVm]
    congr 1
    ext i
    fin_cases i <;> norm_num [bv8, cnn, mul_comm]
  unfold akP
  rw [hinv]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single a]
  · rw [iqL, if_pos rfl]
    ring
  · intro b _ hba
    rw [iqL, if_neg (Ne.symm hba), zero_mul, zero_mul]
  · simp
theorem wJY {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 1)
    {r : ℕ} (theta : aZ) (s : ℝ) (T : (Fin r → Fin 3) → ℝ) :
    akP 0 (chartAt E₂ theta)
        (chartAt E₂ theta theta, s) T ≤
      akP t (chartAt E₂ theta)
        (chartAt E₂ theta theta, s) T := by
  rw [cuO, dEi ht]
  apply Finset.sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact Finset.prod_le_prod
    (fun i _ => (show (0 : ℝ) ≤ 1 / 2 by norm_num).trans (flr _).1)
    (fun i _ => wJX ht0 ht (a i))
noncomputable def b2e (t : ℝ) (B : abl) :
    abl :=
  fun z v w => B z v w + ada 0 z v w -
    ada t z v w
theorem gE6 (t : ℝ) (B : abl)
    (c : Qb aZ E₂) (p : V) (a b : Fin 3) :
    vh (b2e t B) c p a b =
      vh B c p a b + ab6 0 c p a b -
        ab6 t c p a b := rfl
theorem gE7 {t : ℝ} (ht : t < 1)
    (B : abl) (theta : aZ) (k : ℕ) :
    abt 0 (chartAt E₂ theta) (b2e t B) k =
      abt t (chartAt E₂ theta) B k := by
  induction k with
  | zero =>
      funext p a
      simp only [abt, gE6]
      ring
  | succ k ih =>
      simp only [abt, ih, wJZ ht]
theorem wJ0 {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 1)
    (B : abl) (k : ℕ) (z : e8) :
    ah1 0 (b2e t B) k z ≤
      ah1 t B k z := by
  unfold ah1
  simp only [gE7 ht]
  exact Finset.sum_le_sum (fun j _ =>
    wJY ht0 ht z.1 z.2 _)
theorem wJ1 {t epsilon : ℝ} (ht0 : 0 ≤ t) (ht : t < 1)
    {B : abl} (hB : acF epsilon t B) :
    acF epsilon 0 (b2e t B) := by
  refine ⟨?_, ?_⟩
  · intro theta a b
    simp only [gE6]
    exact ((hB.1 theta a b).add
      (fUV 0 theta a b).contDiffOn).sub
        (fUV t theta a b).contDiffOn
  · obtain ⟨bound, hbound, qO⟩ := hB.2
    exact ⟨bound, hbound, fun z hz =>
      (wJ0 ht0 ht B _ z).trans (qO z hz)⟩
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.rH
variable {F : kW.{u}} {C : l5.{u}}
  {origin scale : ℝ} {I : Set ℝ} {U : Set C.carrier}
theorem iqi
    (e : rJ F C origin scale I U)
    {T : ℝ} (hT : T ∈ F.lG) [Nonempty (F.slice T).carrier]
    (hfree : Disjoint F.lG (Ioo (F.event T hT).kQ T))
    (s : ℝ) (hs : s ∈ I) (t : ℝ) (ht : t ∈ I)
    (hs' : origin + s / scale ∈ Ico (F.event T hT).kQ T)
    (ht' : origin + t / scale ∈ Ico (F.event T hT).kQ T)
    (x : C.carrier) (hx : x ∈ U) :
    ((F.event T hT).abr ⟨origin + s / scale, hs'⟩).symm
        (e.forward s hs x) =
      ((F.event T hT).abr ⟨origin + t / scale, ht'⟩).symm
        (e.forward t ht x) := by
  let event := F.event T hT
  let b := (max (origin + s / scale) (origin + t / scale) + T) / 2
  have hmax := max_lt hs'.2 ht'.2
  have hsb : origin + s / scale ≤ b := by
    dsimp [b]
    linarith [le_max_left (origin + s / scale) (origin + t / scale)]
  have htb : origin + t / scale ≤ b := by
    dsimp [b]
    linarith [le_max_right (origin + s / scale) (origin + t / scale)]
  have hbT : b < T := by dsimp [b]; linarith
  have hab : event.kQ < b := by
    dsimp [b]
    linarith [hs'.1, le_max_left (origin + s / scale) (origin + t / scale)]
  have hprefix : Icc 0 T ⊆ F.vO :=
    F.aJc.out F.zero_mem (F.aiI hT)
  have hJ : Icc event.kQ b ⊆ F.vO :=
    fun _ hu => hprefix ⟨event.ayz.trans hu.1, hu.2.trans hbT.le⟩
  have hS : Disjoint F.lG (Ioc event.kQ b) :=
    Set.disjoint_left.mpr fun _ hu hv =>
      Set.disjoint_left.mp hfree hu ⟨hv.1, hv.2.trans_lt hbT⟩
  have hsI : origin + s / scale ∈ Icc event.kQ b := ⟨hs'.1, hsb⟩
  have htI : origin + t / scale ∈ Icc event.kQ b := ⟨ht'.1, htb⟩
  have abC := e.aNd event.kQ b hab hJ hS
    s hs t ht hsI htI x hx
  have hpre := F.cH5 T hT event.kQ b hab hJ hS
    (origin + s / scale) (origin + t / scale) hsI htI hs' ht'
    (((event.abr ⟨origin + s / scale, hs'⟩).symm) (e.forward s hs x))
  rw [Diffeomorph.apply_symm_apply] at hpre
  rw [abC] at hpre
  simpa only [event, Diffeomorph.symm_apply_apply] using
    (congrArg (event.abr ⟨origin + t / scale, ht'⟩).symm hpre).symm
theorem iqn
    (P : aqZ.{u}) (ab5 : ai7 F)
    (e : rJ F C origin scale I U)
    {T : ℝ} (hT : T ∈ F.lG) [Nonempty (F.slice T).carrier]
    (s : ℝ) (hs : s ∈ I) (t : ℝ) (ht : t ∈ I)
    (hs' : origin + s / scale ∈ Ico (F.event T hT).kQ T)
    (ht' : origin + t / scale ∈ Ico (F.event T hT).kQ T)
    (x : C.carrier) (hx : x ∈ U) :
    ((F.event T hT).abr ⟨origin + s / scale, hs'⟩).symm
        (e.forward s hs x) =
      ((F.event T hT).abr ⟨origin + t / scale, ht'⟩).symm
        (e.forward t ht x) :=
  iqi e hT
    (fk9 P F ab5 hT) s hs t ht hs' ht' x hx
end PoincareMT.rH
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.rH
open aaI
local notation "E" => cZ
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ
noncomputable local instance afb7 :
    Qe (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afb8 :
    Qi ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
noncomputable local instance afb9 :
    Qe (afh 3) := Prod.normedAddCommGroup
noncomputable local instance afca :
    Qi ℝ (afh 3) := Prod.normedSpace
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
noncomputable def dT1 (J : afh 3) : ℝ :=
  cqX (Matrix.of (fun i j : Fin 3 => J.1 (e i) (e j)))
    (fun a : Fin 4 → Fin 3 => aY3 J (e (a 0)) (e (a 1)) (e (a 2)) (e (a 3)))
theorem prq
    {g : RiemannianMetric 3 E} (D : aO g) (x : E) :
    dT1 (aax g.jd x) =
      D.iQ x := by
  obtain ⟨A, hA⟩ := D.bRY x
  rw [D.eHI x (e).toBasis A hA]
  unfold dT1
  simp only [dBT D]
  rfl
theorem wMy
    {alpha : Type*} {l : Filter alpha} {g : RiemannianMetric 3 E}
    (D : aO g) (x : E) {J : alpha → afh 3}
    (hJ : Tendsto J l (𝓝 (aax g.jd x))) :
    Tendsto (fun a => dT1 (J a)) l
      (𝓝 (D.iQ x)) := by
  have hdet : (Matrix.of (fun i j : Fin 3 => g.inner x (e i) (e j))).det ≠ 0 := by
    exact g.jjf x LinearMap.id Function.injective_id
  have hI : (aax g.jd x).1.IsInvertible :=
    g.akx x
  have hG (i j : Fin 3) : Tendsto (fun a => (J a).1 (e i) (e j)) l
      (𝓝 ((aax g.jd x).1 (e i) (e j))) := by
    have hc : Continuous (fun A : afh 3 => A.1 (e i) (e j)) := by fun_prop
    exact hc.continuousAt.tendsto.comp hJ
  have hR (a : Fin 4 → Fin 3) :
      Tendsto (fun k => aY3 (J k) (e (a 0)) (e (a 1)) (e (a 2)) (e (a 3))) l
        (𝓝 (aY3 (aax g.jd x)
          (e (a 0)) (e (a 1)) (e (a 2)) (e (a 3)))) :=
    (d8l hI _ _ _ _).continuousAt.tendsto.comp hJ
  have h := g7M hG hR hdet
  change Tendsto (fun a => dT1 (J a)) l
    (𝓝 (dT1 (aax g.jd x))) at h
  simpa only [prq D] using h
theorem wMz
    {M : Type*} [Qc M] [Qf E M]
    [Qg (𝓡 3) ∞ M] [T2Space M]
    (g : RiemannianMetric 3 M) (D : aO g)
    {f : E → M} {U : Set E} (hU : IsOpen U)
    (hf : Qj (𝓡 3) (𝓡 3) ∞ f U)
    (hinv : ∀ y ∈ U, (mfderiv (𝓡 3) (𝓡 3) f y).IsInvertible)
    {x : E} (hx : x ∈ U) :
    dT1 (aax (g.c7 f) x) =
      D.iQ (f x) := by
  obtain ⟨gE, DE, V, hV, hxV, hVU, d7⟩ :=
    RiemannianMetric.aIZ hU hx (g.c7 f)
      (fun y hy => (g.aii
        (hf.contMDiffAt (hU.mem_nhds hy))).contDiffWithinAt)
      (fun y _ a b => g.symm (f y) _ _)
      (fun y hy a ha => by
        apply g.pos (f y)
        intro hz
        apply ha
        apply (hinv y hy).injective
        rw [map_zero]
        exact hz)
  have heq : gE.jd =ᶠ[𝓝 x] g.c7 f :=
    eventually_of_mem (hV.mem_nhds hxV) d7
  have htwo : aax gE.jd x =
      aax (g.c7 f) x := by
    simp only [aax, heq.eq_of_nhds, heq.fderiv_eq,
      (heq.fderiv (𝕜 := ℝ)).fderiv_eq]
  rw [← htwo, prq DE]
  exact DE.em8 D
    (hf.contMDiffAt (hU.mem_nhds hx))
    (eventually_of_mem (hV.mem_nhds hxV) (fun y hy => hinv y (hVU hy)))
    (eventually_of_mem (hV.mem_nhds hxV)
      (fun y hy a b => congrArg (fun C => C a b) (d7 y hy)))
theorem wMA
    (g0 : k5) {lifetime : ℝ}
    (F : bY 3 E (Ico 0 lifetime))
    (J : ℕ → ℝ → E → afh 3)
    (hconv : ∀ t ∈ Ico 0 lifetime, ∀ x,
      Tendsto (fun k => J k t x) atTop
        (𝓝 (aax (F.metric t).jd x)))
    (hbound : ∀ T0 : ℝ, 0 ≤ T0 → T0 < lifetime →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℝ, 0 < R → ∀ᶠ k in atTop,
        ∀ t ∈ Icc 0 T0, ∀ x ∈ g0.metric.ball 0 R,
          dT1 (J k t x) ≤ K) :
    ∀ T0 : ℝ, 0 ≤ T0 → T0 < lifetime →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc 0 T0, ∀ x : E,
        |(F.connection t).iQ x| ≤ K := by
  intro T0 hT0 prs
  obtain ⟨K, hK, hR⟩ := hbound T0 hT0 prs
  refine ⟨K, hK, ?_⟩
  apply wMB g0 F.connection
    (fun k t x => dT1 (J k t x)) _ hR
  intro t ht x
  exact wMy (F.connection t) x
    (hconv t ⟨ht.1, ht.2.trans_lt prs⟩ x)
end PoincareMT.rH
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u v
namespace PoincareMT.RiemannianMetric
variable {X : Type u} {Y : Type v} [Qc X] [Qc Y]
  [Qf (Qa ℝ (Fin 3)) X]
  [Qf (Qa ℝ (Fin 3)) Y]
  [Qg (𝓡 3) ∞ X] [Qg (𝓡 3) ∞ Y]
theorem wLb
    (g : RiemannianMetric 3 X) (h : RiemannianMetric 3 Y)
    (C : Qr (𝓡 3) (𝓡 3) X Y ∞)
    (d7 : ∀ x ∈ C.source, ∀ v w : Qd (𝓡 3) x,
      h.inner (C x) (mfderiv (𝓡 3) (𝓡 3) C x v)
        (mfderiv (𝓡 3) (𝓡 3) C x w) = g.inner x v w)
    {y : Y} (hy : y ∈ C.target) (v w : Qd (𝓡 3) y) :
    g.inner (C.symm y) (mfderiv (𝓡 3) (𝓡 3) C.symm y v)
      (mfderiv (𝓡 3) (𝓡 3) C.symm y w) = h.inner y v w := by
  have he : C.toOpenPartialHomeomorph.MDifferentiable (𝓡 3) (𝓡 3) :=
    ⟨C.mdifferentiableOn (by simp), C.symm.mdifferentiableOn (by simp)⟩
  have hd : (mfderiv (𝓡 3) (𝓡 3) C (C.symm y)).comp
      (mfderiv (𝓡 3) (𝓡 3) C.symm y) =
        ContinuousLinearMap.id ℝ (Qd (𝓡 3) y) := he.comp_symm_deriv hy
  have hv : mfderiv (𝓡 3) (𝓡 3) C (C.symm y)
      (mfderiv (𝓡 3) (𝓡 3) C.symm y v) = v := congrArg (fun A => A v) hd
  have hw : mfderiv (𝓡 3) (𝓡 3) C (C.symm y)
      (mfderiv (𝓡 3) (𝓡 3) C.symm y w) = w := congrArg (fun A => A w) hd
  have hm := d7 (C.symm y) (C.map_target hy)
    (mfderiv (𝓡 3) (𝓡 3) C.symm y v) (mfderiv (𝓡 3) (𝓡 3) C.symm y w)
  rw [hv, hw] at hm
  have hright : C.toPartialEquiv (C.symm.toPartialEquiv y) = y := C.right_inv hy
  exact hm.symm.trans (congrArg (fun q : Y => h.inner q v w) hright)
theorem wLc
    [RegularSpace X] [T2Space Y]
    (g : RiemannianMetric 3 X) (h : RiemannianMetric 3 Y)
    (C : Qr (𝓡 3) (𝓡 3) X Y ∞) (hsource : C.source = univ)
    (d7 : ∀ x (v w : Qd (𝓡 3) x),
      h.inner (C x) (mfderiv (𝓡 3) (𝓡 3) C x v)
        (mfderiv (𝓡 3) (𝓡 3) C x w) = g.inner x v w)
    (p : X) {r : ℝ} (hr : 0 < r) (hcompact : Qh (closure (g.ball p r))) :
    C '' g.ball p r = h.ball (C p) r := by
  have hsrc (x : X) : x ∈ C.source := hsource.symm ▸ mem_univ x
  have hgs : IsOpen (g.ball p r) :=
    isOpen_Iio.preimage ((M36.cnk g).comp
      (continuous_const.prodMk continuous_id))
  have hCs := C.toOpenPartialHomeomorph.isOpen_image_of_subset_source hgs
    (fun x _ => hsrc x)
  have hclosure := C.toOpenPartialHomeomorph.eTH hcompact
    (fun x _ => hsrc x)
  have afW := C.toOpenPartialHomeomorph.iqR hgs hcompact
    (fun x _ => hsrc x)
  change IsOpen (C '' g.ball p r) at hCs
  change C '' closure (g.ball p r) = closure (C '' g.ball p r) at hclosure
  change C '' frontier (g.ball p r) = frontier (C '' g.ball p r) at afW
  have hp : p ∈ g.ball p r := by
    change g.edist p p < ENNReal.ofReal r
    rw [M36.baX]
    exact ENNReal.ofReal_pos.mpr hr
  have htarget : closure (C '' g.ball p r) ⊆ C.target := by
    rw [← hclosure]
    rintro _ ⟨x, _, rfl⟩
    exact C.map_source (hsrc x)
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    let : Bundle.RiemannianBundle (Qd (𝓡 3) : X → Type _) :=
      ⟨g.toRiemannianMetric⟩
    have hx' : Manifold.riemannianEDist (𝓡 3) p x < ENNReal.ofReal r := hx
    obtain ⟨γ, hγ0, hγ1, hγ, uj⟩ := Manifold.exists_lt_of_riemannianEDist_lt hx'
    have hb := M36.eTF g h
      (U := univ) (fun y _ => C.contMDiffOn.contMDiffAt (C.open_source.mem_nhds (hsrc y)))
      (fun y _ v => (d7 y v v).le) zero_le_one hγ (subset_univ _)
    rw [hγ0, hγ1] at hb
    exact hb.trans_lt uj
  · apply h.fUQ g C.symm hCs (mem_image_of_mem C hp)
    · intro y hy
      exact C.symm.contMDiffOn.contMDiffAt (C.open_target.mem_nhds (htarget hy))
    · intro y hy v
      exact (g.wLb h C (fun x _ => d7 x) (htarget hy) v v).le
    · intro y hy
      rw [← afW] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      have hleft (z : X) : C.symm.toPartialEquiv (C.toPartialEquiv z) = z := C.left_inv (hsrc z)
      rw [hleft p, hleft x]
      have hnot : x ∉ g.ball p r := by simpa only [hgs.interior_eq] using hx.2
      exact le_of_not_gt hnot
theorem pqn
    [RegularSpace X] [T2Space Y] [Nonempty X]
    (g : RiemannianMetric 3 X) (h : RiemannianMetric 3 Y) {f : X → Y}
    (hf : Qn (𝓡 3) (𝓡 3) ∞ f) (hinj : Function.Injective f)
    (d7 : ∀ x (v w : Qd (𝓡 3) x),
      h.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v)
        (mfderiv (𝓡 3) (𝓡 3) f x w) = g.inner x v w)
    (p : X) {r : ℝ} (hr : 0 < r) (hcompact : Qh (closure (g.ball p r))) :
    f '' g.ball p r = h.ball (f p) r := by
  have he := g.sXX h hf hinj d7
  let C : Qr (𝓡 3) (𝓡 3) X Y ∞ := {
    toFun := f
    invFun := Function.invFun f
    source := univ
    target := range f
    map_source' := fun x _ => mem_range_self x
    map_target' := fun _ _ => mem_univ _
    left_inv' := fun x _ => Function.leftInverse_invFun hinj x
    right_inv' := fun _ hx => Function.invFun_eq hx
    open_source := isOpen_univ
    open_target := by simpa only [image_univ] using he.isOpenMap univ isOpen_univ
    contMDiffOn_toFun := hf.contMDiffOn
    contMDiffOn_invFun := g.fE3 h hf hinj d7 }
  exact g.wLc h C rfl d7 p hr hcompact
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology
namespace PoincareMT.rH
local notation "E" n:max => EuclideanSpace ℝ (Fin n)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem wLk {n : ℕ} (U : Opens (E n))
    (B : E n → aaI.aaT n)
    (hsmooth : Ql ℝ ∞ B U)
    (hsymm : ∀ x ∈ U, ∀ v w, B x v w = B x w v)
    (hpos : ∀ x ∈ U, ∀ v, v ≠ 0 → 0 < B x v v) :
    ∃ g : RiemannianMetric n U,
      ∀ (x : U) (v w : Qd (𝓡 n) x), g.inner x v w = B x v w := by
  apply RiemannianMetric.kOj U (fun _ => B) B hsmooth
    (fun _ => hsymm) (fun _ _ _ _ => tendsto_const_nhds)
  intro x hx
  obtain ⟨c, hc, hbound⟩ := bVW
    (isCompact_singleton (x := x))
    (hsmooth.continuousOn.mono (singleton_subset_iff.mpr hx))
    (fun y hy => hpos y ((singleton_subset_iff.mpr hx) hy))
  exact ⟨c, hc, Eventually.of_forall (fun _ => hbound x (mem_singleton x))⟩
theorem wLl {n : ℕ} (U : Opens (E n))
    (g : ℝ → RiemannianMetric n U) {J : Set ℝ}
    (B : ℝ × E n → aaI.aaT n)
    (hB : Ql ℝ ∞ B (J ×ˢ U))
    (hcoeff : ∀ t ∈ J, ∀ (x : U) (v w : Qd (𝓡 n) x),
      (g t).inner x v w = B (t, x) v w) :
    RiemannianMetric.ahF g J := by
  apply RiemannianMetric.evC
    (fun _ _ => by simp [Opens.chartAt_eq]) g (fun p => B (p.1, p.2)) _ hcoeff
  have hmap : Qn (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ × E n) ∞
      (fun p : ℝ × U => (p.1, (p.2 : E n))) :=
    contMDiff_fst.prodMk_space (contMDiff_subtype_val.comp contMDiff_snd)
  exact hB.contMDiffOn.comp hmap.contMDiffOn (fun p hp => ⟨hp.1, p.2.property⟩)
theorem wKN {n : ℕ} (U : Opens (E n))
    {J : Set ℝ} (hJ : J.OrdConnected) (hne : J.Nontrivial)
    (B : ℝ × E n → aaI.aaT n)
    (oD : ∀ t, Ql ℝ ∞ (fun x => B (t, x)) U)
    (hsymm : ∀ t, ∀ x ∈ U, ∀ v w, B (t, x) v w = B (t, x) w v)
    (hpos : ∀ t, ∀ x ∈ U, ∀ v, v ≠ 0 → 0 < B (t, x) v v)
    (hsmooth : Ql ℝ ∞ B (J ×ˢ U))
    (aoC : ∀ t ∈ J, ∀ x ∈ U,
      HasDerivWithinAt (fun s => B (s, x))
        (aaI.a5C n
          (aaI.aax (fun y => B (t, y)) x)) J t) :
    ∃ F : bY n U J,
      ∀ t, ∀ (x : U) (v w : Qd (𝓡 n) x),
        (F.metric t).inner x v w = B (t, x) v w := by
  classical
  choose g hcoeff using fun t =>
    wLk U (fun x => B (t, x)) (oD t) (hsymm t) (hpos t)
  let D : ∀ t, aO (g t) := fun t => (g t).fFD U
  refine ⟨{
    metric := g
    connection := D
    interval := hJ
    nontrivial := hne
    smooth := wLl U g B hsmooth (fun t _ => hcoeff t)
    equation := ?_ }, hcoeff⟩
  intro t ht x v w
  have hd : HasDerivWithinAt (fun s => B (s, x) v w)
      (aaI.a5C n
        (aaI.aax (fun y => B (t, y)) x) v w) J t := by
    simpa using ((aoC t ht x x.2).clm_apply
      (hasDerivWithinAt_const t J (show E n from v))).clm_apply
        (hasDerivWithinAt_const t J (show E n from w))
  rw [wLm U (D t) (hcoeff t)] at hd
  simpa only [hcoeff] using hd
end PoincareMT.rH
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology
namespace PoincareMT.rH
local notation "E" n:max => EuclideanSpace ℝ (Fin n)
theorem wK8 {n : ℕ} (U : Opens (E n)) (q x : U) :
    (extChartAt (𝓡 n) q).symm (x : E n) = x := by
  have abp : extChartAt (𝓡 n) q = extChartAt (𝓡 n) x := by
    unfold extChartAt
    rw [show chartAt (E n) q = chartAt (E n) x by simp [Opens.chartAt_eq]]
  rw [abp]
  have h := extChartAt_to_inv (I := 𝓡 n) x
  rw [congrFun (iq5 U x) x] at h
  exact h
theorem wKY
    {n : ℕ} {M : Type*} [Qc M]
    [Qf (E n) M] [Qg (𝓡 n) ∞ M] {J : Set ℝ}
    (e : Qr (𝓡 n) (𝓡 n) (E n) M ∞)
    (G : bY n (⟨e.source, e.open_source⟩ : Opens (E n)) J)
    (t : ℝ) (B : E n → aaI.aaT n)
    (hB : ∀ (x : (⟨e.source, e.open_source⟩ : Opens (E n)))
      (v w : Qd (𝓡 n) x), (G.metric t).inner x v w = B x v w)
    (p : (⟨e.target, e.open_target⟩ : Opens M))
    {x : E n} (hx : x ∈ e.source) :
    ((jOK e G).metric t).c7 (atK e p) x = B x := by
  let U : Opens (E n) := ⟨e.source, e.open_source⟩
  let xU : U := ⟨x, hx⟩
  let d := dTX e
  have d9t : x ∈ (extChartAt (𝓡 n) xU).target := by
    have h := mem_extChartAt_target (I := 𝓡 n) xU
    rw [congrFun (iq5 U xU) xU] at h
    exact h
  have heq : atK e p =ᶠ[𝓝 x] d ∘ (extChartAt (𝓡 n) xU).symm := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    have he := wK8 U xU (⟨y, hy⟩ : U)
    change (extChartAt (𝓡 n) xU).symm y = (⟨y, hy⟩ : U) at he
    apply Subtype.ext
    change (atK e p y).1 = (d ((extChartAt (𝓡 n) xU).symm y)).1
    rw [he, cBQ e p hy]
    rfl
  have hi := (contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) xU).contMDiffAt
    ((isOpen_extChartAt_target xU).mem_nhds d9t)
  have hcoeff := fUR (G.metric t)
    ((jOK e G).metric t)
    (d.contMDiff.mdifferentiable (by simp) _) (hi.mdifferentiableAt (by simp)) heq
    (wK9 e G t ((extChartAt (𝓡 n) xU).symm x))
  exact hcoeff.trans ((pqU U (G.metric t) hB xU).self_of_nhds)
end PoincareMT.rH
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.azy
local notation "E" => cZ
noncomputable local instance : Qe (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance : Qi ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
variable {g₀ : k5} {S : l5.{u}}
  {g : RiemannianMetric 3 S.carrier} {tip : S.carrier} {scale eta : ℝ}
noncomputable def a0U (Q : azy g₀ S g tip scale eta) :
    E → E →L[ℝ] E →L[ℝ] ℝ :=
  fun x => scale⁻¹ ^ 2 • g.c7 Q.map x
theorem lMu (Q : azy g₀ S g tip scale eta)
    (x : E) (v w : E) :
    Q.a0U x v w = scale⁻¹ ^ 2 *
      g.inner (Q.map x) (mfderiv (𝓡 3) (𝓡 3) Q.map x v)
        (mfderiv (𝓡 3) (𝓡 3) Q.map x w) := rfl
theorem flx (Q : azy g₀ S g tip scale eta) :
    Ql ℝ ∞ Q.a0U (g₀.metric.ball 0 eta⁻¹) := by
  intro x hx
  have hf := Q.agA.contMDiffAt (Q.toPartialDiffeomorph.open_source.mem_nhds hx)
  exact ((contDiffAt_const (c := scale⁻¹ ^ 2)).smul
    (g.aii hf)).contDiffWithinAt
theorem jOv
    (g₀ : k5) {K : Set E} (hK : Qh K) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : l5.{u})
      (g : RiemannianMetric 3 S.carrier) (tip : S.carrier) (scale eta : ℝ)
      (Q : azy g₀ S g tip scale eta),
      j ≤ ⌊eta⁻¹⌋₊ → K ⊆ g₀.metric.ball 0 eta⁻¹ → ∀ x ∈ K,
        ‖iteratedFDeriv ℝ j (Q.a0U - g₀.metric.jd) x‖ ≤
          C * eta := by
  obtain ⟨C, hC, hbound⟩ :=
    rH.wLj g₀.connection hK j
  refine ⟨C, hC, ?_⟩
  intro S g tip scale eta Q hj hKsub x hx
  apply hbound Q.a0U (g₀.metric.ball 0 eta⁻¹)
    Q.toPartialDiffeomorph.open_source Q.flx
    eta Q.aIP.le x hx (hKsub hx)
  intro l hl
  exact (Q.pqO (hKsub hx) (hl.trans hj)).le
end PoincareMT.azy
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {F : kW.{u}} {C : l5.{u}}
  {origin scale : ℝ} {I : Set ℝ} {U : Set C.carrier}
theorem pqT
    (e : rJ F C origin scale I U) (hU : IsOpen U)
    (f : Qr (𝓡 3) (𝓡 3) E C.carrier ∞) (hmap : f.target ⊆ U)
    (r0 : ℝ) (hr0 : r0 ∈ I)
    {a b : ℝ} (hab : a < b) (hJ : Icc a b ⊆ F.vO)
    (hNo : Disjoint F.lG (Ioc a b))
    (r : ℝ) (hr : r ∈ I) (hr' : origin + r / scale ∈ Icc a b)
    {J : Set ℝ} (hJI : ∀ t ∈ J, scale * (t - origin) ∈ I)
    (jOL : J ⊆ Icc a b) :
    Ql ℝ ∞ (brf e f r0 hr0) (J ×ˢ f.source) ∧
      ∀ t ∈ J, ∀ x ∈ f.source,
        HasDerivWithinAt (fun s => brf e f r0 hr0 (s, x))
          (aaI.a5C 3 (aaI.aax
            (fun y => brf e f r0 hr0 (t, y)) x)) J t := by
  let S := F.am3 a b hab hJ hNo
  let A := (S.identify ⟨origin + r / scale, hr'⟩).symm ∘ e.forward r hr ∘ f
  have aEP : MapsTo f f.source U := fun _ hx => hmap (f.map_source hx)
  have hA : Qj (𝓡 3) (𝓡 3) ∞ A f.source :=
    (S.identify ⟨origin + r / scale, hr'⟩).symm.contMDiff.comp_contMDiffOn
      ((e.aa6 r hr).comp f.contMDiffOn aEP)
  have hi : ∀ x ∈ f.source, (mfderiv (𝓡 3) (𝓡 3) A x).IsInvertible := by
    intro x hx
    let d := (f.trans (aWD e hU r hr)).trans
      (S.identify ⟨origin + r / scale, hr'⟩).symm.toPartialDiffeomorph
    have hxd : x ∈ d.source := ⟨⟨hx, aEP hx⟩, mem_univ _⟩
    exact ⟨(d.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ hxd).mfderivToContinuousLinearEquiv
      (by simp), rfl⟩
  have heq (t : ℝ) (ht : t ∈ J) (x : E) (hx : x ∈ f.source) :
      brf e f r0 hr0 (t, x) =
        (S.flow.metric t).c7 A x :=
    wK0 e f.open_source f.contMDiffOn aEP r0 hr0
      hab hJ hNo r hr hr' (hJI t ht) (jOL ht) hx
  refine ⟨?_, ?_⟩
  · exact ((bdY S.flow f.open_source hA).mono
      (prod_mono jOL Subset.rfl)).congr (fun p hp => heq p.1 hp.1 p.2 hp.2)
  · intro t ht x hx
    have acP : (fun y => brf e f r0 hr0 (t, y)) =ᶠ[𝓝 x]
        (S.flow.metric t).c7 A := by
      filter_upwards [f.open_source.mem_nhds hx] with y hy
      exact heq t ht y hy
    rw [aaI.dnM acP]
    exact (wK1 S.flow f.open_source hA hi
      (jOL ht) hx).congr_mono (fun s hs => heq s hs x hx) (heq t ht x hx) jOL
end PoincareMT.rH
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology ENNReal
namespace PoincareMT.rH
open M36 RiemannianMetric
noncomputable def cbU (g₀ : k5)
    (v : cZ) : cZ :=
  auy g₀ (aEe g₀ 0 * ‖v‖) • (‖v‖⁻¹ • v)
noncomputable def dEh (g₀ : k5)
    (x : cZ) : cZ :=
  (acJ g₀ ‖x‖ / aEe g₀ 0) • (‖x‖⁻¹ • x)
theorem gFf (g₀ : k5) :
    cbU g₀ 0 = 0 := by
  simp [cbU]
theorem iq2 (g₀ : k5) :
    dEh g₀ 0 = 0 := by
  simp [dEh]
theorem wLG (g₀ : k5)
    (v : cZ) :
    ‖cbU g₀ v‖ =
      auy g₀ (aEe g₀ 0 * ‖v‖) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [gFf, gET]
  have hr : 0 < auy g₀ (aEe g₀ 0 * ‖v‖) :=
    (bPU g₀ _).mpr
      (mul_pos (bDh g₀ 0) (norm_pos_iff.mpr hv))
  simp [cbU, norm_smul, Real.norm_eq_abs,
    abs_of_pos hr, norm_ne_zero_iff.mpr hv]
theorem wLH (g₀ : k5)
    (x : cZ) :
    ‖dEh g₀ x‖ = acJ g₀ ‖x‖ / aEe g₀ 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [iq2, aXq]
  have hr : 0 < acJ g₀ ‖x‖ / aEe g₀ 0 :=
    div_pos (eTG g₀ (norm_pos_iff.mpr hx)) (bDh g₀ 0)
  rw [dEh, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  simp [norm_smul, norm_ne_zero_iff.mpr hx]
theorem jOM (g₀ : k5)
    (v : cZ) :
    dEh g₀ (cbU g₀ v) = v := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [gFf, iq2]
  have aB7 := norm_ne_zero_iff.mpr hv
  have hr : auy g₀ (aEe g₀ 0 * ‖v‖) ≠ 0 :=
    ((bPU g₀ _).mpr
      (mul_pos (bDh g₀ 0) (norm_pos_iff.mpr hv))).ne'
  unfold dEh
  rw [wLG, cS0,
    mul_div_cancel_left₀ _ (bDh g₀ 0).ne']
  simp only [cbU, smul_smul]
  have hc : ‖v‖ *
      ((auy g₀ (aEe g₀ 0 * ‖v‖))⁻¹ *
        (auy g₀ (aEe g₀ 0 * ‖v‖) * ‖v‖⁻¹)) = 1 := by
    rw [inv_mul_cancel_left₀ hr, mul_inv_cancel₀ aB7]
  rw [hc, one_smul]
theorem wLf (g₀ : k5)
    (x : cZ) :
    cbU g₀ (dEh g₀ x) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [iq2, gFf]
  have hxnorm := norm_ne_zero_iff.mpr hx
  have hR := (eTG g₀ (norm_pos_iff.mpr hx)).ne'
  have hc := (bDh g₀ 0).ne'
  unfold cbU
  rw [wLH, mul_div_cancel₀ _ hc,
    dTW]
  simp only [dEh, smul_smul]
  have hs : ‖x‖ * ((acJ g₀ ‖x‖ / aEe g₀ 0)⁻¹ *
      (acJ g₀ ‖x‖ / aEe g₀ 0 * ‖x‖⁻¹)) = 1 := by
    field_simp
  rw [hs, one_smul]
theorem pq4 (g₀ : k5)
    (v : cZ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ γ : ℝ → cZ,
      g₀.metric.og γ (Ioo (-ε) (1 + ε)) ∧ γ 0 = 0 ∧
      Qv γ v 0 ∧ γ 1 = cbU g₀ v := by
  rcases eq_or_ne v 0 with rfl | hv
  · exact ⟨1, zero_lt_one, fun _ => 0, g₀.metric.e9r 0 _, rfl,
      hasDerivAt_const 0 0, (gFf g₀).symm⟩
  let x := cbU g₀ v
  have hx : x ≠ 0 := by
    intro hz
    have h := jOM g₀ v
    change dEh g₀ x = v at h
    rw [hz, iq2] at h
    exact hv h.symm
  let R := acJ g₀ ‖x‖ + 1
  have hR : 0 < R := by
    dsimp only [R]
    linarith [jON g₀ x]
  have hcompact : Qh (closure (g₀.metric.ball 0 R)) := by
    rw [dcR g₀ hR]
    exact byJ g₀ hR.le
  have apn : x ∈ g₀.metric.ball 0 R := by
    change g₀.metric.edist 0 x < ENNReal.ofReal R
    rw [cht, ENNReal.ofReal_lt_ofReal_iff hR]
    dsimp only [R]
    linarith
  obtain ⟨ε, hε, γ, hγ, hγ0, hγ1, hmin⟩ :=
    g₀.metric.cro 0 x hR hcompact apn
  refine ⟨ε, hε, γ, hγ, hγ0, ?_, hγ1⟩
  have hd := wLI g₀ hε hγ hγ0 hγ1 hx hmin
  change HasDerivAt γ (dEh g₀ (cbU g₀ v)) 0
    at hd
  simpa only [jOM] using hd
theorem lMz (g₀ : k5)
    {e : cZ → cZ} {V : Set cZ}
    (hexp : ∀ v ∈ V, ∃ ε : ℝ, 0 < ε ∧ ∃ γ : ℝ → cZ,
      g₀.metric.og γ (Ioo (-ε) (1 + ε)) ∧ γ 0 = 0 ∧
      Qv (fun t => extChartAt (𝓡 3) (0 : cZ) (γ t)) v 0 ∧
      γ 1 = e v) :
    EqOn e (cbU g₀) V := by
  intro v hv
  obtain ⟨ε, hε, γ, hγ, hγ0, hγv, hγ1⟩ := hexp v hv
  obtain ⟨δ, hδ, η, hη, hη0, hηv, hη1⟩ := pq4 g₀ v
  have wLJ : Qv
      (fun t => extChartAt (𝓡 3) (0 : cZ) (η t)) v 0 := by
    simpa only [cZ, extChartAt_self_eq, modelWithCornersSelf_coe,
      id_eq] using hηv
  have hγ' : g₀.metric.og γ (Icc (0 : ℝ) 1) :=
    fun t ht => hγ t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hη' : g₀.metric.og η (Icc (0 : ℝ) 1) :=
    fun t ht => hη t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact hγ1.symm.trans
    ((eKp hγ' hη' hγ0 hη0 hγv wLJ).trans hη1)
end PoincareMT.rH
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.azy
variable {g₀ : k5} {S : l5.{u}}
  {g : RiemannianMetric 3 S.carrier} {tip : S.carrier} {scale eta : ℝ}
set_option backward.isDefEq.respectTransparency false in
theorem wLv (Q : azy g₀ S g tip scale eta)
    {y : S.carrier} (hy : y ∈ Q.map '' g₀.metric.ball 0 eta⁻¹)
    (w : Qd (𝓡 3) y) :
    (scale ^ 2 * (1 - eta)) * g₀.metric.inner (Q.inverse y)
        (mfderiv (𝓡 3) (𝓡 3) Q.inverse y w)
        (mfderiv (𝓡 3) (𝓡 3) Q.inverse y w) ≤ g.inner y w w := by
  let e := Q.toPartialDiffeomorph
  have hD : e.toOpenPartialHomeomorph.MDifferentiable (𝓡 3) (𝓡 3) :=
    ⟨e.mdifferentiableOn (by simp), e.symm.mdifferentiableOn (by simp)⟩
  have hd := hD.comp_symm_deriv hy
  have hcancel : mfderiv (𝓡 3) (𝓡 3) Q.map (Q.inverse y)
      (mfderiv (𝓡 3) (𝓡 3) Q.inverse y w) = w :=
    congrArg (fun L => L w) hd
  have hx : Q.inverse y ∈ g₀.metric.ball 0 eta⁻¹ := e.map_target hy
  have hb := (Q.lMt hx (mfderiv (𝓡 3) (𝓡 3) Q.inverse y w)).1
  rw [hcancel, Q.z7 hy] at hb
  calc
    _ = scale ^ 2 * ((1 - eta) * g₀.metric.inner (Q.inverse y)
        (mfderiv (𝓡 3) (𝓡 3) Q.inverse y w)
        (mfderiv (𝓡 3) (𝓡 3) Q.inverse y w)) := by ring
    _ ≤ scale ^ 2 * (scale⁻¹ ^ 2 * g.inner y w w) :=
      mul_le_mul_of_nonneg_left hb (sq_nonneg scale)
    _ = g.inner y w w := by field_simp [Q.iO.ne']
theorem wLw
    (Q : azy g₀ S g tip scale eta) (jh : eta < 1)
    {r : ℝ} (hr : 0 < r) (boA : r < eta⁻¹) :
    g.ball tip (Real.sqrt (scale ^ 2 * (1 - eta)) * r) ⊆
      Q.map '' g₀.metric.ball 0 r := by
  let c := scale ^ 2 * (1 - eta)
  have hc : 0 < c := mul_pos (sq_pos_of_pos Q.iO) (sub_pos.mpr jh)
  let k := aEY g₀.metric c hc
  let e := Q.toPartialDiffeomorph
  have hsub : g₀.metric.ball 0 r ⊆ e.source := fun _ hx =>
    hx.trans_le (ENNReal.ofReal_le_ofReal boA.le)
  have hopen : IsOpen (g₀.metric.ball 0 r) := by
    rw [M36.bf2 g₀ hr]
    exact Metric.isOpen_ball
  have hU : IsOpen (Q.map '' g₀.metric.ball 0 r) :=
    e.toOpenPartialHomeomorph.isOpen_image_of_subset_source hopen hsub
  have hzero : (0 : cZ) ∈ g₀.metric.ball 0 r := by
    rw [M36.bf2 g₀ hr]
    exact Metric.mem_ball_self ((M36.bPU g₀ r).mpr hr)
  have htip : tip ∈ Q.map '' g₀.metric.ball 0 r := ⟨0, hzero, Q.cuI⟩
  have iq6 : closure (Q.map '' g₀.metric.ball 0 r) ⊆ e.target := by
    rw [Q.cnm hr boA]
    rintro _ ⟨x, hx, rfl⟩
    exact mem_image_of_mem Q.map
      (hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr Q.aIP)).mpr boA))
  have wLx : Q.inverse tip = 0 := by
    exact (congrArg Q.inverse Q.cuI.symm).trans (Q.tA (hsub hzero))
  apply g.fUQ k Q.inverse hU htip
  · intro y hy
    exact (e.symm.contMDiffOn y (iq6 hy)).contMDiffAt
      (e.open_target.mem_nhds (iq6 hy))
  · intro y hy w
    exact Q.wLv (iq6 hy) w
  · intro y hy
    rw [Q.dcV hr boA] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have ax7 : x ∈ g₀.metric.ball 0 eta⁻¹ := by
      change g₀.metric.edist 0 x < ENNReal.ofReal eta⁻¹
      rw [hx]
      exact (ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr Q.aIP)).mpr boA
    change ENNReal.ofReal (Real.sqrt c * r) ≤
      (aEY g₀.metric c hc).edist (Q.inverse tip) (Q.inverse (Q.map x))
    rw [wLx, Q.tA ax7, iqQ, hx,
      ENNReal.ofReal_mul (Real.sqrt_nonneg c)]
theorem pqX
    (Q : azy g₀ S g tip scale eta) (jh : eta < 1)
    {r : ℝ} (hr : 0 < r) (boA : r < eta⁻¹) :
    Qh (closure (g.ball tip (Real.sqrt (scale ^ 2 * (1 - eta)) * r))) := by
  have hcompact : Qh (closure (Q.map '' g₀.metric.ball 0 r)) := by
    rw [Q.cnm hr boA]
    apply (M36.byJ g₀ hr.le).image_of_continuousOn
    apply Q.agA.continuousOn.mono
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr Q.aIP)).mpr boA)
  exact hcompact.of_isClosed_subset isClosed_closure
    (closure_mono (Q.wLw jh hr boA))
end PoincareMT.azy
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
local notation "E" => EuclideanSpace ℝ (Fin 3)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {g0 : k5} {K : agd} {P : aEX}
  {slice : ℝ → l5.{u}}
  {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {T b : ℝ}
theorem prp
    (event : amG g0 K P slice metric T)
    (q : (slice event.kQ).carrier) {U : Set E}
    (lC : U ⊆ (extChartAt (𝓡 3) q).target)
    (hret : (extChartAt (𝓡 3) q).symm '' U ⊆ interior event.acu)
    {x : E} (hx : x ∈ U) :
    (mfderiv (𝓡 3) (𝓡 3)
      (event.abT.map ∘ (extChartAt (𝓡 3) q).symm) x).IsInvertible := by
  have hc := (contMDiffOn_extChartAt_symm (I := 𝓡 3) (n := ∞) q).contMDiffAt
    ((isOpen_extChartAt_target q).mem_nhds (lC hx))
  have gFh := hret (mem_image_of_mem _ hx)
  have hr := event.abT.agA.contMDiffAt
    (mem_interior_iff_mem_nhds.mp gFh)
  have hi : (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm x).IsInvertible := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      isInvertible_mfderivWithin_extChartAt_symm (lC hx)
  have hl := (dTQ event.abT).isLocalDiffeomorphAt
    (𝓡 3) (𝓡 3) ∞ gFh
  have hj : (mfderiv (𝓡 3) (𝓡 3) event.abT.map
      ((extChartAt (𝓡 3) q).symm x)).IsInvertible :=
    ⟨hl.mfderivToContinuousLinearEquiv (by simp), rfl⟩
  rw [mfderiv_comp x (hr.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))]
  exact hj.comp hi
theorem wMw
    (event : amG g0 K P slice metric T)
    (G : bY 3 (slice T).carrier (Icc T b)) (hTb : T < b)
    (q : (slice event.kQ).carrier) {U : Set E} (hU : IsOpen U)
    (lC : U ⊆ (extChartAt (𝓡 3) q).target)
    (hret : (extChartAt (𝓡 3) q).symm '' U ⊆ interior event.acu)
    {t : ℝ} (ht : t ∈ Ioo event.kQ b) (hne : t ≠ T)
    {x : E} (hx : x ∈ U) :
    Qv (fun s => bJo event G q (s, x))
      (aaI.a5C 3 (aaI.aax
        (fun y => bJo event G q (t, y)) x)) t := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let F := Poincare.Geometry.bY.ad8.asr event.aiO
      Ioo_subset_Ico_self ordConnected_Ioo (Ioo_infinite event.ag9).nontrivial
    have hi (y : E) (hy : y ∈ U) :
        (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm y).IsInvertible := by
      simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
        isInvertible_mfderivWithin_extChartAt_symm (lC hy)
    have hd := eTM F isOpen_Ioo hU
      ((contMDiffOn_extChartAt_symm q).mono lC) hi ⟨ht.1, hlt⟩ hx
    have heq : (fun s => bJo event G q (s, x)) =ᶠ[𝓝 t]
        (fun s => (F.metric s).c7 (extChartAt (𝓡 3) q).symm x) := by
      filter_upwards [Iio_mem_nhds hlt] with s hs
      change s < T at hs
      simp only [bJo, if_pos hs, F,
        Poincare.Geometry.bY.ad8.asr]
    simpa only [bJo, if_pos hlt, F,
      Poincare.Geometry.bY.ad8.asr] using
        hd.congr_of_eventuallyEq heq
  · let F := Poincare.Geometry.bY.ad8.asr G
      Ioo_subset_Icc_self ordConnected_Ioo (Ioo_infinite hTb).nontrivial
    have he := jOT event q lC hret
    have hi := fun y hy => prp event q lC hret
      (x := y) hy
    have hd := eTM F isOpen_Ioo hU he hi ⟨hgt, ht.2⟩ hx
    have heq : (fun s => bJo event G q (s, x)) =ᶠ[𝓝 t]
        (fun s => (F.metric s).c7
          (event.abT.map ∘ (extChartAt (𝓡 3) q).symm) x) := by
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      change T < s at hs
      simp only [bJo, if_neg (not_lt_of_gt hs), F,
        Poincare.Geometry.bY.ad8.asr]
    simpa only [bJo, if_neg (not_lt_of_gt hgt), F,
      Poincare.Geometry.bY.ad8.asr] using
        hd.congr_of_eventuallyEq heq
theorem wMx
    (event : amG g0 K P slice metric T)
    (G : bY 3 (slice T).carrier (Icc T b))
    (q : (slice event.kQ).carrier) {U : Set E}
    (lC : U ⊆ (extChartAt (𝓡 3) q).target)
    (hret : (extChartAt (𝓡 3) q).symm '' U ⊆ interior event.acu)
    (t : ℝ) {x : E} (hx : x ∈ U) :
    (bJo event G q (t, x)).IsInvertible := by
  unfold bJo
  split_ifs
  · exact (event.aiO.metric t).aDh q (lC hx)
  · exact (G.metric t).aVi
      (prp event q lC hret hx).injective
theorem wMp
    (event : amG g0 K P slice metric T)
    (G : bY 3 (slice T).carrier (Icc T b)) (hTb : T < b)
    (ahL : G.metric T = metric T)
    (q : (slice event.kQ).carrier) (hq : q ∈ interior event.acu)
    {U : Set E} (hU : IsOpen U) (lC : U ⊆ (extChartAt (𝓡 3) q).target)
    (hret : (extChartAt (𝓡 3) q).symm '' U ⊆ interior event.acu) :
    Ql ℝ ∞ (bJo event G q) (Ioo event.kQ b ×ˢ U) ∧
      ∀ t ∈ Ioo event.kQ b, ∀ x ∈ U,
        Qv (fun s => bJo event G q (s, x))
          (aaI.a5C 3 (aaI.aax
            (fun y => bJo event G q (t, y)) x)) t := by
  have qO := wMq
    event G hTb ahL q hq hU lC hret
  have ao6 : Ql ℝ ∞ (bJo event G q)
      ((Ioo event.kQ b \ {T}) ×ˢ U) := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    have hne : t ≠ T := by simpa only [mem_singleton_iff] using ht.2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ((prk event G q hU lC).contDiffAt
        ((isOpen_Ioo.prod hU).mem_nhds ⟨⟨ht.1.1, hlt⟩, hx⟩)).contDiffWithinAt
    · have hs := (prm event G q hU lC hret).mono
        (prod_mono Ioo_subset_Ico_self Subset.rfl)
      exact (hs.contDiffAt
        ((isOpen_Ioo.prod hU).mem_nhds ⟨⟨hgt, ht.1.2⟩, hx⟩)).contDiffWithinAt
  have hinv : ∀ p ∈ Ioo event.kQ b ×ˢ U,
      (bJo event G q p).IsInvertible :=
    fun p hp => wMx event G q lC hret p.1 hp.2
  have aoC : ∀ t ∈ Ioo event.kQ b, t ∉ ({T} : Set ℝ) → ∀ x ∈ U,
      Qv (fun s => bJo event G q (s, x))
        (aaI.a5C 3 (aaI.aax
          (fun y => bJo event G q (t, y)) x)) t := by
    intro t ht hnot x hx
    exact wMw event G hTb q hU lC hret ht
      (by simpa only [mem_singleton_iff] using hnot) hx
  have hs := pqZ isOpen_Ioo hU (finite_singleton T)
    ao6 (fun t _ => wMs event G q hU lC hret t)
    qO hinv aoC
  refine ⟨hs, ?_⟩
  intro t ht x hx
  exact pq1 isOpen_Ioo (finite_singleton T)
    hs.continuousOn qO hinv aoC ht hx
end PoincareMT.rH
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.rH
open M36
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "IC" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
local notation "axis" => EuclideanSpace.basisFun (Fin 3) ℝ 2
variable {M : Type*} [Qc M] [Qf E M]
  [Qg (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem wI7 (N : d9 g)
    (cQ : N.epsilon ≤ 1 / 12) {x : M} (hx : x ∈ N.carrier)
    (w : Qd (𝓡 3) x) :
    ((1 - 6 * N.epsilon) / N.connection.aF N.center) *
      ((mfderiv (𝓡 3) IC N.dD x w).2) ^ 2 ≤ g.inner x w w := by
  let e := lL4 N
  have hD : e.toOpenPartialHomeomorph.MDifferentiable IC (𝓡 3) :=
    ⟨e.mdifferentiableOn (by simp), e.symm.mdifferentiableOn (by simp)⟩
  have hcancel : mfderiv IC (𝓡 3) N.cO (N.dD x)
      (mfderiv (𝓡 3) IC N.dD x w) = w :=
    congrArg (fun L => L w) (hD.comp_symm_deriv hx)
  let v := mfderiv (𝓡 3) IC N.dD x w
  have hbound := lLG N (N.dD x)
    (N.aa3 x hx).2 v
  rw [iqN] at hbound
  change (1 - 6 * N.epsilon) * (2 * (v.1 0 ^ 2 + v.1 1 ^ 2) + v.2 ^ 2) ≤
    N.connection.aF N.center *
      g.inner (N.cO (N.dD x))
        (mfderiv IC (𝓡 3) N.cO (N.dD x) v)
        (mfderiv IC (𝓡 3) N.cO (N.dD x) v) at hbound
  rw [hcancel, bk7 N hx] at hbound
  change ((1 - 6 * N.epsilon) / N.connection.aF N.center) * v.2 ^ 2 ≤ _
  rw [div_mul_eq_mul_div, div_le_iff₀ N.aiy]
  have hnonneg : 0 ≤ 1 - 6 * N.epsilon := by linarith
  nlinarith [mul_nonneg hnonneg (add_nonneg (sq_nonneg (v.1 0)) (sq_nonneg (v.1 1)))]
noncomputable def ebn (N : d9 g) (x : M) : E :=
  (N.dD x).2 • axis
theorem wIZ (N : d9 g)
    {x : M} (hx : x ∈ N.carrier) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (ebn N) x := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight axis
  exact L.contMDiff.contMDiffAt.comp x (dEf N hx).snd
theorem wI8 (N : d9 g)
    {x : M} (hx : x ∈ N.carrier) (w : Qd (𝓡 3) x) :
    mfderiv (𝓡 3) (𝓡 3) (ebn N) x w =
      (mfderiv (𝓡 3) IC N.dD x w).2 • axis := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight axis
  have hi := ((dEf N hx).mdifferentiableAt (by simp)).hasMFDerivAt
  have hp := (hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ))
    (N.dD x)).comp x hi
  have h := L.hasMFDerivAt.comp x hp
  exact congrArg (fun D => D w) h.mfderiv
theorem wI0 (N : d9 g)
    (cQ : N.epsilon ≤ 1 / 12) {x : M} (hx : x ∈ N.carrier)
    (w : Qd (𝓡 3) x) :
    ((1 - 6 * N.epsilon) / N.connection.aF N.center) *
      (RiemannianMetric.aFI 3).inner (ebn N x)
        (mfderiv (𝓡 3) (𝓡 3) (ebn N) x w)
        (mfderiv (𝓡 3) (𝓡 3) (ebn N) x w) ≤ g.inner x w w := by
  rw [RiemannianMetric.a8E, wI8 N hx,
    real_inner_self_eq_norm_sq]
  simpa only [norm_smul, Real.norm_eq_abs, OrthonormalBasis.norm_eq_one,
    mul_one, sq_abs] using wI7 N cQ hx w
end PoincareMT.rH
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology ENNReal ContinuousMap
namespace PoincareMT.rH
theorem ah5.gEX {length : ℝ} {center : cZ}
    (N : ah5 length center) :
    Qn (𝓡 2) (𝓡 3) ∞ (fun z : aZ => N.coordinate (z, 0)) := by
  intro z
  have hz : (z, (0 : ℝ)) ∈ univ ×ˢ Ioo (-length) length :=
    ⟨mem_univ _, neg_neg_of_pos N.length_pos, N.length_pos⟩
  exact (N.av5.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds hz)).comp z
    (contMDiffAt_id.prodMk contMDiffAt_const)
def ah5.azv {length : ℝ} {center : cZ}
    (N : ah5 length center) : C(aZ, cZ) :=
  ⟨fun z => N.coordinate (z, 0), (ah5.gEX N).continuous⟩
theorem iqx (g0 : k5)
    {K : Set cZ} (hK : Qh K) (A : ℝ) :
    ∃ R : ℝ, 0 < R ∧ A < R ∧ K ⊆ g0.metric.ball 0 R := by
  have hc : Qm (fun y : cZ => M36.acJ g0 ‖y‖) :=
    (M36.bGb g0).continuous.comp continuous_norm
  obtain ⟨B, hB⟩ := hK.bddAbove_image hc.continuousOn
  let R := max 0 (max A B) + 1
  have hR : 0 < R := by dsimp [R]; linarith only [le_max_left (0 : ℝ) (max A B)]
  have hAR : A < R := by
    dsimp [R]
    linarith only [(le_max_left A B).trans (le_max_right (0 : ℝ) (max A B))]
  refine ⟨R, hR, hAR, ?_⟩
  intro y hy
  change g0.metric.edist 0 y < ENNReal.ofReal R
  rw [M36.cht, ENNReal.ofReal_lt_ofReal_iff hR]
  have hb := hB (mem_image_of_mem _ hy)
  have hBR := (le_max_right A B).trans (le_max_right (0 : ℝ) (max A B))
  dsimp only [R]
  linarith only [hb, hBR]
theorem ah5.wH3 {length : ℝ} {center : cZ}
    (N : ah5 length center) (g0 : k5) (A : ℝ) :
    ∃ R : ℝ, 0 < R ∧ A < R ∧
      ∀ z : aZ, N.coordinate (z, 0) ∈ g0.metric.ball 0 R := by
  obtain ⟨R, hR, hAR, hsub⟩ := iqx g0
    (isCompact_range (ah5.azv N).continuous) A
  exact ⟨R, hR, hAR, fun z => hsub (mem_range_self z)⟩
theorem wH4 (g0 : k5) {R : ℝ} (hR : 0 < R) :
    ContractibleSpace (g0.metric.ball 0 R) := by
  rw [M36.bf2 g0 hR]
  exact (convex_ball (0 : cZ) _).contractibleSpace
    ⟨0, Metric.mem_ball_self ((M36.bPU g0 R).mpr hR)⟩
theorem wH5
    (g0 : k5) {R : ℝ} (hR : 0 < R)
    {X : Type*} [Qc X] [T2Space X]
    (f : C(aZ, g0.metric.ball 0 R)) (g : C(g0.metric.ball 0 R, X)) :
    ¬ IsLocalHomeomorph (g.comp f) := by
  let : ContractibleSpace (g0.metric.ball 0 R) := wH4 g0 hR
  have hf : f.Nullhomotopic := (id_nullhomotopic (g0.metric.ball 0 R)).comp_left f
  intro hlocal
  exact wH2 (g.comp f) hlocal (hf.comp_right g)
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
open PoincareMT.M36
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem wHh (P : aqZ.{u}) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : Type u} [Qc M]
      [Qf E M] [Qg (𝓡 3) ∞ M] [T2Space M]
      {g : RiemannianMetric 3 M} (N : d9 g),
      N.epsilon ≤ 1 / 36 → 4 ≤ ⌊N.epsilon⁻¹⌋₊ → ∀ x ∈ N.carrier,
        |N.connection.laplacian N.connection.aF x +
          2 * N.connection.z6 x| ≤
            C * N.connection.aF N.center ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := wHi
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ g N cQ horder x hx
  let z := N.dD x
  have hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    (N.aa3 x hx).2
  have hzero := bmU N hz
  obtain ⟨gE, DE, V, hV, hV0, hVD, d7⟩ :=
    lLv N z.1 z.2 hzero
  have hcoeff : gE.jd =ᶠ[𝓝 0]
      amj (fun q v w => byE N q v w) z.1 z.2 := by
    filter_upwards [hV.mem_nhds hV0] with q hq
    exact (d7 q hq).trans (evk N z.1 z.2
      (hVD hq))
  have hlocal := hbound N cQ horder z hz gE DE hcoeff
  have ay2 := ppd DE (cnj N)
    hV (fun q hq => (a9g N z.1 z.2 (hVD hq)).contMDiffWithinAt)
    (fun q hq => chv N z.1 z.2 (hVD hq))
    (fun q hq v w => congrArg (fun B : E →L[ℝ] E →L[ℝ] ℝ => B v w) (d7 q hq))
    hV0 (flo P (cnj N) _)
  have hpoint : aku N z.1 z.2 0 = x := by
    rw [cJg]
    exact bk7 N hx
  rw [ay2, hpoint] at hlocal
  have jg := jN4 N.connection N.aiy x
    (flo P N.connection)
  change (cnj N).laplacian
      (cnj N).aF x +
      2 * (cnj N).z6 x = _ at jg
  rw [jg, abs_div, abs_of_pos (sq_pos_of_pos N.aiy)] at hlocal
  exact (div_le_iff₀ (sq_pos_of_pos N.aiy)).mp hlocal
theorem wHj {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (cQ : epsilon ≤ 1 / 200) :
    epsilon ≤ 1 / 36 ∧ 4 ≤ ⌊epsilon⁻¹⌋₊ := by
  refine ⟨by linarith, Nat.le_floor ?_⟩
  have hinv : (4 : ℝ) ≤ epsilon⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hepsilon]
    linarith
  exact hinv
end PoincareMT.rH
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.rH
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem ebf {g h : RiemannianMetric 3 E}
    (D : aO g) (m : ℕ) (x : E) {epsilon : ℝ}
    (hbound : g.acp (D.aaC (aUL g h) m) x ≤
      epsilon) (v : Fin (2 + m) → E) :
    |D.aaC (aUL g h) m x v| ≤
      epsilon * ∏ i, g.cV x (v i) := by
  obtain ⟨A, hA⟩ :=
    (D.bdw (gEP g h) m).1 x
  exact (bSa g _ x A hA v).trans
    (mul_le_mul_of_nonneg_right hbound (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _))
theorem ppx {g h : RiemannianMetric 3 E}
    (D : aO g) (D' : aO h) (x : E) {epsilon : ℝ}
    (hbound : g.acp (D.aaC (aUL g h) 1) x ≤
      epsilon) (u v w : E) :
    |h.inner x (a5P g h x u v) w| ≤
      (3 / 2 : ℝ) * epsilon * (g.cV x u * g.cV x v * g.cV x w) := by
  have h1 := ebf D 1 x hbound ![u, v, w]
  have h2 := ebf D 1 x hbound ![v, w, u]
  have h3 := ebf D 1 x hbound ![w, u, v]
  simp only [aO.aaC, Fin.prod_univ_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.prod_univ_zero, mul_one] at h1 h2 h3
  have heq := ppy D D' x u v w
  have h : |D.j7 (aUL g h) x ![u, v, w] +
      D.j7 (aUL g h) x ![v, w, u] -
      D.j7 (aUL g h) x ![w, u, v]| ≤
      |D.j7 (aUL g h) x ![u, v, w]| +
      |D.j7 (aUL g h) x ![v, w, u]| +
      |D.j7 (aUL g h) x ![w, u, v]| :=
    (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  rw [← heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  nlinarith! only [h, h1, h2, h3]
theorem ppw {g h : RiemannianMetric 3 E}
    (D : aO g) (D' : aO h) (x : E) {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon) (cQ : epsilon ≤ 1 / 4)
    (hzero : g.acp (D.aaC (aUL g h) 0) x ≤
      epsilon)
    (hone : g.acp (D.aaC (aUL g h) 1) x ≤
      epsilon) (u v : E) :
    g.cV x (a5P g h x u v) ≤
      2 * epsilon * (g.cV x u * g.cV x v) := by
  let c := a5P g h x u v
  have hc0 : 0 ≤ g.cV x c := Real.sqrt_nonneg _
  have hp : 0 ≤ g.cV x u * g.cV x v :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hgg : 0 ≤ g.inner x c c := by
    by_cases hc : c = 0
    · simp [hc]
    · exact (g.pos x c hc).le
  have hsq : g.cV x c ^ 2 = g.inner x c c := Real.sq_sqrt hgg
  have yJ := ebf D 0 x hzero ![c, c]
  simp! only [Nat.add_zero, aO.aaC, aUL,
    Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ← sq, hsq] at yJ
  have d7 : (3 / 4 : ℝ) * g.cV x c ^ 2 ≤ h.inner x c c := by
    have hh := (abs_le.mp yJ).1
    have he := mul_le_mul_of_nonneg_right cQ hgg
    nlinarith! only [hh, he, hsq]
  have hconn := ppx D D' x hone u v c
  change |h.inner x c c| ≤ _ at hconn
  have hc : (3 / 4 : ℝ) * g.cV x c ^ 2 ≤
      (3 / 2 : ℝ) * epsilon *
        (g.cV x u * g.cV x v * g.cV x c) :=
    d7.trans ((le_abs_self _).trans hconn)
  by_cases hz : g.cV x c = 0
  · rw [hz]
    exact mul_nonneg (mul_nonneg (by norm_num) hepsilon) hp
  · have hpos : 0 < g.cV x c := lt_of_le_of_ne hc0 (Ne.symm hz)
    nlinarith only [hc, hpos]
end PoincareMT.rH
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.rH
open abq
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem ppu (g h : RiemannianMetric 3 E) :
    ContDiff ℝ ∞ (a5P g h) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact (aOg (h.afL x)
    (h.akx x)).sub
    (aOg (g.afL x)
      (g.akx x))
noncomputable def dEe (g h : RiemannianMetric 3 E)
    (x d u v : E) : E :=
  fderiv ℝ (a5P g h) x d u v +
    aaZ g.jd x d (a5P g h x u v) -
    a5P g h x (aaZ g.jd x d u) v -
    a5P g h x u (aaZ g.jd x d v)
theorem wHp {g h : RiemannianMetric 3 E}
    (D : aO g) (D' : aO h) (x u v w : E) :
    (D'.curvature x u v w : E) = HAdd.hAdd (α := E) (β := E) (γ := E) (D.curvature x u v w)
      (dEe g h x u v w -
        dEe g h x v u w) +
      (a5P g h x u (a5P g h x v w) -
        a5P g h x v (a5P g h x u w)) := by
  have hg := (aOg (g.afL x)
    (g.akx x)).differentiableAt (by simp)
  have hh := (aOg (h.afL x)
    (h.akx x)).differentiableAt (by simp)
  rw [← fa4 D', ← fa4 D,
    dxM hh,
    dxM hg]
  have hs := cqW
    ((g.afL x).differentiableAt (by simp))
    (Filter.Eventually.of_forall fun y a b => g.symm y a b) u v
  have hdiff : fderiv ℝ (a5P g h) x =
      fderiv ℝ (aaZ h.jd) x -
      fderiv ℝ (aaZ g.jd) x := fderiv_fun_sub hh hg
  simp only [dEe, hdiff, a5P,
    ah8.aWd]
  convert wGe
      (aaZ g.jd x)
      (aaZ h.jd x)
      (fderiv ℝ (aaZ g.jd) x)
      (fderiv ℝ (aaZ h.jd) x) u v w hs using 1
noncomputable def flq (T : r6 3 E 3) :
    r6 3 E 3 := fun x v =>
  T x v + T x (v ∘ (Equiv.swap 0 1).trans (Equiv.swap 0 2)) -
    T x (v ∘ (Equiv.swap 0 2).trans (Equiv.swap 0 1))
theorem wHq (T : r6 3 E 3) (x u v w : E) :
    flq T x ![u, v, w] =
      T x ![u, v, w] + T x ![v, w, u] - T x ![w, u, v] := by
  have h1 : (![u, v, w] ∘ (Equiv.swap 0 1).trans (Equiv.swap 0 2)) = ![v, w, u] := by
    funext i
    fin_cases i <;> simp! [Equiv.swap_apply_def, Fin.ext_iff]
  have h2 : (![u, v, w] ∘ (Equiv.swap 0 2).trans (Equiv.swap 0 1)) = ![w, u, v] := by
    funext i
    fin_cases i <;> simp! [Equiv.swap_apply_def, Fin.ext_iff]
  simp only [flq, h1, h2]
theorem wHr {T : r6 3 E 3}
    (hT : vX T) : vX (flq T) :=
  (hT.add (hT.perm ((Equiv.swap 0 1).trans (Equiv.swap 0 2)))).sub
    (hT.perm ((Equiv.swap 0 2).trans (Equiv.swap 0 1)))
theorem wHs {g : RiemannianMetric 3 E} (D : aO g)
    {T : r6 3 E 3} (hT : vX T)
    (x d u v w : E) :
    D.j7 (flq T) x ![d, u, v, w] =
      D.j7 T x ![d, u, v, w] +
      D.j7 T x ![d, v, w, u] -
      D.j7 T x ![d, w, u, v] := by
  unfold flq
  rw [D.cYN
    (hT.add (hT.perm ((Equiv.swap 0 1).trans (Equiv.swap 0 2))))
    (hT.perm ((Equiv.swap 0 2).trans (Equiv.swap 0 1))),
    D.crw hT
      (hT.perm ((Equiv.swap 0 1).trans (Equiv.swap 0 2)))]
  simp only [D.bpY, Matrix.cons_val_zero]
  have hp1 : Fin.cons d (fun i : Fin 3 =>
      (![d, u, v, w] : Fin 4 → E)
        (((Equiv.swap 0 1).trans (Equiv.swap 0 2)) i).succ) = ![d, v, w, u] := by
    funext i
    fin_cases i <;> rfl
  have hp2 : Fin.cons d (fun i : Fin 3 =>
      (![d, u, v, w] : Fin 4 → E)
        (((Equiv.swap 0 2).trans (Equiv.swap 0 1)) i).succ) = ![d, w, u, v] := by
    funext i
    fin_cases i <;> rfl
  erw [hp1, hp2]
end PoincareMT.rH
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Topology
namespace PoincareMT.rH
open M36 aaI abq
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ
theorem lLB
    (q : ℕ) {a : ℝ} (ha : 0 < a) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : RiemannianMetric 3 E) (x : E),
      (∀ v : E, a * ‖v‖ ^ 2 ≤ g.inner x v v) →
      (∀ j ≤ q + 1, ‖iteratedFDeriv ℝ j g.jd x‖ ≤ B) →
      ∀ j ≤ q, ∀ b c d : Fin 3,
        ‖iteratedFDeriv ℝ j (cBP g b c d) x‖ ≤ C := by
  let D := max B 1
  have hD : 1 ≤ D := le_max_right _ _
  obtain ⟨C, hC, hbound⟩ := @ppz
    (Qa ℝ (Fin 3)) _ _ _ q a ha B D hD
  refine ⟨C, hC, ?_⟩
  intro g x hell qO j hj b c d
  have hzero := qO 0 (by omega)
  rw [norm_iteratedFDeriv_zero] at hzero
  have d7 (l : ℕ) (hl : 1 ≤ l) (hlq : l ≤ q + 1) :
      ‖iteratedFDeriv ℝ l g.jd x‖ ≤ D ^ l :=
    (qO l hlq).trans ((le_max_left _ _).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ hD hl))
  have h := hbound g.jd x (g.afL x)
    hzero hell d7 j hj (e c) (e d)
  have hcoeff : ContDiffAt ℝ ∞
      (fun y => aaZ g.jd y (e c) (e d)) x :=
    ((aOg (g.afL x)
      (g.akx x)).clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have hcomp := ppC hcoeff j (le_of_eq ((e).norm_eq_one b))
  exact hcomp.trans (by simpa only [(e).norm_eq_one, mul_one] using h)
theorem lLs
    (j : ℕ) {a L : ℝ} (ha : 0 < a) (hL : 0 < L) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {g : RiemannianMetric 3 E} (D : aO g)
      (A : E → E →L[ℝ] E →L[ℝ] ℝ) (U : Set E),
      IsOpen U → Ql ℝ ∞ A U →
      ∀ rho : ℝ, 0 ≤ rho → ∀ x : E, x ∈ U →
      (∀ v : E, a * ‖v‖ ^ 2 ≤ g.inner x v v) →
      (∀ m ≤ j + 1, ‖iteratedFDeriv ℝ m g.jd x‖ ≤ B) →
      (∀ b : Fin 3, g.cV x (e b) ≤ L) →
      (∀ m ≤ j, g.acp (D.aaC (k := 2)
        (fun y v => A y (v 0) (v 1) - g.inner y (v 0) (v 1)) m) x ≤ rho) →
      ‖iteratedFDeriv ℝ j (A - g.jd) x‖ ≤ C * rho := by
  obtain ⟨G, hG, bTP⟩ := lLB j ha B
  obtain ⟨C, hC, hbound⟩ :=
    ppE (fun _ => G)
      (fun _ => hG) hL j
  refine ⟨C, hC, ?_⟩
  intro g D A U hU hA rho jD x hx hell qO hframe hnorm
  exact hbound D A U hU hA rho jD x hx hframe (bTP g x hell qO) hnorm
end PoincareMT.rH
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M] [T3Space M] [Qp M]
  [Qf (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem sDa
    (g : RiemannianMetric n M) (D : aO g) (hc : mC g)
    (f : M → ℝ) (p : M) (hfp : f p = 0) (bZQ : ∀ z, 0 ≤ f z)
    (hconvex : ∀ (curve : ℝ → M) (a b : ℝ),
      g.og curve (Icc a b) → ConvexOn ℝ (Icc a b) (f ∘ curve))
    {K C m : ℝ} (hK : 0 ≤ K) (hC : 0 < C)
    (hCK : 2 * C ≤ Poincare.ODE.Jacobi.a5b K)
    (kq : ∀ z, D.iQ z ≤ K)
    (lP : ∀ z, f z = 0 → m ≤ g.aVj hc C z)
    (x : M) (hx : g.aVj hc C x < min m C) :
    ∃ y : M, f y ≤ f x ∧ ∃ H δ : ℝ, 0 < H ∧ 0 < δ ∧
      ∃ F : ℝ → ℝ, ∃ curve : ℝ → M,
        F 0 = g.aVj hc C x ∧ Qv F 0 0 ∧
          ∀ s ∈ Ioo 0 δ, g.aVj hc C (curve s) ≤ F s ∧
            f (curve s) ≤ f y - H * s := by
  let R := 2 * C
  have hR : 0 < R := by dsimp [R]; positivity
  have hCR : C < R := by dsimp [R]; linarith
  have hRK : R ≤ Poincare.ODE.Jacobi.a5b K := hCK
  have hxC := hx.trans_le (min_le_right _ _)
  have hxpos := g.jnF hc hC x
  obtain ⟨L, e, hL, he, he0, hed, ow, afr, hb, _, _, _⟩ :=
    g.oas D x hR hK
      (g.aLd hc x R) (fun z _ => kq z)
  have hbij (z) (hz : z ∈ Metric.ball 0 R) :
      Function.Bijective (mfderiv (𝓡 n) (𝓡 n) e z) :=
    (hb z (by simpa only [min_eq_left hRK] using hz)).1
  obtain ⟨v, w, ev, ew, hv, hw, hvw, heq, hvs, hws, enG, jnG,
      hev, hew, dOg, cGT, eKA, eKB, abx⟩ :=
    g.tts hc x hC hCR hxC
      L e hL he0 hed (fun z hz => (ow z hz).1) he hbij afr
  have hvR := enG hvs
  have hwR := jnG hws
  change (show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) ev v v) =
    -(show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) ew w w) at abx
  have hdv := (hev.eventuallyEq_of_mem (ev.open_source.mem_nhds hvs)).mfderiv_eq
    (I := 𝓡 n) (I' := 𝓡 n)
  have hdw := (hew.eventuallyEq_of_mem (ew.open_source.mem_nhds hws)).mfderiv_eq
    (I := 𝓡 n) (I' := 𝓡 n)
  have hyf : f (e v) ≤ f x := by
    rw [← he0]
    apply g.trG f hconvex he
      (by dsimp [R]; rw [hv]; linarith) (by simpa using hwR)
      (ow v hvR).1 (ow w hwR).1 heq
    have h := abx
    rw [hdv, hdw] at h
    exact h
  have ttt : g.aVj hc C (e v) ≤
      g.aVj hc C x := by
    have h := g.oa6 hc hC.le x
      L e he0 hed he (fun z hz => (ow z hz).1) afr hvR hwR hvw heq
    rw [hv, hw] at h
    linarith
  have hypos : 0 < f (e v) := by
    apply lt_of_le_of_ne (bZQ _)
    intro hzero
    exact (not_le_of_gt (hx.trans_le (min_le_left _ _)))
      ((lP _ hzero.symm).trans ttt)
  obtain ⟨ε, hε, H, hH, curve, aak, cq2, _, _, eHO, _⟩ :=
    g.sDb hc f hconvex
      (show f p < f (e v) by simpa only [hfp] using hypos)
  have aFm := aak.contMDiffAt
    (show (0 : ℝ) ∈ Ioo (-ε) (1 + ε) by constructor <;> linarith)
  have hyv : e v ∈ ev.target := by simpa only [hev hvs] using ev.map_source hvs
  have hyw : e v ∈ ew.target := by
    rw [heq]
    simpa only [hew hws] using ew.map_source hws
  have hiv : ev.symm (e v) = v := by rw [← hev hvs]; exact ev.left_inv hvs
  have hiw : ew.symm (e v) = w := by rw [heq, ← hew hws]; exact ew.left_inv hws
  have ttu (a : Qa ℝ (Fin n)) :
      g.inner (e v) (mfderiv (𝓡 n) (𝓡 n) ev v v)
        (mfderiv (𝓡 n) (𝓡 n) ev v a) = inner ℝ v a := by
    rw [hdv]
    exact afr v hvR a
  have ttv (a : Qa ℝ (Fin n)) :
      g.inner (e v) (mfderiv (𝓡 n) (𝓡 n) ew w w)
        (mfderiv (𝓡 n) (𝓡 n) ew w a) = inner ℝ w a := by
    rw [hdw, heq]
    exact afr w hwR a
  have havg := g.tr7 ev ew dOg cGT
    eKA eKB hyv hyw (by simpa only [hiv, hv] using hxpos)
    (by simp only [hiv, hiw, hv, hw])
    (by
      intro a
      have h := congrArg (fun z : Qa ℝ (Fin n) =>
        g.inner (e v) (show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) ev z z)
          (show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) ev z a) = inner ℝ z a) hiv
      exact h.mpr (ttu a))
    (by
      intro a
      have h := congrArg (fun z : Qa ℝ (Fin n) =>
        g.inner (e v) (show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) ew z z)
          (show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) ew z a) = inner ℝ z a) hiw
      exact h.mpr (ttv a))
    (by
      have hvd := congrArg (fun z : Qa ℝ (Fin n) =>
        show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) ev z z) hiv
      have hwd := congrArg (fun z : Qa ℝ (Fin n) =>
        -(show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) ew z z)) hiw.symm
      exact hvd.trans (abx.trans hwd))
  let F : ℝ → ℝ := fun s => (‖ev.symm (curve s)‖ + ‖ew.symm (curve s)‖) / 2
  have hF0 : F 0 = g.aVj hc C x := by
    dsimp [F]
    rw [cq2, hiv, hiw, hv, hw]
    ring
  have hFd : Qv F 0 0 := by
    have lC := ((contMDiffAt_extChartAt' (I := 𝓡 n) (n := 1)
      (show curve 0 ∈ (chartAt (EuclideanSpace ℝ (Fin n)) (e v)).source by
        rw [cq2]; exact mem_chart_source _ _)).comp 0 aFm).mdifferentiableAt
      (by simp)
    have kKC := lC.differentiableAt.hasDerivAt
    have ttw : HasFDerivAt
        (fun y => (‖ev.symm ((extChartAt (𝓡 n) (e v)).symm y)‖ +
          ‖ew.symm ((extChartAt (𝓡 n) (e v)).symm y)‖) / 2)
        (0 : Qa ℝ (Fin n) →L[ℝ] ℝ)
        (extChartAt (𝓡 n) (e v) (curve 0)) := by rw [cq2]; exact havg
    have hcomp := ttw.comp_hasDerivAt 0 kKC
    have iJ := aFm.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := 𝓡 n) (e v)).mem_nhds
        (show curve 0 ∈ (extChartAt (𝓡 n) (e v)).source by
          rw [cq2]; exact mem_extChartAt_source _))
    have jnH : F =ᶠ[𝓝 0] (fun s =>
        (‖ev.symm ((extChartAt (𝓡 n) (e v)).symm (extChartAt (𝓡 n) (e v) (curve s)))‖ +
         ‖ew.symm ((extChartAt (𝓡 n) (e v)).symm (extChartAt (𝓡 n) (e v) (curve s)))‖) / 2) := by
      filter_upwards [iJ] with s hs
      simp only [(extChartAt (𝓡 n) (e v)).left_inv hs, F]
    simpa only [zero_apply] using hcomp.congr_of_eventuallyEq jnH
  have bHN : ContinuousAt (fun s => ev.symm (curve s)) 0 :=
    (ev.continuousAt_symm (by simpa only [cq2] using hyv)).comp aFm.continuousAt
  have b4L : ContinuousAt (fun s => ew.symm (curve s)) 0 :=
    (ew.continuousAt_symm (by simpa only [cq2] using hyw)).comp aFm.continuousAt
  have cGU : ev.symm (curve 0) ≠ ew.symm (curve 0) := by
    simpa only [cq2, hiv, hiw] using hvw
  have dlt : ∀ᶠ s in 𝓝 (0 : ℝ), curve s ∈ ev.target :=
    aFm.continuousAt.preimage_mem_nhds
      (ev.open_target.mem_nhds (by simpa only [cq2] using hyv))
  have ttx : ∀ᶠ s in 𝓝 (0 : ℝ), curve s ∈ ew.target :=
    aFm.continuousAt.preimage_mem_nhds
      (ew.open_target.mem_nhds (by simpa only [cq2] using hyw))
  have iJ : ∀ᶠ s in 𝓝 (0 : ℝ), curve s ∈ ev.target ∧ curve s ∈ ew.target ∧
      ev.symm (curve s) ≠ ew.symm (curve s) := by
    filter_upwards [dlt, ttx, (bHN.ne_iff_eventually_ne b4L).mp cGU]
      with s hsv hsw hsne
    exact ⟨hsv, hsw, hsne⟩
  obtain ⟨δ, hδ, cQ⟩ := Metric.eventually_nhds_iff.mp iJ
  refine ⟨e v, hyf, H, min δ 1, hH, lt_min hδ zero_lt_one, F, curve, hF0, hFd, ?_⟩
  intro s hs
  have hsδ : dist s 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
    exact hs.2.trans_le (min_le_left _ _)
  obtain ⟨hsv, hsw, hsne⟩ := cQ hsδ
  have oa7 : e (ev.symm (curve s)) = curve s :=
    (hev (ev.map_target hsv)).symm.trans (ev.right_inv hsv)
  have tty : e (ew.symm (curve s)) = curve s :=
    (hew (ew.map_target hsw)).symm.trans (ew.right_inv hsw)
  refine ⟨?_, eHO s ⟨hs.1.le, hs.2.le.trans (min_le_right _ _)⟩⟩
  have h := g.oa6 hc hC.le x
    L e he0 hed he (fun z hz => (ow z hz).1) afr
    (enG (ev.map_target hsv)) (jnG (ew.map_target hsw)) hsne
    (oa7.trans tty.symm)
  simpa only [oa7, F] using h
end PoincareMT.RiemannianMetric
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M] [T3Space M] [Qs M]
  [Qf (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem kT6
    (g : RiemannianMetric n M) (hc : mC g) (p x : M)
    {T c : ℝ} (hT : 0 < T) (hc0 : 0 ≤ c)
    (aLC : ∀ y : M, (g.edist x y).toReal < T → ∀ s : ℝ, 0 < s →
      ∃ z : M, (g.edist y z).toReal < s ∧
        c * (g.edist y z).toReal < (g.edist p z).toReal - (g.edist p y).toReal) :
    ∃ q : M, (g.edist x q).toReal = T ∧
      (g.edist p x).toReal + (g.edist x q).toReal - (g.edist p q).toReal ≤
        (1 - c) * T := by
  let := g.toMetricSpace
  have hball : Qh (Metric.closedBall x T) := by
    rw [g.toMetricSpace_closedBall x hT.le]
    exact g.aEl hc x T
  apply Poincare.kT6 p hball hT hc0
  intro y hy s hs
  have hxy : (g.edist x y).toReal < T := by
    change dist x y < T
    rw [dist_comm]
    exact hy
  exact aLC y hxy s hs
theorem nOk
    (g : RiemannianMetric n M) (hc : mC g) (p : M)
    {r R T c : ℝ} (hT : 0 < T) (hc0 : 0 ≤ c)
    (aLC : ∀ y : M, r - T < (g.edist p y).toReal →
      (g.edist p y).toReal < R + T → ∀ s : ℝ, 0 < s →
        ∃ z : M, (g.edist y z).toReal < s ∧
          c * (g.edist y z).toReal < (g.edist p z).toReal - (g.edist p y).toReal)
    (x : M) (hrx : r ≤ (g.edist p x).toReal) (hRx : (g.edist p x).toReal ≤ R) :
    ∃ q : M, (g.edist x q).toReal = T ∧
      (g.edist p x).toReal + (g.edist x q).toReal - (g.edist p q).toReal ≤
        (1 - c) * T := by
  apply g.kT6 hc p x hT hc0
  intro y hy
  have hdist := abs_le.mp (g.cYB p x y)
  exact aLC y (by linarith [hdist.2]) (by linarith [hdist.1])
omit [Qs M] in
theorem suM
    [ConnectedSpace M]
    (g : RiemannianMetric n M) (D : aO g)
    (hc : mC g) {K : ℝ} (hK : 0 ≤ K)
    (hsec : ∀ y : M, ∀ v w : TangentSpace (𝓡 n) y,
      -K ≤ D.oH y v w)
    (p : M) {r₀ r₁ R₀ R₁ T ε η c a b : ℝ}
    (hT : 0 < T) (hTr : T < r₀) (hr : r₀ < r₁)
    (hrR : r₁ < R₀) (hR : R₀ < R₁)
    (hε : 0 < ε) (hη : 0 < η) (hc0 : 0 ≤ c)
    (ha : 0 < a) (hab : a < b) (hinner : r₁ + ε < a) (o9 : b < R₀ - ε)
    (cQ : 2 * ε / T +
      (4 / (3 * (r₀ - T)) + K * (R₁ + T) / 4 + η) * T / 2 < c)
    (aLC : ∀ y : M, r₁ - T < (g.edist p y).toReal →
      (g.edist p y).toReal < R₀ + T → ∀ s : ℝ, 0 < s →
        ∃ z : M, (g.edist y z).toReal < s ∧
          c * (g.edist y z).toReal < (g.edist p z).toReal - (g.edist p y).toReal) :
    let H := 4 / (3 * (r₀ - T)) + K * (R₁ + T) / 4 + η
    let L := c - 2 * ε / T - H * T / 2
    ∃ f : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f ∧
      IsProperMap ((Ioo a b).restrictPreimage f) ∧
      (∀ x : M, f x ∈ Ioo a b → mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x ≠ 0) ∧
      (∀ x : M, f x ∈ Ioo a b →
        r₁ < (g.edist p x).toReal ∧ (g.edist p x).toReal < R₀) ∧
      ∀ x : M, r₁ < (g.edist p x).toReal → (g.edist p x).toReal < R₀ →
        |f x - (g.edist p x).toReal| ≤ ε ∧
        L ≤ g.cV x (D.gradient f x) ∧
        g.cV x (D.gradient f x) ≤ 1 + η ∧
        ∀ v : TangentSpace (𝓡 n) x, D.k8 f x v v ≤ H * g.inner x v v := by
  have heq : ((1 - c) * T + 2 * ε) / T = 1 - c + 2 * ε / T := by
    field_simp
  have bdl : ((1 - c) * T + 2 * ε) / T +
      (4 / (3 * (r₀ - T)) + K * (R₁ + T) / 4 + η) * T / 2 < 1 := by
    rw [heq]
    linarith only [cQ]
  have ow (x : M) (hx : r₁ < (g.edist p x).toReal)
      (hy : (g.edist p x).toReal < R₀) :
      ∃ q : M, T ≤ (g.edist x q).toReal ∧
        (g.edist p x).toReal + (g.edist x q).toReal - (g.edist p q).toReal ≤
          (1 - c) * T := by
    obtain ⟨q, hq, he⟩ := g.nOk hc p hT hc0
      aLC x hx.le hy.le
    exact ⟨q, hq.ge, he⟩
  have h := g.tqq D hc hK hsec p hT hTr hr hrR hR
    hε hη ha hab hinner o9 bdl ow
  dsimp only at h ⊢
  have hL : 1 - ((1 - c) * T + 2 * ε) / T -
      (4 / (3 * (r₀ - T)) + K * (R₁ + T) / 4 + η) * T / 2 =
      c - 2 * ε / T -
        (4 / (3 * (r₀ - T)) + K * (R₁ + T) / 4 + η) * T / 2 := by
    rw [heq]
    ring
  simpa only [hL] using h
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
theorem PoincareMT.RiemannianMetric.tqg
    {n : ℕ} {M : Type*} [Qc M] [T3Space M] [Qp M]
    [Qf (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
    (g : PoincareMT.RiemannianMetric n M) {ι : Type*} [Finite ι]
    {f : ι → M → ℝ} {p x : M} (hpx : p ≠ x)
    (hf : ∀ i, ContinuousAt (f i) x) {q : ℝ}
    (o8 : ∀ i, |f i x - f i p| / (g.edist p x).toReal ≤ q)
    (δ C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ y in 𝓝 x, p ≠ y ∧ ∀ i,
      4 * Real.sqrt δ + |f i y - f i p| / (g.edist p y).toReal +
        C * (g.edist p y).toReal / 2 <
      4 * Real.sqrt δ + q + C * (g.edist p x).toReal / 2 + η := by
  let := g.toMetricSpace
  have hd : ContinuousAt (fun y => (g.edist p y).toReal) x :=
    (g.aSv p).continuousAt
  have hdx : (g.edist p x).toReal ≠ 0 := (dist_pos.mpr hpx).ne'
  have hb (i : ι) : ∀ᶠ y in 𝓝 x,
      4 * Real.sqrt δ + |f i y - f i p| / (g.edist p y).toReal +
        C * (g.edist p y).toReal / 2 <
      4 * Real.sqrt δ + q + C * (g.edist p x).toReal / 2 + η := by
    have hc : ContinuousAt (fun y =>
        4 * Real.sqrt δ + |f i y - f i p| / (g.edist p y).toReal +
          C * (g.edist p y).toReal / 2) x :=
      (continuousAt_const.add (((hf i).sub continuousAt_const).abs.div hd hdx)).add
        ((continuousAt_const.mul hd).div_const 2)
    apply hc.eventually_lt continuousAt_const
    linarith [o8 i]
  filter_upwards [isOpen_compl_singleton.mem_nhds (show x ∉ ({p} : Set M) by
    simpa only [mem_singleton_iff] using hpx.symm),
    eventually_all.mpr hb] with y hy hb
  exact ⟨(show y ≠ p from hy).symm, hb⟩
theorem PoincareMT.RiemannianMetric.tqe
    {n : ℕ} {M : Type*} [Qc M] [T3Space M] [Qp M]
    [Qf (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
    (g : PoincareMT.RiemannianMetric n M) (D : PoincareMT.aO g)
    (hc : PoincareMT.mC g) {ι : Type*} [Finite ι]
    {f h : ι → M → ℝ} {p x : M} (hpx : p ≠ x)
    {U : Set M} (hU : IsOpen U)
    (hf : ∀ i, Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f i) U)
    (hh : ∀ i, Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (h i) U)
    {R : ℝ} (hRx : (g.edist p x).toReal < R)
    (hball : ∀ y, g.edist p y ≤ ENNReal.ofReal R → y ∈ U)
    {δ C : ℝ} (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (hpair : ∀ i y, y ∈ U →
      g.cV y (D.gradient (f i) y) ≤ 1 ∧
      g.cV y (D.gradient (h i) y) ≤ 1 ∧
      g.inner y (D.gradient (f i) y) (D.gradient (h i) y) ≤ -1 + 2 * δ)
    (agQ : ∀ i y, y ∈ U → ∀ v : Qd (𝓡 n) y,
      D.k8 (f i) y v v ≤ C * g.inner y v v ∧
      D.k8 (h i) y v v ≤ C * g.inner y v v)
     {q : ℝ} (o8 : ∀ i, |f i x - f i p| / (g.edist p x).toReal ≤ q)
    {η : ℝ} (hη : 0 < η) :
    ∃ W : Set M, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      ∀ y ∈ W, p ≠ y ∧
        ∃ (V : Set M) (rho : M → ℝ), IsOpen V ∧ y ∈ V ∧
          Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ rho V ∧
          rho y = (g.edist p y).toReal ∧
          (∀ z ∈ V, (g.edist p z).toReal ≤ rho z) ∧
          g.inner y (D.gradient rho y) (D.gradient rho y) = 1 ∧
          ∀ i, |g.inner y (D.gradient rho y) (D.gradient (f i) y)| ≤
            4 * Real.sqrt δ + q + C * (g.edist p x).toReal / 2 + η ∧
          |g.inner y (D.gradient rho y) (D.gradient (h i) y)| ≤
            4 * Real.sqrt δ + q + C * (g.edist p x).toReal / 2 + η := by
  have hrad (y : M) (hy : (g.edist p y).toReal < R) :
      g.edist p y ≤ ENNReal.ofReal R := by
    rw [← ENNReal.ofReal_toReal (g.edist_ne_top p y)]
    exact ENNReal.ofReal_le_ofReal hy.le
  have hxU := hball x (hrad x hRx)
  have hev := g.tqg hpx
    (fun i => ((hf i).contMDiffAt (hU.mem_nhds hxU)).continuousAt) o8 δ C hη
  have d3q : ∀ᶠ y in 𝓝 x, (g.edist p y).toReal < R ∧ p ≠ y ∧ ∀ i,
      4 * Real.sqrt δ + |f i y - f i p| / (g.edist p y).toReal +
        C * (g.edist p y).toReal / 2 <
      4 * Real.sqrt δ + q + C * (g.edist p x).toReal / 2 + η := by
    filter_upwards [hev, (g.aSv p).continuousAt.eventually_lt
      continuousAt_const hRx] with y hy hdist
    exact ⟨hdist, hy⟩
  obtain ⟨W, hWsub, hW, hxW⟩ := mem_nhds_iff.mp d3q
  refine ⟨W, hW, hxW, fun y hy => hball y (hrad y (hWsub hy).1), ?_⟩
  intro y hy
  obtain ⟨hyR, hpy, hb⟩ := hWsub hy
  refine ⟨hpy, ?_⟩
  obtain ⟨V, rho, hV, hyV, jD, hvalue, j4, hunit, hbounds⟩ :=
    g.tp0 D hc p y hpy hU hf hh
      (fun z hz => hball z (hz.trans (hrad y hyR))) hδ hC hpair agQ
  exact ⟨V, rho, hV, hyV, jD, hvalue, j4, hunit,
    fun i => ⟨(hbounds i).1.trans (hb i).le, (hbounds i).2.trans (hb i).le⟩⟩
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aO.Dirichlet.ckS
variable {n : ℕ} {M : Type u} [Qc M]
  [Qq M] [Qu M] [T3Space M]
  [Qf (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : aO g}
  {Ω : Set M} {K : ℝ → M → M → ℝ} (hK : ckS D Ω K)
include hK
theorem fbR {t : ℝ} (ht : 0 < t) (x : M) :
    Integrable (K t x) g.e6 :=
  IntegrableOn.integrable_of_forall_notMem_eq_zero (hK.mass t ht x).1
    (fun y hy => hK.d4F t ht x y (Or.inr hy))
theorem jmZ {t : ℝ} (ht : 0 < t) (x : M) :
    (∫ y, K t x y ∂g.e6) ≤ 1 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Ω) (fun y hy => hK.d4F t ht x y (Or.inr hy))]
  exact (hK.mass t ht x).2
theorem kS5 {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : M) :
    Integrable (fun z => K s x z * K t z y) g.e6 ∧
      K (s + t) x y = ∫ z, K s x z * K t z y ∂g.e6 := by
  have hz (z : M) (hz : z ∉ Ω) : K s x z * K t z y = 0 := by
    rw [hK.d4F s hs x z (Or.inr hz), zero_mul]
  obtain ⟨hi, he⟩ := hK.semigroup s t hs ht x y
  exact ⟨IntegrableOn.integrable_of_forall_notMem_eq_zero hi hz,
    he.trans (setIntegral_eq_integral_of_forall_compl_eq_zero hz)⟩
theorem n8y {φ : M → ℝ}
    (hφ : Qt φ (closure Ω)) {x : M} (hx : x ∈ Ω) :
    Tendsto (fun t => ∫ y, K t x y * φ y ∂g.e6)
      (𝓝[>] 0) (𝓝 (φ x)) := by
  apply (hK.initial φ hφ x hx).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
    rw [hK.d4F t ht x y (Or.inr hy), zero_mul]
end PoincareMT.aO.Dirichlet.ckS
end
section
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem sGF
    (tensor : ∀ (n : ℕ) (M : Type u) [Qc M]
      [Qf (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
      (g : RiemannianMetric n M) (D : aO g), D.adt)
    (scalar : ∀ (n : ℕ) (M : Type u) [Qc M]
      [Qf (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
      (J : Set ℝ) (F : bY n M J),
      Qj ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × M => (F.connection p.1).aF p.2) (J ×ˢ Set.univ))
    (least : ∀ {n : ℕ} {M : Type u} [Qc M]
      [Qf (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
      [T2Space M] [SecondCountableTopology M] (g : RiemannianMetric n M),
      Qh (Set.univ : Set M) → ∀ x : M,
        Nontrivial (HomotopyGroup.Pi 2 M x) → gl9 g) :
    kJX.{u} := by
  refine ⟨?_, ?_, least, ?_, ?_⟩
  · intro n M _ _ _ _ _ g f hf
    exact nRK g f hf
  · intro M _ _ _ _ _ g hcompact
    exact sGo g hcompact
  · intro n M _ _ _ _ _ a b hab F _ D hD hnorm f hf
    exact nRL hab F
      (fun t _ => tensor n M (F.metric t) (F.connection t)) D hD hnorm f hf
  · intro M _ _ _ _ _ a b hab F hcompact f t ht hf
    exact sGG hab F hcompact
      (fun s _ => tensor 3 M (F.metric s) (F.connection s))
      (scalar 3 M (Set.Icc a b) F) f t ht hf
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M] [T2Space M]
  [Qf (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem sI9 (g : RiemannianMetric n M)
    (f : aZ → M) (hf : Qn (𝓡 2) (𝓡 n) 1 f)
    (hzero : ∀ z : aW, bBX g f z = 0) :
    ∃ c : M, ∀ p : aZ, f p = c := by
  let φ := f ∘ aeJ
  have hφ : MDifferentiable (𝓡 2) (𝓡 n) φ :=
    (hf.comp (bds.of_le (by simp))).mdifferentiable (by simp)
  have hd (z : aW) : mfderiv (𝓡 2) (𝓡 n) φ z = 0 := by
    have he := hzero z
    change (1 / 2 : ℝ) * Matrix.trace (xZ g φ z) = 0 at he
    rw [Matrix.trace_fin_two] at he
    have h0 := bZU g φ z 0
    have h1 := bZU g φ z 1
    have hb (i : Fin 2) : mfderiv (𝓡 2) (𝓡 n) φ z
        (EuclideanSpace.basisFun (Fin 2) ℝ i) = 0 := by
      have hg : xZ g φ z i i = 0 := by
        fin_cases i
        · change xZ g φ z 0 0 = 0
          linarith
        · change xZ g φ z 1 1 = 0
          linarith
      by_contra hne
      have hp := g.pos (φ z) _ hne
      change 0 < xZ g φ z i i at hp
      linarith
    apply ContinuousLinearMap.ext
    intro w
    have heq := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr w
    rw [← heq, map_sum]
    simp only [map_smul, hb, smul_zero, Finset.sum_const_zero, zero_apply]
  have hc (z : aW) : φ z = φ 0 := q6.sP7 hφ hd z 0
  refine ⟨φ 0, ?_⟩
  have hoff : EqOn f (fun _ => φ 0) ({aF6}ᶜ : Set aZ) := by
    intro p hp
    have hps : p ∈ arU.source := by simpa [arU] using hp
    have hpz : aeJ (arU p) = p := arU.left_inv hps
    simpa only [φ, Function.comp_apply, hpz] using hc (arU p)
  have hclosed := hoff.closure hf.continuous continuous_const
  have hdense : Dense ({aF6}ᶜ : Set aZ) :=
    q6.kMd (H := aW) aF6
  exact fun p => hclosed (hdense p)
end PoincareMT
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.RiemannianMetric.bpZ
variable {M : Type*} [Qc M] [T3Space M] [Qs M]
  [Qf (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {p : M}
private theorem sDI (x : {x : M // x ≠ p}) :
    0 < (g.edist p x).toReal := by
  let : Bundle.RiemannianBundle (Qd (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qa ℝ (Fin 3))
      (Qd (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
  exact ENNReal.toReal_pos (ne_of_gt (edist_pos.mpr x.property.symm))
    (g.edist_ne_top p x)
def sDJ
    (F : (aZ × Ioi (0 : ℝ)) ≃ₜ {x : M // x ≠ p})
    (hmono : ∀ theta, StrictMono
      (fun t : Ioi (0 : ℝ) => (g.edist p (F (theta, t))).toReal))
    (hsurj : ∀ theta r, 0 < r → ∃ t : Ioi (0 : ℝ),
      (g.edist p (F (theta, t))).toReal = r) : bpZ g p := by
  let f : aZ × Ioi (0 : ℝ) → Ioi (0 : ℝ) :=
    fun z => ⟨(g.edist p (F z)).toReal, sDI (F z)⟩
  have hf : Qm f :=
    ((g.aSv p).comp
      (continuous_subtype_val.comp F.continuous)).subtype_mk _
  have hfm : ∀ theta, StrictMono (fun t => f (theta, t)) := fun theta => hmono theta
  have hfs : ∀ theta, Function.Surjective (fun t => f (theta, t)) := by
    intro theta r
    obtain ⟨t, ht⟩ := hsurj theta r r.property
    exact ⟨t, Subtype.ext ht⟩
  let K := Poincare.Topology.sDH f hf hfm hfs
  refine ⟨K.symm.trans F, ?_⟩
  intro z
  have h := congrArg (fun w : aZ × Ioi (0 : ℝ) => (w.2 : ℝ))
    (K.apply_symm_apply z)
  exact h
end PoincareMT.RiemannianMetric.bpZ
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M] [T3Space M]
  [Qp M] [Qf (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M]
theorem nQK
    (g : RiemannianMetric n M) (D : aO g)
    (hc : mC g) (hsec : D.ahW)
    {o p : M} {c : ℝ}
    (oW : letI := g.toMetricSpace;
      Poincare.Riemannian.ayY.aDP o c = {p})
    {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hcenter : g.gradient f p = 0) {R : ℝ} (hR : 0 < R)
    (hderiv : ∀ y : M, (g.edist y p).toReal < R → ∀ γ : ℝ → M,
      g.og γ (Icc 0 (g.edist y p).toReal) → γ 0 = y →
      γ (g.edist y p).toReal = p →
      (∀ t ∈ Icc 0 (g.edist y p).toReal,
        g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = 1) →
      (∀ s ∈ Icc 0 (g.edist y p).toReal, ∀ t ∈ Icc 0 (g.edist y p).toReal,
        g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|) →
      mvfderiv (𝓡 n) f y (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1) =
        -2 * (g.edist y p).toReal) :
    ∃ (X : (y : M) → TangentSpace (𝓡 n) y) (a : M → ℝ),
      ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ (T% X) ∧
      Continuous a ∧ X p = 0 ∧ a p = 0 ∧
      (∀ y, (g.edist y p).toReal ≤ R / 4 → X y = g.gradient f y) ∧
      (∀ y, y ≠ p → 0 < a y) ∧
      ∀ y : M, ∀ γ : ℝ → M,
        g.og γ (Icc 0 (g.edist y p).toReal) → γ 0 = y →
        γ (g.edist y p).toReal = p →
        (∀ t ∈ Icc 0 (g.edist y p).toReal,
          g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = 1) →
        (∀ s ∈ Icc 0 (g.edist y p).toReal, ∀ t ∈ Icc 0 (g.edist y p).toReal,
          g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|) →
        g.inner y (X y) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1) ≤ -a y := by
  let := g.toMetricSpace
  let := g.a0j hc
  have cQ : 0 < R / 4 := by positivity
  obtain ⟨Y, hYs, hY⟩ :=
    g.sD7 D hc hsec oW cQ
  obtain ⟨χ, hχs, _, e9v, c7u, sD8⟩ :=
    PoincareMT.fCo (n := n)
      (isCompact_closedBall p (R / 4)) Metric.isOpen_ball
      (show Metric.closedBall p (R / 4) ⊆ Metric.ball p (R / 2) from by
        intro y hy
        change dist y p < R / 2
        have hy' : dist y p ≤ R / 4 := hy
        linarith)
  have awy (y : M) (hy : dist y p ≤ R / 4) : χ y = 1 :=
    (sD8 y hy).self_of_nhds
  have hχp : χ p = 1 := awy p (by simpa using cQ.le)
  let X : (y : M) → TangentSpace (𝓡 n) y :=
    fun y => χ y • g.gradient f y + (1 - χ y) • Y y
  let a : M → ℝ := fun y => χ y * (2 * dist y p) + (1 - χ y)
  have hXs : ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      ∞ (T% X) :=
    (hχs.smul_section (g.bp1 hf)).add_section
      ((contMDiff_const.sub hχs).smul_section hYs)
  have ha : Continuous a :=
    (hχs.continuous.mul (continuous_const.mul
      (continuous_id.dist continuous_const))).add (continuous_const.sub hχs.continuous)
  refine ⟨X, a, hXs, ha, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [X, hχp, hcenter, smul_zero, sub_self, zero_smul, add_zero]
  · simp only [a, hχp, dist_self, mul_zero, sub_self, add_zero]
  · intro y hy
    simp only [X, awy y hy, one_smul, sub_self, zero_smul, add_zero]
  · intro y hyp
    have hd : 0 < dist y p := dist_pos.mpr hyp
    by_cases hzero : χ y = 0
    · simp only [a, hzero, zero_mul, sub_zero, zero_add, zero_lt_one]
    · have sD9 : 0 < χ y := lt_of_le_of_ne (c7u y).1 (Ne.symm hzero)
      exact add_pos_of_pos_of_nonneg (mul_pos sD9 (mul_pos zero_lt_two hd))
        (sub_nonneg.mpr (c7u y).2)
  · intro y γ hγ hγ0 hγL oM hmin
    let v : TangentSpace (𝓡 n) y := mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1
    have fO : χ y * g.inner y (g.gradient f y) v ≤ -(χ y * (2 * dist y p)) := by
      by_cases hzero : χ y = 0
      · simp only [hzero, zero_mul, neg_zero, le_refl]
      · have azk := e9v (subset_tsupport χ hzero)
        have hyR : (g.edist y p).toReal < R := by
          change dist y p < R
          change dist y p < R / 2 at azk
          linarith
        rw [g.aha, hderiv y hyR γ hγ hγ0 hγL oM hmin]
        change χ y * (-2 * dist y p) ≤ -(χ y * (2 * dist y p))
        ring_nf
        exact le_refl _
    have kJ : (1 - χ y) * g.inner y (Y y) v ≤ -(1 - χ y) := by
      by_cases hone : χ y = 1
      · simp only [hone, sub_self, zero_mul, neg_zero, le_refl]
      · have hyr : R / 4 ≤ (g.edist y p).toReal := by
          by_contra aKA
          exact hone (awy y (lt_of_not_ge aKA).le)
        have h := mul_le_mul_of_nonneg_left
          (hY y hyr γ hγ hγ0 hγL oM hmin) (sub_nonneg.mpr (c7u y).2)
        simpa only [mul_neg, mul_one] using h
    change g.inner y (χ y • g.gradient f y + (1 - χ y) • Y y) v ≤
      -(χ y * (2 * dist y p) + (1 - χ y))
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    linarith only [fO, kJ]
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open scoped Manifold ContDiff Bundle
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M]
  [Qf (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem sEq
    (D : aO g) (x : M)
    (hsec : ∀ u v, g.inner x u u = 1 → g.inner x v v = 1 →
      g.inner x u v = 0 → 0 < D.oH x u v)
    {u v : Qd (𝓡 n) x} (hxy : LinearIndependent ℝ ![u, v]) :
    0 < D.jW x u v u v := by
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨a, b, c, d, hdet, hp, hq, hpq⟩ :=
    dxl u v hxy
  have hnum : D.jW x (a • u + b • v) (c • u + d • v)
      (a • u + b • v) (c • u + d • v) =
      (a * d - b * c) ^ 2 * D.jW x u v u v := by
    simp only [ceb, cki,
      cx2, b8Z,
      bnX, bxr,
      bN8, bst,
      cec, cGe]
    rw [awa, ayW,
      D.awa x v u u v]
    ring
  have hh := hsec (a • u + b • v) (c • u + d • v) hp hq hpq
  unfold oH at hh
  change 0 < D.jW x (a • u + b • v) (c • u + d • v)
    (a • u + b • v) (c • u + d • v) /
    (inner ℝ (a • u + b • v) (a • u + b • v) *
      inner ℝ (c • u + d • v) (c • u + d • v) -
      inner ℝ (a • u + b • v) (c • u + d • v) ^ 2) at hh
  rw [hp, hq, hpq, hnum] at hh
  norm_num only [one_mul, zero_pow, sub_zero, div_one] at hh
  exact pos_of_mul_pos_right hh (sq_nonneg _)
end PoincareMT.aO
namespace PoincareMT.aO.bR0
end PoincareMT.aO.bR0
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric.bpZ
variable {M : Type*} [Qc M]
  [Qf (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {p : M}
theorem nQD (H : bpZ g p)
    {x : M} (hxp : x ≠ p) :
    ¬IsLocalMax (fun y => (g.edist p y).toReal) x := by
  intro hmax
  let z := H.toHomeomorph.symm ⟨x, hxp⟩
  let c : {r : ℝ // r ∈ Ioi (0 : ℝ)} → M :=
    fun r => H.toHomeomorph (z.1, r)
  have hc : Qm c := continuous_subtype_val.comp
    (H.toHomeomorph.continuous.comp (continuous_const.prodMk continuous_id))
  have hcz : c z.2 = x :=
    congrArg Subtype.val (H.toHomeomorph.apply_symm_apply ⟨x, hxp⟩)
  rw [← hcz] at hmax
  have hbound : ∀ᶠ (r : {r : ℝ // r ∈ Ioi (0 : ℝ)}) in 𝓝 z.2,
      (r : ℝ) ≤ (z.2 : ℝ) := by
    have h := hmax.comp_continuous hc.continuousAt
    change ∀ᶠ r in 𝓝 z.2,
      (g.edist p (c r)).toReal ≤ (g.edist p (c z.2)).toReal at h
    simpa only [c, H.djX] using h
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hbound
  let t : {r : ℝ // r ∈ Ioi (0 : ℝ)} :=
    ⟨(z.2 : ℝ) + δ / 2, add_pos z.2.property (half_pos hδ)⟩
  have ht : t ∈ Metric.ball z.2 δ := by
    change dist ((z.2 : ℝ) + δ / 2) (z.2 : ℝ) < δ
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
    linarith
  have hle := hball ht
  change (z.2 : ℝ) + δ / 2 ≤ (z.2 : ℝ) at hle
  linarith
theorem sDt
    [T3Space M] [Qs M]
    (H : bpZ g p) {A : Set M}
    (hcompact : Qh (closure A)) (hne : A.Nonempty)
    (hp : p ∉ interior A) :
    ∃ x ∈ frontier A, IsMaxOn (fun y => (g.edist p y).toReal) (closure A) x := by
  obtain ⟨x, hx, hmax⟩ := hcompact.exists_isMaxOn hne.closure
    (g.aSv p).continuousOn
  refine ⟨x, ⟨hx, ?_⟩, hmax⟩
  intro aga
  have hxp : x ≠ p := fun heq => hp (heq ▸ aga)
  apply H.nQD hxp
  exact hmax.isLocalMax (Filter.mem_of_superset
    (isOpen_interior.mem_nhds aga) (interior_subset.trans subset_closure))
theorem sDd
    [T3Space M] [Qs M]
    (H : bpZ g p) {A : Set M}
    (hcompact : Qh (closure A)) (hp : p ∉ interior A)
    {x : M} (hx : x ∈ closure A) :
    ∃ y ∈ frontier A, (g.edist p x).toReal ≤ (g.edist p y).toReal := by
  have hne : A.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, closure_empty] at hx
    exact hx
  obtain ⟨y, hy, hmax⟩ := H.sDt hcompact hne hp
  exact ⟨y, hy, hmax hx⟩
end PoincareMT.RiemannianMetric.bpZ
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric.bpZ
variable {M : Type*} [Qc M] [T3Space M]
  [Qp M] [Nonempty M]
  [Qf (Qa ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] [NoncompactSpace M]
  {g : RiemannianMetric 3 M} {p : M}
private instance : Qp aZ := by
  apply isConnected_iff_connectedSpace.mp
  exact isConnected_sphere
    (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num)
theorem nQE (H : bpZ g p) {r : ℝ} (hr : 0 < r) :
    g7X g p r =
      Set.range (fun q : aZ =>
        (H.toHomeomorph (q, ⟨r, hr⟩) : M)) := by
  ext x
  constructor
  · intro hx
    have hxp : x ≠ p := by
      intro heq
      subst x
      have hzero : (g.edist p p).toReal = 0 := by
        let : Bundle.RiemannianBundle (Qd (𝓡 3) : M → Type _) :=
          ⟨g.toRiemannianMetric⟩
        let : IsContinuousRiemannianBundle (Qa ℝ (Fin 3))
            (Qd (𝓡 3) : M → Type _) :=
          ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
        let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
        have he : g.edist p p = 0 := Manifold.riemannianEDist_self
        rw [he, ENNReal.toReal_zero]
      exact hr.ne (hzero.symm.trans hx)
    let z := H.toHomeomorph.symm ⟨x, hxp⟩
    have hz : (H.toHomeomorph z : M) = x :=
      congrArg Subtype.val (H.toHomeomorph.apply_symm_apply ⟨x, hxp⟩)
    have hrz : (z.2 : ℝ) = r := by
      rw [← H.djX z, hz]
      exact hx
    refine ⟨z.1, ?_⟩
    have hpair : (z.1, (⟨r, hr⟩ : {r : ℝ // r ∈ Ioi 0})) = z := by
      apply Prod.ext
      · rfl
      · exact Subtype.ext hrz.symm
    change (H.toHomeomorph (z.1, ⟨r, hr⟩) : M) = x
    rw [hpair, hz]
  · rintro ⟨q, rfl⟩
    exact H.djX (q, ⟨r, hr⟩)
theorem sDp (H : bpZ g p) {r : ℝ} (hr : 0 < r) :
    IsConnected (g7X g p r) := by
  rw [H.nQE hr]
  exact isConnected_range
    (continuous_subtype_val.comp (H.toHomeomorph.continuous.comp
      (continuous_id.prodMk continuous_const)))
theorem sDq (H : bpZ g p) {r : ℝ} (hr : 0 < r) :
    Qh (g7X g p r) := by
  rw [H.nQE hr]
  exact isCompact_range
    (continuous_subtype_val.comp (H.toHomeomorph.continuous.comp
      (continuous_id.prodMk continuous_const)))
end PoincareMT.RiemannianMetric.bpZ
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M] [T3Space M]
  [Qs M] [Qq M] [Qu M]
  [Qf (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem sVX
    (D : aO g) {f : M → ℝ} (hf : Qm f)
    (hsub : ∀ ψ : M → ℝ, Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ →
      Qk ψ → (∀ x, 0 ≤ ψ x) →
      0 ≤ ∫ x, f x * D.laplacian ψ x ∂g.e6)
    (eIY : ∀ ψ : M → ℝ, Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ →
      Qk ψ → (∀ x, 0 ≤ ψ x) →
      0 ≤ ∫ x, (-f x) * D.laplacian ψ x ∂g.e6)
    (ψ : M → ℝ) (hψ : Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ)
    (hc : Qk ψ) :
    (∫ x, f x * D.laplacian ψ x ∂g.e6) = 0 := by
  let : SecondCountableTopology M := g.secondCountableTopology
  have hnonneg (θ : M → ℝ) (hθ : Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ θ)
      (hθc : Qk θ) (hθ0 : ∀ x, 0 ≤ θ x) :
      (∫ x, f x * D.laplacian θ x ∂g.e6) = 0 := by
    have hp := hsub θ hθ hθc hθ0
    have hn := eIY θ hθ hθc hθ0
    simp only [neg_mul, integral_neg] at hn
    linarith
  obtain ⟨χ, hχ, hχc, _, c7u, hχ1, _⟩ :=
    Poincare.Manifold.fCm (𝓡 n) hc isOpen_univ (subset_univ _)
  obtain ⟨C₀, hC₀⟩ := hc.exists_bound_of_continuous hψ.continuous
  let C := max C₀ 0
  have hC : 0 ≤ C := le_max_right _ _
  have hbound (x : M) : |ψ x| ≤ C := (hC₀ x).trans (le_max_left _ _)
  let η := fun x => C * χ x
  have hη : Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ η := contMDiff_const.mul hχ
  have hηc : Qk η := hχc.mul_left
  have hη0 : ∀ x, 0 ≤ η x := fun x => mul_nonneg hC (c7u x).1
  have ji8 : ∀ x, 0 ≤ ψ x + η x := by
    intro x
    by_cases hx : x ∈ tsupport ψ
    · have hχx := hχ1.self_of_nhdsSet x hx
      dsimp [η]
      rw [hχx, mul_one]
      linarith [neg_abs_le (ψ x), hbound x]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_add]
      exact hη0 x
  have sVY := hnonneg η hη hηc hη0
  have kNJ := hnonneg (fun x => ψ x + η x) (hψ.add hη) (hc.add hηc) ji8
  have fDm {θ : M → ℝ} (hθc : Qk θ) : Qk (D.laplacian θ) :=
    hθc.of_isClosed_subset (isClosed_tsupport _) (D.cyq θ)
  have ji9 : Integrable (fun x => f x * D.laplacian ψ x) g.e6 :=
    (hf.mul (D.bir hψ)).integrable_of_hasCompactSupport
      (fDm hc).mul_left
  have sVZ : Integrable (fun x => f x * D.laplacian η x) g.e6 :=
    (hf.mul (D.bir hη)).integrable_of_hasCompactSupport
      (fDm hηc).mul_left
  simp_rw [D.laplacian_add hψ hη, mul_add] at kNJ
  rw [integral_add ji9 sVZ, sVY, add_zero] at kNJ
  exact kNJ
end PoincareMT.aO
namespace PoincareMT.RiemannianMetric
variable {m : ℕ} {M : Type*} [Qc M] [T3Space M] [Qp M]
  [Qq M] [Qu M]
  [Qf (Qa ℝ (Fin (m + 1))) M]
  [Qg (𝓡 (m + 1)) ∞ M]
theorem sV0
    (g : RiemannianMetric (m + 1) M) (D : aO g)
    (hm : 0 < m) (hcomplete : mC g)
    (m5 : D.bKS) {γ : ℝ → M}
    (hγ : ∀ s t : ℝ, g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|)
    (hsub : ∀ ψ : M → ℝ, Qn (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ ψ →
      Qk ψ → (∀ x, 0 ≤ ψ x) →
      0 ≤ ∫ x, g.aiH γ x * D.laplacian ψ x ∂g.e6)
    (g96 : ∀ ψ : M → ℝ, Qn (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ ψ →
      Qk ψ → (∀ x, 0 ≤ ψ x) →
      0 ≤ ∫ x, g.aiH (fun t => γ (-t)) x * D.laplacian ψ x ∂g.e6)
    (ψ : M → ℝ) (hψ : Qn (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ ψ)
    (hc : Qk ψ) :
    (∫ x, g.aiH γ x * D.laplacian ψ x ∂g.e6) = 0 := by
  apply D.sVX
    (g.gnL hγ) hsub ?_ ψ hψ hc
  intro θ hθ hθc hθ0
  simpa only [g.kNI D hm hcomplete m5 hγ] using g96 θ hθ hθc hθ0
theorem sV1
    (g : RiemannianMetric (m + 1) M) (D : aO g)
    (hm : 0 < m) (hcomplete : mC g)
    (m5 : D.bKS) {γ : ℝ → M}
    (hγ : ∀ s t : ℝ, g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|)
    (hsub : ∀ ψ : M → ℝ, Qn (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ ψ →
      Qk ψ → (∀ x, 0 ≤ ψ x) →
      0 ≤ ∫ x, g.aiH γ x * D.laplacian ψ x ∂g.e6)
    (g96 : ∀ ψ : M → ℝ, Qn (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ ψ →
      Qk ψ → (∀ x, 0 ≤ ψ x) →
      0 ≤ ∫ x, g.aiH (fun t => γ (-t)) x * D.laplacian ψ x ∂g.e6) :
    Qn (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ (g.aiH γ) ∧
      ∀ x, D.laplacian (g.aiH γ) x = 0 :=
  D.sVs (by omega)
    (g.gnL hγ) (g.gnM hγ)
    (g.sV0 D hm hcomplete m5 hγ hsub g96)
theorem sVg
    (g : RiemannianMetric (m + 1) M) (D : aO g)
    (hm : 0 < m) (hcomplete : mC g)
    (m5 : D.bKS) {γ : ℝ → M}
    (hγ : ∀ s t : ℝ, g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|)
    (hsub : ∀ ψ : M → ℝ, Qn (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ ψ →
      Qk ψ → (∀ x, 0 ≤ ψ x) →
      0 ≤ ∫ x, g.aiH γ x * D.laplacian ψ x ∂g.e6)
    (g96 : ∀ ψ : M → ℝ, Qn (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ ψ →
      Qk ψ → (∀ x, 0 ≤ ψ x) →
      0 ≤ ∫ x, g.aiH (fun t => γ (-t)) x * D.laplacian ψ x ∂g.e6) :
    (∀ x, Tendsto (fun t => g.aQY γ t x) atTop (𝓝 (g.aiH γ x))) ∧
    (∀ x, Tendsto (fun t => g.aQY (fun s => γ (-s)) t x)
      atTop (𝓝 (g.aiH (fun s => γ (-s)) x))) ∧
    Qn (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ (g.aiH γ) ∧
    Qn (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ (g.aiH (fun t => γ (-t))) ∧
    (∀ x, g.aiH (fun t => γ (-t)) x = -g.aiH γ x) ∧
    (∀ s, g.aiH γ (γ s) = s) ∧
    (∀ x, D.laplacian (g.aiH γ) x = 0) ∧
    (∀ x, g.inner x (D.gradient (g.aiH γ) x) (D.gradient (g.aiH γ) x) = 1) ∧
    (∀ x v, D.connection (D.gradient (g.aiH γ)) x v = 0) ∧
    (∀ x v w, D.k8 (g.aiH γ) x v w = 0) := by
  obtain ⟨hs, hh⟩ := g.sV1
    D hm hcomplete m5 hγ hsub g96
  have heq : g.aiH (fun t => γ (-t)) = fun x => -g.aiH γ x :=
    funext (g.kNI D hm hcomplete m5 hγ)
  refine ⟨g.ckk hγ,
    g.ckk (g.eoa hγ), hs, ?_,
    g.kNI D hm hcomplete m5 hγ, g.faO hγ, hh,
    g.kND D hcomplete hγ hs,
    g.nXq D hcomplete m5 hγ hs hh,
    g.sVk D hcomplete m5 hγ hs hh⟩
  rw [heq]
  exact hs.neg
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set VectorField
open scoped Manifold ContDiff Bundle Interval
namespace PoincareMT.Topology.Surface
variable {S : Type*} [Qc S]
theorem n4D
    (e : Qb S (ℝ × ℝ))
    (ht : {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} ⊆ e.target) :
    e.symm '' {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1} ⊆
      interior (e.symm '' {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}) := by
  have hsub : {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1} ⊆
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} :=
    fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.le⟩
  have hopen : IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1} :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
  exact interior_maximal (image_mono hsub)
    (e.isOpen_image_symm_of_subset_target hopen (hsub.trans ht))
theorem taM
    (F G : Qb (Qa ℝ (Fin 2)) S)
    (b c : Qo (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (hb : convexHull ℝ (range b) ⊆ F.source)
    (hc : convexHull ℝ (range c) ⊆ G.source)
    (hdisjoint : Disjoint (interior (F '' convexHull ℝ (range b)))
      (interior (G '' convexHull ℝ (range c)))) :
    Disjoint ((awf F b).symm ''
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1})
      ((awf G c).symm ''
        {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}) := by
  apply hdisjoint.mono
  · simpa only [kQ1] using
      n4D (awf F b)
        (fby F b hb)
  · simpa only [kQ1] using
      n4D (awf G c)
        (fby G c hc)
variable [Qf (Qa ℝ (Fin 2)) S] [Qg (𝓡 2) ∞ S]
theorem s8R
    {g : RiemannianMetric 2 S} (D : aO g)
    (F G : Qb (Qa ℝ (Fin 2)) S)
    (b c : Qo (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (hF : Qj (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qj (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hG : Qj (𝓡 2) (𝓡 2) ∞ G G.source)
    (hGi : Qj (𝓡 2) (𝓡 2) ∞ G.symm G.target)
    (hb : convexHull ℝ (range b) ⊆ F.source)
    (hc : convexHull ℝ (range c) ⊆ G.source)
    (Q : RiemannianMetric.a5j g (awf F b))
    (R : RiemannianMetric.a5j g (awf G c))
    (himage : (fun t : ℝ => G (AffineMap.lineMap (c 0) (c 2) t)) '' Icc (0 : ℝ) 1 =
      (fun t : ℝ => F (AffineMap.lineMap (b 0) (b 2) t)) '' Icc (0 : ℝ) 1)
    (hdisjoint : Disjoint (interior (F '' convexHull ℝ (range b)))
      (interior (G '' convexHull ℝ (range c)))) :
    (∫ t in (0 : ℝ)..1, D.aLc R.first R.second
      (gpa g G c) (eJR G c)
      (G (AffineMap.lineMap (c 0) (c 2) t))) +
    (∫ t in (0 : ℝ)..1, D.aLc Q.first Q.second
      (gpa g F b) (eJR F b)
      (F (AffineMap.lineMap (b 0) (b 2) t))) = 0 := by
  have het (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (0, t) ∈ (awf F b).target :=
    fby F b hb (by simpa using And.intro (le_refl (0 : ℝ)) ht)
  have hft (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (0, t) ∈ (awf G c).target :=
    fby G c hc (by simpa using And.intro (le_refl (0 : ℝ)) ht)
  have bgY : (fun t : ℝ => (awf G c).symm (0, t)) '' Icc (0 : ℝ) 1 =
      (fun t : ℝ => (awf F b).symm (0, t)) '' Icc (0 : ℝ) 1 := by
    simpa only [kQq] using himage
  have h := taN D
    (awf F b) (awf G c)
    (ce0 F b hFi) (cyV F b hF)
    (ce0 G c hGi) (cyV G c hG)
    Q R het hft bgY (taM F G b c hb hc hdisjoint)
  change (∫ t in (0 : ℝ)..1, D.aLc R.first R.second
      (gpa g G c) (eJR G c)
      ((awf G c).symm (0, t))) +
    (∫ t in (0 : ℝ)..1, D.aLc Q.first Q.second
      (gpa g F b) (eJR F b)
      ((awf F b).symm (0, t))) = 0 at h
  simpa only [kQq] using h
end PoincareMT.Topology.Surface
end
section
set_option backward.isDefEq.respectTransparency false
open Set VectorField MeasureTheory
open scoped Manifold ContDiff Bundle Matrix Interval
open Poincare.Topology.Plane.Triangles Poincare.Topology.Plane.Curves
namespace PoincareMT.Topology.Surface
variable {S : Type*} [Qc S]
theorem fbl
    (F : Qb (Qa ℝ (Fin 2)) S)
    (b : Qo (Fin 3) ℝ (Qa ℝ (Fin 2))) (t : ℝ) :
    (awf F b).symm (t, 0) = F (AffineMap.lineMap (b 0) (b 1) t) := by
  have h := fbq F b 0 1 t
  have he : AffineMap.lineMap (aAu 0) (aAu 1) t =
      (t, 0) := by
    change AffineMap.lineMap ((0, 0) : ℝ × ℝ) (1, 0) t = (t, 0)
    simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  rwa [he] at h
theorem hn9
    (F : Qb (Qa ℝ (Fin 2)) S)
    (b : Qo (Fin 3) ℝ (Qa ℝ (Fin 2))) (t : ℝ) :
    (awf F b).symm (1 - t, t) = F (AffineMap.lineMap (b 1) (b 2) t) := by
  have h := fbq F b 1 2 t
  have he : AffineMap.lineMap (aAu 1) (aAu 2) t =
      (1 - t, t) := by
    change AffineMap.lineMap ((1, 0) : ℝ × ℝ) (0, 1) t = (1 - t, t)
    ext <;> simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    ring
  rwa [he] at h
namespace bCf
variable [Qf (Qa ℝ (Fin 2)) S] [Qg (𝓡 2) ∞ S]
  {F : Qb (Qa ℝ (Fin 2)) S}
  {lo hi : ℝ → ℝ} {a b : ℝ} {hab : a < b}
  (B : bCf F lo hi hab)
  {U : Set ℝ} (hU : IsOpen U)
  (hlo : Ql ℝ ∞ lo U) (hhi : Ql ℝ ∞ hi U)
theorem n2Z (t : ℝ) :
    (awf (B.adI hU hlo hhi) (B.aa5 false)).symm
      (t, 0) = (B.lower.boundary 2).map t := by
  rw [fbl, B.fFS]
  change F (m8.symm (a5k lo hi
    (m8 (AffineMap.lineMap (!₂[a, 0] : Qa ℝ (Fin 2)) !₂[b, 0] t)))) = _
  have he : m8
      (AffineMap.lineMap (!₂[a, 0] : Qa ℝ (Fin 2)) !₂[b, 0] t) =
      (a + t * (b - a), 0) := by
    ext <;> simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, m8, add_comm]
  rw [he, kRW]
theorem kRe (t : ℝ) :
    (awf (B.adI hU hlo hhi) (B.aa5 false)).symm
      (1 - t, t) = (B.lower.boundary 0).map t := by
  rw [hn9, B.right_edge]
  change F (m8.symm (a5k lo hi
    (m8 (AffineMap.lineMap (!₂[b, 0] : Qa ℝ (Fin 2)) !₂[b, 1] t)))) = _
  have he : m8
      (AffineMap.lineMap (!₂[b, 0] : Qa ℝ (Fin 2)) !₂[b, 1] t) = (b, t) := by
    ext <;> simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, m8]
  rw [he]
  rfl
theorem kRd (t : ℝ) :
    (awf (B.adI hU hlo hhi) (B.aa5 true)).symm
      (t, 0) = (B.upper.boundary 2).map t := by
  rw [fbl, B.left_edge]
  change F (m8.symm (a5k lo hi
    (m8 (AffineMap.lineMap (!₂[a, 0] : Qa ℝ (Fin 2)) !₂[a, 1] t)))) = _
  have he : m8
      (AffineMap.lineMap (!₂[a, 0] : Qa ℝ (Fin 2)) !₂[a, 1] t) = (a, t) := by
    ext <;> simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, m8]
  rw [he]
  rfl
end bCf
end PoincareMT.Topology.Surface
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Matrix
open Poincare.Topology.Plane.anf
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface
def eJZ
    (b : Qo (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (f : Qa ℝ (Fin 2) →ᵃ[ℝ] ℝ)
    (h0 : 0 < f (b 0)) (h1 : f (b 1) < 0) (h2 : f (b 2) < 0) :
    Fin 3 → Qo (Fin 3) ℝ (Qa ℝ (Fin 2)) :=
  let l := ckP b f h0 h1 false
  let hl0 : 0 < f (l 0) := by simpa [l] using h0
  let hl1 : f (l 1) < 0 := by simpa [l] using h2
  ![ckP l f hl0 hl1 false,
    ckP b f h0 h1 true,
    ckP l f hl0 hl1 true]
@[simp] theorem aeZr
    (b : Qo (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (f : Qa ℝ (Fin 2) →ᵃ[ℝ] ℝ)
    (h0 : 0 < f (b 0)) (h1 : f (b 1) < 0) (h2 : f (b 2) < 0)
    (i k : Fin 3) :
    eJZ b f h0 h1 h2 i k =
      ![![b 0, auZ f (b 0) (b 1), auZ f (b 0) (b 2)],
        ![b 1, b 2, auZ f (b 0) (b 1)],
        ![b 2, auZ f (b 0) (b 1), auZ f (b 0) (b 2)]] i k := by
  fin_cases i <;> fin_cases k <;> simp [eJZ]
def crI (i k : Fin 3) : Fin 5 :=
  ![![0, 3, 4], ![1, 2, 3], ![2, 3, 4]] i k
theorem tdb :
    Function.Injective (fun i : Fin 3 =>
      ({crI i 0, crI i 1,
        crI i 2} : Finset (Fin 5))) := by
  decide
theorem tdd
    (b : Qo (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (f : Qa ℝ (Fin 2) →ᵃ[ℝ] ℝ)
    (h0 : 0 < f (b 0)) (h1 : f (b 1) < 0) (h2 : f (b 2) < 0)
    (i k : Fin 3) :
    eJZ b f h0 h1 h2 i k =
      vE.dyw b f (crI i k) := by
  fin_cases i <;> fin_cases k <;>
    simp [crI, vE.dyw]
theorem tde (M : vE)
    (f : Qa ℝ (Fin 2) →ᵃ[ℝ] ℝ) (v : Fin 3 → M.Vertex)
    (hv : AffineIndependent ℝ (M.position ∘ v))
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0)
    (h2 : f (M.position (v 2)) < 0) (i k : Fin 3) :
    eJZ (a9Z (M.position ∘ v) hv) f h0 h1 h2 i k =
      (M.bSg f v h0 h1 h2 (crI i k) :
        Qa ℝ (Fin 2)) := by
  rw [M.hs7]
  exact tdd _ f h0 h1 h2 i k
theorem tdf (M : vE)
    (f : Qa ℝ (Fin 2) →ᵃ[ℝ] ℝ) (v : Fin 3 → M.Vertex)
    (hv : AffineIndependent ℝ (M.position ∘ v))
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0)
    (h2 : f (M.position (v 2)) < 0) (i : Fin 3) :
    {M.bSg f v h0 h1 h2 (crI i 0),
      M.bSg f v h0 h1 h2 (crI i 1),
      M.bSg f v h0 h1 h2 (crI i 2)} ∈
        (M.b9y f v hv h0 h1 h2).triangles := by
  rw [M.fGi]
  fin_cases i <;> simp [crI, vE.fbF]
theorem tdg (M : vE)
    (f : Qa ℝ (Fin 2) →ᵃ[ℝ] ℝ) (v : Fin 3 → M.Vertex)
    (hv : AffineIndependent ℝ (M.position ∘ v))
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0)
    (h2 : f (M.position (v 2)) < 0) :
    (M.b9y f v hv h0 h1 h2).triangles = Finset.univ.image (fun i : Fin 3 =>
      {M.bSg f v h0 h1 h2 (crI i 0),
        M.bSg f v h0 h1 h2 (crI i 1),
        M.bSg f v h0 h1 h2 (crI i 2)}) := by
  rw [M.fGi, show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide]
  simp [crI, vE.fbF]
theorem tdh (M : vE)
    (f : Qa ℝ (Fin 2) →ᵃ[ℝ] ℝ) (v : Fin 3 → M.Vertex)
    (hv : AffineIndependent ℝ (M.position ∘ v))
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0)
    (h2 : f (M.position (v 2)) < 0) :
    Function.Injective (fun i : Fin 3 =>
      ({M.bSg f v h0 h1 h2 (crI i 0),
        M.bSg f v h0 h1 h2 (crI i 1),
        M.bSg f v h0 h1 h2 (crI i 2)} :
          Finset (M.anq f))) := by
  intro i j hij
  apply tdb
  apply Finset.map_injective (M.eJ0 f v hv h0 h1 h2)
  simpa only [Finset.map_insert, Finset.map_singleton, vE.eJ0,
    Function.Embedding.coeFn_mk] using hij
variable {S : Type*} [Qc S]
  [Qf (Qa ℝ (Fin 2)) S] [Qg (𝓡 2) ∞ S]
theorem tdi (g : RiemannianMetric 2 S)
    (F : Qb (Qa ℝ (Fin 2)) S)
    (b : Qo (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (f : Qa ℝ (Fin 2) →ᵃ[ℝ] ℝ)
    (hF : Qj (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qj (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hb : convexHull ℝ (range b) ⊆ F.source)
    (h0 : 0 < f (b 0)) (h1 : f (b 1) < 0) (h2 : f (b 2) < 0) (x : S) :
    (∑ i : Fin 3, ∑ k : Fin 3,
      if F (eJZ b f h0 h1 h2 i k) = x then
        au8 g F (eJZ b f h0 h1 h2 i) k else 0) =
      (∑ k : Fin 3, if F (b k) = x then au8 g F b k else 0) +
        (if F (auZ f (b 0) (b 1)) = x then Real.pi else 0) +
        (if F (auZ f (b 0) (b 2)) = x then Real.pi else 0) := by
  let l := ckP b f h0 h1 false
  have hl0 : 0 < f (l 0) := by simpa [l] using h0
  have hl1 : f (l 1) < 0 := by simpa [l] using h2
  have hl : convexHull ℝ (range l) ⊆ F.source :=
    (tdj b f h0 h1 false).trans hb
  let A (c : Qo (Fin 3) ℝ (Qa ℝ (Fin 2))) :=
    ∑ k : Fin 3, if F (c k) = x then au8 g F c k else 0
  have fO := kRD g F b f hF hFi hb h0 h1 x
  have kJ := kRD g F l f hF hFi hl hl0 hl1 x
  have hq : auZ f (l 0) (l 1) = auZ f (b 0) (b 2) := by
    simp [l]
  rw [hq] at kJ
  change (∑ i : Bool, A (ckP b f h0 h1 i)) = _ at fO
  change (∑ i : Bool, A (ckP l f hl0 hl1 i)) = _ at kJ
  simp only [Fintype.sum_bool] at fO kJ
  change (∑ i : Fin 3, A (eJZ b f h0 h1 h2 i)) = _
  rw [Fin.sum_univ_three]
  change A (ckP l f hl0 hl1 false) +
    A (ckP b f h0 h1 true) +
    A (ckP l f hl0 hl1 true) = _
  change _ = A b + _ at fO
  change _ = A l + _ at kJ
  linarith only [fO, kJ]
end PoincareMT.Topology.Surface
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter VectorField
open scoped Manifold ContDiff Bundle Topology Interval
namespace PoincareMT.Topology.Surface
variable {S : Type*} [Qc S]
  [Qf (Qa ℝ (Fin 2)) S] [Qg (𝓡 2) ∞ S]
noncomputable def bsG
    (F : Qb (Qa ℝ (Fin 2)) S)
    (b : Qo (Fin 3) ℝ (Qa ℝ (Fin 2))) (i j : Fin 3)
    (x : S) : Qd (𝓡 2) x :=
  mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (awf F b)
    (fun _ => aAu j - aAu i) x
noncomputable def bCd (g : RiemannianMetric 2 S)
    (F : Qb (Qa ℝ (Fin 2)) S)
    (b : Qo (Fin 3) ℝ (Qa ℝ (Fin 2))) (i j : Fin 3)
    (x : S) : Qd (𝓡 2) x :=
  (Real.sqrt (g.inner x (bsG F b i j x)
    (bsG F b i j x)))⁻¹ • bsG F b i j x
theorem fFM (g : RiemannianMetric 2 S)
    (F : Qb (Qa ℝ (Fin 2)) S)
    (b : Qo (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (hF : Qj (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qj (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    {i j : Fin 3} (hij : i ≠ j) :
    Qj (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞
      (T% (bCd g F b i j)) F.target := by
  have hv : aAu j - aAu i ≠ 0 := by
    intro hzero
    have heq := congrArg (bEV b) (sub_eq_zero.mp hzero)
    rw [cGJ, cGJ] at heq
    exact hij (b.ind.injective heq).symm
  have h := (aO.jls g (awf F b)
    (ce0 F b hFi) (cyV F b hF) hv).1
  simpa only [bCd, bsG,
    c8k] using h
omit [Qg (𝓡 2) ∞ S] in
theorem dkR
    (F : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) S)
    (b : AffineBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2)))
    (hF : ContMDiffOn (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : ContMDiffOn (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hb : convexHull ℝ (range b) ⊆ F.source) (i j : Fin 3)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let γ := fun s : ℝ => F (AffineMap.lineMap (b i) (b j) s)
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ t ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1 = bsG F b i j (γ t) := by
  let e := awf F b
  let p := aAu i
  let v := aAu j - aAu i
  have hmap (s : ℝ) : e.symm (p + s • v) = F (AffineMap.lineMap (b i) (b j) s) := by
    have h := fbq F b i j s
    simpa only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm] using h
  have ht' : p + t • v ∈ e.target := by
    change p + t • v ∈ ((bEV b).toHomeomorph.toOpenPartialHomeomorph.trans F).source
    refine ⟨mem_univ _, hb ?_⟩
    change bEV b (p + t • v) ∈ convexHull ℝ (range b)
    have h := hoC b i j t
    have heq : p + t • v = AffineMap.lineMap (aAu i) (aAu j) t := by
      simp [p, v, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
    rw [heq, h]
    exact (convex_convexHull ℝ (range b)).lineMap_mem
      (subset_convexHull ℝ _ (mem_range_self i)) (subset_convexHull ℝ _ (mem_range_self j)) ht
  have h := aO.gpd e (ce0 F b hFi)
    (cyV F b hF) p v ht'
  have aak := funext hmap
  have hpoint := hmap t
  dsimp only [TangentSpace] at h ⊢
  rw [aak, hpoint] at h
  exact h
end PoincareMT.Topology.Surface
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
local notation "Iprod" => ModelWithCorners.prod (𝓡 1) 𝓘(Real, Real)
private theorem zR2
    {v : E3} {f : S2 → E3}
    (P : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (e : Qb E2 S2)
    (J : E2 ≃ₗᵢ[Real] Hemisphere.Plane v)
    {c r ρ : Real} (hρ : 0 < ρ) (hr : 0 < r)
    (agL : ∀ q : E2, ‖q‖ = 1 →
      P (f (e (ρ • q))) = (r • J q : Hemisphere.Plane v) + c • v) :
    (Hemisphere.Plane v).orthogonalProjectionOnto ''
      (P '' (f '' (e '' sphere (0 : E2) ρ))) = sphere (0 : Hemisphere.Plane v) r := by
  rw [← qyM hρ]
  simp only [← range_comp, Function.comp_def]
  have hfun : (fun q : S1 => (Hemisphere.Plane v).orthogonalProjectionOnto
      (P (f (e (ρ • (q : E2)))))) = fun q : S1 => J (r • (q : E2)) := by
    funext q
    rw [agL q (mem_sphere_zero_iff_norm.mp q.property)]
    simp
  rw [hfun, show (fun q : S1 => J (r • (q : E2))) = J ∘ (fun q : S1 => r • (q : E2)) from rfl,
    range_comp, qyM hr, J.image_sphere, map_zero]
private theorem zR3
    {f : S2 → E3} (hf : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    (P : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞) :
    _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (P ∘ f) := by
  apply Poincare.Geometry.Manifold.bj0
    (P.contMDiff.comp hf.contMDiff) (P.injective.comp hf.isEmbedding.injective)
  intro p
  rw [mfderiv_comp p (P.contMDiff.mdifferentiable (by simp) _)
    (hf.contMDiff.mdifferentiable (by simp) p)]
  exact (P.mfderivToContinuousLinearEquiv (by simp) (f p)).injective.comp
    (ccE hf p)
theorem qxu
    {f : S2 → E3} (hf : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    {v : E3} (hv : ‖v‖ = 1)
    (d : OpenPartialHomeomorph E2 S2) (hds : closedBall 0 1 ⊆ d.source)
    {p : S2} (hp : p ∈ d '' closedBall 0 1) {b : Real}
    (hpb : inner Real v (f p) < b)
    (fq : ∀ x ∈ sphere (0 : E2) 1, inner Real v (f (d x)) = b)
    (hunique : ∀ x ∈ d '' closedBall 0 1,
      mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (f q)) x = 0 → x = p)
    (e : OpenPartialHomeomorph E2 S2) (he0 : 0 ∈ e.source) (hep : e 0 = p)
    (he : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (zF : ∀ x ∈ e.source, inner Real v (f (e x)) = inner Real v (f p) + ‖x‖ ^ 2)
    (hcover : ∃ R : Real, 0 < R ∧ inner Real v (f p) + R ^ 2 < b ∧
      closedBall (0 : E2) R ⊆ e.source ∧
      ∀ r ∈ Ioc (0 : Real) R,
        ∃ δ : Real, 0 < δ ∧ ∃ F : OpenPartialHomeomorph (S1 × Real) S2,
          F.source = univ ×ˢ Ioo (inner Real v (f p) + r ^ 2 - δ) (b + δ) ∧
          ContMDiffOn Iprod (𝓡 2) ∞ F F.source ∧
          ContMDiffOn (𝓡 2) Iprod ∞ F.symm F.target ∧
          (∀ q t, t ∈ Ioo (inner Real v (f p) + r ^ 2 - δ) (b + δ) →
            inner Real v (f (F (q, t))) = t) ∧
          range (fun q : S1 => F (q, inner Real v (f p) + r ^ 2)) =
            e '' sphere (0 : E2) r ∧
          F '' (univ ×ˢ Icc (inner Real v (f p) + r ^ 2) b) =
            (d '' closedBall 0 1) \ (e '' ball (0 : E2) r) ∧
          d '' closedBall 0 1 =
            e '' closedBall (0 : E2) r ∪
              F '' (univ ×ˢ Icc (inner Real v (f p) + r ^ 2) b))
    {ε : Real} (hε : 0 < ε) (T : OpenPartialHomeomorph (S1 × Real) S2)
    (hTs : T.source = univ ×ˢ Ioo (-ε) ε)
    (γ : S1 → Hemisphere.Plane v)
    (cUA : ∀ q t, t ∈ Ioo (-ε) ε →
      f (T (q, t)) = (b + t) • v + (γ q : E3))
    (hTc : range (fun q : S1 => T (q, 0)) = d '' sphere (0 : E2) 1)
    (bwA : ∀ q : S1, ∀ t ∈ Ioo (-ε) 0, T (q, t) ∈ d '' ball 0 1)
    {η : Real} (hη : 0 < η) :
    ∃ J : E2 ≃ₗᵢ[Real] Hemisphere.Plane v, ∃ r ∈ Ioo (0 : Real) η,
      closedBall (0 : E2) r ⊆ e.source ∧
      let a := inner Real v (f p) + (7 * r / 8) ^ 2
      ∃ A : Diffeomorph 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
          (Hemisphere.Plane v) (Hemisphere.Plane v) ∞,
      ∃ D : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
        (∀ y, inner Real v (D y) = inner Real v y) ∧
        (∃ δ : Real, 0 < δ ∧ ∀ (t : Real) (x : Hemisphere.Plane v), b - δ ≤ t →
          D (t • v + (x : E3)) = t • v + (A x : E3)) ∧
        (∀ x ∈ closedBall (0 : E2) (r / 2),
          D (f (e x)) = (J x : E3) + (inner Real v (f p) + ‖x‖ ^ 2) • v) ∧
        (∀ x ∈ closedBall (0 : E2) (7 * r / 8),
          D (f (e x)) =
            ((Real.sqrt (b2N (‖x‖ ^ 2 / r ^ 2)))⁻¹ • J x : Hemisphere.Plane v) +
              (inner Real v (f p) + ‖x‖ ^ 2) • v) ∧
        D '' (f '' ((d '' closedBall 0 1) \ (e '' ball (0 : E2) (7 * r / 8)))) =
          (fun z : Real × Hemisphere.Plane v => z.1 • v + (z.2 : E3)) ''
            (Icc a b ×ˢ sphere (0 : Hemisphere.Plane v) r) ∧
        D '' (f '' (d '' closedBall 0 1)) =
          D '' (f '' (e '' closedBall (0 : E2) (7 * r / 8))) ∪
            (fun z : Real × Hemisphere.Plane v => z.1 • v + (z.2 : E3)) ''
              (Icc a b ×ˢ sphere (0 : Hemisphere.Plane v) r) := by
  let h : S2 → Real := fun q => inner Real v (f q)
  let c := h p
  have hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ h :=
    (innerSL Real v).contMDiff.comp hf.contMDiff
  obtain ⟨hmin, hbounds, _, _⟩ :=
    eAs hh d hds hp hpb fq hunique
  obtain ⟨R, hR, hRb, hRs, hcover⟩ := hcover
  obtain ⟨R₀, hR₀, _, _, _, j8p⟩ :=
    qyN hh d hds hp hpb fq hunique e he0 hep zF
  let η₀ := min η (min R (min R₀ (Real.sqrt ((b - c) / 4))))
  have hη₀ : 0 < η₀ := lt_min hη (lt_min hR (lt_min hR₀
    (Real.sqrt_pos.mpr (by dsimp [c]; linarith))))
  obtain ⟨J, r, hr, hrs, A₀, P, efh, qyO, zR4, cP5, zR5⟩ :=
    zR6 hf hv p hmin e he0 hep he hei
      (fun _ => 1) (fun _ => Or.inr rfl)
      (by simpa only [one_mul, ← EuclideanSpace.real_norm_sq_eq] using zF) hη₀
  have hrη : r < η := hr.2.trans_le (min_le_left _ _)
  have hrR : r ≤ R := hr.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have qyP : r ≤ R₀ := hr.2.le.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have qxv : r < Real.sqrt ((b - c) / 4) := hr.2.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have azm : r ^ 2 < (b - c) / 4 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ (b - c) / 4 by dsimp [c]; linarith),
      Real.sqrt_nonneg ((b - c) / 4), hr.1]
  let ρ := 7 * r / 8
  let a := c + ρ ^ 2
  have hρ : 0 < ρ := by dsimp [ρ]; linarith [hr.1]
  have hρr : ρ ≤ r := by dsimp [ρ]; linarith [hr.1]
  obtain ⟨δ, hδ, F, hFs, hF, hFi, bph, _, brA, eZd⟩ :=
    hcover ρ ⟨hρ, hρr.trans hrR⟩
  obtain ⟨afvQ, zR7, _⟩ := j8p ρ ⟨hρ, hρr.trans qyP⟩
  have hab : a < b := by dsimp [a, ρ]; dsimp [c] at azm; nlinarith [azm]
  have frD : F '' (univ ×ˢ Icc a b) =
      (d '' closedBall 0 1) ∩ h ⁻¹' Icc a b := by
    rw [brA, zR7]
    ext x
    constructor
    · rintro ⟨hx, hxnot⟩
      exact ⟨hx, le_of_not_gt (fun hlt => hxnot ⟨hx, hlt⟩), (hbounds x hx).2⟩
    · rintro ⟨hx, hxa, hxb⟩
      exact ⟨hx, fun hlt => (not_lt_of_ge hxa) hlt.2⟩
  have sO (t : Real) (ht : t ∈ Icc a b) :
      range (fun q : S1 => F (q, t)) = (d '' closedBall 0 1) ∩ h ⁻¹' {t} := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      have hx : F (q, t) ∈ F '' (univ ×ˢ Icc a b) :=
        mem_image_of_mem F ⟨mem_univ _, ht⟩
      rw [frD] at hx
      exact ⟨hx.1, bph q t ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
    · rintro ⟨hxK, hxt⟩
      have aYU : x ∈ (d '' closedBall 0 1) ∩ h ⁻¹' Icc a b := by
        refine ⟨hxK, ?_⟩
        change h x ∈ Icc a b
        rw [show h x = t from hxt]
        exact ht
      rw [← frD] at aYU
      obtain ⟨⟨q, s⟩, ⟨_, hs⟩, rfl⟩ := aYU
      have hst : s = t := (bph q s
        ⟨by linarith [hs.1], by linarith [hs.2]⟩).symm.trans hxt
      exact ⟨q, by rw [hst]⟩
  have hTh (q : S1) (t : Real) (ht : t ∈ Ioo (-ε) ε) : h (T (q, t)) = b + t := by
    change inner Real v (f (T (q, t))) = _
    rw [cUA q t ht]
    simp [inner_add_right, inner_smul_right, hv,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (γ q).property]
  obtain ⟨mwj, jMe, afvR, htop⟩ :=
    zR8 hh d hds hp hpb fq hunique
      hε T hTs hTh hTc bwA
  let w := min (mwj / 2) (min (r ^ 2 / 128) ((b - c) / 16))
  have hw : 0 < w := lt_min (half_pos jMe)
    (lt_min (div_pos (sq_pos_of_pos hr.1) (by norm_num)) (by dsimp [c]; linarith))
  have exw : w ≤ mwj / 2 := min_le_left _ _
  have hwr : w ≤ r ^ 2 / 128 := (min_le_right _ _).trans (min_le_left _ _)
  have afvS : w ≤ (b - c) / 16 := (min_le_right _ _).trans (min_le_right _ _)
  have hsep : a + w < b - w := by dsimp [a, ρ]; nlinarith [azm, sq_pos_of_pos hr.1]
  let C : Real → Set (Hemisphere.Plane v) := fun t =>
    range (fun q => (Hemisphere.Plane v).orthogonalProjectionOnto (P (f (F (q, t)))))
  have cv2 (t : Real) : C t = (Hemisphere.Plane v).orthogonalProjectionOnto ''
      (P '' (f '' range (fun q : S1 => F (q, t)))) := by
    simp only [← range_comp, Function.comp_def]
    rfl
  have c0k (t : Real) (ht : t ∈ Icc a (a + w)) : C t = sphere 0 r := by
    let s := Real.sqrt (t - c)
    have hsc : 0 < t - c := by dsimp [a] at ht; nlinarith [sq_pos_of_pos hρ, ht.1]
    have hs : 0 < s := Real.sqrt_pos.mpr hsc
    have gMo : s ^ 2 = t - c := Real.sq_sqrt hsc.le
    have bkN : 3 * r / 4 ≤ s := by dsimp [a, ρ] at ht; nlinarith [ht.1, hr.1]
    have btx : s ≤ r := by dsimp [a, ρ] at ht; nlinarith [ht.2, hr.1]
    obtain ⟨_, _, agL⟩ := j8p s ⟨hs, btx.trans qyP⟩
    have oW : (d '' closedBall 0 1) ∩ h ⁻¹' {t} = e '' sphere (0 : E2) s := by
      rw [agL, show h p + s ^ 2 = t by dsimp [c] at gMo; linarith]
    rw [cv2, sO t ⟨ht.1, by linarith [ht.2]⟩, oW]
    have zR9 : inner Real v (f p) + s ^ 2 = t := by
      change c + s ^ 2 = t
      linarith
    exact zR2 P e J hs hr.1
      (fun q hq => by simpa only [zR9] using zR5 q s hq ⟨bkN, btx⟩)
  have gvI (t : Real) (ht : t ∈ Icc (b - w) b) : C t = range (fun q => A₀ (γ q)) := by
    have cCu : t - b ∈ Icc (-mwj) 0 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have htε : t - b ∈ Ioo (-ε) ε := ⟨by linarith [cCu.1], by linarith [cCu.2]⟩
    have zSa : c + 3 * r ^ 2 / 2 ≤ t := by nlinarith [azm, ht.1]
    have oW : (d '' closedBall 0 1) ∩ h ⁻¹' {t} =
        range (fun q : S1 => T (q, t - b)) := by
      rw [← htop (t - b) cCu, add_sub_cancel]
    rw [cv2, sO t ⟨by linarith [ht.1], ht.2⟩, oW]
    simp only [← range_comp, Function.comp_def]
    congr 1
    funext q
    rw [cUA q (t - b) htε, add_sub_cancel, qyO t (γ q) zSa]
    simp
  have hfP := zR3 hf P
  obtain ⟨Q, _, B, eNQ, bp7, fPy, _, j8q⟩ :=
    mvf hfP hv hδ hw hsep F hFs hF hFi
      (fun q t ht => (efh _).trans (bph q t ht))
      (fun t ht => (c0k t ht).trans (c0k a ⟨le_rfl, by linarith⟩).symm)
      (fun t ht => (gvI t ht).trans (gvI b ⟨by linarith, le_rfl⟩).symm)
  let D := P.trans B
  let A := A₀.trans Q
  have j8k : D '' (f '' ((d '' closedBall 0 1) \ (e '' ball (0 : E2) ρ))) =
      (fun z : Real × Hemisphere.Plane v => z.1 • v + (z.2 : E3)) ''
        (Icc a b ×ˢ sphere (0 : Hemisphere.Plane v) r) := by
    rw [← brA]
    change (B ∘ P) '' _ = _
    rw [image_comp, ← image_comp P f, j8q]
    congr 2
    exact c0k a ⟨le_rfl, by linarith⟩
  refine ⟨J, r, ⟨hr.1, hrη⟩, hrs, A, D, ?_, ?_, ?_, ?_, j8k, ?_⟩
  · intro y
    exact (eNQ (P y)).trans (efh y)
  · refine ⟨w / 4, by linarith, ?_⟩
    intro t x ht
    change B (P (t • v + (x : E3))) = _
    rw [qyO t x (by change c + 3 * r ^ 2 / 2 ≤ t; nlinarith [azm]),
      fPy t (A₀ x) (by linarith)]
    rfl
  · intro x hx
    change B (P (f (e x))) = _
    rw [bp7]
    · exact cP5 x hx
    · rw [efh]
      have hxs := hrs (closedBall_subset_closedBall (by linarith [hr.1] : r / 2 ≤ r) hx)
      rw [zF x hxs]
      have hxnorm := mem_closedBall_zero_iff.mp hx
      change c + ‖x‖ ^ 2 ≤ a + w / 4
      dsimp [a, ρ]
      nlinarith [norm_nonneg x]
  · intro x hx
    have hxr : x ∈ closedBall (0 : E2) r := closedBall_subset_closedBall hρr hx
    change B (P (f (e x))) = _
    rw [bp7]
    · exact zR4 x hxr
    · rw [efh, zF x (hrs hxr)]
      have hxnorm := mem_closedBall_zero_iff.mp hx
      change c + ‖x‖ ^ 2 ≤ a + w / 4
      dsimp [a, ρ] at *
      nlinarith [norm_nonneg x]
  · rw [eZd, image_union, image_union]
    congr 1
    rw [brA]
    exact j8k
theorem zSb
    {f : S2 → E3} (hf : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    {v : E3} (hv : ‖v‖ = 1)
    (d : OpenPartialHomeomorph E2 S2) (hds : closedBall 0 1 ⊆ d.source)
    {p : S2} (hp : p ∈ d '' closedBall 0 1) {b : Real}
    (hpb : inner Real v (f p) < b)
    (fq : ∀ x ∈ sphere (0 : E2) 1, inner Real v (f (d x)) = b)
    (hunique : ∀ x ∈ d '' closedBall 0 1,
      mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (f q)) x = 0 → x = p)
    (e : OpenPartialHomeomorph E2 S2) (he0 : 0 ∈ e.source) (hep : e 0 = p)
    (he : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (zF : ∀ x ∈ e.source, inner Real v (f (e x)) = inner Real v (f p) + ‖x‖ ^ 2)
    (hcover : ∃ R : Real, 0 < R ∧ inner Real v (f p) + R ^ 2 < b ∧
      closedBall (0 : E2) R ⊆ e.source ∧
      ∀ r ∈ Ioc (0 : Real) R,
        ∃ δ : Real, 0 < δ ∧ ∃ F : OpenPartialHomeomorph (S1 × Real) S2,
          F.source = univ ×ˢ Ioo (inner Real v (f p) + r ^ 2 - δ) (b + δ) ∧
          ContMDiffOn Iprod (𝓡 2) ∞ F F.source ∧
          ContMDiffOn (𝓡 2) Iprod ∞ F.symm F.target ∧
          (∀ q t, t ∈ Ioo (inner Real v (f p) + r ^ 2 - δ) (b + δ) →
            inner Real v (f (F (q, t))) = t) ∧
          range (fun q : S1 => F (q, inner Real v (f p) + r ^ 2)) =
            e '' sphere (0 : E2) r ∧
          F '' (univ ×ˢ Icc (inner Real v (f p) + r ^ 2) b) =
            (d '' closedBall 0 1) \ (e '' ball (0 : E2) r) ∧
          d '' closedBall 0 1 =
            e '' closedBall (0 : E2) r ∪
              F '' (univ ×ˢ Icc (inner Real v (f p) + r ^ 2) b))
    {ε : Real} (hε : 0 < ε) (T : OpenPartialHomeomorph (S1 × Real) S2)
    (hTs : T.source = univ ×ˢ Ioo (-ε) ε)
    (γ : S1 → Hemisphere.Plane v)
    (cUA : ∀ q t, t ∈ Ioo (-ε) ε →
      f (T (q, t)) = (b + t) • v + (γ q : E3))
    (hTc : range (fun q : S1 => T (q, 0)) = d '' sphere (0 : E2) 1)
    (bwA : ∀ q : S1, ∀ t ∈ Ioo (-ε) 0, T (q, t) ∈ d '' ball 0 1)
    {η : Real} (hη : 0 < η) :
    ∃ J : E2 ≃ₗᵢ[Real] Hemisphere.Plane v, ∃ r ∈ Ioo (0 : Real) η,
      closedBall (0 : E2) r ⊆ e.source ∧
      let a := inner Real v (f p) + (7 * r / 8) ^ 2
      ∃ A : Diffeomorph 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
          (Hemisphere.Plane v) (Hemisphere.Plane v) ∞,
      ∃ D : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
        (∀ y, inner Real v (D y) = inner Real v y) ∧
        (∀ (t : Real) (x : Hemisphere.Plane v), b ≤ t →
          D (t • v + (x : E3)) = t • v + (A x : E3)) ∧
        (∀ x ∈ closedBall (0 : E2) (r / 2),
          D (f (e x)) = (J x : E3) + (inner Real v (f p) + ‖x‖ ^ 2) • v) ∧
        (∀ x ∈ closedBall (0 : E2) (7 * r / 8),
          D (f (e x)) =
            ((Real.sqrt (b2N (‖x‖ ^ 2 / r ^ 2)))⁻¹ • J x : Hemisphere.Plane v) +
              (inner Real v (f p) + ‖x‖ ^ 2) • v) ∧
        D '' (f '' ((d '' closedBall 0 1) \ (e '' ball (0 : E2) (7 * r / 8)))) =
          (fun z : Real × Hemisphere.Plane v => z.1 • v + (z.2 : E3)) ''
            (Icc a b ×ˢ sphere (0 : Hemisphere.Plane v) r) ∧
        D '' (f '' (d '' closedBall 0 1)) =
          D '' (f '' (e '' closedBall (0 : E2) (7 * r / 8))) ∪
            (fun z : Real × Hemisphere.Plane v => z.1 • v + (z.2 : E3)) ''
              (Icc a b ×ˢ sphere (0 : Hemisphere.Plane v) r) := by
  obtain ⟨J, r, hr, hrs, A, D, hh, ⟨δ, hδ, hu⟩, hc, hp, hb, hw⟩ :=
    qxu
      hf hv d hds hp hpb fq hunique e he0 hep he hei zF hcover
      hε T hTs γ cUA hTc bwA hη
  exact ⟨J, r, hr, hrs, A, D, hh, fun t x ht => hu t x (by linarith),
    hc, hp, hb, hw⟩
theorem zSc
    {f : S2 → E3} (hf : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    {v : E3} (hv : ‖v‖ = 1)
    (d : OpenPartialHomeomorph E2 S2) (hds : closedBall 0 1 ⊆ d.source)
    {p : S2} (hp : p ∈ d '' closedBall 0 1) {b : Real}
    (hpb : inner Real v (f p) < b)
    (fq : ∀ x ∈ sphere (0 : E2) 1, inner Real v (f (d x)) = b)
    (hunique : ∀ x ∈ d '' closedBall 0 1,
      mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (f q)) x = 0 → x = p)
    (habove : ∀ x ∉ d '' closedBall 0 1, b < inner Real v (f x))
    (e : OpenPartialHomeomorph E2 S2) (he0 : 0 ∈ e.source) (hep : e 0 = p)
    (he : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (zF : ∀ x ∈ e.source, inner Real v (f (e x)) = inner Real v (f p) + ‖x‖ ^ 2)
    {ε : Real} (hε : 0 < ε) (T : OpenPartialHomeomorph (S1 × Real) S2)
    (hTs : T.source = univ ×ˢ Ioo (-ε) ε)
    (γ : S1 → Hemisphere.Plane v)
    (cUA : ∀ q t, t ∈ Ioo (-ε) ε →
      f (T (q, t)) = (b + t) • v + (γ q : E3))
    (hTc : range (fun q : S1 => T (q, 0)) = d '' sphere (0 : E2) 1)
    (bwA : ∀ q : S1, ∀ t ∈ Ioo (-ε) 0, T (q, t) ∈ d '' ball 0 1)
    {η : Real} (hη : 0 < η) :
    ∃ J : E2 ≃ₗᵢ[Real] Hemisphere.Plane v, ∃ r ∈ Ioo (0 : Real) η,
      closedBall (0 : E2) r ⊆ e.source ∧
      let a := inner Real v (f p) + (7 * r / 8) ^ 2
      ∃ A : Diffeomorph 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
          (Hemisphere.Plane v) (Hemisphere.Plane v) ∞,
      ∃ D : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
        (∀ y, inner Real v (D y) = inner Real v y) ∧
        (∀ (t : Real) (x : Hemisphere.Plane v), b ≤ t →
          D (t • v + (x : E3)) = t • v + (A x : E3)) ∧
        (∀ x ∈ closedBall (0 : E2) (r / 2),
          D (f (e x)) = (J x : E3) + (inner Real v (f p) + ‖x‖ ^ 2) • v) ∧
        (∀ x ∈ closedBall (0 : E2) (7 * r / 8),
          D (f (e x)) =
            ((Real.sqrt (b2N (‖x‖ ^ 2 / r ^ 2)))⁻¹ • J x : Hemisphere.Plane v) +
              (inner Real v (f p) + ‖x‖ ^ 2) • v) ∧
        D '' (f '' ((d '' closedBall 0 1) \ (e '' ball (0 : E2) (7 * r / 8)))) =
          (fun z : Real × Hemisphere.Plane v => z.1 • v + (z.2 : E3)) ''
            (Icc a b ×ˢ sphere (0 : Hemisphere.Plane v) r) ∧
        D '' (f '' (d '' closedBall 0 1)) =
          D '' (f '' (e '' closedBall (0 : E2) (7 * r / 8))) ∪
            (fun z : Real × Hemisphere.Plane v => z.1 • v + (z.2 : E3)) ''
              (Icc a b ×ˢ sphere (0 : Hemisphere.Plane v) r) := by
  have hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ (fun q => inner Real v (f q)) :=
    (innerSL Real v).contMDiff.comp hf.contMDiff
  exact zSb
    hf hv d hds hp hpb fq hunique e he0 hep he hei zF
    (qxq hh d hds hp hpb fq hunique
      habove e he0 hep zF)
    hε T hTs γ cUA hTc bwA hη
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.ahp
private abbrev E2 := Qa Real (Fin 2)
private abbrev S2 := sphere (0 : Qa Real (Fin 3)) 1
theorem zLk
    {h : S2 → Real} (hh : Qn (𝓡 2) 𝓘(Real, Real) ∞ h)
    {p : S2} (hunique : ∀ q, h q = h p →
      mfderiv (𝓡 2) 𝓘(Real, Real) h q = 0 → q = p)
    (e : Qb E2 S2) (he0 : 0 ∈ e.source) (hep : e 0 = p)
    (he : Qj (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : Qj (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (zF : ∀ x ∈ e.source, h (e x) = h p - x 0 ^ 2 + x 1 ^ 2)
    {r : Real} (hr : 0 < r) (hrs : agC r ⊆ e.source) :
    Nat.card (ConnectedComponents
      (connectedComponentIn (h ⁻¹' {h p}) p \ e '' aiU r : Set S2)) = 2 := by
  let K := connectedComponentIn (h ⁻¹' {h p}) p \ e '' aiU r
  obtain ⟨hinj, fq, _, _, _, _⟩ :=
    iIU hh hunique e he0 hep zF hr hrs
  have hmem (i : Fin 2 × Fin 2) : e (contact r i) ∈ K := by
    have hi : e (contact r i) ∈ K ∩ e '' agC r := by
      rw [fq]
      exact mem_range_self i
    exact hi.1
  let b : Fin 2 × Fin 2 → K := fun i => ⟨e (contact r i), hmem i⟩
  apply Poincare.Topology.qvG b
    (by simp [Nat.card_eq_fintype_card])
  intro q
  obtain ⟨γ, a, b, _, hγe, _, hab, _, axW⟩ :=
    qvH hh hunique e he0 hep he hei zF hr hrs
      q q.property
  exact Poincare.Topology.qvI hinj
    (fun heq => hab.ne (hγe.injective heq)) axW
end Poincare.Manifold.kG.ahp
end
end
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle.Nested
theorem zKE :
    ∃ p ∈ fq3, mfderiv (𝓡 2) 𝓘(Real, Real) height p = 0 ∧
      ∀ q ∈ fq3, mfderiv (𝓡 2) 𝓘(Real, Real) height q = 0 ↔ q = p := by
  obtain ⟨p, hpz, hph, hpc, hu⟩ := f2Y
  refine ⟨p, ⟨hph.1.le, by linarith [hph.2]⟩, hpc, ?_⟩
  exact fun q hq => hu q hq
end Poincare.Manifold.kG.Saddle.Nested
end
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
private noncomputable def abwM
    (ε η : ℝ) (hε : ε = 1 ∨ ε = -1) (hη : η = 1 ∨ η = -1) :
    V3 ≃L[ℝ] C3 :=
  ({ toFun := fun z ↦ ((η * z 1, z 2), ε * z 0)
     invFun := fun z ↦ ![ε * z.2, η * z.1.1, z.1.2]
     left_inv := by
       intro z
       rcases hε with rfl | rfl <;> rcases hη with rfl | rfl <;>
         funext i <;> fin_cases i <;> simp
     right_inv := by
       intro z
       rcases hε with rfl | rfl <;> rcases hη with rfl | rfl <;> ext <;> simp
     map_add' := by intro z w; ext <;> simp [mul_add]
     map_smul' := by intro a z; ext <;> simp [mul_left_comm] } :
    V3 ≃ₗ[ℝ] C3).toContinuousLinearEquiv
private theorem reQ
    {X ι : Type*} [Qc X]
    {e : ι → Qb X V3}
    (H : Qb X V3)
    (hH : ∀ i, (e i).symm.trans H ∈ jz V3)
    (a : V3 ≃ᴬ[ℝ] C3) (i : ι) :
    k7 ((e i).symm.trans
      (H.trans a.toHomeomorph.toOpenPartialHomeomorph))
      ((e i).symm.trans (H.trans a.toHomeomorph.toOpenPartialHomeomorph)).source := by
  have ha : k7 a.toHomeomorph.toOpenPartialHomeomorph
      a.toHomeomorph.toOpenPartialHomeomorph.source :=
    adV a.toContinuousAffineMap isOpen_univ
  have hh : k7
      (((e i).symm.trans H).trans a.toHomeomorph.toOpenPartialHomeomorph)
      (((e i).symm.trans H).trans a.toHomeomorph.toOpenPartialHomeomorph).source :=
    ha.comp (hH i).1
  simpa only [OpenPartialHomeomorph.trans_assoc] using hh
theorem j3.abws
    {X ι : Type*} [Qc X]
    {e : ι → Qb X V3} {D W : Set X}
    (hD : j3 e D) (hW : j3 e W)
    (mD : ∀ x ∈ frontier D ∩ frontier W,
      ∃ H : Qb X V3,
        x ∈ H.source ∧ H x = 0 ∧
        (∀ i, (e i).symm.trans H ∈ jz V3) ∧
        (∀ y ∈ H.source, y ∈ frontier D ↔ H y 0 = 0) ∧
        ∀ y ∈ H.source, y ∈ frontier W ↔ H y 1 = 0)
    {x : X} (hx : x ∈ frontier D ∩ W) :
    ∃ B : Qb X C3,
      x ∈ B.source ∧ B x = 0 ∧
      (∀ i, k7 ((e i).symm.trans B)
        ((e i).symm.trans B).source) ∧
      (∀ y ∈ B.source, y ∈ D ↔ 0 ≤ (B y).2) ∧
      (∀ y ∈ B.source, y ∈ frontier D ↔ (B y).2 = 0) ∧
      ((x ∈ interior W ∧ B.source ⊆ interior W) ∨
        (x ∈ frontier W ∧
          (∀ y ∈ B.source, y ∈ W ↔ 0 ≤ (B y).1.1) ∧
          ∀ y ∈ B.source, y ∈ frontier W ↔ (B y).1.1 = 0)) := by
  by_cases hxW : x ∈ frontier W
  · obtain ⟨H, hxH, hHz, hHe, hHD, hHW⟩ := mD x ⟨hx.1, hxW⟩
    obtain ⟨T, hxT, hTz, hcv, hTH, _, _, hval, _⟩ :=
      H.eBu hxH hHz isClosed_empty (notMem_empty x)
    have hTe (i : ι) : (e i).symm.trans T ∈ jz V3 := by
      apply (amL _).mpr
      exact ((hHe i).1.mono ((e i).symm.trans T).open_source
        (fun _ hz ↦ ⟨hz.1, hTH hz.2⟩)).congr (fun z _ ↦ (hval ((e i).symm z)).symm)
    have hTD (y : X) (hy : y ∈ T.source) : y ∈ frontier D ↔ T y 0 = 0 := by
      rw [hval]
      exact hHD y (hTH hy)
    have hTW (y : X) (hy : y ∈ T.source) : y ∈ frontier W ↔ T y 1 = 0 := by
      rw [hval]
      exact hHW y (hTH hy)
    obtain ⟨ε, hε, hDs⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
        ∀ y ∈ T.source, y ∈ D ↔ 0 ≤ ε * T y 0 := by
      rcases dXw hD.closed hD.aJn
        hx.1 T hxT (ContinuousLinearMap.proj 0) hcv hTD with hp | hn
      · exact ⟨1, Or.inl rfl, fun y hy ↦ by simpa using hp y hy⟩
      · exact ⟨-1, Or.inr rfl, fun y hy ↦ by simpa using hn y hy⟩
    obtain ⟨η, hη, hWs⟩ : ∃ η : ℝ, (η = 1 ∨ η = -1) ∧
        ∀ y ∈ T.source, y ∈ W ↔ 0 ≤ η * T y 1 := by
      rcases dXw hW.closed hW.aJn
        hxW T hxT (ContinuousLinearMap.proj 1) hcv hTW with hp | hn
      · exact ⟨1, Or.inl rfl, fun y hy ↦ by simpa using hp y hy⟩
      · exact ⟨-1, Or.inr rfl, fun y hy ↦ by simpa using hn y hy⟩
    let c := abwM ε η hε hη
    let B := T.trans c.toHomeomorph.toOpenPartialHomeomorph
    refine ⟨B, ⟨hxT, mem_univ _⟩, ?_,
      reQ T hTe c.toContinuousAffineEquiv, ?_, ?_, Or.inr ?_⟩
    · change c (T x) = 0
      rw [hTz, map_zero]
    · intro y hy
      exact hDs y hy.1
    · intro y hy
      change y ∈ frontier D ↔ ε * T y 0 = 0
      rw [hTD y hy.1]
      rcases hε with rfl | rfl <;> simp
    · refine ⟨hxW, fun y hy ↦ hWs y hy.1, ?_⟩
      intro y hy
      change y ∈ frontier W ↔ η * T y 1 = 0
      rw [hTW y hy.1]
      rcases hη with rfl | rfl <;> simp
  · have eB9 : x ∈ interior W := (mem_interior_iff_notMem_frontier hx.2).mpr hxW
    obtain ⟨ell, v, H, hv, hxH, hzero, hHe, kF⟩ := hD.halfspace x hx.1
    have hell : ell.toAffineMap.linear ≠ 0 := by
      intro h
      have hval : ell.toAffineMap.linear v = 1 := hv
      rw [h] at hval
      norm_num at hval
    obtain ⟨f, _, hf⟩ := a3B.gWz
      (E := ℝ × ℝ) ell.toAffineMap hell (by simp) 0
    let a := f.symm.trans (ContinuousAffineEquiv.constVAdd ℝ C3 (-(f.symm (H x))))
    let T := H.restrOpen (interior W) isOpen_interior
    let B := T.trans a.toHomeomorph.toOpenPartialHomeomorph
    have ju (y : X) : (B y).2 = ell (H y) := by
      change -(f.symm (H x)).2 + (f.symm (H y)).2 = ell (H y)
      rw [hf, hf]
      change -(ell (H x) - 0) + (ell (H y) - 0) = ell (H y)
      rw [hzero]
      simp
    have hTe (i : ι) : (e i).symm.trans T ∈ jz V3 := by
      apply (amL _).mpr
      exact (hHe i).1.mono ((e i).symm.trans T).open_source
        (fun _ hy ↦ ⟨hy.1, hy.2.1⟩)
    refine ⟨B, ⟨⟨hxH, eB9⟩, mem_univ _⟩, ?_, reQ T hTe a,
      ?_, ?_, Or.inl ⟨eB9, fun _ hy ↦ hy.1.2⟩⟩
    · change -f.symm (H x) + f.symm (H x) = 0
      exact neg_add_cancel _
    · intro y hy
      rw [ju]
      exact kF y hy.1.1
    · intro y hy
      rw [ju]
      exact ((H.aN7 ell hell kF).apply_mem_iff hy.1.1).symm
end PoincareMT.aY
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qe E] [Qi ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
local notation "I" => Icc (-1 : ℝ) 1
open Classical in
theorem azB.gbr
    (T : azB E) :
    (⋃ p : (T.marked 2).vertices, T.aCI {(p : E)}) =
      (T.marked 2).space := by
  classical
  let : Fintype (T.marked 2).faces := (T.aDd 2).fintype
  ext x
  constructor
  · intro hx
    obtain ⟨p, hp⟩ := mem_iUnion.mp hx
    exact hp.2
  · intro hx
    have hxn := (T.marked 2).c4t
      (show T.marked 2 ≤ T.marked 2 from le_rfl) hx
    rw [(T.marked 2).cVy] at hxn
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp hxn
    refine mem_iUnion.mpr ⟨⟨p, hp⟩, ?_⟩
    exact (T.fwQ {p}).symm.subset hxp
open Classical in
theorem iWS.iWT
    {T : azB E} (P : iWS T) :
    ∃ g : E × ℝ → E,
      fF g ((T.marked 2).space ×ˢ I) ∧
      InjOn g ((T.marked 2).space ×ˢ I) ∧
      g '' ((T.marked 2).space ×ˢ I) =
        ⋃ p : (T.marked 2).vertices, T.ad3 {(p : E)} ∧
      (∀ x ∈ (T.marked 2).space, g (x, 0) = x) ∧
      (∀ x ∈ (T.marked 2).space ×ˢ I,
        g x ∈ (T.marked 1).space ↔ x.1 ∈ (T.marked 1).space) ∧
      (∀ (p : (T.marked 2).vertices) x, x ∈ (T.marked 2).space ×ˢ I →
        g x ∈ (T.ambient.jZ p).space → (0 ≤ T.height p (g x) ↔ 0 ≤ x.2)) ∧
      ∀ (p : (T.marked 2).vertices) x, x ∈ (T.marked 2).space ×ˢ I →
        g x ∈ (T.ambient.jZ p).space → (T.height p (g x) ≤ 0 ↔ x.2 ≤ 0) := by
  classical
  let : Finite (T.marked 2).vertices :=
    ((T.marked 2).asy (T.aDd 2)).to_subtype
  let S : (T.marked 2).vertices → Set (E × ℝ) := fun p => T.aCI {(p : E)} ×ˢ I
  have hcover : (⋃ p, S p) = (T.marked 2).space ×ˢ I := by
    ext x
    constructor
    · intro hx
      obtain ⟨p, hp⟩ := mem_iUnion.mp hx
      exact ⟨T.gbr.subset (mem_iUnion.mpr ⟨p, hp.1⟩), hp.2⟩
    · rintro ⟨hx, ht⟩
      obtain ⟨p, hp⟩ := mem_iUnion.mp (T.gbr.symm.subset hx)
      exact mem_iUnion.mpr ⟨p, hp, ht⟩
  let g : E × ℝ → E := fun x => if hx : x ∈ ⋃ p, S p then
    P.map (mem_iUnion.mp hx).choose x else 0
  have hvalue (p : (T.marked 2).vertices) (x : E × ℝ) (hx : x ∈ S p) :
      g x = P.map p x := by
    have hu : x ∈ ⋃ q, S q := mem_iUnion.mpr ⟨p, hx⟩
    dsimp only [g]
    rw [dif_pos hu]
    exact P.agrees _ p x ⟨⟨(mem_iUnion.mp hu).choose_spec.1, hx.1⟩, hx.2⟩
  have hPL : fF g ((T.marked 2).space ×ˢ I) := by
    rw [← hcover]
    exact fF.iUnion fun p =>
      (P.afd p).congr fun x hx => (hvalue p x hx).symm
  have htarget (p : (T.marked 2).vertices) (x : E × ℝ) (hx : x ∈ S p) :
      P.map p x ∈ T.ad3 {(p : E)} :=
    (P.image_eq p).subset ⟨x, hx, rfl⟩
  have hinj : InjOn g ((T.marked 2).space ×ˢ I) := by
    intro x hx y hy hxy
    obtain ⟨p, hxp⟩ := mem_iUnion.mp (hcover.symm.subset hx)
    obtain ⟨q, hyq⟩ := mem_iUnion.mp (hcover.symm.subset hy)
    have hmaps : P.map p x = P.map q y :=
      (hvalue p x hxp).symm.trans (hxy.trans (hvalue q y hyq))
    have hint : P.map p x ∈ T.ad3 {(p : E)} ∩ T.ad3 {(q : E)} :=
      ⟨htarget p x hxp, hmaps.symm ▸ htarget q y hyq⟩
    obtain ⟨z, hz, hzx⟩ := (P.cEu p q).symm.subset hint
    have bcz : z = x := P.injective p ⟨hz.1.1, hz.2⟩ hxp hzx
    subst z
    exact P.injective q ⟨hz.1.2, hz.2⟩ hyq ((P.agrees p q x hz).symm.trans hmaps)
  refine ⟨g, hPL, hinj, ?_, ?_, ?_, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨p, hp⟩ := mem_iUnion.mp (hcover.symm.subset hx)
      rw [hvalue p x hp]
      exact mem_iUnion.mpr ⟨p, htarget p x hp⟩
    · intro hy
      obtain ⟨p, hp⟩ := mem_iUnion.mp hy
      obtain ⟨x, hx, hxy⟩ := (P.image_eq p).symm.subset hp
      exact ⟨x, hcover.subset (mem_iUnion.mpr ⟨p, hx⟩), (hvalue p x hx).trans hxy⟩
  · intro x hx
    obtain ⟨p, hp⟩ := mem_iUnion.mp (T.gbr.symm.subset hx)
    exact (hvalue p (x, 0) ⟨hp, by norm_num⟩).trans (P.central p x hp)
  · intro x hx
    obtain ⟨p, hp⟩ := mem_iUnion.mp (hcover.symm.subset hx)
    rw [hvalue p x hp]
    exact P.proper p x hp
  · intro p x hx hp
    obtain ⟨q, hq⟩ := mem_iUnion.mp (hcover.symm.subset hx)
    have hxq : g x ∈ T.ad3 {(q : E)} := (hvalue q x hq).symm ▸ htarget q x hq
    have dl8 := T.cEk q (Finset.mem_singleton_self _) hxq
    exact (T.iWy p q (g x) hp dl8).trans (by
      rw [hvalue q x hq]
      exact P.positive q x hq)
  · intro p x hx hp
    obtain ⟨q, hq⟩ := mem_iUnion.mp (hcover.symm.subset hx)
    have hxq : g x ∈ T.ad3 {(q : E)} := (hvalue q x hq).symm ▸ htarget q x hq
    have dl8 := T.cEk q (Finset.mem_singleton_self _) hxq
    exact (T.m1f p q hp dl8).trans (by
      rw [hvalue q x hq]
      exact P.negative q x hq)
theorem azB.iWT (T : azB E) :
    ∃ g : E × ℝ → E,
      fF g ((T.marked 2).space ×ˢ I) ∧
      InjOn g ((T.marked 2).space ×ˢ I) ∧
      g '' ((T.marked 2).space ×ˢ I) =
        ⋃ p : (T.marked 2).vertices, T.ad3 {(p : E)} ∧
      (∀ x ∈ (T.marked 2).space, g (x, 0) = x) ∧
      (∀ x ∈ (T.marked 2).space ×ˢ I,
        g x ∈ (T.marked 1).space ↔ x.1 ∈ (T.marked 1).space) ∧
      (∀ (p : (T.marked 2).vertices) x, x ∈ (T.marked 2).space ×ˢ I →
        g x ∈ (T.ambient.jZ p).space → (0 ≤ T.height p (g x) ↔ 0 ≤ x.2)) ∧
      ∀ (p : (T.marked 2).vertices) x, x ∈ (T.marked 2).space ×ˢ I →
        g x ∈ (T.ambient.jZ p).space → (T.height p (g x) ≤ 0 ↔ x.2 ≤ 0) := by
  obtain ⟨P⟩ := T.e3Z
  exact P.iWT
end Geometry.SimplicialComplex
end
section
open Set Geometry PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
open Classical in
theorem abt5
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    (e : ι → OpenPartialHomeomorph X V3) {R A : Set X}
    (hR : j3 e R) (beF : IsConnected R) (hB : IsCompact (frontier R))
    (j6 : bKn R) (hA : IsCompact A) (hAR : A ⊆ R) :
    ∃ C : Set X, IsCompact C ∧ IsConnected C ∧ j3 e C ∧ C ⊆ R ∧
      frontier R ⊆ C ∧
      (Subtype.val : R → X) ⁻¹' (A ∪ frontier R) ⊆
        interior ((Subtype.val : R → X) ⁻¹' C) ∧
      let admissible : ℕ → Prop := fun complexity =>
        ∃ K F : Set X, IsCompact K ∧ IsConnected K ∧ j3 e K ∧
          C ⊆ K ∧ K ⊆ R ∧ F.Nonempty ∧ IsCompact F ∧ F ⊆ interior R ∧
          Disjoint (frontier R) F ∧ frontier K = frontier R ∪ F ∧
          frontier ((Subtype.val : R → X) ⁻¹' K) = (Subtype.val : R → X) ⁻¹' F ∧
          (Subtype.val : R → X) ⁻¹' C ⊆
            interior ((Subtype.val : R → X) ⁻¹' K) ∧
          (∀ (x : R) (p : Path x x),
            (∀ t, p t ∈ (Subtype.val : R → X) ⁻¹' F) →
            ∃ H : p.Homotopy (Path.refl x),
              ∀ z, H z ∉ (Subtype.val : R → X) ⁻¹' C) ∧
          ∃ (Z : Set X) (s : Finset Z) (B : SimplicialComplex ℝ (s → ℝ × V3))
            (g : (s → ℝ × V3) → X) (n : ℕ)
            (pick : Fin n ↪ B.lJ.pZ.ConnectedComponent)
            (S : Fin n → Set X) (aAI : Fin n → ℕ),
            B.faces.Finite ∧ (∀ t ∈ B.faces, t.card ≤ 3) ∧
            e5 e g B.space ∧ InjOn g B.space ∧
            (∀ i, S i = g '' (B.abX (pick i)).space) ∧
            (⋃ i, S i) = F ∧ (Pairwise fun i j => Disjoint (S i) (S j)) ∧
            (∀ i, IsCompact (S i) ∧ IsConnected (S i) ∧ S i ⊆ F ∧
              ∀ x ∈ S i, connectedComponentIn F x = S i) ∧
            (∀ i, Nat.card (B.abX (pick i)).vertices +
              Nat.card (Triangle
                (B.abX (pick i)).lJ.toPreAbstractSimplicialComplex) +
              2 * aAI i = Nat.card (Edge
                (B.abX (pick i)).lJ.toPreAbstractSimplicialComplex) + 2) ∧
            Wall.bwV ((List.finRange n).map aAI) = complexity;
      ∃ complexity, admissible complexity ∧
        ∀ smaller, admissible smaller → ¬smaller < complexity := by
  classical
  obtain ⟨C, hC, bgj, aXy, hCR, eDY, D, _, _, _,
    K, F, hK, a89, hCK, hKR, aRw, hFne, hF, hFi, hBF, cW,
    aHb, _, hrel, _, hloops⟩ :=
    abt6 e hR beF hB j6 hA hAR
  have hBC : frontier R ⊆ C := by
    intro x hx
    have hxR := hR.closed.frontier_subset hx
    have hxC : (⟨x, hxR⟩ : R) ∈ (Subtype.val : R → X) ⁻¹' C :=
      interior_subset (eDY (show (⟨x, hxR⟩ : R) ∈
        (Subtype.val : R → X) ⁻¹' (A ∪ frontier R) from Or.inr hx))
    exact hxC
  obtain ⟨_, hFY, _⟩ := Set.eiM hC.isClosed hBC
    (hFi.trans interior_subset) aHb hrel cW
  obtain ⟨s, phi, m0H, B, g, n, pick, S, aAI,
    _, _, _, _, _, hBK, klX, hg, hgi,
    hpure, _, _, _, hS, hcover, hdisjoint, aqt, hcount, _, _⟩ :=
    aRw.rdP hK a89.nonempty isClosed_frontier
      hF.isClosed hBF cW hFne hFY hloops
  have hBS : B.space ⊆ m0H.space := SimplicialComplex.zV hBK
  have hdim : ∀ t ∈ B.faces, t.card ≤ 3 := by
    intro t ht
    obtain ⟨u, _, htu, hu⟩ := hpure t ht
    exact (Finset.card_le_card htu).trans_eq hu
  refine ⟨C, hC, bgj, aXy, hCR, hBC, eDY, ?_⟩
  dsimp only
  apply Nat.lt_wfRel.wf.has_min
  refine ⟨Wall.bwV ((List.finRange n).map aAI),
    K, F, hK, a89, aRw, hCK, hKR, hFne, hF, hFi, hBF, cW, hrel,
    aHb, hloops, K, s, B, (fun z => (g z : X)), n, pick, S, aAI,
    klX, hdim, hg.restrict_finite B klX hBS, hgi.mono hBS,
    hS, hcover, hdisjoint, ?_, hcount, rfl⟩
  intro i
  exact ⟨(aqt i).1, (aqt i).2.1,
    (aqt i).2.2.1, (aqt i).2.2.2.1⟩
end PoincareMT.aY
end
section
namespace PoincareMT.aY
open Set Geometry Geometry.SimplicialComplex unitInterval
theorem j3.abBV
    {E X ι : Type*} [Qe E] [Qi ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [DecidableEq E]
    [Qc X] [Nonempty X]
    {e : ι → Qb X (Fin 3 → ℝ)} {N Y F : Set X}
    (hN : j3 e N) (hY : IsOpen Y) (j8 : Y ∩ frontier N = F)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hdim : Module.finrank ℝ E = 2)
    (hcv : Convex ℝ K.space) (hne : (interior K.space).Nonempty)
    (f : E → X) (hf : e5 e f K.space) (hfY : MapsTo f K.space Y)
    (fq : ∀ x ∈ frontier K.space, f x ∉ F) :
    ∃ (G : C(I × K.space, X)) (g : E → X) (S : Set (Set E)),
      (∀ z, G z ∈ Y) ∧ (∀ x : K.space, G (0, x) = f x) ∧
      (∀ x : K.space, G (1, x) = g x) ∧
      (∀ (t : I) (x : K.space), (x : E) ∈ frontier K.space → G (t, x) = f x) ∧
      e5 e g K.space ∧ S.Finite ∧
      (∀ s ∈ S, ∃ n : ℕ, ∃ p : Polygon E (n + 3),
        Function.Injective p ∧ p.vH ∧ p.boundary ℝ = s) ∧
      S.PairwiseDisjoint id ∧ K.space ∩ g ⁻¹' F = ⋃ s ∈ S, s ∧
      ∀ s ∈ S, s ⊆ interior K.space := by
  classical
  obtain ⟨R, L, hR, hRK, _, ac6⟩ := hN.abBk hY j8
    K hK hf hfY (fun i : Empty => i.elim) (fun i => i.elim) (fun i => i.elim)
  choose B hBY lV hsource jU ayi using fun v : R.vertices => ac6 v v.property
  have abBW (v : R.vertices) : Disjoint (B v).source F ∨ ∃ ell : (Fin 3 → ℝ) →ᴬ[ℝ] ℝ,
      (∀ y ∈ (B v).source, y ∈ N ↔ 0 ≤ ell (B v y)) ∧
      ∀ y ∈ (B v).source, y ∈ F ↔ ell (B v y) = 0 := by
    rcases ayi v with hd | ⟨ell, _, _, hN, hF⟩
    · exact Or.inl hd
    · exact Or.inr ⟨ell, hN, hF⟩
  obtain ⟨G, g, S, hGY, hG0, hG1, a7m, hg, hS, am5, hdisjoint, hcover, hinterior⟩ :=
    hN.abBH hY j8 R hR hdim
      (hRK.aaN.symm ▸ hcv) (hRK.aaN.symm ▸ hne) f
      (hRK.aaN.symm ▸ hfY) B lV hsource jU abBW
      (hRK.aaN.symm ▸ fq)
  let G' : C(I × K.space, X) := G.comp
    ⟨fun z => (z.1, ⟨z.2, hRK.aaN.symm.subset z.2.property⟩),
      continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)⟩
  refine ⟨G', g, S, fun z => hGY _, fun x => hG0 _, fun x => hG1 _, ?_,
    hRK.aaN ▸ hg, hS, am5, hdisjoint, hRK.aaN ▸ hcover,
    hRK.aaN ▸ hinterior⟩
  intro t x hx
  exact a7m t ⟨x, hRK.aaN.symm.subset x.property⟩ (by simpa only [hRK.aaN] using hx)
end PoincareMT.aY
end
section
open Set Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
open Classical in
theorem j3.abxp
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {L : Set X}
    (he : j3 e L) (hL : IsCompact L)
    {q : ℝ → X} (hq : e5 e q I) (hqi : InjOn q I)
    (hzero : q 0 ∈ frontier L) (hone : q 1 ∈ frontier L)
    (kZ : ∀ t ∈ Ioo (0 : ℝ) 1, q t ∉ L)
    {W : Set X} (hW : IsOpen W) (hqW : MapsTo q I W)
    (U : Fin 2 → Set X) (hU : ∀ i, IsOpen (U i))
    (hU0 : q 0 ∈ U 0) (hU1 : q 1 ∈ U 1)
    (S : Fin 2 → Set X) (aaW : ∀ i, oG e (S i))
    (hSL : ∀ i, S i ⊆ frontier L) :
    ∃ (s : Finset (L ∪ q '' I : Set X)) (F : X → (s → ℝ × V3)) (C : Set X)
      (K : SimplicialComplex ℝ (s → ℝ × V3))
      (A : Fin 5 → SimplicialComplex ℝ (s → ℝ × V3))
      (H : C ≃ₜ K.space) (g : (s → ℝ × V3) → C)
      (N : SimplicialComplex ℝ (s → ℝ × V3))
      (b3G : (C \ interior L : Set X) ≃ₜ N.space)
      (v : (s → ℝ × V3) → (C \ interior L : Set X))
      (n : ℕ) (p : Fin (n + 2) → (s → ℝ × V3))
      (hN : N.faces.Finite) (hD : (A 1).faces.Finite),
      let _ : Fintype N.faces := hN.fintype
      let _ : Fintype (A 1).faces := hD.fintype
      IsCompact C ∧ L ∪ q '' I ⊆ interior C ∧ Continuous F ∧
      (∀ i, k7 (F ∘ (e i).symm) (e i).target) ∧
      K.faces.Finite ∧
      (∀ i, A i ≤ K ∧ (A i).faces.Finite ∧
        ∀ t ∈ K.faces, (∀ z ∈ t, z ∈ (A i).vertices) → t ∈ (A i).faces) ∧
      K.space = F '' C ∧ (A 0).space = F '' L ∧
      (A 1).space = F '' frontier L ∧ (A 2).space = F '' (q '' I) ∧
      (A 3).space = F '' S 0 ∧ (A 4).space = F '' S 1 ∧
      (∀ x : C, (H x : s → ℝ × V3) = F x) ∧
      ContinuousOn g K.space ∧
      (∀ z : K.space, (g z : X) = (H.symm z : X)) ∧
      e5 e (fun z => (g z : X)) K.space ∧
      N ≤ K ∧ N.space = F '' (C \ interior L) ∧
      A 1 ≤ N ∧ A 2 ≤ N ∧ A 3 ≤ N ∧ A 4 ≤ N ∧
      (∀ x : (C \ interior L : Set X), (b3G x : s → ℝ × V3) = F x) ∧
      ContinuousOn v N.space ∧
      (∀ z : N.space, (v z : X) = (b3G.symm z : X)) ∧
      e5 e (fun z => (v z : X)) N.space ∧
      (∀ z ∈ N.space, (v z : X) = (g z : X)) ∧
      (∀ t ∈ (A 2).faces, t.card ≤ 2) ∧
      (∀ z ∈ (A 2).vertices, ∃ G : OpenPartialHomeomorph X V3,
        MapsTo (fun y => (g y : X)) (K.jZ z).space G.source ∧
        (K.jZ z).n9 (fun y => G (g y)) ∧
        (∀ i, (e i).symm.trans G ∈ jz V3) ∧
        G.source ⊆ interior C ∩ W ∧
        (G.source ⊆ Lᶜ ∨ ∃ (i : Fin 2) (ell : V3 →L[ℝ] ℝ) (w : V3),
          G.source ⊆ U i ∧ ell w = 1 ∧
          (∀ y ∈ G.source, y ∈ L ↔ 0 ≤ ell (G y)) ∧
          ∀ y ∈ G.source, y ∈ frontier L ↔ ell (G y) = 0)) ∧
      Function.Injective p ∧ p 0 = F (q 0) ∧
      p (Fin.last (n + 1)) = F (q 1) ∧
      (∀ i : Fin (n + 1), {p i.castSucc, p i.succ} ∈ (A 2).faces) ∧
      (A 2).space = ⋃ i : Fin (n + 1), segment ℝ (p i.castSucc) (p i.succ) ∧
      (A 2).vertices = _root_.Set.range p ∧
      (A 2).space ∩ (A 1).space = {p 0, p (Fin.last (n + 1))} ∧
      (∀ z ∈ (A 2).vertices, z ∈ (A 1).vertices →
        c8 (ℝ × ℝ) ((N.m6 {z}).link z).space
          (((N.m6 {z}).link z).space ∩
            ((A 1).m6 {z}).space) ∧
        c8 (ℝ × ℝ) ((A 1).m6 {z}).space
          (((N.m6 {z}).link z).space ∩
            ((A 1).m6 {z}).space)) ∧
      let T := fun i : Fin (n + 2) =>
        ((N.m6 {p i}).link (p i)).space ∪
          ((A 1).m6 {p i}).space
      let J := fun i : Fin (n + 1) => (N.m6 {p i.castSucc, p i.succ}).space
      let Q := fun i : Fin (n + 1) =>
        ((N.m6 {p i.castSucc, p i.succ}).link
          (({p i.castSucc, p i.succ} : Finset (s → ℝ × V3)).centroid ℝ id)).space
      c8 ((ℝ × ℝ) × ℝ) (N.ai9 (A 2)).space
          ((⋃ i, T i) \ ⋃ i, J i \ Q i) ∧
        ((A 1).m6 {p 0}).space ⊆ ((⋃ i, T i) \ ⋃ i, J i \ Q i) ∧
        ((A 1).m6 {p (Fin.last (n + 1))}).space ⊆
          ((⋃ i, T i) \ ⋃ i, J i \ Q i) ∧
        (N.ai9 (A 2)).space ∩ (A 1).space =
          ((A 1).m6 {p 0}).space ∪
            ((A 1).m6 {p (Fin.last (n + 1))}).space := by
  classical
  obtain ⟨s, F, C, K, A, H, g, b, hC, lP, hFc, akw, hK, hA,
    hKs, hA0, hA1, hA2, hA3, hA4, hHF, hgc, hg, abw, _, hb,
    hdim, r8, ac6⟩ := he.abys hL hq hqi
      hzero hone kZ hW hqW U hU hU0 hU1 S aaW hSL
  let E := s → ℝ × V3
  have hLC : L ⊆ interior C := fun _ hx => lP (Or.inl hx)
  have hqC : MapsTo q I (interior C) := fun _ ht => lP (Or.inr ⟨_, ht, rfl⟩)
  have hFi : InjOn F C := by
    intro x hx y hy hxy
    have heq : H ⟨x, hx⟩ = H ⟨y, hy⟩ := Subtype.ext
      ((hHF ⟨x, hx⟩).trans (hxy.trans (hHF ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (H.injective heq)
  have hgF (x : X) (hx : x ∈ C) : (g (F x) : X) = x := by
    have h := hg (H ⟨x, hx⟩)
    rw [H.symm_apply_apply] at h
    simpa only [hHF] using h
  let B : Fin 2 → SimplicialComplex ℝ E := Fin.cases (A 3) (fun _ => A 4)
  have hBK (i : Fin 2) : B i ≤ K := by
    fin_cases i
    · exact (hA 3).1
    · exact (hA 4).1
  have hB (i : Fin 2) : (B i).space = F '' S i := by
    fin_cases i
    · exact hA3
    · exact hA4
  obtain ⟨N, b3G, v, hNK, hN, hNs, hDN, hAN, hBN,
    hJF, hvc, hv, bY1, hvg⟩ := abyr e hC hL.isClosed
      lP hzero hone kZ S hSL K (A 0) (A 1) (A 2) B hK
      (hA 0).1 (hA 1).1 (hA 2).1 hBK F hFc H g hHF hg hA0 hA1 hA2 hB r8
  let : Fintype N.faces := hN.fintype
  let : Fintype (A 1).faces := (hA 1).2.1.fintype
  have hB0 : A 3 ≤ N := hBN 0
  have hB1 : A 4 ≤ N := hBN 1
  obtain ⟨_, cQX, hq0A, _, hq1A, _⟩ := abyg
    hL.isClosed (fun _ hx => interior_subset (hLC hx)) hzero hone kZ
    (fun _ ht => interior_subset (hqC ht)) hFi K (A 2) (A 0) (A 1)
    (hA 2).1 (hA 1).1 hA2 hA0 hA1
  obtain ⟨n, p, hpi, hp0, hp1, u6, hcover, am4⟩ :=
    (A 2).rbm (hA 2).2.1 b
      (by rw [hb]; exact hq0A) (by rw [hb]; exact hq1A)
  have rhk : p 0 = F (q 0) := hp0.trans (hb _)
  have rhl : p (Fin.last (n + 1)) = F (q 1) := hp1.trans (hb _)
  have kS : (A 2).space ∩ (A 1).space = {p 0, p (Fin.last (n + 1))} := by
    rw [rhk, rhl]
    exact cQX
  have hfinite : ((A 2).space ∩ (A 1).space).Finite := by
    rw [kS]
    exact (finite_singleton _).insert _
  have fw5 : MapsTo (fun z => (v z : X)) (A 2).space (q '' I) := by
    intro z hz
    have hvz := hvg z (zV hAN hz)
    obtain ⟨x, hx, hxz⟩ := hA2.subset hz
    change (v z : X) ∈ q '' I
    rw [hvz, ← hxz, hgF x (interior_subset (lP (Or.inr hx)))]
    exact hx
  have m3d : ∀ z ∈ (A 2).vertices, ∃ G : OpenPartialHomeomorph X V3,
      MapsTo (fun y => (v y : X)) (N.jZ z).space G.source ∧
      (N.jZ z).n9 (fun y => G (v y)) ∧
      G.source ⊆ interior C ∧
      (G.source ⊆ Lᶜ ∨ ∃ (ell : V3 →L[ℝ] ℝ) (w : V3),
        ell w = 1 ∧ ∀ y ∈ G.source, y ∈ L ↔ 0 ≤ ell (G y)) := by
    intro z hz
    obtain ⟨G, hsource, n8, _, lU, wD⟩ := ac6 z hz
    have ab8 : N.jZ z ≤ K.jZ z := fun _ ht => ⟨hNK ht.1, hNK ht.2⟩
    have hsub : (N.jZ z).space ⊆ N.space := zV (fun _ ht => ht.1)
    have aWW : (N.jZ z).n9 (fun y => G (g y)) :=
      fun t ht => n8 t (ab8 ht)
    refine ⟨G, ?_, aWW.congr ?_, fun y hy => (lU hy).1, ?_⟩
    · intro y hy
      change (v y : X) ∈ G.source
      rw [hvg y (hsub hy)]
      exact hsource (zV ab8 hy)
    · intro y hy
      exact congrArg G (hvg y (hsub hy)).symm
    · rcases wD with h | ⟨i, ell, w, _, hw, kF, _⟩
      · exact Or.inl h.1
      · exact Or.inr ⟨ell, w, hw, kF⟩
  obtain ⟨ahJ, a5d⟩ := abyA hL.isClosed hLC
    N (A 2) (A 1) hAN hDN (fun t ht => (hA 1).2.2 t (hNK ht)) hfinite
    F b3G v hJF hv hA1 hzero hone kZ hqC fw5 m3d
  have hchain := N.abDc (A 2) (A 1) hAN hDN
    (fun t ht => (hA 2).2.2 t (hNK ht)) (fun t ht => (hA 1).2.2 t (hNK ht))
    p hpi am4 u6 hcover kS (fun z hz => (ahJ z hz).1)
    (fun t ht hc => (a5d t ht hc).1)
  refine ⟨s, F, C, K, A, H, g, N, b3G, v, n, p, hN, (hA 1).2.1,
    hC, lP, hFc, akw,
    hK, hA, hKs, hA0, hA1, hA2, hA3, hA4, hHF, hgc, hg, abw,
    hNK, hNs, hDN, hAN, hB0, hB1, hJF, hvc, hv, bY1, hvg, hdim,
    ?_, hpi, rhk, rhl, u6, hcover, am4, kS,
    fun z hz => (ahJ z hz).2, hchain⟩
  intro z hz
  obtain ⟨G, hsource, n8, lV, lU, wD⟩ := ac6 z hz
  refine ⟨G, hsource, n8, lV, lU, ?_⟩
  rcases wD with h | ⟨i, ell, w, hU', hw, kF, cW, _⟩
  · exact Or.inl h.1
  · exact Or.inr ⟨i, ell, w, hU', hw, kF, cW⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.dO.Annuli
local notation "V2" => (Fin 2 → ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "Cyl" => Set.prod Q (Icc (-1 : ℝ) 1)
theorem abeI :
    ∃ J : Cyl ≃ₜ Cyl, J.f8 ∧ ∀ x, (J x : V2 × ℝ) = (x.val.1, -x.val.2) := by
  let f : (V2 × ℝ) →ᴬ[ℝ] (V2 × ℝ) :=
    (ContinuousLinearMap.fst ℝ V2 ℝ).toContinuousAffineMap.prod
      (-(ContinuousLinearMap.snd ℝ V2 ℝ).toContinuousAffineMap)
  have hfv (x : V2 × ℝ) : f x = (x.1, -x.2) := rfl
  have aEP : MapsTo f Cyl Cyl := by
    intro x hx
    exact ⟨hx.1, by change -1 ≤ -x.2 ∧ -x.2 ≤ 1; constructor <;> linarith [hx.2.1, hx.2.2]⟩
  have hff (x : V2 × ℝ) : f (f x) = x := by rw [hfv, hfv]; simp
  have hfi : Function.Injective f := fun _ _ h ↦
    (hff _).symm.trans ((congrArg f h).trans (hff _))
  obtain ⟨K, hK, hKs⟩ := a2d (ι := Fin 2)
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨L, hL, hLs, _⟩, _⟩, _⟩ :=
    aa2 (show (-1 : ℝ) < 1 by norm_num)
  have hqid : fF (id : V2 → V2) Q :=
    ⟨K, hK, hKs, K.wY (ContinuousAffineMap.id ℝ V2)⟩
  have hiid : fF (id : ℝ → ℝ) (Icc (-1 : ℝ) 1) :=
    ⟨L, hL, hLs, L.wY (ContinuousAffineMap.id ℝ ℝ)⟩
  have hid : fF (id : V2 × ℝ → V2 × ℝ) Cyl := hqid.prodMap hiid
  have hf : fF f Cyl := hid.postcomp f
  have himage : f '' Cyl = Cyl := by
    apply Subset.antisymm (image_subset_iff.mpr aEP)
    intro x hx
    exact ⟨f x, aEP hx, hff x⟩
  obtain ⟨J, hJ, hJv⟩ := hf.akI hfi.injOn
  exact ⟨J.trans (Homeomorph.setCongr himage), hJ.setCongr rfl himage,
    fun x ↦ (hJv x).trans (hfv x)⟩
end PoincareMT.aY.dO.Annuli
end
section
open Set Metric Geometry
namespace PoincareMT.aY.dO.Annuli
local notation "V2" => (Fin 2 → ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "Cyl" => Set.prod Q I
variable {E : Type*} [Qc E]
theorem mV0 {T B : Set E} (c : Cyl ≃ₜ T) (g : Q ≃ₜ B)
    (v : I) (hvalue : ∀ u : Q, (c ⟨(u, v), u.property, v.property⟩ : E) = g u)
    (x : Cyl) : (c x : E) ∈ B ↔ x.val.2 = v := by
  constructor
  · intro hx
    let u := g.symm ⟨c x, hx⟩
    have heq : c ⟨(u, v), u.property, v.property⟩ = c x :=
      Subtype.ext ((hvalue u).trans (congrArg Subtype.val (g.apply_symm_apply _)))
    exact (congrArg (fun y : Cyl ↦ y.val.2) (c.injective heq)).symm
  · intro hx
    have hxeq : x = ⟨(x.val.1, v), x.property.1, v.property⟩ :=
      Subtype.ext (Prod.ext rfl hx)
    rw [hxeq, hvalue ⟨x.val.1, x.property.1⟩]
    exact (g _).property
end PoincareMT.aY.dO.Annuli
end
section
open Set Metric Geometry
namespace PoincareMT.aY.dO.Annuli
local notation "V2" => (Fin 2 → ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "Cyl" => (Q ×ˢ I : Set (V2 × ℝ))
variable {E : Type*} [Qe E] [Qi ℝ E]
theorem abeL {T : Set E} (c : Cyl ≃ₜ T) (hc : c.f8)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ∃ (S : Set E) (hST : S ⊆ T) (H : Cyl ≃ₜ S), H.f8 ∧
      (∀ x : Cyl, (c.symm ⟨H x, hST (H x).property⟩ : V2 × ℝ) =
        (x.val.1, σ * (x.val.2 + 1) / 2)) ∧
      (∀ x : Cyl, (c x : E) ∈ S ↔ 0 ≤ σ * x.val.2) ∧
      (∀ u : Q, (H ⟨(u, -1), u.property, le_rfl, by norm_num⟩ : E) =
        c ⟨(u, 0), u.property, by norm_num, by norm_num⟩) ∧
      ∀ u : Q, (H ⟨(u, 1), u.property, by norm_num, le_rfl⟩ : E) =
        c ⟨(u, σ), u.property, by rcases hσ with rfl | rfl <;> norm_num⟩ := by
  obtain ⟨F, hF, hFv⟩ := hc
  let a : (V2 × ℝ) →ᴬ[ℝ] (V2 × ℝ) :=
    (ContinuousLinearMap.fst ℝ V2 ℝ).toContinuousAffineMap.prod
      ((σ / 2) • (ContinuousLinearMap.snd ℝ V2 ℝ).toContinuousAffineMap +
        ContinuousAffineMap.const ℝ (V2 × ℝ) (σ / 2))
  have hav (x : V2 × ℝ) : a x = (x.1, σ * (x.2 + 1) / 2) := by
    refine Prod.ext rfl ?_
    change σ / 2 * x.2 + σ / 2 = _
    ring
  have aFg : MapsTo a Cyl Cyl := by
    intro x hx
    rw [hav]
    refine ⟨hx.1, ?_⟩
    rcases hσ with rfl | rfl <;> constructor <;> linarith [hx.2.1, hx.2.2]
  have hai : Function.Injective a := by
    intro x y h
    rw [hav, hav] at h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    refine Prod.ext (show x.1 = y.1 from h1) ?_
    dsimp at h2
    rcases hσ with rfl | rfl <;> linarith
  obtain ⟨K, hK, hKs, hKF⟩ := hF
  have ha : fF a Cyl := ⟨K, hK, hKs, K.wY a⟩
  have hcomp : fF (F ∘ a) Cyl :=
    (show fF F Cyl from ⟨K, hK, hKs, hKF⟩).comp ha aFg
  have h1y (x : Cyl) : F (a x) = (c ⟨a x, aFg x.property⟩ : E) :=
    (hFv ⟨a x, aFg x.property⟩).symm
  have e0V : InjOn (F ∘ a) Cyl := by
    intro x hx y hy h
    apply hai
    have heq : c ⟨a x, aFg hx⟩ = c ⟨a y, aFg hy⟩ :=
      Subtype.ext ((hFv ⟨a x, aFg hx⟩).trans
        (h.trans (hFv ⟨a y, aFg hy⟩).symm))
    exact congrArg (fun z : Cyl ↦ z.val) (c.injective heq)
  obtain ⟨H, hH, hHv⟩ := hcomp.akI e0V
  let S := (F ∘ a) '' Cyl
  have hST : S ⊆ T := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Function.comp_apply, h1y ⟨x, hx⟩]
    exact (c _).property
  have hvalue (x : Cyl) : (H x : E) = c ⟨a x, aFg x.property⟩ :=
    (hHv x).trans (h1y x)
  refine ⟨S, hST, H, hH, ?_, ?_, ?_, ?_⟩
  · intro x
    have heq : (⟨H x, hST (H x).property⟩ : T) = c ⟨a x, aFg x.property⟩ :=
      Subtype.ext (hvalue x)
    rw [heq, c.symm_apply_apply]
    exact hav x
  · intro x
    constructor
    · rintro ⟨y, hy, heq⟩
      have hax : a y = x := congrArg (fun z : Cyl ↦ z.val) (c.injective
        (Subtype.ext ((hFv ⟨a y, aFg hy⟩).trans heq)))
      have hh := congrArg Prod.snd hax
      rw [hav] at hh
      dsimp at hh
      rcases hσ with rfl | rfl <;> nlinarith [hy.2.1]
    · intro hx
      let y : V2 × ℝ := (x.val.1, 2 * σ * x.val.2 - 1)
      have hy : y ∈ Cyl := by
        refine ⟨x.property.1, ?_⟩
        dsimp [y]
        rcases hσ with rfl | rfl <;> constructor <;>
          linarith [x.property.2.1, x.property.2.2]
      have hay : a y = x := by
        rw [hav]
        refine Prod.ext ?_ ?_
        · rfl
        dsimp [y]
        rcases hσ with rfl | rfl <;> ring
      refine ⟨y, hy, ?_⟩
      change F (a y) = (c x : E)
      rw [hay]
      exact (hFv x).symm
  · intro u
    refine (hvalue _).trans (congrArg (fun x : Cyl ↦ (c x : E)) (Subtype.ext ?_))
    change a (u, -1) = ((u : V2), 0)
    rw [hav]
    simp
  · intro u
    refine (hvalue _).trans (congrArg (fun x : Cyl ↦ (c x : E)) (Subtype.ext ?_))
    change a (u, 1) = ((u : V2), σ)
    rw [hav]
    congr 1
    dsimp
    ring
end PoincareMT.aY.dO.Annuli
end
section
open Set Metric Geometry wZ
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "Q" => sphere (0 : Fin 2 → ℝ) 1
local notation "Cyl" => Set.prod Q (Icc (-1 : ℝ) 1)
theorem egG :
    ∃ C : m9 8 1 ≃ₜ Cyl, C.f8 ∧
      ∀ p, (C p : (Fin 2 → ℝ) × ℝ).2 = depth 8 p := by
  obtain ⟨_, H, _, _, hH, _, _⟩ :=
    afx.kiV
  obtain ⟨_, ⟨K, hK, hKs, _⟩, _⟩ := hH
  let scale : P2 →ᴬ[ℝ] P2 := (1 / 8 : ℝ) • ContinuousAffineMap.id ℝ P2
  have kj1 (p : P2) : scale p = (p.1 / 8, p.2 / 8) := by
    change ((1 / 8 : ℝ) * p.1, (1 / 8 : ℝ) * p.2) = _
    congr 1 <;> ring
  have ahb (p : P2) : depth 1 (scale p) = depth 8 p / 8 := by
    rw [kj1]
    unfold depth
    change min (min (p.1 / 8) (p.2 / 8)) (min (1 - p.1 / 8) (1 - p.2 / 8)) = _
    rw [show (1 : ℝ) - p.1 / 8 = (8 - p.1) / 8 by ring,
      show (1 : ℝ) - p.2 / 8 = (8 - p.2) / 8 by ring]
    rw [min_div_div_right (by norm_num : (0 : ℝ) ≤ 8),
      min_div_div_right (by norm_num : (0 : ℝ) ≤ 8),
      min_div_div_right (by norm_num : (0 : ℝ) ≤ 8)]
  have hf : fF scale (m9 8 1) :=
    ⟨K, hK, hKs, K.wY scale⟩
  have hi : InjOn scale (m9 8 1) := by
    intro p _ q _ h
    rw [kj1, kj1] at h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext (by dsimp at h1; linarith) (by dsimp at h2; linarith)
  have himage : scale '' m9 8 1 = m9 1 (1 / 8) := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [arO, ahb]
      have h := arO.mp hq
      constructor <;> linarith [h.1, h.2]
    · intro hp
      let q : P2 := (8 * p.1, 8 * p.2)
      have hq : scale q = p := by rw [kj1]; dsimp [q]; ext <;> dsimp <;> ring
      have hd := ahb q
      rw [hq] at hd
      have h := arO.mp hp
      refine ⟨q, arO.mpr ⟨?_, ?_⟩, hq⟩ <;>
        linarith [h.1, h.2]
  obtain ⟨S, hS, hSv⟩ := hf.akI hi
  let T := S.trans (Homeomorph.setCongr himage)
  obtain ⟨C, hC, hCv⟩ := gU3
  refine ⟨T.trans C, (hS.setCongr rfl himage).trans hC, ?_⟩
  intro p
  change (C (T p) : (Fin 2 → ℝ) × ℝ).2 = _
  rw [hCv]
  have hTv : (T p : P2) = scale p := hSv p
  rw [hTv, ahb]
  ring
end PoincareMT.aY.dO.Annuli
end
section
open Set Metric Geometry
namespace PoincareMT.aY.dO.Annuli
local notation "V2" => (Fin 2 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "J" => Icc (-1 : ℝ) 1
local notation "Cyl" => (Q ×ˢ J : Set E)
local notation "Left" => (Set.prod Q (Icc (-1 : ℝ) 0) : Set E)
local notation "Right" => (Set.prod Q (Icc (0 : ℝ) 1) : Set E)
theorem q5A
    {F X ι : Type*} [Qe F] [Qi ℝ F]
    [FiniteDimensional ℝ F] [Qc X]
    (e : ι → Qb X F)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz F)
    (f₀ f₁ : E → X) (hf₀ : e5 e f₀ Cyl)
    (hf₁ : e5 e f₁ Cyl)
    (q : Q ≃ₜ Q) (hq : q.f8)
    (ajN : ∀ u : Q, f₀ (u, 1) = f₁ (q u, -1)) :
    ∃ (g : E → X) (l : Cyl ≃ₜ Left) (r : Cyl ≃ₜ Right),
      e5 e g Cyl ∧ l.f8 ∧ r.f8 ∧
      (∀ x : Cyl, (l x).val = (x.val.1, (x.val.2 - 1) / 2)) ∧
      (∀ x : Cyl, (r x).val = ((q.symm ⟨x.val.1, x.property.1⟩ : V2),
        (x.val.2 + 1) / 2)) ∧
      (∀ x : Cyl, g (l x) = f₀ x) ∧
      (∀ x : Cyl, g (r x) = f₁ x) ∧
      (∀ u : Q, g (u, -1) = f₀ (u, -1)) ∧
      (∀ u : Q, g (u, 1) = f₁ (q u, 1)) ∧
      g '' Cyl = f₀ '' Cyl ∪ f₁ '' Cyl ∧
      ∀ W : Set X, Cyl ∩ g ⁻¹' W =
        (fun x : Cyl ↦ (l x : E)) '' {x | f₀ x ∈ W} ∪
        (fun x : Cyl ↦ (r x : E)) '' {x | f₁ x ∈ W} := by
  obtain ⟨l, hl, hlv⟩ := kjn (Homeomorph.refl Q)
    q5B (-1) 0 (by norm_num)
  obtain ⟨r, hr, hrv⟩ := kjn q.symm hq.symm 0 1 (by norm_num)
  have bfw (x : Cyl) : (l x).val = (x.val.1, (x.val.2 - 1) / 2) := by
    rw [hlv]
    apply Prod.ext
    · rfl
    · dsimp
      ring
  have aDn (x : Cyl) : (r x).val =
      ((q.symm ⟨x.val.1, x.property.1⟩ : V2), (x.val.2 + 1) / 2) := by
    simpa using hrv x
  obtain ⟨il, hil, mT2⟩ := hl.symm
  obtain ⟨ir, hir, mT4⟩ := hr.symm
  have hilm : MapsTo il Left Cyl := by
    intro x hx
    rw [← mT2 ⟨x, hx⟩]
    exact (l.symm ⟨x, hx⟩).property
  have hirm : MapsTo ir Right Cyl := by
    intro x hx
    rw [← mT4 ⟨x, hx⟩]
    exact (r.symm ⟨x, hx⟩).property
  have abci := hil
  have abcj := hir
  obtain ⟨K, hK, hKs, _⟩ := abci
  obtain ⟨N, hN, hNs, _⟩ := abcj
  have hp₀ : e5 e (f₀ ∘ il) K.space :=
    hf₀.afH K hK (by simpa only [hKs] using hil)
      (fun _ hx ↦ hilm (hKs.subset hx))
  have hp₁ : e5 e (f₁ ∘ ir) N.space :=
    hf₁.afH N hN (by simpa only [hNs] using hir)
      (fun _ hx ↦ hirm (hNs.subset hx))
  have hagree (x : E) (hxl : x ∈ Left) (hxr : x ∈ Right) :
      f₀ (il x) = f₁ (ir x) := by
    have ht : x.2 = 0 := le_antisymm hxl.2.2 hxr.2.1
    have hle : l ⟨(x.1, 1), hxl.1, by norm_num, le_rfl⟩ = ⟨x, hxl⟩ := by
      apply Subtype.ext
      rw [bfw]
      exact Prod.ext rfl (by dsimp; linarith)
    have hre : r ⟨(q ⟨x.1, hxl.1⟩, -1), (q _).property, le_rfl, by norm_num⟩ =
        ⟨x, hxr⟩ := by
      apply Subtype.ext
      rw [aDn]
      apply Prod.ext
      · exact congrArg Subtype.val (q.symm_apply_apply _)
      · dsimp
        linarith
    rw [← mT2 ⟨x, hxl⟩, ← mT4 ⟨x, hxr⟩, ← hle, ← hre,
      l.symm_apply_apply, r.symm_apply_apply]
    exact ajN ⟨x.1, hxl.1⟩
  obtain ⟨g, hg, hgl, hgr⟩ := _root_.dO.bJ8
    lV K N hK hN hp₀ hp₁
      (fun x hx hy ↦ hagree x (hKs.subset hx) (hNs.subset hy))
  have hunion : Left ∪ Right = Cyl := by
    ext x
    constructor
    · rintro (hx | hx) <;>
        exact ⟨hx.1, by linarith [hx.2.1], by linarith [hx.2.2]⟩
    · intro hx
      rcases le_total x.2 0 with ht | ht
      · exact Or.inl ⟨hx.1, hx.2.1, ht⟩
      · exact Or.inr ⟨hx.1, ht, hx.2.2⟩
  have dI5 (x : Cyl) : g (l x) = f₀ x := by
    rw [hgl (hKs.symm.subset (l x).property)]
    change f₀ (il (l x)) = _
    rw [← mT2, l.symm_apply_apply]
  have dI6 (x : Cyl) : g (r x) = f₁ x := by
    rw [hgr (hNs.symm.subset (r x).property)]
    change f₁ (ir (r x)) = _
    rw [← mT4, r.symm_apply_apply]
  refine ⟨g, l, r, ?_, hl, hr, bfw, aDn, dI5, dI6, ?_, ?_, ?_, ?_⟩
  · rw [hKs, hNs] at hg
    exact hunion ▸ hg
  · intro u
    have hv := dI5 ⟨(u, -1), u.property, le_rfl, by norm_num⟩
    rw [bfw] at hv
    norm_num at hv
    exact hv
  · intro u
    have hv := dI6 ⟨(q u, 1), (q u).property, by norm_num, le_rfl⟩
    rw [aDn] at hv
    simpa using hv
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases hunion.symm.subset hx with hx | hx
      · exact Or.inl ⟨l.symm ⟨x, hx⟩, (l.symm ⟨x, hx⟩).property,
          (dI5 _).symm.trans (congrArg (fun z : Left ↦ g z) (l.apply_symm_apply _))⟩
      · exact Or.inr ⟨r.symm ⟨x, hx⟩, (r.symm ⟨x, hx⟩).property,
          (dI6 _).symm.trans (congrArg (fun z : Right ↦ g z) (r.apply_symm_apply _))⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact ⟨l ⟨x, hx⟩, hunion.subset (Or.inl (l ⟨x, hx⟩).property), dI5 _⟩
      · exact ⟨r ⟨x, hx⟩, hunion.subset (Or.inr (r ⟨x, hx⟩).property), dI6 _⟩
  · intro W
    ext x
    constructor
    · rintro ⟨hx, hgx⟩
      rcases hunion.symm.subset hx with hx | hx
      · refine Or.inl ⟨l.symm ⟨x, hx⟩, ?_, congrArg Subtype.val (l.apply_symm_apply _)⟩
        change f₀ (l.symm ⟨x, hx⟩) ∈ W
        rw [← dI5, l.apply_symm_apply]
        exact hgx
      · refine Or.inr ⟨r.symm ⟨x, hx⟩, ?_, congrArg Subtype.val (r.apply_symm_apply _)⟩
        change f₁ (r.symm ⟨x, hx⟩) ∈ W
        rw [← dI6, r.apply_symm_apply]
        exact hgx
    · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
      · refine ⟨hunion.subset (Or.inl (l y).property), ?_⟩
        change g (l y) ∈ W
        rwa [dI5]
      · refine ⟨hunion.subset (Or.inr (r y).property), ?_⟩
        change g (r y) ∈ W
        rwa [dI6]
end PoincareMT.aY.dO.Annuli
end
section
open Set Geometry
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
theorem qNb
    {E : Type*} [Qe E] [Qi ℝ E]
    {n : ℕ} (t : Fin (n + 4) → ℝ) (ht : StrictMono t)
    (B : Fin (n + 3) → Set E) (J : Fin (n + 2) → Set E)
    (G : ∀ e, oN ≃ₜ J e) (hG : ∀ e, (G e).f8)
    (map : ∀ i, ↥(oN ×ˢ Icc (t i.castSucc) (t i.succ)) ≃ₜ B i)
    (hmap : ∀ i, (map i).f8)
    (left right : Fin (n + 2) → Fin 2 → Bool) (first last initial : Fin 2 → Bool)
    (kS : ∀ e : Fin (n + 2), B e.castSucc ∩ B e.succ = J e)
    (j4 : ∀ (e : Fin (n + 2)) (x : oN),
      (map e.castSucc ⟨(x, t e.castSucc.succ), x.property,
        (ht Fin.castSucc_lt_succ).le, le_rfl⟩ : E) =
          G e (azU (left e) x))
    (jG : ∀ (e : Fin (n + 2)) (x : oN),
      (map e.succ ⟨(x, t e.succ.castSucc), x.property,
        le_rfl, (ht Fin.castSucc_lt_succ).le⟩ : E) =
          G e (azU (right e) x))
    (bJ5 : Set E) (cda : oN ≃ₜ bJ5)
    (lZ : B 0 ∩ B (Fin.last (n + 2)) = bJ5)
    (fO : ∀ x : oN,
      (map 0 ⟨(x, t 0), x.property, le_rfl,
        (ht (show (0 : Fin (n + 4)) < (0 : Fin (n + 3)).succ from by change (0 : ℕ) < 1; omega)).le⟩ : E) =
          cda (azU first x))
    (hlast : ∀ x : oN,
      (map (Fin.last (n + 2)) ⟨(x, t (Fin.last (n + 3))), x.property,
        (ht Fin.castSucc_lt_succ).le, le_rfl⟩ : E) =
          cda (azU last x))
    (acH : ∀ i j : Fin (n + 3), i.val + 1 < j.val →
      ¬ (i = 0 ∧ j = Fin.last (n + 2)) → Disjoint (B i) (B j)) :
    ∃ (frame : Fin (n + 3) → Fin 2 → Bool) (closing : Fin 2 → Bool) (τ : P2 × ℝ → E),
      frame 0 = initial ∧
      closing = gVA first last (frame 0) (frame (Fin.last (n + 2))) ∧
      fF τ (oN ×ˢ Icc (t 0) (t (Fin.last (n + 3)))) ∧
      (∀ i (x : ↥(oN ×ˢ Icc (t i.castSucc) (t i.succ))),
        τ x = map i (dJz
          (azU (frame i)) (t i.castSucc) (t i.succ) x)) ∧
      τ '' (oN ×ˢ Icc (t 0) (t (Fin.last (n + 3)))) = ⋃ i, B i ∧
      ∀ x y : ↥(oN ×ˢ Icc (t 0) (t (Fin.last (n + 3)))),
        τ x = τ y ↔ x = y ∨
          ((x : P2 × ℝ).2 = t 0 ∧ (y : P2 × ℝ).2 = t (Fin.last (n + 3)) ∧
            bcX closing (x : P2 × ℝ).1 = (y : P2 × ℝ).1) ∨
          ((y : P2 × ℝ).2 = t 0 ∧ (x : P2 × ℝ).2 = t (Fin.last (n + 3)) ∧
            bcX closing (y : P2 × ℝ).1 = (x : P2 × ℝ).1) := by
  obtain ⟨frame, closing, h0, hframe, bzc, mXQ⟩ :=
    abjb n left right first last initial
  let maps := fun i ↦ (dJz
    (azU (frame i)) (t i.castSucc) (t i.succ)).trans (map i)
  have hmaps (i) : (maps i).f8 :=
    (gUT
      (mX4 (hG 0) (frame i)) (ht Fin.castSucc_lt_succ)).trans
        (hmap i)
  let joint := fun e ↦ ((azU (frame e.castSucc)).trans
    (azU (left e))).trans (G e)
  have hu (e) (x : oN) :
      (maps e.castSucc ⟨(x, t e.castSucc.succ), x.property,
        (ht Fin.castSucc_lt_succ).le, le_rfl⟩ : E) = joint e x :=
    j4 e (azU (frame e.castSucc) x)
  have hl (e) (x : oN) :
      (maps e.succ ⟨(x, t e.succ.castSucc), x.property,
        le_rfl, (ht Fin.castSucc_lt_succ).le⟩ : E) = joint e x := by
    exact (jG e (azU (frame e.succ) x)).trans
      (congrArg Subtype.val (q9O
        (G e) (left e) (right e) (frame e.castSucc) (frame e.succ) (hframe e) x)).symm
  let gar := ((azU (frame (Fin.last (n + 2)))).trans
    (azU last)).trans cda
  have a1l (x : oN) :
      (maps 0 ⟨(x, t 0), x.property, le_rfl,
        (ht (show (0 : Fin (n + 4)) < (0 : Fin (n + 3)).succ from by change (0 : ℕ) < 1; omega)).le⟩ : E) =
          gar (azU closing x) := by
    exact (fO (azU (frame 0) x)).trans
      (congrArg (fun z : oN ↦ (cda z : E)) (mXQ x)).symm
  have hlast' (x : oN) :
      (maps (Fin.last (n + 2)) ⟨(x, t (Fin.last (n + 3))), x.property,
        (ht Fin.castSucc_lt_succ).le, le_rfl⟩ : E) = gar x :=
    hlast (azU (frame (Fin.last (n + 2))) x)
  obtain ⟨τ, hτ, hval, himage, abD⟩ := q9r t ht B J joint maps
    hmaps kS hu hl bJ5 gar (azU closing)
      lZ a1l hlast' acH
  exact ⟨frame, closing, τ, h0, bzc, hτ, hval, himage, abD⟩
end PoincareMT.aY.dO
end
section
open Set Metric Geometry
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (0 : ℝ) 1
theorem aa3s
    {E X ι : Type*} [Qe E] [Qi ℝ E]
    [FiniteDimensional ℝ E] [Qc X] [T2Space X]
    {e : ι → Qb X V3} {N : Set X} {j : V2 → X}
    (lV : ∀ i k, (e i).symm.trans (e k) ∈ jz V3)
    (hj : e5 e j D)
    (bQV : Topology.IsEmbedding (fun x : D => j x))
    (hjB : MapsTo j D (frontier N))
    (L : SimplicialComplex ℝ E) (hL : L.faces.Finite)
    (HB : L.space ≃ₜ frontier N) (c : E × ℝ → X)
    (hc : e5 e c (L.space ×ˢ I))
    (hi : Topology.IsEmbedding (fun z : (L.space ×ˢ I : Set (E × ℝ)) => c z))
    (lU : MapsTo c (L.space ×ˢ I) N)
    (hbase : ∀ x : L.space, c ((x : E), 0) = HB x)
    (kZ : ∀ z : (L.space ×ˢ I : Set (E × ℝ)),
      c z ∈ frontier N ↔ (z : E × ℝ).2 = 0) :
    ∃ k : V2 → X, e5 e k D ∧
      Topology.IsEmbedding (fun x : D => k x) ∧ MapsTo k D N ∧
      EqOn k j Q ∧ ∀ x : D, k x ∈ frontier N ↔ (x : V2) ∈ Q := by
  obtain ⟨q, hq, abR⟩ := aa8U
    lV hj hjB L hL HB c hc hi hbase
  obtain ⟨h, hh, ju⟩ := aa8M
  have aMB : MapsTo q D L.space := by
    intro x hx
    rw [abR ⟨x, hx⟩]
    exact (HB.symm ⟨j x, hjB hx⟩).property
  have aMW (x : D) : c (q x, 0) = j x := by
    rw [abR x, hbase, HB.apply_symm_apply]
  let a : V2 → E × ℝ := fun x => (q x, h x)
  have aFg : MapsTo a D (L.space ×ˢ I) := by
    intro x hx
    exact ⟨aMB hx, (ju x hx).1.1,
      (ju x hx).1.2.trans (by norm_num)⟩
  have a3w : fF a D := hq.prod_mk hh
  let k : V2 → X := c ∘ a
  have bhZ : e5 e k D := by
    obtain ⟨T, hT, hTD, hTa⟩ := a3w
    have haT : fF a T.space := ⟨T, hT, rfl, hTa⟩
    have h := hc.afH T hT haT
      (fun _ hx => aFg (hTD.subset hx))
    exact hTD ▸ h
  have bB0 : InjOn k D := by
    intro x hx y hy hxy
    have hpair : (⟨a x, aFg hx⟩ : (L.space ×ˢ I : Set (E × ℝ))) =
        ⟨a y, aFg hy⟩ := hi.injective hxy
    have hqeq : q x = q y := congrArg
      (fun z : (L.space ×ˢ I : Set (E × ℝ)) => z.val.1) hpair
    have f89 : j x = j y := by
      rw [← aMW ⟨x, hx⟩, ← aMW ⟨y, hy⟩, hqeq]
    have hsub : (⟨x, hx⟩ : D) = ⟨y, hy⟩ := bQV.injective f89
    exact congrArg Subtype.val hsub
  let : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : V2) 1)
  have cLy : Topology.IsEmbedding (fun x : D => k x) :=
    (bhZ.continuousOn.domRestrict.isClosedEmbedding
      (fun x y hxy => Subtype.ext (bB0 x.property y.property hxy))).isEmbedding
  refine ⟨k, bhZ, cLy, fun x hx => lU (aFg hx), ?_, ?_⟩
  · intro x hx
    have hzero := (ju x (sphere_subset_closedBall hx)).2.mpr hx
    change c (q x, h x) = j x
    rw [hzero]
    exact aMW ⟨x, sphere_subset_closedBall hx⟩
  · intro x
    exact (kZ ⟨a x, aFg x.property⟩).trans (ju x x.property).2
end PoincareMT.aY.dO
end
section
open Set Geometry Geometry.SimplicialComplex AbstractSimplicialComplex
namespace PoincareMT.aY.dO
private theorem aa8h {T : Type*}
    (label : Bool → T → ZMod 2) (t u : Bool → Bool → T)
    (ht : ∀ j b, label j (t j b) = if b then 1 else 0)
    (hu : ∀ j b, u j b = t j false ∨ u j b = t j true)
    (hun : ∀ j, u j false ≠ u j true)
    (aeF : ∀ b, label false (u false b) = label true (u true b)) :
    ∃ flip : Bool, ∀ j b, u j (Bool.xor flip b) = t j b := by
  have aa8i : Function.Injective (fun b : Bool => (if b then 1 else 0 : ZMod 2)) := by
    intro b c h
    cases b <;> cases c <;> simp_all
  have hunique (j b c : Bool) (h : label j (t j b) = label j (t j c)) : b = c := by
    apply aa8i
    simpa only [ht] using h
  have abZ (b : Bool) (h : u false false = t false b) : u false true = t false (!b) := by
    rcases hu false true with h0 | h1 <;> cases b
    · exact False.elim (hun false (h.trans h0.symm))
    · exact h0
    · exact h1
    · exact False.elim (hun false (h.trans h1.symm))
  have aRU (i b : Bool) (h : u false i = t false b) : u true i = t true b := by
    have he : label true (u true i) = label true (t true b) := by
      rw [← aeF, h, ht, ht]
    rcases hu true i with h0 | h1
    · rw [h0] at he
      exact (hunique true false b he) ▸ h0
    · rw [h1] at he
      exact (hunique true true b he) ▸ h1
  rcases hu false false with h0 | h1
  · refine ⟨false, ?_⟩
    have h1 := abZ false h0
    intro j b
    cases j <;> cases b
    · exact h0
    · exact h1
    · exact aRU false false h0
    · exact aRU true true h1
  · refine ⟨true, ?_⟩
    have h0 := abZ true h1
    intro j b
    cases j <;> cases b
    · exact h0
    · exact h1
    · exact aRU true false h0
    · exact aRU false true h1
theorem aa8f
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [DecidableEq E] (A L : SimplicialComplex ℝ E) [Fintype A.faces] [Fintype L.faces]
    (hLA : L ≤ A)
    (hpure : ∀ s ∈ A.faces, ∃ t ∈ A.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ s ∈ A.faces, s.card = 2 →
      {t : Finset E | t ∈ A.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (kL : ∀ t ∈ A.faces, (∀ v ∈ t, v ∈ L.vertices) → t ∈ L.faces)
    (aIs : ∀ s ∈ L.faces, s.card ≤ 2)
    (number : E → ℕ) (sign : Finset E → ZMod 2) (aBt : InjOn number A.vertices)
    (hcancel : ∀ t ∈ A.faces, t.card = 3 → ∀ u ∈ A.faces, u.card = 3 → t ≠ u →
      ∀ s : Finset E, s.card = 2 → s ⊆ t → s ⊆ u →
        (sign t + aqM number t s) +
          (sign u + aqM number u s) = 1)
    (v : E) (p : Bool → E) (hvp : ∀ j, v ≠ p j) (hpne : p false ≠ p true)
    (u6 : ∀ j, ({v, p j} : Finset E) ∈ L.faces)
    (ace : IsConnected (A.link v).space)
    (aJ2 : ∀ s ∈ L.faces, v ∈ s → s.card = 2 →
      s = {v, p false} ∨ s = {v, p true})
    (t : Bool → Bool → Finset E)
    (_ht : ∀ j b, t j b ∈ A.faces ∧ (t j b).card = 3 ∧ ({v, p j} : Finset E) ⊆ t j b)
    (eDa : ∀ j u, u ∈ A.faces → u.card = 3 → ({v, p j} : Finset E) ⊆ u →
      u = t j false ∨ u = t j true)
    (gUn : ∀ j b, sign (t j b) + aSr number (t j b)
      (if j then v else p false) (if j then p true else v) = if b then 1 else 0) :
    let V := (A.m6 {v}).space
    let W := (A.aaB.link v).space
    let Z := V ∩ L.space
    let c := fun j => ({v, p j} : Finset E).centroid ℝ id
    c false ≠ c true ∧ c8 ℝ Z {c false, c true} ∧
      ∃ (U F : Bool → Set E),
        (∀ b, c8 ℝ (U b) {c false, c true}) ∧
        (∀ b, c8 (ℝ × ℝ) (F b) (Z ∪ U b)) ∧
        (∀ b, Z ∩ U b = {c false, c true}) ∧
        U false ∪ U true = W ∧ U false ∩ U true = {c false, c true} ∧
        F false ∪ F true = V ∧ F false ∩ F true = Z ∧
        ∀ j b, segment ℝ (c j) ((t j b).centroid ℝ id) ⊆ U b := by
  classical
  let s := fun j => ({v, p j} : Finset E)
  have hv : v ∈ L.vertices := L.ala (u6 false) (Finset.mem_insert_self _ _)
  have hsc (j : Bool) : (s j).card = 2 := Finset.card_pair (hvp j)
  have hvs (j : Bool) : v ∈ s j := Finset.mem_insert_self _ _
  have hsne : s false ≠ s true := by
    intro he
    have hp : p false ∈ s true := he ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rcases Finset.mem_insert.mp hp with h | h
    · exact hvp false h.symm
    · exact hpne (Finset.mem_singleton.mp h)
  obtain ⟨hc, _, hZ, hZW, _, U₀, U₁, F₀, F₁, hU₀, hU₁, hUU, hUI,
    hF₀, hF₁, hFU, hFI, _, _⟩ := q3z
      A L hLA hpure k9 aIs hv ace s u6 hsc hvs hsne aJ2
  let U : Bool → Set E := fun b => if b then U₁ else U₀
  let F : Bool → Set E := fun b => if b then F₁ else F₀
  let Z := (A.m6 {v}).space ∩ L.space
  let c := fun j => (s j).centroid ℝ id
  have hU (b : Bool) : c8 ℝ (U b) {c false, c true} := by
    cases b
    · exact hU₀
    · exact hU₁
  have hF (b : Bool) : c8 (ℝ × ℝ) (F b) (Z ∪ U b) := by
    cases b
    · simpa only [F, U, Bool.false_eq_true, ↓reduceIte, union_comm] using hF₀
    · exact hF₁
  have hZU (b : Bool) : Z ∩ U b = {c false, c true} := by
    have hUW : U b ⊆ (A.aaB.link v).space := by
      rw [← hUU]
      cases b
      · exact subset_union_left
      · exact subset_union_right
    exact Subset.antisymm (fun _ hx => hZW.subset ⟨hx.1, hUW hx.2⟩)
      (fun _ hx => ⟨hZ.1 hx, (hU b).1 hx⟩)
  have hbound (u : Finset E) (hu : u ∈ A.faces) : u.card ≤ 3 := by
    obtain ⟨w, _, hwc, huw⟩ := hpure u hu
    exact (Finset.card_le_card huw).trans_eq hwc
  obtain ⟨u, hu, hun, huex, _, _, huU, _, _⟩ :=
    aa8k A L hLA hbound k9 kL aIs
      s u6 hsc hvs hsne U hU hUU hUI
  have aeF := aa8l A number sign aBt hcancel
    v p hvp hpne (fun j => hLA (u6 j)) U
    (fun b => (hU b).isCompact.isClosed) (fun b => (hU b).isConnected.isPreconnected)
    hUU hUI (fun j b => (hU b).1 (by cases j; exact Or.inl rfl; exact Or.inr rfl))
    u huex (fun j b => huU j b (right_mem_segment ℝ _ _))
  let label : Bool → Finset E → ZMod 2 := fun j r => sign r + aSr number r
    (if j then v else p false) (if j then p true else v)
  obtain ⟨flip, aRQ⟩ := aa8h label t u gUn
    (fun j b => eDa j _ (hu j b).1 (hu j b).2.1 (hu j b).2.2) hun
    (show ∀ b, label false (u false b) = label true (u true b) from aeF)
  refine ⟨hc, hZ, (fun b => U (Bool.xor flip b)), (fun b => F (Bool.xor flip b)),
    (fun b => hU _), (fun b => hF _), (fun b => hZU _), ?_, ?_, ?_, ?_, ?_⟩
  · cases flip
    · exact hUU
    · simpa [U, union_comm] using hUU
  · cases flip
    · exact hUI
    · simpa [U, s, inter_comm] using hUI
  · cases flip
    · exact hFU
    · simpa [F, union_comm] using hFU
  · cases flip
    · exact hFI
    · simpa [F, inter_comm] using hFI
  · intro j b
    rw [← aRQ j b]
    exact huU j _
end PoincareMT.aY.dO
end
section
open Set Metric Geometry
namespace PoincareMT.aY.dO.aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
local notation "D2" => closedBall (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1
structure bnA {X : Type*} (f g : V2 → X)
    (S : Set V2) (j : S → V2) : Prop where
  bur : S ⊆ D2
  injective : Function.Injective j
  continuous : Qm j
  mapsTo : ∀ x, j x ∈ D2
  keep : ∀ x, g (j x) = f x
  boundary : ∀ x, j x ∈ Q2 ↔ (x : V2) ∈ Q2
  fva :
    {v : V2 × V2 | v.1 ∈ D2 ∧ v.2 ∈ D2 ∧ g v.1 = g v.2 ∧ v.1 ≠ v.2} =
      (fun v : S × S ↦ (j v.1, j v.2)) ''
        {v | f v.1 = f v.2 ∧ (v.1 : V2) ≠ v.2}
  fu7 :
    {z : V2 | z ∈ D2 ∧ ∃ w ∈ D2, g z = g w ∧ z ≠ w} =
      j '' {x : S | ∃ y : S, f x = f y ∧ (x : V2) ≠ y}
variable {F X ι : Type*} [Qe F] [Qi ℝ F] [Qc X]
  {e : ι → Qb X F}
  {f : V2 → X} {Z : Set X} {base : Z} {G : Subgroup (FundamentalGroup Z base)}
  {c : Bool → P2 → V2} {τ : C3 → X}
  {D : cEH f Z base G c τ (1 / 4)}
noncomputable def bG8.fu8
    (P : bG8 e D) : (D.A ∪ D.C : Set V2) → V2 :=
  bBt D.dYS P.dg5.jA P.dg5.jC
noncomputable def bG8.fu9
    (P : bG8 e D) : ((D.A ∪ D.M) ∪ D.C : Set V2) → V2 :=
  bBt (disjoint_union_left.mpr ⟨D.dYS, D.e2v⟩)
    (bBt D.e2w P.cjb.jA P.cjb.jM) P.cjb.jC
theorem bG8.f8R
    (P : bG8 e D)
    (hτ : InjOn τ iG)
    (kL : D2 ∩ f ⁻¹' (τ '' iG) = (c false '' source) ∪ (c true '' source))
    (h0 : ∀ p ∈ source, f (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c true p) = τ ((p.2, -p.2), p.1))
    (hfZ : ∀ x ∈ D2, f x ∈ Z ↔ x ∈ Q2) :
    bnA f P.gU (D.A ∪ D.C) P.fu8 ∧
      bnA f P.gV ((D.A ∪ D.M) ∪ D.C) P.fu9 := by
  have hAS : D.A ⊆ D2 := fun x hx ↦ D.cover.subset (Or.inl (Or.inl (Or.inl hx)))
  have hMS : D.M ⊆ D2 := fun x hx ↦ D.cover.subset (Or.inl (Or.inl (Or.inr hx)))
  have hCS : D.C ⊆ D2 := fun x hx ↦ D.cover.subset (Or.inl (Or.inr hx))
  have hUS : D.A ∪ D.C ⊆ D2 := union_subset hAS hCS
  have hVS : (D.A ∪ D.M) ∪ D.C ⊆ D2 := union_subset (union_subset hAS hMS) hCS
  let τ' := τ ∘ aBL D.s0 D.s1
  have hτ' : InjOn τ' iG := by
    intro x hx y hy hxy
    apply iRG D.s0 D.s1
    exact hτ ((brR D.s0 D.s1 x).mpr hx)
      ((brR D.s0 D.s1 y).mpr hy) hxy
  have b4q : D2 ∩ f ⁻¹' (τ' '' iG) = (c false '' source) ∪ (c true '' source) := by
    simpa only [τ', iOR] using kL
  have hrange (i s : Bool) : c i '' arm (adl s) =
      range (fun t : I01 ↦ c i ((t : ℝ), adl s)) := by
    ext y
    constructor
    · rintro ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
      have he : u = adl s := hu
      subst u
      exact ⟨⟨t, ht⟩, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨((t : ℝ), adl s), ⟨t.property, rfl⟩, rfl⟩
  have hA0 : D.A ∩ (c false '' source) =
      range (fun t : I01 ↦ c false ((t : ℝ), adl (!D.s0))) := by
    rw [inter_comm, D.gT4, hrange]
  have hA1 : D.A ∩ (c true '' source) = ∅ := disjoint_iff_inter_eq_empty.mp D.gT5
  have hM0 : D.M ∩ (c false '' source) =
      range (fun t : I01 ↦ c false ((t : ℝ), adl D.s0)) := by
    rw [inter_comm, D.gT6, hrange]
  have hM1 : D.M ∩ (c true '' source) =
      range (fun t : I01 ↦ c true ((t : ℝ), adl D.s1)) := by
    rw [inter_comm, D.gT7, hrange]
  have hC0 : D.C ∩ (c false '' source) = ∅ := disjoint_iff_inter_eq_empty.mp D.gT8
  have hC1 : D.C ∩ (c true '' source) =
      range (fun t : I01 ↦ c true ((t : ℝ), adl (!D.s1))) := by
    rw [inter_comm, D.gT9, hrange]
  have aCa := iRH f (c false) (c true) τ h0 h1 D.s0 D.s1
  obtain ⟨iRI, jZt, q2b, aa40, aa41⟩ :=
    aa3T P.dg5 D.dYS hτ' b4q hAS hCS hA0 hA1 hC0 hC1
      (fun t ↦ (aCa t).1) (fun t ↦ (aCa t).2.2.2)
  obtain ⟨iRJ, aa42, q2c, aa43, aa44⟩ :=
    aa45 P.cjb D.e2w D.dYS D.e2v
      hτ' b4q hAS hMS hCS hA0 hA1 hM0 hM1 hC0 hC1
      (fun t ↦ (aCa t).1) (fun t ↦ (aCa t).2.1)
      (fun t ↦ (aCa t).2.2.1) (fun t ↦ (aCa t).2.2.2)
  have daB (x : (D.A ∪ D.C : Set V2)) : P.fu8 x ∈ D2 := by
    rcases jZt.subset (mem_range_self x) with hxA | hxC
    · exact P.dg5.cover.subset (Or.inl (Or.inl hxA))
    · exact P.dg5.cover.subset (Or.inr hxC)
  have gvV (x : ((D.A ∪ D.M) ∪ D.C : Set V2)) : P.fu9 x ∈ D2 := by
    rcases aa42.subset (mem_range_self x) with (hxA | hxM) | hxC
    · exact P.cjb.cover.subset (Or.inl (Or.inl (Or.inl (Or.inl hxA))))
    · exact P.cjb.cover.subset (Or.inl (Or.inl (Or.inr hxM)))
    · exact P.cjb.cover.subset (Or.inr hxC)
  refine ⟨{
    bur := hUS
    injective := iRI
    continuous := P.dg5.mRq D.ehF D.ehG D.dYS
    mapsTo := daB
    keep := q2b
    boundary := ?_
    fva := aa40
    fu7 := aa41 }, {
    bur := hVS
    injective := iRJ
    continuous := P.cjb.mRq D.ehF D.eC0 D.ehG
      D.e2w D.dYS D.e2v
    mapsTo := gvV
    keep := q2c
    boundary := ?_
    fva := aa43
    fu7 := aa44 }⟩
  · intro x
    have hk : P.gU (P.fu8 x) = f x := q2b x
    exact (P.kh3 _ (daB x)).symm.trans
      ((Iff.of_eq (congrArg (fun y ↦ y ∈ Z) hk)).trans (hfZ x (hUS x.property)))
  · intro x
    have hk : P.gV (P.fu9 x) = f x := q2c x
    exact (P.kh4 _ (gvV x)).symm.trans
      ((Iff.of_eq (congrArg (fun y ↦ y ∈ Z) hk)).trans (hfZ x (hVS x.property)))
end PoincareMT.aY.dO.aef
end
section
open Set Metric Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
open Classical in
theorem abl6
    {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {R C A : Set X}
    (hAC : A ⊆ interior C) (hAR : A ⊆ R) (hAF : (A ∩ frontier R).Finite)
    (S : Fin 2 → Set X) (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (F : X → E) (hF : Continuous F) (H : C ≃ₜ K.space)
    (hH : ∀ x : C, (H x : E) = F x) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (abw : e5 e (fun z => (g z : X)) K.space)
    (M : κ → SimplicialComplex ℝ E) [∀ i, Fintype (M i).faces]
    (hMK : ∀ i, M i ≤ K)
    (kL : ∀ i t, t ∈ K.faces → (∀ v ∈ t, v ∈ (M i).vertices) → t ∈ (M i).faces)
    (reg fr arc : κ) (sheet : Fin 2 → κ)
    (hreg : ∀ z ∈ K.space, z ∈ (M reg).space ↔ (g z : X) ∈ R)
    (hfr : ∀ z ∈ K.space, z ∈ (M fr).space ↔ (g z : X) ∈ frontier R)
    (afn : ∀ z ∈ K.space, z ∈ (M arc).space ↔ (g z : X) ∈ A)
    (aer : ∀ i z, z ∈ K.space →
      (z ∈ (M (sheet i)).space ↔ (g z : X) ∈ S i))
    (B : (M arc).vertices → OpenPartialHomeomorph X V3)
    (hB : ∀ p : (M arc).vertices,
      MapsTo (fun z => (g z : X)) (K.jZ p).space (B p).source ∧
      (K.jZ p).n9 (fun z => B p (g z)) ∧
      (∀ y ∈ (B p).source, y ∈ A ↔ y ∈ R ∧ B p y 0 = 0 ∧ B p y 1 = 0) ∧
      ∀ i y, y ∈ (B p).source →
        (y ∈ S i ↔ y ∈ R ∧ B p y i.castSucc = 0))
    (s : Finset E) (hs : s ∈ (M arc).faces) (hcard : s.card = 2)
    (v : (M arc).vertices) (hvs : (v : E) ∈ s)
    (wD : (B v).source ⊆ interior R ∨
      (∀ y ∈ (B v).source, y ∈ R ↔ 0 ≤ B v y 2) ∧
      ∀ y ∈ (B v).source, y ∈ frontier R ↔ B v y 2 = 0)
    (bc5 : (g v : X) ∈ frontier R)
    (aGs : Icc (0 : ℝ) 1 ≃ₜ (M arc).space) (bNg : aGs.f8) :
    let V := K.m6 {(v : E)}
    let D := (M reg).m6 {(v : E)}
    let J := K.m6 s
    let face := fun (i : Fin 2) (sign : Bool) =>
      {z | z ∈ D.space ∧ z ∈ (M (sheet i)).space ∧
        if sign then 0 ≤ B v (g z) i.rev.castSucc else B v (g z) i.rev.castSucc ≤ 0}
    ∃ (p : (M arc).vertices) (c5H : oN ≃ₜ J.space)
      (eta : Fin 2 → Bool) (bND : oN ≃ₜ ↥(V.space ∩ (M fr).space))
      (α β : Icc (0 : ℝ) 1) (hlt : α < β)
      (hsub : Icc (α : ℝ) (β : ℝ) ⊆ Icc (0 : ℝ) 1) (a06 : Bool),
      let cWo := (azU eta).trans bND
      let index := fun j : Bool => if a06 then !j else j
      let bKm := fun i sign => aCH (eta i.rev) sign
      ∃ (aQT : ∀ i sign,
          ↥(afy i sign ×ˢ Icc (α : ℝ) (β : ℝ)) ≃ₜ face i (bKm i sign))
        (map : ↥(oN ×ˢ Icc (α : ℝ) (β : ℝ)) ≃ₜ D.space),
        c5H.f8 ∧ cWo.f8 ∧ map.f8 ∧
        (∀ i sign, (aQT i sign).f8) ∧
        (∀ i sign (x : ↥(afy i sign ×ˢ Icc (α : ℝ) (β : ℝ))),
          (map ⟨x, axu i sign x.property.1, x.property.2⟩ : E) =
            aQT i sign x) ∧
        (∀ j (x : oN),
          (map ⟨(x, if j then (β : ℝ) else (α : ℝ)), x.property,
            by cases j <;> simp [show (α : ℝ) ≤ β from hlt.le]⟩ : E) =
            if index j then (c5H x : E) else (cWo x : E)) ∧
        (∀ t : Icc (α : ℝ) (β : ℝ),
          (map ⟨((0, 0), t), axu 0 false
            (left_mem_segment ℝ _ _), t.property⟩ : E) = aGs ⟨t, hsub t.property⟩) ∧
        ∀ eps delta (x : ↥(oN ×ˢ Icc (α : ℝ) (β : ℝ))),
          (x : P2 × ℝ).1 ∈ ahI eps delta ↔
            (map x : E) ∈ D.space ∩ {z | ∀ i : Fin 2,
              if aCH (eta i) (![eps, delta] i) then
                0 ≤ B v (g z) i.castSucc else B v (g z) i.castSucc ≤ 0} := by
  classical
  dsimp only
  let V := K.m6 {(v : E)}
  let D := (M reg).m6 {(v : E)}
  let Z := V.space ∩ (M arc).space
  obtain ⟨p, c5H, eta, bND, α, β, hlt, hsub, a06, aQT,
    caP, eiI, dhc, abl7, e23⟩ :=
    abl8 hAC hAR hAF S K F hF H hH g hg abw M hMK
      kL reg fr arc sheet hreg hfr afn aer B hB s hs hcard v hvs wD bc5 aGs bNg
  let coords := fun (i : Fin 2) (z : E) => B v (g z) i.castSucc
  let ab0 := fun eps delta : Bool => D.space ∩ {z | ∀ i : Fin 2,
    if aCH (eta i) (![eps, delta] i) then
      0 ≤ coords i z else coords i z ≤ 0}
  let face := fun (i : Fin 2) (sign : Bool) =>
    {z | z ∈ D.space ∧ z ∈ (M (sheet i)).space ∧
      if aCH (eta i.rev) sign then 0 ≤ coords i.rev z else coords i.rev z ≤ 0}
  obtain ⟨cD6, aIK⟩ := gaF S K (fun z => (g z : X))
    M hMK reg arc sheet hreg afn aer v (B v) (hB v).1 (hB v).2.2.1 (hB v).2.2.2
  have bKj (eps delta : Bool) : ab0 eps delta = a8p D.space coords eta eps delta := by
    ext z
    constructor
    · intro hz
      exact ⟨hz.1, hz.2 0, hz.2 1⟩
    · rintro ⟨hd, h0, h1⟩
      refine ⟨hd, ?_⟩
      intro i
      fin_cases i
      · exact h0
      · exact h1
  have bzd (i : Fin 2) (sign : Bool) : face i sign = cw3 D.space coords eta i sign := by
    ext z
    exact ⟨fun hz => ⟨hz.1, (cD6 i z hz.1).mp hz.2.1, hz.2.2⟩,
      fun hz => ⟨hz.1, (cD6 i z hz.1).mpr hz.2.1, hz.2.2⟩⟩
  have cEP : {z | z ∈ D.space ∧ coords 0 z = 0 ∧ coords 1 z = 0} = Z := aIK
  have aDG (eps delta : Bool) :
      ab0 eps delta ∩ ab0 eps (!delta) = face 1 eps ∧
      ab0 eps delta ∩ ab0 (!eps) delta = face 0 delta ∧
      ab0 eps delta ∩ ab0 (!eps) (!delta) = Z := by
    have h := dJf D.space coords eta eps delta
    rw [bKj, bKj, bKj, bKj, bzd, bzd, ← cEP]
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  have cpv (eps delta : Bool) : face 0 delta ∩ face 1 eps = Z := by
    rw [bzd, bzd, ← cEP]
    exact (dJf D.space coords eta eps delta).2.2.2
  have dqK : (⋃ eps, ⋃ delta, ab0 eps delta) = D.space := by
    simp only [bKj]
    exact kjz D.space coords eta
  choose maps eh1 eh2 f9t eh3 mUS using
    fun eps delta => e23 ![eps, delta]
  have h0 (eps delta : Bool) (x : ↥(afy 0 delta ×ˢ Icc (α : ℝ) (β : ℝ))) :
      (maps eps delta ⟨x, (bgr eps delta).1
        (Or.inr (Or.inl x.property.1)), x.property.2⟩ : E) = aQT 0 delta x :=
    eh2 eps delta 0 x
  have h1 (eps delta : Bool) (x : ↥(afy 1 eps ×ˢ Icc (α : ℝ) (β : ℝ))) :
      (maps eps delta ⟨x, (bgr eps delta).1
        (Or.inr (Or.inr x.property.1)), x.property.2⟩ : E) = aQT 1 eps x :=
    eh2 eps delta 1 x
  obtain ⟨map, hmap, aas, hmem⟩ := kjA α β ab0 face Z D.space
    aQT maps eh1 aDG cpv dqK h0 h1
      (fun t => (aGs ⟨t, hsub t.property⟩ : E)) eh3
  refine ⟨p, c5H, eta, bND, α, β, hlt, hsub, a06,
    aQT, map, caP, eiI, hmap, dhc, ?_, ?_, ?_, hmem⟩
  · intro i sign x
    fin_cases i
    · exact (aas false sign ⟨x, (bgr false sign).1
        (Or.inr (Or.inl x.property.1)), x.property.2⟩).trans (h0 false sign x)
    · exact (aas sign false ⟨x, (bgr sign false).1
        (Or.inr (Or.inr x.property.1)), x.property.2⟩).trans (h1 sign false x)
  · intro j x
    obtain ⟨eps, oQ⟩ := mem_iUnion.mp x.property
    obtain ⟨delta, hx⟩ := mem_iUnion.mp oQ
    exact (aas eps delta ⟨(x, if j then (β : ℝ) else (α : ℝ)), hx,
      by cases j <;> simp [show (α : ℝ) ≤ β from hlt.le]⟩).trans (f9t eps delta j ⟨x, hx⟩)
  · intro t
    exact (aas false false ⟨((0, 0), t), dJa, t.property⟩).trans
      (eh3 false false t)
end PoincareMT.aY.dO
end
section
open Set Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
open Classical in
theorem ablu
    {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {R C A : Set X}
    (hAC : A ⊆ interior C) (hAR : A ⊆ R) (hAF : (A ∩ frontier R).Finite)
    (S : Fin 2 → Set X) (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (F : X → E) (hF : Continuous F) (H : C ≃ₜ K.space)
    (hH : ∀ x : C, (H x : E) = F x) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (abw : e5 e (fun z => (g z : X)) K.space)
    (M : κ → SimplicialComplex ℝ E) [∀ i, Fintype (M i).faces]
    (hMK : ∀ i, M i ≤ K)
    (kL : ∀ i t, t ∈ K.faces → (∀ v ∈ t, v ∈ (M i).vertices) → t ∈ (M i).faces)
    (reg fr arc : κ) (sheet : Fin 2 → κ)
    (hreg : ∀ z ∈ K.space, z ∈ (M reg).space ↔ (g z : X) ∈ R)
    (hfr : ∀ z ∈ K.space, z ∈ (M fr).space ↔ (g z : X) ∈ frontier R)
    (afn : ∀ z ∈ K.space, z ∈ (M arc).space ↔ (g z : X) ∈ A)
    (aer : ∀ i z, z ∈ K.space → (z ∈ (M (sheet i)).space ↔ (g z : X) ∈ S i))
    (B : (M arc).vertices → OpenPartialHomeomorph X V3)
    (hB : ∀ p : (M arc).vertices,
      MapsTo (fun z => (g z : X)) (K.jZ p).space (B p).source ∧
      (K.jZ p).n9 (fun z => B p (g z)) ∧
      (∀ y ∈ (B p).source, y ∈ A ↔ y ∈ R ∧ B p y 0 = 0 ∧ B p y 1 = 0) ∧
      ∀ i y, y ∈ (B p).source → (y ∈ S i ↔ y ∈ R ∧ B p y i.castSucc = 0))
    (v : (M arc).vertices) (bc5 : (g v : X) ∉ frontier R)
    (wD : (B v).source ⊆ interior R ∨
      (∀ y ∈ (B v).source, y ∈ R ↔ 0 ≤ B v y 2) ∧
      ∀ y ∈ (B v).source, y ∈ frontier R ↔ B v y 2 = 0)
    (s : Bool → Finset E) (hs : ∀ j, s j ∈ (M arc).faces)
    (hcard : ∀ j, (s j).card = 2) (hvs : ∀ j, (v : E) ∈ s j)
    (hdisj : Disjoint (K.m6 (s false)).space
      (K.m6 (s true)).space) (signs : Fin 2 → Bool) :
    let V := K.m6 {(v : E)}
    let D := (M reg).m6 {(v : E)}
    let cuts := {z | ∀ i : Fin 2,
      if signs i then 0 ≤ B v (g z) i.castSucc else B v (g z) i.castSucc ≤ 0}
    let faces := fun i : Fin 2 => {z | z ∈ D.space ∧ z ∈ (M (sheet i)).space ∧
      if signs i.rev then 0 ≤ B v (g z) i.rev.castSucc else B v (g z) i.rev.castSucc ≤ 0}
    let Q := fun j => (K.m6 (s j)).space ∩ cuts
    let prescribed := (faces 0 ∪ faces 1) ∪ (Q false ∪ Q true)
    let boundary := {z | z ∈ D.space ∧ z ∈ cuts ∧
      (z ∈ (V.link v).space ∨ z ∈ (M fr).space ∨ ∃ i, z ∈ (M (sheet i)).space)}
    ∃ rim, c8 P2 prescribed rim ∧ prescribed ⊆ boundary ∧
      (boundary \ prescribed).Nonempty ∧ c8 V3 (D.space ∩ cuts) boundary ∧
      c8 P2 (boundary \ (prescribed \ rim)) rim ∧
      faces 0 ∩ faces 1 = V.space ∩ (M arc).space ∧
      (∀ j i, Q j ∩ faces i = Q j ∩ (M (sheet i)).space) ∧ Disjoint (Q false) (Q true) := by
  classical
  dsimp only
  let V := K.m6 {(v : E)}
  let D := (M reg).m6 {(v : E)}
  let Lp := (V.link v).space
  let Z := V.space ∩ (M arc).space
  let bZ := {z | z ∈ Z ∧ (z ∈ Lp ∨ z ∈ (M fr).space)}
  let cuts := {z | ∀ i : Fin 2,
    if signs i then 0 ≤ B v (g z) i.castSucc else B v (g z) i.castSucc ≤ 0}
  let faces := fun i : Fin 2 => {z | z ∈ D.space ∧ z ∈ (M (sheet i)).space ∧
    if signs i.rev then 0 ≤ B v (g z) i.rev.castSucc else B v (g z) i.rev.castSucc ≤ 0}
  let outer := fun i => {z | z ∈ faces i ∧ (z ∈ Lp ∨ z ∈ (M fr).space)}
  let Q := fun j => (K.m6 (s j)).space ∩ cuts
  let U := fun j => (Q j ∩ (M (sheet 0)).space) ∪ (Q j ∩ (M (sheet 1)).space)
  let O := fun j => Q j ∩ ((K.m6 (s j)).link ((s j).centroid ℝ id)).space
  let prescribed := (faces 0 ∪ faces 1) ∪ (Q false ∪ Q true)
  let boundary := {z | z ∈ D.space ∧ z ∈ cuts ∧
    (z ∈ Lp ∨ z ∈ (M fr).space ∨ ∃ i, z ∈ (M (sheet i)).space)}
  obtain ⟨C0, L, theta, hC, hcv, hzero, hL, hrep, lX, eiH,
    ace, hmarks, hZ, q7, bnG⟩ := kk1
      hAC hAR S K H g hg abw M hMK reg fr arc sheet hreg hfr afn aer v (B v)
      (hB v).1 (hB v).2.1 (hB v).2.2.1 (hB v).2.2.2 wD
  have apj (j : Bool) := abmO
    hAC hAR hAF S K F hF H hH g hg abw M hMK kL reg fr arc sheet
      hreg hfr afn aer B hB (s j) (hs j) (hcard j) v (hvs j) signs
  choose a b hab bt4 bCl hQD cw4 using apj
  obtain ⟨hD, aso, lU⟩ := kkV hAC hAR K H g hg abw
    M hMK reg fr arc hreg hfr afn v (B v) (hB v).1 (hB v).2.1 bc5
  have hvK : (v : E) ∈ K.vertices := hMK arc v.property
  have hVK : V.space ⊆ K.space :=
    (zV (K.bbp {(v : E)})).trans
      K.azA.aaN.subset
  have hVB : MapsTo (fun z => (g z : X)) V.space (B v).source := by
    intro z hz
    obtain ⟨t, ht, hzt⟩ := mem_space_iff.mp hz
    obtain ⟨u, hu, htu⟩ := K.bHa hvK ht
    exact (hB v).1 ((K.jZ v).convexHull_subset_space hu (htu hzt))
  have jU (z : E) (hz : z ∈ D.space) (i : Fin 2) :
      z ∈ (M (sheet i)).space ↔ B v (g z) i.castSucc = 0 := by
    rw [aer i z (hVK (hD.subset hz)), (hB v).2.2.2 i (g z) (hVB (hD.subset hz))]
    exact and_iff_right (interior_subset (lU z (hD.subset hz)))
  have hZF (i : Fin 2) : Z ⊆ faces i :=
    fun z hz => (q7 i (signs i.rev)).1.1 (Or.inl hz)
  have hOZ (i : Fin 2) : outer i ∩ Z = bZ := by
    ext z
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hZF i h.1, h.2⟩, h.1⟩⟩
  have hFF : faces 0 ∩ faces 1 = Z := by
    ext z
    constructor
    · rintro ⟨h₀, h₁⟩
      refine ⟨hD.subset h₀.1, (afn z (hVK (hD.subset h₀.1))).mpr ?_⟩
      exact ((hB v).2.2.1 (g z) (hVB (hD.subset h₀.1))).mpr
        ⟨interior_subset (lU z (hD.subset h₀.1)),
          (jU z h₀.1 0).mp h₀.2.1, (jU z h₁.1 1).mp h₁.2.1⟩
    · exact fun hz => ⟨hZF 0 hz, hZF 1 hz⟩
  have f9s : c8 P2 (faces 0 ∪ faces 1) (outer 0 ∪ outer 1) := by
    apply c8.iRt (d := Z) (q := bZ)
    · simpa [faces, outer, Z, V, D, Lp, Fin.rev, Fin.last, union_comm] using (q7 0 (signs 1)).1
    · simpa [faces, outer, Z, V, D, Lp, Fin.rev, Fin.last, union_comm] using (q7 1 (signs 0)).1
    · exact (q7 0 (signs 1)).2
    · exact (q7 1 (signs 0)).2
    · exact hZ
    · exact hOZ 0
    · exact hOZ 1
    · exact hFF
  have kS (j : Bool) (i : Fin 2) : Q j ∩ faces i = Q j ∩ (M (sheet i)).space := by
    ext z
    exact ⟨fun hz => ⟨hz.1, hz.2.2.1⟩,
      fun hz => ⟨hz.1, hQD j hz.1, hz.2, hz.1.2 i.rev⟩⟩
  have nZ (j : Bool) : (faces 0 ∪ faces 1) ∩ Q j = U j := by
    rw [inter_comm, inter_union_distrib_left, kS j 0, kS j 1]
  have dX6 (j : Bool) : U j ⊆ outer 0 ∪ outer 1 := by
    rintro z (hz | hz)
    · exact Or.inl ⟨((kS j 0).superset hz).2, Or.inl (cw4 j hz.1)⟩
    · exact Or.inr ⟨((kS j 1).superset hz).2, Or.inl (cw4 j hz.1)⟩
  have fvH : Disjoint (Q false) (Q true) :=
    hdisj.mono inter_subset_left inter_subset_left
  have c21 := mUQ Q O U a b f9s
    bt4 bCl hab dX6 nZ fvH
  obtain ⟨rim, aj9⟩ : ∃ rim, c8 P2 prescribed rim :=
    ⟨_, by simpa only [prescribed, union_assoc] using c21⟩
  have fvI (i : Fin 2) {z : E} (hz : z ∈ faces i) : z ∈ cuts := by
    intro j
    have hzero := (jU z hz.1 i).mp hz.2.1
    fin_cases i <;> fin_cases j
    · change if signs 0 then 0 ≤ B v (g z) 0 else B v (g z) 0 ≤ 0
      change B v (g z) 0 = 0 at hzero
      rw [hzero]
      cases signs 0 <;> exact le_rfl
    · exact hz.2.2
    · exact hz.2.2
    · change if signs 1 then 0 ≤ B v (g z) 1 else B v (g z) 1 ≤ 0
      change B v (g z) 1 = 0 at hzero
      rw [hzero]
      cases signs 1 <;> exact le_rfl
  have hsub : prescribed ⊆ boundary := by
    rintro z ((hz | hz) | hz | hz)
    · exact ⟨hz.1, fvI 0 hz, Or.inr (Or.inr ⟨0, hz.2.1⟩)⟩
    · exact ⟨hz.1, fvI 1 hz, Or.inr (Or.inr ⟨1, hz.2.1⟩)⟩
    · exact ⟨hQD false hz, hz.2, Or.inl (cw4 false hz)⟩
    · exact ⟨hQD true hz, hz.2, Or.inl (cw4 true hz)⟩
  have c5v : (v : E) ∈ (K.jZ v).space := by
    apply (K.jZ v).vertices_subset_space
    change {(v : E)} ∈ K.faces ∧ insert (v : E) {(v : E)} ∈ K.faces
    simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self (v : E)), and_self]
      using (show {(v : E)} ∈ K.faces from hvK)
  have hvA : (g v : X) ∈ A := (afn v (K.vertices_subset_space hvK)).mp
    ((M arc).vertices_subset_space v.property)
  have aom (i : Fin 2) : B v (g v) i.castSucc = 0 := by
    have hz := (((hB v).2.2.1 (g v) ((hB v).1 c5v)).mp hvA).2
    fin_cases i
    · exact hz.1
    · exact hz.2
  have cEO (i : Fin 2) (z : V.space) :
      ((theta z : V3) i.castSucc = 0 ↔ B v (g z) i.castSucc = 0) ∧
      (0 ≤ (theta z : V3) i.castSucc ↔ 0 ≤ B v (g z) i.castSucc) := by
    simpa only [Pi.sub_apply, aom i, sub_zero] using hmarks i.castSucc z
  have hout : (boundary \ prescribed).Nonempty := by
    obtain ⟨z, hzD, bps, hzJ, f5S, eBR, cV9⟩ :=
      abmP hAC hAR hAF S K F hF H hH g hg abw
        M hMK kL reg fr arc sheet hreg hfr afn aer B hB v bc5 s hs hcard hvs
        hdisj C0 theta hC hcv hzero ace cEO signs
    have aaj (i : Fin 2) :
        if signs i then 0 ≤ B v (g z) i.castSucc else B v (g z) i.castSucc ≤ 0 := by
      have hi := cV9 i
      cases gaN : signs i <;> simp only [gaN, Bool.false_eq_true, ↓reduceIte] at hi ⊢ <;>
        exact hi.le
    refine ⟨z, ⟨hzD, aaj, Or.inl bps⟩, ?_⟩
    rintro ((hz | hz) | hz | hz)
    · exact eBR 0 hz.2.1
    · exact eBR 1 hz.2.1
    · exact hzJ false hz.1
    · exact hzJ true hz.1
  have hball := ablq hAC hAR S K H g hg abw M hMK
    reg fr arc sheet hreg hfr afn aer v (B v) (hB v).1 (hB v).2.1
    (hB v).2.2.1 (hB v).2.2.2 bc5 signs
  exact ⟨rim, aj9, hsub, hout, hball,
    hball.cc1 (by simp) aj9 hsub hout, hFF, kS, fvH⟩
end PoincareMT.aY.dO
end
section
open Set unitInterval
namespace Geometry.aCl
theorem iTO {E X ι : Type*}
    [Qe E] [Qi ℝ E] [FiniteDimensional ℝ E]
    [Qc X] [T2Space X]
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite)
    {P : Set E} {ε : ℝ} (H : aCl J.space P ε)
    (Q : Qb E X) (hJQ : J.space ⊆ Q.source)
    (hPQ : P ⊆ Q.source) (e : ι → Qb X E)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz E)
    (hQ : ∀ i, (e i).symm.trans Q.symm ∈ jz E)
    {R F : Set X} (hF : F ⊆ frontier R)
    (oq : Q.target ⊆ interior R ∨
      ∃ ell : E →ᴬ[ℝ] ℝ, ell.toAffineMap.linear ≠ 0 ∧
        J.space ⊆ {x | 0 ≤ ell x} ∧
        ∀ z ∈ Q.source, Q z ∈ R ↔ 0 ≤ ell z) :
    ∃ G : I → X ≃ₜ X,
      Qm (fun p : I × X => G p.1 p.2) ∧
      Qm (fun p : I × X => (G p.1).symm p.2) ∧
      (∀ y, G 0 y = y) ∧
      (∀ t, EqOn (G t)
        (Q.symm.trans ((H.map t).toOpenPartialHomeomorph.trans Q)) Q.target) ∧
      (∀ t, EqOn (G t) id (Q '' J.space)ᶜ) ∧
      (∀ t, EqOn (G t) id (Q '' P)) ∧
      (∀ t, EqOn (G t).symm
        (Q.symm.trans ((H.map t).symm.toOpenPartialHomeomorph.trans Q)) Q.target) ∧
      (∀ t, EqOn (G t).symm id (Q '' J.space)ᶜ) ∧
      (∀ t, EqOn (G t) id (frontier R)) ∧
      (∀ t, (G t) ⁻¹' R = R ∧ (G t) ⁻¹' F = F) ∧
      (∀ t i j, (e i).symm.trans ((G t).toOpenPartialHomeomorph.trans (e j)) ∈
        jz E) ∧
      (∀ t i j, (e i).symm.trans ((G t).symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz E) := by
  obtain ⟨G, hG, apS, hzero, hGQ, anQ, auI, iUz, iUA⟩ :=
    mHj J hJ H Q hJQ hPQ
  have hfix (t : I) : EqOn (H.map t) id J.spaceᶜ := by
    intro x hx
    exact H.outside t x (fun hi => hx (interior_subset hi))
  have wD : ∀ t, (G t) ⁻¹' R = R := by
    intro t
    rcases oq with lU | ⟨ell, hell, kF, hQR⟩
    · apply Q.iUD (H.map t) (G t) hJQ (hfix t)
        (hGQ t) (anQ t) (B := univ)
      · intro z hz
        exact iff_of_true (interior_subset (lU (Q.map_source hz))) (mem_univ z)
      · exact fun _ => iff_of_true (mem_univ _) (mem_univ _)
    · have abho := (H.q8D ell hell kF).1 t
      exact Q.iUD (H.map t) (G t) hJQ (hfix t)
        (hGQ t) (anQ t) hQR (fun z => Set.ext_iff.mp abho z)
  have cW : ∀ t, EqOn (G t) id (frontier R) := by
    intro t y hy
    by_cases hyQ : y ∈ Q.target
    · rcases oq with lU | ⟨ell, hell, kF, hQR⟩
      · exact False.elim (hy.2 (lU hyQ))
      · have yI : ∀ x ∈ Q.target, x ∈ R ↔ 0 ≤ ell (Q.symm x) := by
          intro x hx
          simpa only [Q.right_inv hx] using hQR (Q.symm x) (Q.map_target hx)
        have fq := Q.symm.aN7 ell hell yI
        have mNt : ell (Q.symm y) = 0 := (fq.apply_mem_iff hyQ).mpr hy
        have nT : H.map t (Q.symm y) = Q.symm y :=
          (H.q8D ell hell kF).2 t mNt
        rw [hGQ t hyQ]
        change Q (H.map t (Q.symm y)) = y
        rw [nT, Q.right_inv hyQ]
    · apply anQ t
      rintro ⟨z, hz, rfl⟩
      exact hyQ (Q.map_source (hJQ hz))
  have hmark (t : I) : (G t) ⁻¹' F = F := by
    have nT : EqOn (G t) id F := fun _ hx => cW t (hF hx)
    ext y
    constructor
    · intro hy
      change G t y ∈ F at hy
      have iNd : G t y = y := (G t).injective (nT hy)
      exact iNd ▸ hy
    · intro hy
      change G t y ∈ F
      have iNd : G t y = y := nT hy
      rw [iNd]
      exact hy
  have adx (t : I) := mHk J hJ H Q hJQ e he hQ t (G t)
    (hGQ t) (anQ t)
  exact ⟨G, hG, apS, hzero, hGQ, anQ, auI, iUz, iUA,
    cW, fun t => ⟨wD t, hmark t⟩, fun t => (adx t).1, fun t => (adx t).2⟩
end Geometry.aCl
end
section
open Set unitInterval
namespace Geometry.aCl
theorem mXm {E X ι : Type*}
    [Qe E] [Qi ℝ E] [FiniteDimensional ℝ E]
    [Qc X] [T2Space X]
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite)
    {P : Set E} {ε : ℝ} (H : aCl J.space P ε)
    (Q : Qb E X) (hJQ : J.space ⊆ Q.source)
    (hPQ : P ⊆ Q.source) (e : ι → Qb X E)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz E)
    (hQ : ∀ i, (e i).symm.trans Q.symm ∈ jz E)
    {B : Set E} {R F W : Set X}
    (oq : ∀ z ∈ Q.source, Q z ∈ R ↔ z ∈ B)
    (hB : ∀ t z, H.map t z ∈ B ↔ z ∈ B)
    (hF : F = frontier R ∩ W) (hsupport : Q '' J.space ⊆ W) :
    ∃ G : I → X ≃ₜ X,
      Qm (fun p : I × X => G p.1 p.2) ∧
      Qm (fun p : I × X => (G p.1).symm p.2) ∧
      (∀ y, G 0 y = y) ∧
      (∀ t, EqOn (G t)
        (Q.symm.trans ((H.map t).toOpenPartialHomeomorph.trans Q)) Q.target) ∧
      (∀ t, EqOn (G t) id (Q '' J.space)ᶜ) ∧
      (∀ t, EqOn (G t) id (Q '' P)) ∧
      (∀ t, EqOn (G t).symm
        (Q.symm.trans ((H.map t).symm.toOpenPartialHomeomorph.trans Q)) Q.target) ∧
      (∀ t, EqOn (G t).symm id (Q '' J.space)ᶜ) ∧
      (∀ t, (G t) ⁻¹' R = R ∧ (G t) ⁻¹' frontier R = frontier R ∧
        (G t) ⁻¹' F = F) ∧
      (∀ t i j, (e i).symm.trans ((G t).toOpenPartialHomeomorph.trans (e j)) ∈
        jz E) ∧
      (∀ t i j, (e i).symm.trans ((G t).symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz E) := by
  obtain ⟨G, hG, apS, hzero, hGQ, anQ, auI, iUz, iUA⟩ :=
    mHj J hJ H Q hJQ hPQ
  have hfix (t : I) : EqOn (H.map t) id J.spaceᶜ := by
    intro x hx
    exact H.outside t x (fun hi => hx (interior_subset hi))
  have wD (t : I) : (G t) ⁻¹' R = R :=
    Q.iUD (H.map t) (G t) hJQ (hfix t)
      (hGQ t) (anQ t) oq (hB t)
  have hmark (t : I) :=
    (G t).abhp (wD t) (anQ t) hsupport
  have adx (t : I) := mHk J hJ H Q hJQ e he hQ t (G t)
    (hGQ t) (anQ t)
  refine ⟨G, hG, apS, hzero, hGQ, anQ, auI, iUz, iUA,
    ?_, fun t => (adx t).1, fun t => (adx t).2⟩
  intro t
  refine ⟨wD t, (hmark t).1, ?_⟩
  rw [hF]
  exact (hmark t).2
end Geometry.aCl
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem oG.q0l
    {X α : Type*} [Qc X]
    {e : α → Qb X V3} {S : Set X}
    (s : oG e S)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (i : α) (hsource : S ⊆ (e i).source) :
    ∃ b : sphere (0 : V3) 1 ≃ₜ (e i) '' S,
      b.f8 ∧ ∀ x, (b x : V3) = e i (s.parametrization x) := by
  obtain ⟨K, hK, hKs⟩ := a2d (ι := Fin 3)
  have hPL : fF ((e i) ∘ s.map) (sphere (0 : V3) 1) := by
    rw [← hKs]
    have hmap : e5 e s.map K.space := hKs.symm ▸ s.afd
    apply hmap.dIF lV K hK i
    intro x hx
    rw [s.map_eq ⟨x, hKs ▸ hx⟩]
    exact hsource (s.parametrization ⟨x, hKs ▸ hx⟩).property
  let b := s.parametrization.trans ((e i).homeomorphOfImageSubsetSource hsource rfl)
  exact ⟨b, ⟨(e i) ∘ s.map, hPL, fun x => congrArg (e i) (s.map_eq x).symm⟩,
    fun _ => rfl⟩
end PoincareMT.aY
end
section
open Set unitInterval
namespace Polygon
theorem abvp {X : Type*} [Qc X]
    {n : ℕ} (P : Polygon (ℝ × ℝ) (n + 3)) (hP : P.vH)
    (hinj : Function.Injective P) (e : X ≃ₜ (ℝ × ℝ)) {s B W : Set X}
    (hs : P.boundary ℝ = e '' s) (hB : B = e.symm '' closure P.inside)
    (hW : IsOpen W) (hsW : s ⊆ W) :
    ∃ c : C(s × I, X), Topology.IsEmbedding c ∧
      (∀ z : s, c (z, 0) = z) ∧ (∀ z, c z ∈ W) ∧
      (∀ (z : s) (t : I), 0 < (t : ℝ) → c (z, t) ∉ B) ∧
      Qh (B ∪ range c) ∧ B ⊆ interior (B ∪ range c) ∧
      frontier (B ∪ range c) ⊆ range (fun z : s => c (z, 1)) := by
  let b : s ≃ₜ P.boundary ℝ := (e.image s).trans (Homeomorph.setCongr hs.symm)
  have hb (z : s) : (b z : ℝ × ℝ) = e z := rfl
  obtain ⟨p, hpi, hp0, hpW, c5S, _, acTo, _, aMk, ah0⟩ :=
    P.acTp hP hinj
      (e.isOpenMap _ hW) (hs ▸ image_mono hsW)
  let c : C(s × I, X) := ⟨fun z => e.symm (p (b z.1, z.2)),
    e.symm.continuous.comp (p.continuous.comp
      ((b.continuous.comp continuous_fst).prodMk continuous_snd))⟩
  have hci : Topology.IsEmbedding c := e.symm.isEmbedding.comp
    (hpi.comp (b.prodCongr (Homeomorph.refl I)).isEmbedding)
  have hrange : range c = e.symm '' range p := by
    ext x
    constructor
    · rintro ⟨⟨z, t⟩, rfl⟩
      exact ⟨p (b z, t), mem_range_self _, rfl⟩
    · rintro ⟨y, ⟨⟨z, t⟩, rfl⟩, rfl⟩
      exact ⟨(b.symm z, t), by simp [c]⟩
  have hE : B ∪ range c = e.symm '' (closure P.inside ∪ range p) := by
    rw [hB, hrange, image_union]
  refine ⟨c, hci, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    change e.symm (p (b z, 0)) = z
    rw [hp0, hb, e.symm_apply_apply]
  · intro z
    obtain ⟨x, hx, hxe⟩ := hpW (b z.1, z.2)
    change e.symm (p (b z.1, z.2)) ∈ W
    rw [← hxe, e.symm_apply_apply]
    exact hx
  · intro z t ht hx
    rw [hB] at hx
    obtain ⟨y, hy, heq⟩ := hx
    exact c5S (b z) t ht ((e.symm.injective heq) ▸ hy)
  · rw [hE]
    exact acTo.image e.symm.continuous
  · rw [hE, hB, ← e.symm.image_interior]
    exact image_mono aMk
  · rw [hE, ← e.symm.image_frontier]
    rintro x ⟨y, hy, rfl⟩
    obtain ⟨z, rfl⟩ := ah0 hy
    exact ⟨b.symm z, by simp [c]⟩
end Polygon
end
section
open Set Geometry
namespace aPj
theorem kvU
    {E X ι : Type*} [Qe E] [Qi ℝ E]
    [FiniteDimensional ℝ E] [Qc X]
    (Q : ι → Qb E X)
    (hQ : aCq Q Q id univ)
    (delta : ℝ) (hd : 0 < delta) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hc : Qm w)
    (hPL : ∀ i, k7 (w ∘ Q i) (Q i).source) :
    aCq (aAJ Q (aNo ℝ)) (aAJ Q (aNo ℝ))
      (homeomorph delta hd w hw hc) univ := by
  let C := homeomorph delta hd w hw hc
  let A := aAJ Q (aNo ℝ)
  refine ⟨isOpen_univ, C.continuous.continuousOn, ?_⟩
  intro i j
  let D := cFs (A i) (A j) C univ
  have hD : IsOpen D := eE6 (A i) (A j) C univ isOpen_univ
    C.continuous.continuousOn
  let fst := (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap
  let snd := (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap
  have hf : k7 fst univ := adV fst isOpen_univ
  have hbase := ((hQ.coordinates i.1 j.1).comp hf).mono hD
    (fun z hz => ⟨mem_univ _, ⟨⟨hz.1.1.1, mem_univ _⟩, hz.2.1⟩⟩)
  have oT := ((hPL i.1).comp hf).mono hD
    (fun z hz => ⟨mem_univ _, hz.1.1.1⟩)
  have ju : k7 snd D := adV snd hD
  exact hbase.prod_mk (gZ4 delta oT ju)
end aPj
end
section
open Set Geometry
namespace Geometry
variable {E F G X Y Z ι κ nu : Type*}
  [Qe E] [Qi ℝ E] [FiniteDimensional ℝ E]
  [Qe F] [Qi ℝ F] [FiniteDimensional ℝ F]
  [Qe G] [Qi ℝ G] [FiniteDimensional ℝ G]
  [Qc X] [Qc Y] [Qc Z]
theorem rME
    {Q : ι → Qb E X} {R : κ → Qb F Y}
    {S : nu → Qb G Z}
    (hQ : aCq Q Q id univ) (hR : aCq R R id univ)
    (hS : aCq S S id univ) :
    aCq (aAJ (aAJ Q R) S) (aAJ Q (aAJ R S))
      (Homeomorph.prodAssoc X Y Z) univ := by
  refine ⟨isOpen_univ, (Homeomorph.prodAssoc X Y Z).continuous.continuousOn, ?_⟩
  intro i j
  let A := ContinuousLinearEquiv.prodAssoc ℝ E F G
  have hA := adV A.toContinuousLinearMap.toContinuousAffineMap
    isOpen_univ
  have aae := (hQ.coordinates i.1.1 j.1).prodMap
    ((hR.coordinates i.1.2 j.2.1).prodMap (hS.coordinates i.2 j.2.2))
  apply (aae.comp hA).mono
    (eE6 _ _ _ _ isOpen_univ
      (Homeomorph.prodAssoc X Y Z).continuous.continuousOn)
  intro z hz
  exact ⟨mem_univ _, ⟨⟨⟨hz.1.1.1.1, mem_univ _⟩, hz.2.1⟩,
    ⟨⟨⟨hz.1.1.1.2, mem_univ _⟩, hz.2.2.1⟩,
      ⟨⟨hz.1.1.2, mem_univ _⟩, hz.2.2.2⟩⟩⟩⟩
theorem rMF
    {Q : ι → Qb E X} {R : κ → Qb F Y}
    {S : nu → Qb G Z}
    (hQ : aCq Q Q id univ) (hR : aCq R R id univ)
    (hS : aCq S S id univ) :
    aCq (aAJ Q (aAJ R S)) (aAJ (aAJ Q R) S)
      (Homeomorph.prodAssoc X Y Z).symm univ := by
  refine ⟨isOpen_univ, (Homeomorph.prodAssoc X Y Z).symm.continuous.continuousOn, ?_⟩
  intro i j
  let A := (ContinuousLinearEquiv.prodAssoc ℝ E F G).symm
  have hA := adV A.toContinuousLinearMap.toContinuousAffineMap
    isOpen_univ
  have aae := ((hQ.coordinates i.1 j.1.1).prodMap
    (hR.coordinates i.2.1 j.1.2)).prodMap (hS.coordinates i.2.2 j.2)
  apply (aae.comp hA).mono
    (eE6 _ _ _ _ isOpen_univ
      (Homeomorph.prodAssoc X Y Z).symm.continuous.continuousOn)
  intro z hz
  exact ⟨mem_univ _, ⟨⟨⟨⟨hz.1.1.1, mem_univ _⟩, hz.2.1.1⟩,
    ⟨⟨hz.1.1.2.1, mem_univ _⟩, hz.2.1.2⟩⟩,
      ⟨⟨hz.1.1.2.2, mem_univ _⟩, hz.2.2⟩⟩⟩
theorem ac0r
    {Q : ι → Qb E X} {R : κ → Qb F Y}
    (hQ : aCq Q Q id univ) (hR : aCq R R id univ) :
    aCq (aAJ Q R) (aAJ R Q) (Homeomorph.prodComm X Y) univ := by
  refine ⟨isOpen_univ, (Homeomorph.prodComm X Y).continuous.continuousOn, ?_⟩
  intro i j
  let A := ContinuousLinearEquiv.prodComm ℝ E F
  have hA := adV A.toContinuousLinearMap.toContinuousAffineMap
    isOpen_univ
  have aae := (hR.coordinates i.2 j.1).prodMap (hQ.coordinates i.1 j.2)
  apply (aae.comp hA).mono
    (eE6 _ _ _ _ isOpen_univ
      (Homeomorph.prodComm X Y).continuous.continuousOn)
  intro z hz
  exact ⟨mem_univ _, ⟨⟨⟨hz.1.1.2, mem_univ _⟩, hz.2.1⟩,
    ⟨⟨hz.1.1.1, mem_univ _⟩, hz.2.2⟩⟩⟩
theorem rMG
    {Q : ι → Qb E X} {R : κ → Qb F Y}
    {S : nu → Qb G Z}
    (hQ : aCq Q Q id univ) (hR : aCq R R id univ)
    (hS : aCq S S id univ)
    (hQc : ∀ x, ∃ i, x ∈ (Q i).target) (hRc : ∀ y, ∃ j, y ∈ (R j).target)
    (hSc : ∀ z, ∃ k, z ∈ (S k).target) :
    aCq (aAJ (aAJ Q R) S) (aAJ (aAJ Q S) R)
      (fun z : (X × Y) × Z => ((z.1.1, z.2), z.1.2)) univ := by
  have hmid := (hQ.prodMap (ac0r hR hS)).mono isOpen_univ
    (fun _ _ => ⟨mem_univ _, mem_univ _⟩)
  have fO := hmid.comp_mapsTo (rME hQ hR hS)
    (cjE Q (aAJ R S) hQc (cjE R S hRc hSc))
    (fun _ _ => mem_univ _)
  exact (rMF hQ hS hR).comp_mapsTo fO
    (cjE Q (aAJ S R) hQc (cjE S R hSc hRc))
    (fun _ _ => mem_univ _)
end Geometry
end
section
open Set Geometry
namespace dKA
theorem acZh
    {E F X Y ι κ : Type*}
    [Qe E] [Qi ℝ E] [FiniteDimensional ℝ E]
    [Qe F] [Qi ℝ F] [FiniteDimensional ℝ F]
    [Qc X] [Qc Y]
    {Q : ι → Qb E X} {R : κ → Qb F Y}
    (hQ : aCq Q Q id univ) (hR : aCq R R id univ)
    (hQc : ∀ x, ∃ i, x ∈ (Q i).target) (hRc : ∀ y, ∃ j, y ∈ (R j).target)
    (p : ℝ) [Fact (0 < p)] {delta : ℝ} (hd1 : delta ≤ 1) (hdp : delta < p / 2)
    (f : X × ℝ → Y × ℝ) (g : X → Y) (U : Set X)
    (hf : aCq (aAJ Q (aNo ℝ)) (aAJ R (aNo ℝ))
      f (univ ×ˢ Ioo (-1) 1)) (hg : aCq Q R g U)
    (G : X × AddCircle p → Y × AddCircle p)
    (hGo : EqOn G (fun z => (g z.1, z.2)) (U ×ˢ univ))
    (hGn : ∀ x : X, ∀ s ∈ Ioo (-delta) delta,
      G (x, (s : AddCircle p)) = ((f (x, s)).1, ((f (x, s)).2 : AddCircle p))) :
    aCq (aAJ Q (AddCircle.bBB p))
      (aAJ R (AddCircle.bBB p)) G
      ((U ×ˢ univ) ∪ (univ ×ˢ (((↑) : ℝ → AddCircle p) '' Ioo (-delta) delta))) := by
  let q := AddCircle.br6 p delta
  have hqS : q.source = Ioo (-delta) delta := AddCircle.d0n p hdp
  have hqT : q.target = ((↑) : ℝ → AddCircle p) '' Ioo (-delta) delta :=
    AddCircle.eEt p hdp
  have hold := (hg.prodMap (AddCircle.gfk p)).congr hGo.symm
  have hpre := hQ.prodMap (AddCircle.rIx p delta)
  have fO := hf.comp_mapsTo hpre
    (cjE Q (aNo ℝ) hQc (dKz ℝ)) (by
      intro z hz
      have hs : q.symm z.2 ∈ Ioo (-delta) delta := hqS ▸ q.map_target hz.2
      refine ⟨mem_univ _, ?_⟩
      change q.symm z.2 ∈ Ioo (-1) 1
      constructor <;> linarith [hs.1, hs.2])
  have hpost := (hR.prodMap (AddCircle.ac0t p)).mono isOpen_univ
    (fun _ _ => ⟨mem_univ _, mem_univ _⟩)
  have hnew := hpost.comp_mapsTo fO
    (cjE R (aNo ℝ) hRc (dKz ℝ)) (fun _ _ => mem_univ _)
  have ac2S : aCq (aAJ Q (AddCircle.bBB p))
      (aAJ R (AddCircle.bBB p)) G (univ ×ˢ q.target) := by
    apply hnew.congr
    intro z hz
    have hs : q.symm z.2 ∈ Ioo (-delta) delta := hqS ▸ q.map_target hz.2
    have he := hGn z.1 (q.symm z.2) hs
    have hrep : ((q.symm z.2 : ℝ) : AddCircle p) = z.2 := q.right_inv hz.2
    rw [hrep] at he
    exact he.symm
  rw [← hqT]
  exact hold.union ac2S
end dKA
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "D0" => closedBall (0 : V3) 1
local notation "B0" => frontier (closedBall (0 : V3) 1)
private theorem aaLC :
    ∃ (s : Finset D0) (L : SimplicialComplex ℝ (s → ℝ × V3))
      (HB : L.space ≃ₜ B0) (c : (s → ℝ × V3) × ℝ → V3),
      L.faces.Finite ∧ HB.f8 ∧
      fF c (L.space ×ˢ I) ∧
      Topology.IsEmbedding (fun z : (L.space ×ˢ I : Set ((s → ℝ × V3) × ℝ)) => c z) ∧
      MapsTo c (L.space ×ˢ I) D0 ∧
      (∀ x : L.space, c ((x : s → ℝ × V3), 0) = HB x) ∧
      (∀ z : (L.space ×ˢ I : Set ((s → ℝ × V3) × ℝ)),
        c z ∈ B0 ↔ (z : (s → ℝ × V3) × ℝ).2 = 0) ∧
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ δ →
          IsOpen ((Subtype.val : D0 → V3) ⁻¹' (c '' (L.space ×ˢ Ico 0 ε))) := by
  classical
  let e := fun _ : Unit => (Homeomorph.refl V3).toOpenPartialHomeomorph
  have hball : c8 V3 D0 B0 := by
    rw [frontier_closedBall _ one_ne_zero]
    exact arl
  have aaLD := hball
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := aaLD
  have hp : (1 : V3) ∈ B0 := by
    rw [frontier_closedBall _ one_ne_zero, mem_sphere_zero_iff_norm]
    simp
  have hm : (-1 : V3) ∈ B0 := by
    rw [frontier_closedBall _ one_ne_zero, mem_sphere_zero_iff_norm]
    simp
  have hpm : (1 : V3) ≠ -1 := by
    intro h
    have hh := congrFun h 0
    norm_num at hh
  have he : j3 e D0 :=
    K.iPk hK (isCompact_closedBall _ _)
      (convex_closedBall _ _) ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩
      hKs hp hm hpm
  obtain ⟨b⟩ := iNI e
    (Homeomorph.refl V3).toOpenPartialHomeomorph (fun y _ => ⟨(), mem_univ y⟩)
    (fun _ => he.compatible () ()) (ContinuousLinearEquiv.refl ℝ V3) hball (subset_univ _)
  have hb : adW e D0 B0 := by simpa using b
  obtain ⟨s, L, HB, c, hL, hc, hci, hcD, hc0, cSI, δ, hδ, aqC, _, hopen⟩ :=
    gQ6 (isCompact_closedBall _ _) he subset_rfl hb
      isOpen_univ (subset_univ _)
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨KI, hKI, aXA, _⟩, _⟩, _⟩ :=
    (aa2 (by norm_num : (0 : ℝ) < 1))
  obtain ⟨LP, hLP, mKZ, _⟩ := L.bwJ KI hL hKI
  rw [aXA] at mKZ
  have hcf : fF c (L.space ×ˢ I) := by
    have h : e5 e c LP.space := mKZ.symm ▸ hc
    have hi : ∀ i : Unit, k7 (id ∘ (e i).symm) (e i).target :=
      fun _ => adV (ContinuousAffineMap.id ℝ V3) isOpen_univ
    exact mKZ ▸ h.aQN LP hLP hi
  let a : (s → ℝ × V3) →ᴬ[ℝ] (s → ℝ × V3) × ℝ :=
    (ContinuousAffineMap.id ℝ _).prod (ContinuousAffineMap.const ℝ _ 0)
  have ha : fF a L.space :=
    ⟨L, hL, rfl, L.wY a⟩
  have hHB : HB.f8 :=
    ⟨c ∘ a, hcf.comp ha (fun x hx => ⟨hx, le_rfl, zero_le_one⟩),
      fun x => (hc0 x).symm⟩
  exact ⟨s, L, HB, c, hL, hHB, hcf, hci, hcD, hc0, cSI,
    δ, hδ, aqC, hopen⟩
theorem _root_.Set.c8.qUI
    {E : Type*} [Qe E] [Qi ℝ E] [FiniteDimensional ℝ E]
    {D B : Set E} (hD : c8 V3 D B) :
    ∃ (f : E × ℝ → E)
      (H : (B ×ˢ I : Set (E × ℝ)) ≃ₜ f '' (B ×ˢ I)),
      H.f8 ∧ (∀ z, (H z : E) = f z) ∧ MapsTo f (B ×ˢ I) D ∧
      (∀ x ∈ B, f (x, 0) = x) ∧
      (∀ z ∈ B ×ˢ I, f z ∈ B ↔ z.2 = 0) ∧
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ δ →
          IsOpen ((Subtype.val : D → E) ⁻¹' (f '' (B ×ˢ Ico 0 ε))) := by
  classical
  obtain ⟨d, hd, hdb⟩ := hD.aXz (ContinuousLinearEquiv.refl ℝ V3)
  obtain ⟨_, LB, _, _, hLB, qUJ⟩ := hD.aN8
  let db := d.aqz hD.1 isClosed_closedBall.frontier_subset hdb
  have aaLE : db.f8 :=
    hd.aqz hD.1 isClosed_closedBall.frontier_subset hdb LB hLB qUJ
  obtain ⟨s, L, HB, c, hL, hHB, hc, hci, hcD, hc0, cSI, δ, hδ, aqC, hopen⟩ :=
    aaLC
  let Z : B ≃ₜ L.space := db.trans HB.symm
  have hZ : Z.f8 := aaLE.trans hHB.symm
  obtain ⟨a, ha, axv⟩ := hZ
  obtain ⟨g, hg, ag6⟩ := hd.symm
  have haL (x : E) (hx : x ∈ B) : a x ∈ L.space :=
    (axv ⟨x, hx⟩) ▸ (Z ⟨x, hx⟩).property
  have haB (x : E) (hx : x ∈ B) : (HB ⟨a x, haL x hx⟩ : V3) = d ⟨x, hD.1 hx⟩ := by
    have hax : (⟨a x, haL x hx⟩ : L.space) = Z ⟨x, hx⟩ :=
      Subtype.ext (axv ⟨x, hx⟩).symm
    rw [hax]
    exact congrArg Subtype.val (HB.apply_symm_apply (db ⟨x, hx⟩))
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨KI, hKI, aXA, _⟩, _⟩, _⟩ :=
    (aa2 (by norm_num : (0 : ℝ) < 1))
  have hid : fF (id : ℝ → ℝ) I :=
    ⟨KI, hKI, aXA, KI.wY (ContinuousAffineMap.id ℝ ℝ)⟩
  have aFg : MapsTo (Prod.map a id) (B ×ˢ I) (L.space ×ˢ I) :=
    fun z hz => ⟨haL z.1 hz.1, hz.2⟩
  let f : E × ℝ → E := g ∘ c ∘ Prod.map a id
  have hf : fF f (B ×ˢ I) :=
    hg.comp (hc.comp (ha.prodMap hid) aFg) (fun z hz => hcD (aFg hz))
  have aeh (z : E × ℝ) (hz : z ∈ B ×ˢ I) :
      f z = (d.symm ⟨c (a z.1, z.2), hcD (aFg hz)⟩ : E) :=
    (ag6 ⟨c (a z.1, z.2), hcD (aFg hz)⟩).symm
  have hfD : MapsTo f (B ×ˢ I) D := fun z hz => aeh z hz ▸
    (d.symm ⟨c (a z.1, z.2), hcD (aFg hz)⟩).property
  have hfi : InjOn f (B ×ˢ I) := by
    intro x hx y hy hxy
    rw [aeh x hx, aeh y hy] at hxy
    have heq := congrArg Subtype.val (d.symm.injective (Subtype.ext hxy))
    have hpair := congrArg Subtype.val (hci.injective
      (a₁ := ⟨(a x.1, x.2), aFg hx⟩) (a₂ := ⟨(a y.1, y.2), aFg hy⟩) heq)
    have hxy0 : x.1 = y.1 := by
      have hZZ : Z ⟨x.1, hx.1⟩ = Z ⟨y.1, hy.1⟩ := by
        apply Subtype.ext
        rw [axv, axv]
        exact congrArg (fun z : (s → ℝ × V3) × ℝ => z.1) hpair
      exact congrArg Subtype.val (Z.injective hZZ)
    exact Prod.ext hxy0 (congrArg (fun z : (s → ℝ × V3) × ℝ => z.2) hpair)
  let k : (B ×ˢ I : Set (E × ℝ)) → E := fun z => f z
  have hkc : Qm k := hf.continuousOn.domRestrict
  have hki : Function.Injective k := fun x y h => Subtype.ext (hfi x.property y.property h)
  have hBc : Qh B := qUJ ▸ LB.adC hLB
  let : CompactSpace (B ×ˢ I : Set (E × ℝ)) :=
    isCompact_iff_compactSpace.mp (hBc.prod isCompact_Icc)
  let H := (hkc.isClosedEmbedding hki).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (image_eq_range f (B ×ˢ I)).symm)
  have hbase (x : E) (hx : x ∈ B) : f (x, 0) = x := by
    rw [aeh (x, 0) ⟨hx, le_rfl, zero_le_one⟩]
    have hcd : (⟨c (a x, 0), hcD ⟨haL x hx, le_rfl, zero_le_one⟩⟩ : D0) =
        d ⟨x, hD.1 hx⟩ := Subtype.ext ((hc0 ⟨a x, haL x hx⟩).trans (haB x hx))
    rw [hcd, d.symm_apply_apply]
  have hzero (z : E × ℝ) (hz : z ∈ B ×ˢ I) : f z ∈ B ↔ z.2 = 0 := by
    rw [aeh z hz, hdb, d.apply_symm_apply]
    exact cSI ⟨(a z.1, z.2), aFg hz⟩
  refine ⟨f, H, ⟨f, hf, fun _ => rfl⟩, (fun _ => rfl), hfD, hbase, hzero,
    δ, hδ, aqC, ?_⟩
  intro ε hε hεδ
  have heq : d ⁻¹' ((Subtype.val : D0 → V3) ⁻¹' (c '' (L.space ×ˢ Ico 0 ε))) =
      (Subtype.val : D → E) ⁻¹' (f '' (B ×ˢ Ico 0 ε)) := by
    ext x
    constructor
    · rintro ⟨z, hz, hzx⟩
      let y : B := Z.symm ⟨z.1, hz.1⟩
      have hay : a y = z.1 := (axv y).symm.trans
        (congrArg Subtype.val (Z.apply_symm_apply ⟨z.1, hz.1⟩))
      have hyI : ((y : E), z.2) ∈ B ×ˢ I :=
        ⟨y.property, hz.2.1, by linarith [hz.2.2]⟩
      refine ⟨((y : E), z.2), ⟨y.property, hz.2⟩, ?_⟩
      rw [aeh _ hyI]
      have hpt : (⟨c (a y, z.2), hcD (aFg hyI)⟩ : D0) = d x := by
        apply Subtype.ext
        change c (a y, z.2) = (d x : V3)
        rw [hay]
        exact hzx
      rw [hpt, d.symm_apply_apply]
    · rintro ⟨z, hz, hzx⟩
      have hzI : z ∈ B ×ˢ I := ⟨hz.1, hz.2.1, by linarith [hz.2.2]⟩
      refine ⟨(a z.1, z.2), ⟨haL z.1 hz.1, hz.2⟩, ?_⟩
      have hsub : d.symm ⟨c (a z.1, z.2), hcD (aFg hzI)⟩ = x :=
        Subtype.ext ((aeh z hzI).symm.trans hzx)
      exact congrArg Subtype.val (d.symm.injective (hsub.trans (d.symm_apply_apply x).symm))
  rw [← heq]
  exact (hopen ε hε hεδ).preimage d.continuous
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Sphere" => sphere (0 : V3) 1
private theorem aaYH
    {X ι E M : Type*} [Qc X] [T2Space X]
    [Qe E] [Qi ℝ E] [FiniteDimensional ℝ E]
    [Qe M] [Qi ℝ M] [FiniteDimensional ℝ M]
    {e : ι → Qb X V3} {S : Set X}
    (s : oG e S)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    {d b r : Set V3} {c q : Set E} {p : E → X}
    (hd : c8 P2 d r) (hb : c8 P2 b r)
    (hc : c8 M c q)
    (hp : e5 e p c) (hpi : InjOn p c)
    (hunion : d ∪ b = Sphere) (hinter : d ∩ b = r)
    (hcap : (p '' c) ∩ S = p '' q)
    (er : r ≃ₜ q) (her : er.f8)
    (eBQ : ∀ x : r, s.map x = p (er x)) :
    ∃ t : oG e ((s.map '' d) ∪ (p '' c)),
      EqOn t.map s.map d ∧ t.map '' b = p '' c := by
  classical
  obtain ⟨H, hH, hHr, bfl⟩ := hb.exists_extension hc er her
  obtain ⟨f, hf, hHf⟩ := hH
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨D, hD, hDs, _⟩, _⟩, _⟩ := hd
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨B, hB, hBs, _⟩, _⟩, _⟩ := hb
  have hdS : d ⊆ Sphere := subset_union_left.trans hunion.subset
  have hbS : b ⊆ Sphere := subset_union_right.trans hunion.subset
  have bX9 (x : V3) (hx : x ∈ b) : f x ∈ c := by
    rw [← hHf ⟨x, hx⟩]
    exact (H ⟨x, hx⟩).property
  have gRp : e5 e (p ∘ f) B.space := by
    exact hp.afH B hB (hBs.symm ▸ hf)
      (fun x hx => bX9 x (hBs.subset hx))
  have hagree (x : V3) (hxd : x ∈ d) (hxb : x ∈ b) : s.map x = p (f x) := by
    have hxr : x ∈ r := hinter.subset ⟨hxd, hxb⟩
    have hval := congrArg (fun y : c => (y : E)) (hHr ⟨x, hxr⟩)
    exact (eBQ ⟨x, hxr⟩).trans (congrArg p (hval.symm.trans (hHf ⟨x, hxb⟩)))
  obtain ⟨k, hk, hkd, hkb⟩ := dO.bJ8 he D B hD hB
    (s.afd.restrict_finite D hD (hDs.subset.trans hdS)) gRp
    (fun x hx hy => hagree x (hDs.subset hx) (hBs.subset hy))
  have by6 : EqOn k s.map d := hDs ▸ hkd
  have dgm : EqOn k (p ∘ f) b := hBs ▸ hkb
  have hkS : e5 e k Sphere := by
    simpa only [hDs, hBs, hunion] using hk
  have hsi : InjOn s.map Sphere := by
    intro x hx y hy hxy
    rw [s.map_eq ⟨x, hx⟩, s.map_eq ⟨y, hy⟩] at hxy
    exact congrArg Subtype.val (s.parametrization.injective (Subtype.ext hxy))
  have hfi : InjOn f b := by
    intro x hx y hy hxy
    have hh : H ⟨x, hx⟩ = H ⟨y, hy⟩ :=
      Subtype.ext ((hHf ⟨x, hx⟩).trans (hxy.trans (hHf ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (H.injective hh)
  have aPp (x : V3) (hx : x ∈ d) (y : V3) (hy : y ∈ b)
      (hxy : s.map x = p (f y)) : x = y := by
    have hxS : s.map x ∈ S := by
      rw [s.map_eq ⟨x, hdS hx⟩]
      exact (s.parametrization ⟨x, hdS hx⟩).property
    have hyq : f y ∈ q := by
      obtain ⟨z, hz, hzy⟩ := hcap.subset ⟨⟨f y, bX9 y hy, rfl⟩, hxy ▸ hxS⟩
      exact hpi (hc.1 hz) (bX9 y hy) hzy ▸ hz
    have hyr : y ∈ r := (bfl ⟨y, hy⟩).mpr (by rwa [hHf])
    have hyd : y ∈ d := (hinter.symm.subset hyr).1
    exact hsi (hdS hx) (hbS hy) (hxy.trans (hagree y hyd hy).symm)
  have hki : InjOn k Sphere := by
    intro x hx y hy hxy
    rcases hunion.symm.subset hx with hxd | hxb
    · rcases hunion.symm.subset hy with hyd | hyb
      · exact hsi hx hy ((by6 hxd).symm.trans (hxy.trans (by6 hyd)))
      · exact aPp x hxd y hyb ((by6 hxd).symm.trans (hxy.trans (dgm hyb)))
    · rcases hunion.symm.subset hy with hyd | hyb
      · exact (aPp y hyd x hxb ((by6 hyd).symm.trans (hxy.symm.trans (dgm hxb)))).symm
      · apply hfi hxb hyb
        exact hpi (bX9 x hxb) (bX9 y hyb)
          ((dgm hxb).symm.trans (hxy.trans (dgm hyb)))
  have hfb : f '' b = c := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact bX9 x hx
    · intro y hy
      obtain ⟨x, hx⟩ := H.surjective ⟨y, hy⟩
      exact ⟨x, x.property, (hHf x).symm.trans (congrArg Subtype.val hx)⟩
  have aMM : k '' b = p '' c := by
    rw [image_congr dgm, image_comp, hfb]
  have oL : k '' Sphere = (s.map '' d) ∪ (p '' c) := by
    rw [← hunion, image_union, image_congr by6, aMM]
  let fS : Sphere → X := fun x => k x
  have hfc : Qm fS := hkS.continuousOn.domRestrict
  have hfsi : Function.Injective fS := fun x y h =>
    Subtype.ext (hki x.property y.property h)
  let : CompactSpace Sphere := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let u := hfc.isClosedEmbedding hfsi |>.isEmbedding.toHomeomorph
  have hrange : range fS = (s.map '' d) ∪ (p '' c) := by
    rw [← oL]
    exact (image_eq_range k Sphere).symm
  let t : oG e ((s.map '' d) ∪ (p '' c)) := {
    parametrization := u.trans (Homeomorph.setCongr hrange)
    map := k
    map_eq := fun _ => rfl
    afd := hkS }
  exact ⟨t, by6, aMM⟩
theorem oG.qXB
    {X ι E M : Type*} [Qc X] [T2Space X]
    [Qe E] [Qi ℝ E] [FiniteDimensional ℝ E]
    [Qe M] [Qi ℝ M] [FiniteDimensional ℝ M]
    {e : ι → Qb X V3} {S : Set X}
    (s : oG e S)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    {d b r : Set V3} {c q : Set E} {p : E → X}
    (hd : c8 P2 d r) (hb : c8 P2 b r)
    (hc : c8 M c q)
    (hp : e5 e p c) (hpi : InjOn p c)
    (hunion : d ∪ b = Sphere) (hinter : d ∩ b = r)
    (hcap : (p '' c) ∩ S = p '' q) (aNN : s.map '' r = p '' q) :
    ∃ t : oG e ((s.map '' d) ∪ (p '' c)),
      EqOn t.map s.map d ∧ t.map '' b = p '' c := by
  classical
  have hdS : d ⊆ Sphere := subset_union_left.trans hunion.subset
  have hrS : r ⊆ Sphere := hd.1.trans hdS
  let : CompactSpace c := isCompact_iff_compactSpace.mp hc.isCompact
  let H := hp.continuousOn.domRestrict.isClosedEmbedding
    (fun x y h => Subtype.ext (hpi x.property y.property h)) |>.isEmbedding.toHomeomorph
  let pr : c ≃ₜ (p '' c) := H.trans (Homeomorph.setCongr (image_eq_range p c).symm)
  have iQo : MapsTo s.map r (p '' c) := by
    intro x hx
    exact image_mono hc.1 (aNN.subset ⟨x,hx,rfl⟩)
  let g : V3 → E := fun x => if hx : x ∈ r then pr.symm ⟨s.map x,iQo hx⟩ else 0
  have ag6 (x : r) : g x = (pr.symm ⟨s.map x,iQo x.property⟩ : E) := by
    simp only [g,dif_pos x.property]
  have hgc : MapsTo g r c := by
    intro x hx
    rw [ag6 ⟨x,hx⟩]
    exact (pr.symm ⟨s.map x,iQo hx⟩).property
  have hvalue (x : V3) (hx : x ∈ r) : p (g x) = s.map x := by
    rw [ag6 ⟨x,hx⟩]
    exact congrArg Subtype.val (pr.apply_symm_apply ⟨s.map x,iQo hx⟩)
  have bK4 : Qt g r := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have h := continuous_subtype_val.comp (pr.symm.continuous.comp
      ((s.afd.continuousOn.mono hrS).domRestrict.subtype_mk
        (fun x => iQo x.property)))
    convert h using 1
    funext x
    exact ag6 x
  obtain ⟨n,P,_,hP,hPr⟩ := hd.bIv
  let J := P.aSn hP
  have hJ := P.bew hP
  have hJr : J.space = r := (P.a69 hP).trans hPr
  have hg : fF g r := by
    rw [←hJr]
    exact hp.a4T he hpi J hJ (bK4.mono hJr.subset)
      (fun _ hx => hgc (hJr.subset hx))
      ((s.afd.restrict_finite J hJ (hJr.subset.trans hrS)).congr
        (fun x hx => (hvalue x (hJr.subset hx)).symm))
  have hsi : InjOn s.map Sphere := by
    intro x hx y hy hxy
    rw [s.map_eq ⟨x,hx⟩,s.map_eq ⟨y,hy⟩] at hxy
    exact congrArg Subtype.val (s.parametrization.injective (Subtype.ext hxy))
  have hgi : InjOn g r := by
    intro x hx y hy hxy
    apply hsi (hrS hx) (hrS hy)
    rw [←hvalue x hx,←hvalue y hy,hxy]
  have ax9 : g '' r = q := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨y,hy,hyx⟩ := aNN.subset ⟨x,hx,rfl⟩
      exact hpi (hc.1 hy) (hgc hx) (hyx.trans (hvalue x hx).symm) ▸ hy
    · intro y hy
      obtain ⟨x,hx,hxy⟩ := aNN.symm.subset ⟨y,hy,rfl⟩
      exact ⟨x,hx,hpi (hgc hx) (hc.1 hy) ((hvalue x hx).trans hxy)⟩
  obtain ⟨er,her,f6u⟩ := hg.akI hgi
  let er' : r ≃ₜ q := er.trans (Homeomorph.setCongr ax9)
  have gGK : er'.f8 := her.setCongr rfl ax9
  have eBQ (x : r) : s.map x = p (er' x) := by
    have hx : (er' x : E) = g x := f6u x
    rw [hx,hvalue x x.property]
  exact aaYH s he hd hb hc hp hpi hunion hinter hcap
    er' gGK eBQ
end PoincareMT.aY
end
section
noncomputable section
open CategoryTheory HomologicalComplex
universe u v
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
set_option backward.isDefEq.respectTransparency false in
theorem j3.iN9
    {X : Type u} {ι : Type v} [Qc X] [T2Space X]
    {e : ι → Qb X V3} {R : Set X}
    (he : j3 e R) (hR : Qh R) (n : ℕ) :
    Module.Finite (ZMod 2)
      (SSet.homology (C := ModuleCat.{u} (ZMod 2)) (TopCat.toSSet.obj (TopCat.of R))
        (ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2))) n) := by
  classical
  let : LocallyCompactSpace X := he.locallyCompactSpace
  obtain ⟨s, F, K, L, H, _, _, hK, _⟩ :=
    OpenPartialHomeomorph.dXB
      e he.compatible he.cover hR he.halfspace
  let iso := TopCat.toSSet.mapIso
    (TopCat.isoOfHomeo (X := TopCat.of R) (Y := TopCat.of K.space) H)
  let gRT := ((SSet.chainComplexFunctor (ModuleCat.{u} (ZMod 2))).obj
    (ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2)))).mapIso iso
  let homIso := ((homologyFunctor (ModuleCat.{u} (ZMod 2)) (.down ℕ) n).mapIso gRT)
  let : Module.Finite (ZMod 2)
      ((homologyFunctor (ModuleCat.{u} (ZMod 2)) (.down ℕ) n).obj
        ((TopCat.toSSet.obj (TopCat.of K.space)).chainComplex
          (ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2))))) := by
    exact eB3.iN9 K hK n
  exact Module.Finite.equiv homIso.symm.toLinearEquiv
end PoincareMT.aY
end
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qc X] [T2Space X]
  {e : ι → Qb X V3}
theorem oG.eBt
    {S D A : Set X} (s : oG e S)
    (hD : IsClosed D) (hreg : closure (interior D) = D)
    (hA : IsClosed A)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (cW : frontier D = A ∪ S) {x : X} (hx : x ∈ S) (hxA : x ∉ A) :
    ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3) (B : Qb X V3),
      ell.contLinear v = 1 ∧ x ∈ B.source ∧ ell (B x) = 0 ∧
      (∀ i, (e i).symm.trans B ∈ jz V3) ∧
      ∀ y ∈ B.source, y ∈ D ↔ 0 ≤ ell (B y) := by
  obtain ⟨H, hxH, hHx, hHe, hHs⟩ :=
    s.gQH lV (fun y _ => hcover y) hx
  obtain ⟨B, hxB, hBx, hcv, hBs, _, hBA, hval, _⟩ :=
    H.eBu hxH hHx hA hxA
  have hBe (i : ι) : (e i).symm.trans B ∈ jz V3 := by
    apply (amL _).mpr
    have h := (hHe i).1.mono ((e i).symm.trans B).open_source
      (fun _ hz => ⟨hz.1, hBs hz.2⟩)
    apply h.congr
    intro z _
    exact (hval ((e i).symm z)).symm
  let ell : V3 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have aCk (y : X) (hy : y ∈ B.source) : y ∈ frontier D ↔ ell (B y) = 0 := by
    rw [cW, mem_union, or_iff_right (fun ha => disjoint_left.mp hBA hy ha), hval]
    exact hHs y (hBs hy)
  have hxD : x ∈ frontier D := cW.symm.subset (Or.inr hx)
  rcases dXw hD hreg hxD B hxB ell hcv aCk
    with hpos | hneg
  · refine ⟨ell.toContinuousAffineMap, Pi.single 0 1, B, ?_, hxB, ?_, hBe, hpos⟩
    · simp [ell]
    · rw [hBx]
      rfl
  · refine ⟨-ell.toContinuousAffineMap, Pi.single 0 (-1), B, ?_, hxB, ?_, hBe, ?_⟩
    · simp [ell]
    · rw [hBx]
      simp
    · intro y hy
      simpa using hneg y hy
theorem j3.aamb
    {R U Sm Sp : Set X} (he : j3 e R)
    (hR : Qh R) (hU : IsOpen U) (hUR : closure U ⊆ interior R)
    (sm : oG e Sm) (sp : oG e Sp)
    (hdis : Disjoint Sm Sp) (cW : frontier U = Sm ∪ Sp)
    (hreg : closure (interior (R \ U)) = R \ U) :
    j3 e (R \ U) := by
  obtain ⟨hK, _, aUt, _, _, iL8⟩ := eBq hR hU hUR
  rw [cW] at aUt iL8
  refine ⟨he.cover, he.compatible, hK.isClosed, ?_⟩
  intro x hx
  by_cases hxC : x ∈ closure U
  · have aUm : x ∈ Sm ∪ Sp := by
      rcases aUt.subset hx with hold | hnew
      · exact False.elim (hold.2 (hUR hxC))
      · exact hnew
    rcases aUm with hxm | hxp
    · apply sm.eBt (A := frontier R ∪ Sp) hK.isClosed hreg
        (isClosed_frontier.union sp.isCompact.isClosed) he.compatible he.cover
        (by rw [aUt]; ext y; simp only [mem_union]; tauto) hxm
      rintro (hold | hxp)
      · exact disjoint_left.mp iL8 hold (Or.inl hxm)
      · exact disjoint_left.mp hdis hxm hxp
    · apply sp.eBt (A := frontier R ∪ Sm) hK.isClosed hreg
        (isClosed_frontier.union sm.isCompact.isClosed) he.compatible he.cover
        (by rw [aUt, union_assoc]) hxp
      rintro (hold | hxm)
      · exact disjoint_left.mp iL8 hold (Or.inr hxp)
      · exact disjoint_left.mp hdis hxm hxp
  · have hxR : x ∈ frontier R := by
      rcases aUt.subset hx with hold | hnew
      · exact hold
      · exact False.elim (hxC (frontier_subset_closure (cW.symm.subset hnew)))
    obtain ⟨ell, v, H, hv, hxH, hzero, lV, kF⟩ := he.halfspace x hxR
    let B := H.restrOpen (closure U)ᶜ isClosed_closure.isOpen_compl
    refine ⟨ell, v, B, hv, ⟨hxH, hxC⟩, hzero, ?_, ?_⟩
    · intro i
      exact (e i).blG H (lV i)
        isClosed_closure.isOpen_compl
    · intro y hy
      change y ∈ R \ U ↔ 0 ≤ ell (H y)
      constructor
      · intro h
        exact (kF y hy.1).mp h.1
      · intro h
        exact ⟨(kF y hy.1).mpr h, fun hu => hy.2 (subset_closure hu)⟩
theorem oG.qLF
    {E : Type*} [Qe E] [Qi ℝ E] [FiniteDimensional ℝ E]
    {R S : Set X} (s : oG e S) (hR : Qh R) (he : j3 e R)
    (F : X → E)
    (hF : ∀ i, k7 (F ∘ (e i).symm) (e i).target)
    (hFi : InjOn F S) {N : Set E} (hN : N = F '' S) (hNc : Qh N)
    (c : E × ℝ → X)
    (hc : e5 e c (N ×ˢ Icc (-1 : ℝ) 1))
    (hci : Topology.IsEmbedding
      (fun z : (N ×ˢ Icc (-1 : ℝ) 1 : Set (E × ℝ)) => c z))
    {ε δ : ℝ} (hε : 0 < ε) (hεδ : ε < δ) (hδ : δ ≤ 1)
    (lU : MapsTo c (N ×ˢ Icc (-δ) δ) (interior R))
    (hopen : IsOpen (c '' (N ×ˢ Ioo (-ε) ε))) :
    j3 e (R \ c '' (N ×ˢ Ioo (-ε) ε)) := by
  have a1J : ε ≤ 1 := hεδ.le.trans hδ
  have hm : -ε ∈ Icc (-1 : ℝ) 1 := by constructor <;> linarith
  have hp : ε ∈ Icc (-1 : ℝ) 1 := by constructor <;> linarith
  obtain ⟨sm, _⟩ := s.gQG F hF hFi hN c hc hci hm
  obtain ⟨sp, _⟩ := s.gQG F hF hFi hN c hc hci hp
  have hcl := hc.continuousOn.eBr hNc hε a1J
  have cU6 : closure (c '' (N ×ˢ Ioo (-ε) ε)) ⊆ interior R := by
    rw [hcl]
    rintro _ ⟨z, hz, rfl⟩
    exact lU ⟨hz.1, by constructor <;> linarith [hz.2.1, hz.2.2]⟩
  exact he.aamb hR hopen cU6 sm sp
    (mC8 c hci hm hp (by linarith))
    (hci.iL3 hNc hε a1J hopen)
    (aamc hNc hR he.aJn hci
      hε hεδ hδ lU hopen)
end PoincareMT.aY
end
section
open Set
namespace OpenPartialHomeomorph
variable {X E : Type*} [Qc X]
  [Qe E] [Qi ℝ E] [FiniteDimensional ℝ E]
theorem mDM (B : Qb X E)
    {R : Set X} (ell : E →ᴬ[ℝ] ℝ) (v : E) (hv : ell.contLinear v = 1)
    (kF : ∀ x ∈ B.source, x ∈ R ↔ 0 ≤ ell (B x)) :
    B.IsImage (interior R) {z | 0 < ell z} := by
  have hlin : ell.toAffineMap.linear ≠ 0 := by
    intro h
    have he : ell.toAffineMap.linear v = 1 := hv
    rw [h] at he
    exact zero_ne_one he
  have hopen : IsOpenMap (ell : E → ℝ) := ell.toAffineMap.isOpenMap ell.continuous
    (ell.toAffineMap.linear_surjective_iff.mp (LinearMap.surjective hlin))
  have hint : interior {z : E | 0 ≤ ell z} = {z : E | 0 < ell z} := by
    change interior ((ell : E → ℝ) ⁻¹' Ici 0) = (ell : E → ℝ) ⁻¹' Ioi 0
    rw [← hopen.preimage_interior_eq_interior_preimage ell.continuous, interior_Ici]
  have himage : B.IsImage R {z | 0 ≤ ell z} := fun {x} hx => (kF x hx).symm
  simpa only [hint] using himage.interior
end OpenPartialHomeomorph
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qc X]
  {e : ι → Qb X V3} {R : Set X}
theorem j3.cLC (he : j3 e R) :
    frontier (interior R)ᶜ = frontier R := by
  rw [frontier_compl, frontier, he.aJn, interior_interior]
  exact he.closed.frontier_eq.symm
theorem j3.dHL (he : j3 e R) :
    j3 e (interior R)ᶜ := by
  refine ⟨he.cover, he.compatible, isOpen_interior.isClosed_compl, ?_⟩
  intro x hx
  obtain ⟨ell, v, B, hv, hxB, hzero, hPL, kF⟩ :=
    he.halfspace x (he.cLC ▸ hx)
  have hi := B.mDM ell v hv kF
  refine ⟨-ell, -v, B, ?_, hxB, ?_, hPL, ?_⟩
  · change -(ell.contLinear (-v)) = 1
    rw [map_neg, neg_neg, hv]
  · change -ell (B x) = 0
    rw [hzero, neg_zero]
  · intro y hy
    change y ∉ interior R ↔ 0 ≤ -ell (B y)
    rw [← hi.apply_mem_iff hy]
    change ¬0 < ell (B y) ↔ 0 ≤ -ell (B y)
    exact not_lt.trans neg_nonneg.symm
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
local notation "Z" => (Set.preimage (Prod.snd : (ℝ × ℝ) → ℝ) ({0} : Set ℝ))
theorem qMz
    {X : Type*} [Qc X]
    (B : Qb X V3) (T : P3 ≃ᴬ[ℝ] V3)
    {D w : Set P2} {r : ℝ} {edge : Set X}
    (bJ2 : D ∩ Z = w)
    (b26 : T '' (D ×ˢ Icc (-r) r) ⊆ B.target)
    (u6 : ∀ x ∈ edge ∩ B.source,
      (T.symm (B x)).1 ∈ Z ∧ (T.symm (B x)).2 = 0) :
    edge ∩ ((B.symm ∘ T) '' (D ×ˢ Icc (-r) r)) ⊆
      (fun z : P2 => B.symm (T (z, 0))) '' w := by
  rintro x ⟨hx, z, hz, rfl⟩
  have hzB : T z ∈ B.target := b26 ⟨z, hz, rfl⟩
  have jU := u6 (B.symm (T z)) ⟨hx, B.mapsTo_symm hzB⟩
  rw [B.right_inv hzB, T.symm_apply_apply] at jU
  refine ⟨z.1, bJ2.subset ⟨hz.1, jU.1⟩, ?_⟩
  change B.symm (T (z.1, 0)) = B.symm (T z)
  rw [← jU.2]
theorem aaov
    {X : Type*} [Qc X]
    (B : Qb X V3) (T : P3 ≃ᴬ[ℝ] V3)
    {D w : Set P2} {r : ℝ} {edge : Set X}
    (bJ2 : D ∩ Z = w)
    (b26 : T '' (D ×ˢ Icc (-r) r) ⊆ B.target)
    (u6 : ∀ x ∈ edge ∩ B.source,
      (T.symm (B x)).1 ∈ Z ∧ (T.symm (B x)).2 = 0)
    (F : X ≃ₜ X)
    (hfix : ∀ x ∉ (B.symm ∘ T) '' (D ×ˢ Icc (-r) r), F x = x) :
    EqOn F id (edge \ ((fun z : P2 => B.symm (T (z, 0))) '' w)) := by
  intro x hx
  apply hfix
  intro hxC
  exact hx.2 (qMz B T bJ2 b26 u6 ⟨hx.1, hxC⟩)
theorem aaow
    {X ι κ : Type*} [Qc X] [T2Space X]
    (e : ι → Qb X V3)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (B : Qb X V3)
    (hB : ∀ i, (e i).symm.trans B ∈ jz V3)
    (T : P3 ≃ᴬ[ℝ] V3)
    {D q w W : Set P2} {a b : P2}
    (hD : c8 P2 D q)
    (hw : c8 ℝ w {a, b})
    (hW : c8 ℝ W {a, b})
    (hab : a ≠ b) (ha : a ∈ q) (hb : b ∈ q)
    (hwD : w ⊆ D) (hWD : W ⊆ D)
    (kZ : w \ {a, b} ⊆ D \ q)
    (iMl : W \ {a, b} ⊆ D \ q)
    (axis : w ≃ₜ W) (mJ : axis.f8)
    (mDQ : ∀ x : w, (x : P2) ∈ ({a, b} : Set P2) → (axis x : P2) = x)
    (bJ2 : D ∩ Z = w)
    {U : Set X} (hU : IsOpen U)
    (hzero : ∀ z ∈ D, T (z, 0) ∈ B.target ∧ B.symm (T (z, 0)) ∈ U)
    {Sigma edge : Set X} {u v : X}
    (kO : Disjoint W ((fun z : P2 => B.symm (T (z, 0))) ⁻¹' Sigma))
    (kS : ((fun z : P2 => B.symm (T (z, 0))) '' w) ∩ Sigma = {u, v})
    (huv : u ≠ v)
    (dmA : ((fun z : P2 => B.symm (T (z, 0))) '' w) ⊆ edge)
    (gQV : ∀ x ∈ edge ∩ B.source,
      (T.symm (B x)).1 ∈ Z ∧ (T.symm (B x)).2 = 0)
    (hfinite : (edge ∩ Sigma).Finite)
    (untouched : κ → Set X) (auI : ∀ i, Disjoint U (untouched i)) :
    ∃ (F : X ≃ₜ X) (C : Set X),
      Qh C ∧ C ⊆ U ∧
      (∃ r : ℝ, 0 < r ∧ C = (B.symm ∘ T) '' (D ×ˢ Icc (-r) r) ∧
        T '' (D ×ˢ Icc (-r) r) ⊆ B.target) ∧
      (∀ y ∉ C, F y = y) ∧ (∀ y ∉ U, F y = y) ∧
      (∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (F.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      EqOn F id (edge \ ((fun z : P2 => B.symm (T (z, 0))) '' w)) ∧
      F '' edge = (edge \ ((fun z : P2 => B.symm (T (z, 0))) '' w)) ∪
        ((fun z : P2 => B.symm (T (z, 0))) '' W) ∧
      edge ∩ (F.symm '' Sigma) = (edge ∩ Sigma) \ ({u, v} : Set X) ∧
      (edge ∩ (F.symm '' Sigma)).ncard = (edge ∩ Sigma).ncard - 2 ∧
      (∀ i, untouched i ∩ (F.symm '' Sigma) = untouched i ∩ Sigma) ∧
      (∀ i, (untouched i ∩ (F.symm '' Sigma)).ncard = (untouched i ∩ Sigma).ncard) := by
  let j : P2 → X := fun z => B.symm (T (z, 0))
  obtain ⟨F, C, hC, hCU, ⟨r, hr, hCr, b26⟩, hFC, hFU, akw, auc,
      b0K, hdis, _⟩ :=
    aaox e he B hB T
      hD hw hW hab ha hb hwD hWD kZ iMl axis mJ mDQ
      hU hzero kO kS huv
  have hfix : EqOn F id (edge \ j '' w) :=
    aaov B T bJ2 b26 gQV F
      (fun x hx => hFC x (by rwa [hCr]))
  have aaoy : F '' (edge \ j '' w) = edge \ j '' w := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa only [hfix hy, id_eq] using hy
    · intro hx
      exact ⟨x, hx, hfix hx⟩
  have hdecomp : edge = (edge \ j '' w) ∪ (j '' w) := by
    ext x
    constructor
    · intro hx
      by_cases hxw : x ∈ j '' w
      · exact Or.inr hxw
      · exact Or.inl ⟨hx, hxw⟩
    · rintro (hx | hx)
      · exact hx.1
      · exact dmA hx
  have iMm : F '' edge = (edge \ j '' w) ∪ (j '' W) := by
    calc
      F '' edge = F '' ((edge \ j '' w) ∪ (j '' w)) := congrArg (image F) hdecomp
      _ = (edge \ j '' w) ∪ (j '' W) := by rw [image_union, aaoy, b0K]
  have iMn : (edge \ j '' w) ∩ Sigma = (edge ∩ Sigma) \ ({u, v} : Set X) := by
    ext x
    have hc : (x ∈ j '' w ∧ x ∈ Sigma) ↔ x ∈ ({u, v} : Set X) := by
      change x ∈ j '' w ∩ Sigma ↔ _
      rw [kS]
    simp only [mem_inter_iff, mem_sdiff] at *
    tauto
  have hu : u ∈ edge ∩ Sigma := by
    have h : u ∈ j '' w ∩ Sigma := by rw [kS]; simp
    exact ⟨dmA h.1, h.2⟩
  have hv : v ∈ edge ∩ Sigma := by
    have h : v ∈ j '' w ∩ Sigma := by rw [kS]; simp
    exact ⟨dmA h.1, h.2⟩
  have aJE : edge ∩ (F.symm '' Sigma) = (edge ∩ Sigma) \ ({u, v} : Set X) :=
    (qMA F iMm hfix hdis).trans iMn
  have bqZ := qMB F iMm hfix hdis iMn hfinite hu hv huv
  have qMC (i : κ) : EqOn F id (untouched i) := by
    intro x hx
    exact hFU x (fun hxU => disjoint_left.mp (auI i) hxU hx)
  exact ⟨F, C, hC, hCU, ⟨r, hr, hCr, b26⟩, hFC, hFU, akw, auc,
    hfix, iMm, aJE, bqZ,
    (fun i => qMD F (qMC i)),
    (fun i => aaoz F (qMC i))⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
theorem mDW
    {E X ι : Type*} [Qe E] [Qi ℝ E]
    [FiniteDimensional ℝ E] [Qc X] [T2Space X]
    (e : ι → Qb X E)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz E)
    (B : Qb X E)
    (hB : ∀ i, (e i).symm.trans B ∈ jz E)
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite)
    (hJB : J.space ⊆ B.target) {P₀ : Set E} (hP₀J : P₀ ⊆ J.space)
    {ε : ℝ} (H : aCl J.space P₀ ε)
    (S : Set X) (P : Set E)
    (hlocal : ∀ x ∈ J.space, B.symm x ∈ S ↔ x ∈ P) :
    ∃ F : X ≃ₜ X,
      (∀ x ∈ B.target, F (B.symm x) = B.symm (H.map 1 x)) ∧
      EqOn F id (B.symm '' J.space)ᶜ ∧ EqOn F id (B.symm '' P₀) ∧
      (∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
        jz E) ∧
      (∀ i j, (e i).symm.trans (F.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz E) ∧
      ∀ x ∈ J.space, B.symm x ∈ F '' S ↔ x ∈ H.map 1 '' P := by
  obtain ⟨G, _, _, _, hGQ, anQ, dgq, _, _⟩ :=
    aCl.mHj J hJ H B.symm hJB (hP₀J.trans hJB)
  have adx := aCl.mHk J hJ H B.symm hJB
    e he hB 1 (G 1) (hGQ 1) (anQ 1)
  have jU (x : E) (hx : x ∈ B.target) :
      G 1 (B.symm x) = B.symm (H.map 1 x) := by
    have h := hGQ 1 (B.map_target hx)
    change G 1 (B.symm x) = B.symm (H.map 1 (B (B.symm x))) at h
    rw [B.right_inv hx] at h
    exact h
  refine ⟨G 1, jU, anQ 1, dgq 1, adx.1, adx.2, ?_⟩
  intro x hx
  let z := (H.map 1).symm x
  have hz : z ∈ J.space := by
    apply (H.mHl (Subset.rfl : J.space ⊆ J.space) 1 z).mp
    simpa only [z, Homeomorph.apply_symm_apply] using hx
  have hzx : H.map 1 z = x := (H.map 1).apply_symm_apply x
  have qQd : G 1 (B.symm z) = B.symm x := by
    rw [jU z (hJB hz), hzx]
  have oL : B.symm x ∈ G 1 '' S ↔ B.symm z ∈ S := by
    constructor
    · rintro ⟨y, hy, a0u⟩
      have hyz : y = B.symm z := (G 1).injective (a0u.trans qQd.symm)
      exact hyz ▸ hy
    · intro hzS
      exact ⟨B.symm z, hzS, qQd⟩
  rw [oL, hlocal z hz]
  constructor
  · intro hzP
    exact ⟨z, hzP, hzx⟩
  · rintro ⟨y, hy, a0u⟩
    have hyz : y = z := (H.map 1).injective (a0u.trans hzx.symm)
    exact hyz ▸ hy
end PoincareMT.aY
end
section
open Set Metric
open scoped Topology
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
private theorem j3.aaXF
    {X ι : Type*} [Qc X]
    {e : ι → Qb X V3} {R : Set X} (he : j3 e R)
    {x : X} (hx : x ∈ R) {N : Set X} (hN : IsOpen N) (hxN : x ∈ N) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ N ∧ IsPreconnected (U ∩ interior R) := by
  have lC : ∃ (H : Qb X V3) (A : Set V3),
      x ∈ H.source ∧ Convex ℝ A ∧ H.IsImage (interior R) A := by
    by_cases hxi : x ∈ interior R
    · obtain ⟨i, hi⟩ := he.cover x
      let H := (e i).restrOpen (interior R) isOpen_interior
      refine ⟨H, univ, ⟨hi,hxi⟩, convex_univ, ?_⟩
      intro y hy
      exact iff_of_true (mem_univ _) hy.2
    · obtain ⟨ell,v,H,hv,hxH,_,_,kF⟩ := he.halfspace x
        ⟨he.closed.closure_eq.symm ▸ hx,hxi⟩
      have hn : ell.toAffineMap.linear ≠ 0 := by
        intro hz
        have hv' : ell.toAffineMap.linear v = 1 := hv
        rw [hz] at hv'
        norm_num at hv'
      have ho : IsOpenMap (ell : V3 → ℝ) := ell.toAffineMap.isOpenMap ell.continuous
        (ell.toAffineMap.linear_surjective_iff.mp (LinearMap.surjective hn))
      have hi : interior {z | 0 ≤ ell z} = {z | 0 < ell z} := by
        change interior ((ell : V3 → ℝ) ⁻¹' Ici 0) = (ell : V3 → ℝ) ⁻¹' Ioi 0
        rw [← ho.preimage_interior_eq_interior_preimage ell.continuous, interior_Ici]
      have him : H.IsImage R {z | 0 ≤ ell z} := fun {y} hy => (kF y hy).symm
      refine ⟨H, {z | 0 < ell z}, hxH,
        Convex.affine_preimage ell.toAffineMap (convex_Ioi (0 : ℝ)), ?_⟩
      rw [←hi]
      exact him.interior
  obtain ⟨H,A,hxH,hA,him⟩ := lC
  have hop := H.isOpen_inter_preimage_symm hN
  have hmem : H x ∈ H.target ∩ H.symm ⁻¹' N :=
    ⟨H.map_source hxH, by simpa only [mem_preimage,H.left_inv hxH] using hxN⟩
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hop (H x) hmem
  let U := H.source ∩ H ⁻¹' ball (H x) r
  have hUt : ball (H x) r ∩ A ⊆ H.target := fun _ hy => (hball hy.1).1
  have hEq : U ∩ interior R = H.symm '' (ball (H x) r ∩ A) := by
    apply Subset.antisymm
    · rintro y ⟨⟨hyH,azk⟩,hyR⟩
      exact ⟨H y,⟨azk,(him.apply_mem_iff hyH).mpr hyR⟩,H.left_inv hyH⟩
    · rintro _ ⟨y,hy,rfl⟩
      have hyH := hUt hy
      refine ⟨⟨H.map_target hyH,?_⟩,?_⟩
      · simpa only [mem_preimage,H.right_inv hyH] using hy.1
      · exact (him.symm.apply_mem_iff hyH).mpr hy.2
  refine ⟨U,H.isOpen_inter_preimage isOpen_ball,⟨hxH,mem_ball_self hr⟩,?_,?_⟩
  · intro y hy
    have hn := (hball hy.2).2
    simpa only [mem_preimage,H.left_inv hy.1] using hn
  · rw [hEq]
    exact ((convex_ball (H x) r).inter hA).isPreconnected.image H.symm
      (H.symm.continuousOn.mono hUt)
theorem j3.kfB
    {X ι : Type*} [Qc X]
    {e : ι → Qb X V3} {R D : Set X}
    (he : j3 e R) (hD : IsClosed D) :
    closure (R \ D) = closure (interior R \ D) := by
  have hout : R \ D ⊆ closure (interior R \ D) := by
    intro x hx
    have hxR : x ∈ closure (interior R) := he.aJn.symm ▸ hx.1
    have h := hD.isOpen_compl.inter_closure ⟨hx.2,hxR⟩
    exact closure_mono (fun y hy => show y ∈ interior R \ D from ⟨hy.2,hy.1⟩) h
  exact Subset.antisymm (closure_minimal hout isClosed_closure)
    (closure_mono (sdiff_subset_sdiff_left interior_subset))
theorem j3.e1l
    {X ι : Type*} [Qc X]
    {e : ι → Qb X V3} {R D : Set X}
    (he : j3 e R) (hD : IsClosed D) (hDR : D ⊆ R)
    (hreg : closure (interior D) = D) :
    closure (R \ D) ∩ D = closure (frontier D ∩ interior R) := by
  rw [he.kfB hD]
  apply Subset.antisymm
  · intro x hx
    by_contra hn
    obtain ⟨U,hU,hxU,hUN,hconn⟩ := he.aaXF (hDR hx.2)
      isClosed_closure.isOpen_compl hn
    have kO : Disjoint (frontier (interior D)) (U ∩ interior R) := by
      apply disjoint_left.mpr
      intro y hy hyU
      exact hUN hyU.1 (subset_closure ⟨frontier_interior_subset hy,hyU.2⟩)
    obtain ⟨y,hyU,hyD⟩ := mem_closure_iff.mp (hreg.symm ▸ hx.2) U hU hxU
    have hin := hconn.aTT isOpen_interior kO
      ⟨y,⟨hyU,interior_mono hDR hyD⟩,hyD⟩
    obtain ⟨z,hzU,hz⟩ := mem_closure_iff.mp hx.1 U hU hxU
    exact hz.2 (interior_subset (hin ⟨hzU,hz.1⟩))
  · apply closure_minimal _ (isClosed_closure.inter hD)
    intro x hx
    refine ⟨?_,hD.frontier_subset hx.1⟩
    have hc : x ∈ closure Dᶜ := by rw [closure_compl]; exact hx.1.2
    exact isOpen_interior.inter_closure ⟨hx.2,hc⟩
end PoincareMT.aY
end
section
set_option maxHeartbeats 1200000
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qe E] [Qi ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
omit [FiniteDimensional ℝ E] in
private theorem mEK
    (K T Q : SimplicialComplex ℝ E) (hT : T.faces.Finite) (hTK : T ≤ K)
    (hQT : Q ≤ T)
    (kL : ∀ a ∈ T.faces, (∀ v ∈ a, v ∈ Q.vertices) → a ∈ Q.faces)
    {p : E} (hp : p ∈ Q.vertices) (ab8 : K.jZ p ≤ T)
    {D : Set E} (hmem : ∀ z ∈ (K.jZ p).space, z ∈ Q.space ↔ z ∈ D) :
    (Q.jZ p).space = (K.jZ p).space ∩ D ∧
      (Q.link p).space = (K.link p).space ∩ D := by
  have hs := K.qOe T hTK p ab8
  have hl := K.qOf T hTK p ab8
  have hqs := T.f6a Q hT hQT kL hp
  have hql := T.aarR Q hT hQT kL hp
  rw [hs] at hqs
  rw [hl] at hql
  constructor
  · rw [hqs]
    ext z
    exact and_congr_right (hmem z)
  · rw [hql]
    ext z
    exact and_congr_right (fun hz => hmem z
      (zV (K.c4x p) hz))
end Geometry.SimplicialComplex
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem oG.aarS
    {X ι : Type*} [MetricSpace X]
    {e : ι → Qb X V3} {R S : Set X}
    (s : oG e S) (hR : Qh R) (he : j3 e R)
    (hSR : S ⊆ interior R) :
    ∃ (t : Finset R) (F : X → (t → ℝ × V3))
      (K L N T P M : SimplicialComplex ℝ (t → ℝ × V3))
      (H : R ≃ₜ K.space) (g : (t → ℝ × V3) → R)
      (W Rpos aZd : Set X)
      (B : N.vertices → Qb X V3),
      Qm F ∧
      (∀ i, k7 (F ∘ (e i).symm) (e i).target) ∧
      K.faces.Finite ∧ T.faces.Finite ∧ P.faces.Finite ∧ M.faces.Finite ∧
      L ≤ K ∧ T ≤ K ∧ N ≤ T ∧ P ≤ T ∧ M ≤ T ∧ N ≤ P ∧ N ≤ M ∧
      (∀ a ∈ K.faces, (∀ v ∈ a, v ∈ L.vertices) → a ∈ L.faces) ∧
      (∀ a ∈ K.faces, (∀ v ∈ a, v ∈ N.vertices) → a ∈ N.faces) ∧
      (∀ a ∈ T.faces, (∀ v ∈ a, v ∈ P.vertices) → a ∈ P.faces) ∧
      (∀ a ∈ T.faces, (∀ v ∈ a, v ∈ M.vertices) → a ∈ M.faces) ∧
      (∀ Q ∈ ({T, P, M} : Set (SimplicialComplex ℝ (t → ℝ × V3))),
        ∀ a ∈ Q.faces, (∀ v ∈ a, v ∈ N.vertices) → a ∈ N.faces) ∧
      K.space = F '' R ∧ L.space = F '' frontier R ∧ N.space = F '' S ∧
      (∀ x : R, (H x : t → ℝ × V3) = F x) ∧
      Qt g K.space ∧
      (∀ z : K.space, (g z : X) = (H.symm z : X)) ∧
      e5 e (fun z => (g z : X)) K.space ∧
      IsOpen W ∧ S ⊆ W ∧ Rpos ∪ aZd = W ∧ Rpos ∩ aZd = S ∧
      T.faces = ⋃ p : N.vertices, (K.jZ p).faces ∧
      T.space = ⋃ p : N.vertices, (K.jZ p).space ∧
      MapsTo (fun z => (g z : X)) T.space W ∧
      P.space = T.space ∩ (fun z => (g z : X)) ⁻¹' Rpos ∧
      M.space = T.space ∩ (fun z => (g z : X)) ⁻¹' aZd ∧
      P.space ∪ M.space = T.space ∧ P.space ∩ M.space = N.space ∧
      (∀ a ∈ T.faces, a ∈ P.faces ∨ a ∈ M.faces) ∧
      P.faces ∩ M.faces = N.faces ∧
      ∀ p : N.vertices,
        MapsTo (fun z => (g z : X)) (K.jZ p).space (B p).source ∧
        (B p).source ⊆ W ∧
        (∀ i, (e i).symm.trans (B p) ∈ jz V3) ∧
        (K.jZ p).n9 (fun z => B p (g z)) ∧
        InjOn (fun z => B p (g z)) (K.jZ p).space ∧
        (∃ O : Set X, IsOpen O ∧ (g p : X) ∈ O ∧ O ⊆ (B p).source ∧
          O ⊆ (fun z => (g z : X)) '' (K.jZ p).space) ∧
        B p (g p) ∈ interior ((fun z => B p (g z)) '' (K.jZ p).space) ∧
        (∀ z ∈ (K.jZ p).space,
          (z ∈ N.space ↔ (B p (g z)) 0 = 0) ∧
          ((g z : X) ∈ Rpos ↔ 0 ≤ (B p (g z)) 0) ∧
          ((g z : X) ∈ aZd ↔ (B p (g z)) 0 ≤ 0)) ∧
        T.jZ p = K.jZ p ∧ T.link p = K.link p ∧
        (P.jZ p).space = (K.jZ p).space ∩ {z | 0 ≤ (B p (g z)) 0} ∧
        (M.jZ p).space = (K.jZ p).space ∩ {z | (B p (g z)) 0 ≤ 0} ∧
        (N.jZ p).space = (K.jZ p).space ∩ {z | (B p (g z)) 0 = 0} ∧
        (P.link p).space = (K.link p).space ∩ {z | 0 ≤ (B p (g z)) 0} ∧
        (M.link p).space = (K.link p).space ∩ {z | (B p (g z)) 0 ≤ 0} ∧
        (N.link p).space = (K.link p).space ∩ {z | (B p (g z)) 0 = 0} ∧
        c8 V3 (P.jZ p).space
          ((P.link p).space ∪ (N.jZ p).space) ∧
        c8 V3 (M.jZ p).space
          ((M.link p).space ∪ (N.jZ p).space) ∧
        c8 (ℝ × ℝ) (N.jZ p).space (N.link p).space := by
  classical
  obtain ⟨t, F, K, L, N, T, P, M, H, g, W, Rp, Rn, B,
    hFc, hF, hK, hT, hP, hM, hLK, hTK, hNT, hPT, hMT, hNP, hNM,
    hLf, hNf, hPf, hMf, cLI, hKs, hLs, hNs, hHF, hgc, hg, abw,
    hW, hSW, hu, hi, hTf, hTs, hTW, hPs, hMs, egf, egg, q7, hinter, ac6⟩ :=
    s.aarT hR he hSR
  refine ⟨t, F, K, L, N, T, P, M, H, g, W, Rp, Rn, B,
    hFc, hF, hK, hT, hP, hM, hLK, hTK, hNT, hPT, hMT, hNP, hNM,
    hLf, hNf, hPf, hMf, cLI, hKs, hLs, hNs, hHF, hgc, hg, abw,
    hW, hSW, hu, hi, hTf, hTs, hTW, hPs, hMs, egf, egg, q7, hinter, ?_⟩
  intro p
  obtain ⟨hsource, hBW, hB, hf, hinj, hO, hint, oq⟩ := ac6 p
  have ab8 : K.jZ (p : t → ℝ × V3) ≤ T := by
    intro a ha
    change a ∈ T.faces
    rw [hTf]
    exact mem_iUnion.mpr ⟨p, ha⟩
  have kcL := SimplicialComplex.zV ab8
  have hpK : (p : t → ℝ × V3) ∈ K.vertices := hTK (hNT p.property)
  have aJo : (p : t → ℝ × V3) ∈ (K.jZ p).space := by
    apply (K.jZ p).vertices_subset_space
    refine ⟨hpK, ?_⟩
    rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]
    exact hpK
  have hzero : (B p (g p)) 0 = 0 :=
    (oq p aJo).1.mp (N.vertices_subset_space p.property)
  have baD (z : t → ℝ × V3) (hz : z ∈ (K.jZ p).space) :
      z ∈ P.space ↔ 0 ≤ (B p (g z)) 0 := by
    rw [hPs]
    exact ⟨fun h => (oq z hz).2.1.mp h.2,
      fun h => ⟨kcL hz, (oq z hz).2.1.mpr h⟩⟩
  have mEL (z : t → ℝ × V3) (hz : z ∈ (K.jZ p).space) :
      z ∈ M.space ↔ (B p (g z)) 0 ≤ 0 := by
    rw [hMs]
    exact ⟨fun h => (oq z hz).2.2.mp h.2,
      fun h => ⟨kcL hz, (oq z hz).2.2.mpr h⟩⟩
  obtain ⟨dej, ccS⟩ := K.mEK T P hT hTK hPT hPf
    (hNP p.property) ab8 (D := {z | 0 ≤ (B p (g z)) 0}) baD
  obtain ⟨dXE, cVc⟩ := K.mEK T M hT hTK hMT hMf
    (hNM p.property) ab8 (D := {z | (B p (g z)) 0 ≤ 0}) mEL
  obtain ⟨bUJ, eBE⟩ := K.mEK T N hT hTK hNT
    (fun a ha => hNf a (hTK ha)) p.property ab8
    (D := {z | (B p (g z)) 0 = 0}) (fun z hz => (oq z hz).1)
  obtain ⟨hpos, hneg⟩ := K.aarU hK hpK hf hinj hzero hint
  have aj9 := K.aarV hK hpK hf hinj hzero hint
  rw [← dej, ← ccS, ← bUJ] at hpos
  rw [← dXE, ← cVc, ← bUJ] at hneg
  rw [← bUJ, ← eBE] at aj9
  exact ⟨hsource, hBW, hB, hf, hinj, hO, hint, oq,
    K.qOe T hTK p ab8,
    K.qOf T hTK p ab8,
    dej, dXE, bUJ, ccS, cVc, eBE, hpos, hneg, aj9⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Sphere" => sphere (0 : V3) 1
theorem oG.aath
    {X ι : Type*} [Qc X] [T2Space X]
    {e : ι → Qb X V3} {S : Set X}
    (s : oG e S)
    (d : Bool → Set V3) {r : Set V3}
    (hd : ∀ b, c8 P2 (d b) r)
    (oL : d true ∪ d false = Sphere) (hinter : d true ∩ d false = r)
    (p : Bool → V3) (hp : ∀ b, p b ∈ d b \ r)
    {U : Set X} (abY : ∀ b, s.map (p b) ∉ U)
    (k q : Bool → Set V3) (hk : ∀ b, c8 P2 (k b) (q b))
    (hkS : ∀ b, k b ⊆ Sphere) (hkr : ∀ b, Disjoint (k b) r)
    {rE : Set V3} (hcover : (k true ∪ k false) ∪ rE = Sphere)
    (iNj : ∀ b, k b ∩ rE = q b) (eBO : s.map '' rE ⊆ U)
    {region : Set X} (hclosed : IsClosed region) (hRU : region ⊆ U)
    (afW : frontier region ∩ S = s.map '' rE) :
    region ∩ S = s.map '' rE ∧ Disjoint (interior region) S ∧
      ∀ b, region ∩ (s.map '' k b) = s.map '' q b := by
  have iNk : rE ⊆ Sphere := subset_union_right.trans hcover.subset
  have bGH (b : Bool) : q b ⊆ rE := (iNj b).symm.subset.trans inter_subset_right
  obtain daZ := aatf s.map d hd oL hinter
    p hp abY k q hk hkS hkr hcover bGH eBO
  have hsi : InjOn s.map Sphere := by
    intro x hx y hy hxy
    rw [s.map_eq ⟨x,hx⟩,s.map_eq ⟨y,hy⟩] at hxy
    exact congrArg Subtype.val (s.parametrization.injective (Subtype.ext hxy))
  have hcont : Qt s.map Sphere := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (continuous_subtype_val.comp s.parametrization.continuous).congr
      (fun x => (s.map_eq x).symm)
  have himage : s.map '' Sphere = S := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      rw [s.map_eq ⟨x,hx⟩]
      exact (s.parametrization ⟨x,hx⟩).property
    · intro x hx
      obtain ⟨y,hy⟩ := s.parametrization.surjective ⟨x,hx⟩
      exact ⟨y,y.property,(s.map_eq y).trans (congrArg Subtype.val hy)⟩
  have f6i : s.map '' rE ⊆ region := by
    rw [←afW]
    exact inter_subset_left.trans hclosed.frontier_subset
  have qOC (b : Bool) : s.map '' (k b \ q b) ⊆ regionᶜ := by
    have cwq : k b \ q b ⊆ Sphere := sdiff_subset.trans (hkS b)
    have hpre := ((hk b).bnp.image s.map
      (hcont.mono cwq)).isPreconnected
    apply hpre.aTT hclosed.isOpen_compl
    · rw [frontier_compl]
      apply Set.disjoint_left.mpr
      rintro y hy ⟨x,hx,rfl⟩
      have hxS : s.map x ∈ S := himage.subset ⟨x,cwq hx,rfl⟩
      obtain ⟨z,hz,hzx⟩ := afW.subset ⟨hy,hxS⟩
      have bcz := hsi (iNk hz) (cwq hx) hzx
      exact hx.2 ((iNj b).subset ⟨hx.1,bcz ▸ hz⟩)
    · obtain ⟨i,hi,hnot⟩ := daZ b
      exact ⟨s.map (p i),⟨p i,hi,rfl⟩,fun hx => hnot (hRU hx)⟩
  have bcq : region ∩ S = s.map '' rE := by
    apply Subset.antisymm
    · rintro y ⟨hyR,hyS⟩
      obtain ⟨x,hx,rfl⟩ := himage.symm.subset hyS
      have bci := hcover.symm.subset hx
      rcases bci with (hx | hx) | hx
      · by_cases hq : x ∈ q true
        · exact ⟨x,bGH true hq,rfl⟩
        · exact (qOC true ⟨x,⟨hx,hq⟩,rfl⟩ hyR).elim
      · by_cases hq : x ∈ q false
        · exact ⟨x,bGH false hq,rfl⟩
        · exact (qOC false ⟨x,⟨hx,hq⟩,rfl⟩ hyR).elim
      · exact ⟨x,hx,rfl⟩
    · exact fun _ hx => ⟨f6i hx,himage.subset (image_mono iNk hx)⟩
  refine ⟨bcq,?_,?_⟩
  · apply Set.disjoint_left.mpr
    intro x hxR hxS
    have aYU := bcq.subset ⟨interior_subset hxR,hxS⟩
    exact (afW.symm.subset aYU).1.2 hxR
  · intro b
    apply Subset.antisymm
    · rintro y ⟨hyR,x,hx,rfl⟩
      have hxS : s.map x ∈ S := himage.subset ⟨x,hkS b hx,rfl⟩
      obtain ⟨z,hz,hzx⟩ := bcq.subset ⟨hyR,hxS⟩
      have heq := hsi (iNk hz) (hkS b hx) hzx
      exact ⟨x,(iNj b).subset ⟨hx,heq ▸ hz⟩,rfl⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨f6i ⟨x,bGH b hx,rfl⟩,x,(hk b).1 hx,rfl⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.aeQ
local notation "V3" => (Fin 3 → ℝ)
theorem aaVy
    {E X A ι κ : Type*} [Qe E] [Qi ℝ E]
    [FiniteDimensional ℝ E] [Qc X] [T2Space X]
    [Qc A] [LocallyPathConnectedSpace A] [Finite κ]
    {e : ι → Qb X V3} {U : Set E} {B M : Set X}
    (hU : Qh U) (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (f : U → X) (hf : Qm f) {D : Set U}
    (H : D ≃ₜ B) (hH : ∀ x : D, f x = H x)
    (O K : κ → Set X) (W : ∀ i, (A × unitInterval) ≃ₜ K i)
    (hO : ∀ i, IsOpen (O i)) (hOK : ∀ i, O i ⊆ K i)
    (hOM : ∀ i, O i ⊆ M) (hSO : ∀ i, S i ⊆ O i)
    (hcenter : ∀ i z, (W i z : X) ∈ S i ↔ (z.2 : ℝ) = 1/2)
    (y₀ : X) (hcover : connectedComponentIn (M \ ⋃ i, S i) y₀ ⊆ B)
    (hfinite : ∀ y, (f ⁻¹' {y}).Finite)
    (x₀ : U) (hx₀ : f x₀ ∈ ⋃ i, S i)
    (Γ : C(connectedComponentIn (f ⁻¹' ⋃ i, S i) x₀ × unitInterval,U))
    (bsF : ∀ q, Γ (q,0) = q)
    (az2 : ∀ q (t : unitInterval), 0 < (t : ℝ) → (t : ℝ) < 1 →
      Γ (q,t) ∈ D ∧ f (Γ (q,t)) ∈ connectedComponentIn (M \ ⋃ i, S i) y₀)
    (F : X → E)
    (hF : ∀ i, k7 (F ∘ (e i).symm) (e i).target)
    (hFi : InjOn F (⋃ i, S i))
    (p : E → E)
    (hp : fF p
      ((Subtype.val : U → E) '' connectedComponentIn (f ⁻¹' ⋃ i, S i) x₀))
    (anH : ∀ q : connectedComponentIn (f ⁻¹' ⋃ i, S i) x₀, p (q : U) = F (f q)) :
    ∃ i, f x₀ ∈ S i ∧
      ∃ Q : sphere (0 : V3) 1 ≃ₜ
        ((Subtype.val : U → E) '' connectedComponentIn (f ⁻¹' ⋃ j, S j) x₀),
        Q.f8 ∧ Q.symm.f8 ∧ ∀ z, p (Q z) = F ((sS i).parametrization z) := by
  obtain ⟨i,⟨hxi,heq⟩,_⟩ := aavE S
    (fun i => (sS i).isCompact.isClosed) hdis f hf x₀ hx₀
  refine ⟨i,hxi,?_⟩
  revert Γ
  rw [heq] at hp anH ⊢
  intro Γ bsF az2
  let R : Set X := ⋃ j : {j : κ // j ≠ i}, S j.val
  have hR : IsClosed R := isClosed_iUnion_of_finite (fun j => (sS j.val).isCompact.isClosed)
  have hSR : Disjoint (S i) R := by
    apply disjoint_left.mpr
    rintro x hx ⟨_,⟨j,rfl⟩,hj⟩
    exact disjoint_left.mp (hdis (Ne.symm j.property)) hx hj
  have hdiff : ((M \ R) \ S i : Set X) = M \ ⋃ j, S j := by
    ext x
    constructor
    · rintro ⟨⟨hxM,hxR⟩,hxi⟩
      refine ⟨hxM,?_⟩
      intro hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      by_cases hji : j = i
      · exact hxi (hji ▸ hj)
      · exact hxR (mem_iUnion.mpr ⟨⟨j,hji⟩,hj⟩)
    · rintro ⟨hxM,hx⟩
      refine ⟨⟨hxM,?_⟩,fun hi => hx (mem_iUnion.mpr ⟨i,hi⟩)⟩
      intro hr
      obtain ⟨j,hj⟩ := mem_iUnion.mp hr
      exact hx (mem_iUnion.mpr ⟨j.val,hj⟩)
  apply aaUR (M := M \ R) (O := O i \ R)
    hU (sS i) f hf H hH (W i)
    ((hO i).sdiff hR) (fun _ hx => hOK i hx.1)
    (fun _ hx => ⟨hOM i hx.1,hx.2⟩)
    (fun _ hx => ⟨hSO i hx,fun hr => disjoint_left.mp hSR hx hr⟩)
    (hcenter i) y₀ (by simpa only [hdiff] using hcover)
    (fun _ => hfinite _) x₀ hxi Γ bsF
    (by simpa only [hdiff] using az2) F hF (hFi.mono (subset_iUnion S i)) p hp anH
end PoincareMT.aY.aeQ
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "Sphere" => sphere (0 : V3) 1
theorem oG.mLZ
    {X E ι : Type*} [Qc X] [T2Space X]
    [Qe E] [Qi ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qb X V3} {S : Set X}
    (s : oG e S)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    {n : ℕ} (P : Polygon E (n + 3)) (hP : P.vH)
    (hPi : Function.Injective P) {g : E → X}
    (hg : e5 e g (P.boundary ℝ))
    (hgi : InjOn g (P.boundary ℝ)) (hPS : g '' P.boundary ℝ ⊆ S)
    (p : S) (hp : (p : X) ∉ g '' P.boundary ℝ) :
    ∃ (m : ℕ) (R : Polygon V3 (m + 3)) (d : Fin 2 → Set V3),
      Function.Injective R ∧ R.vH ∧
      (∀ i, c8 (ℝ × ℝ) (d i) (R.boundary ℝ)) ∧
      d 0 ∪ d 1 = Sphere ∧ d 0 ∩ d 1 = R.boundary ℝ ∧
      s.map '' R.boundary ℝ = g '' P.boundary ℝ := by
  classical
  have b56 (x : Sphere) : s.map x ∈ S := by
    rw [s.map_eq x]
    exact (s.parametrization x).property
  have hsi : InjOn s.map Sphere := by
    intro x hx y hy hxy
    rw [s.map_eq ⟨x,hx⟩,s.map_eq ⟨y,hy⟩] at hxy
    exact congrArg Subtype.val (s.parametrization.injective (Subtype.ext hxy))
  let q : E → V3 := fun x => if hx : x ∈ P.boundary ℝ then
    s.parametrization.symm ⟨g x,hPS ⟨x,hx,rfl⟩⟩ else 0
  have abR (x : P.boundary ℝ) :
      q x = (s.parametrization.symm ⟨g x,hPS ⟨x,x.property,rfl⟩⟩ : V3) := by
    simp only [q,dif_pos x.property]
  have hqS : MapsTo q (P.boundary ℝ) Sphere := by
    intro x hx
    rw [abR ⟨x,hx⟩]
    exact (s.parametrization.symm ⟨g x,hPS ⟨x,hx,rfl⟩⟩).property
  have hvalue (x : E) (hx : x ∈ P.boundary ℝ) : s.map (q x) = g x := by
    rw [abR ⟨x,hx⟩,s.map_eq]
    exact congrArg Subtype.val (s.parametrization.apply_symm_apply ⟨g x,hPS ⟨x,hx,rfl⟩⟩)
  have aVd : Qt q (P.boundary ℝ) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have h := continuous_subtype_val.comp (s.parametrization.symm.continuous.comp
      (hg.continuousOn.domRestrict.subtype_mk (fun x => hPS ⟨x,x.property,rfl⟩)))
    convert h using 1
    funext x
    exact abR x
  let A := P.aSn hP
  have hA := P.bew hP
  have hAs : A.space = P.boundary ℝ := P.a69 hP
  have hq : fF q (P.boundary ℝ) := by
    rw [←hAs]
    apply s.afd.a4T he hsi A hA
      (aVd.mono hAs.subset) (fun _ hx => hqS (hAs.subset hx))
    exact (hAs.symm ▸ hg).congr (fun x hx => (hvalue x (hAs.subset hx)).symm)
  have hqi : InjOn q (P.boundary ℝ) := by
    intro x hx y hy hxy
    apply hgi hx hy
    rw [←hvalue x hx,←hvalue y hy,hxy]
  obtain ⟨m,R,hRi,hR,hRr⟩ := P.brO hP hPi hq subset_rfl hqi
  have hRS : R.boundary ℝ ⊆ Sphere := by
    rw [hRr]
    exact image_subset_iff.mpr hqS
  let pole := s.parametrization.symm p
  have bdt : (pole : V3) ∉ R.boundary ℝ := by
    rw [hRr]
    rintro ⟨x,hx,hxp⟩
    apply hp
    refine ⟨x,hx,?_⟩
    rw [←hvalue x hx,hxp,s.map_eq pole]
    exact congrArg Subtype.val (s.parametrization.apply_symm_apply p)
  obtain ⟨K,hK,hKs⟩ := a2d (ι := Fin 3)
  have cW : Sphere = frontier (closedBall (0 : V3) 1) := by
    rw [frontier_closedBall _ one_ne_zero]
  obtain ⟨d0,d1,hd0,hd1,oL,hinter,_⟩ := K.gRk hK
    (isCompact_closedBall (0 : V3) 1) (convex_closedBall _ _)
    ⟨0,ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩
    (hKs.trans cW) (by simp) R hR hRi (hRS.trans cW.subset)
    ⟨pole,cW.subset pole.property⟩ bdt
  refine ⟨m,R,![d0,d1],hRi,hR,?_,oL.trans cW.symm,hinter,?_⟩
  · intro i
    fin_cases i <;> assumption
  · rw [hRr,image_image]
    exact image_congr (fun x hx => hvalue x hx)
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "Q" => sphere (0 : V3) 1
local notation "I" => Icc (0 : ℝ) 1
variable {E X ι : Type*} [Qe E] [Qi ℝ E]
  [FiniteDimensional ℝ E] [Qc X] [T2Space X]
  {e : ι → Qb X V3} {C : Set X}
theorem adW.rtx
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (L : SimplicialComplex ℝ E) (hL : L.faces.Finite) (c : E × ℝ → X)
    (hc : e5 e c (L.space ×ˢ I))
    (hi : Topology.IsEmbedding (fun z : (L.space ×ˢ I : Set (E × ℝ)) => c z))
    {t : ℝ} (ht : t ∈ I)
    (b : adW e C (c '' (L.space ×ˢ {t}))) :
    ∃ qH : Q ≃ₜ L.space, qH.f8 ∧
      ∀ z : Q, c ((qH z : E), t) = b.map z := by
  classical
  obtain ⟨H, anh⟩ := nbx L hL c hc hi ht
  let rb : Q ≃ₜ (c '' (L.space ×ˢ {t}) : Set X) :=
    b.parametrization.aqz sphere_subset_closedBall b.aoY
      (fun x => (b.aBy x).symm)
  let qH : Q ≃ₜ L.space := rb.trans H.symm
  have hvalue (z : Q) : c ((qH z : E), t) = b.map z := by
    rw [← anh]
    change (H (H.symm (rb z)) : X) = b.map z
    rw [H.apply_symm_apply]
    exact (b.map_eq ⟨z, sphere_subset_closedBall z.property⟩).symm
  let q : V3 → E := fun x => if hx : x ∈ Q then qH ⟨x, hx⟩ else 0
  have abR (x : Q) : q x = (qH x : E) := by
    simp only [q, dif_pos x.property]
  have aVd : Qt q Q := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (continuous_subtype_val.comp qH.continuous).congr
      (fun x => (abR x).symm)
  have aMB : MapsTo q Q L.space := by
    intro x hx
    rw [abR ⟨x, hx⟩]
    exact (qH ⟨x, hx⟩).property
  have sO : e5 e (fun z => c (z, t)) L.space :=
    e5.ehO L hL hc ht
  have ab9u : InjOn (fun z => c (z, t)) L.space := by
    intro x hx y hy hxy
    have aqI : (⟨(x, t), ⟨hx, ht⟩⟩ : (L.space ×ˢ I : Set (E × ℝ))) =
        ⟨(y, t), ⟨hy, ht⟩⟩ := hi.injective hxy
    exact congrArg (fun z : (L.space ×ˢ I : Set (E × ℝ)) => z.1.1) aqI
  obtain ⟨K, hK, hKQ⟩ := a2d (ι := Fin 3)
  have hbQ : e5 e b.map Q :=
    hKQ ▸ b.afd.restrict_finite K hK
      (hKQ.subset.trans sphere_subset_closedBall)
  have hcomp : e5 e ((fun z => c (z, t)) ∘ q) Q :=
    hbQ.congr (by
      intro z hz
      change b.map z = c (q z, t)
      rw [abR ⟨z, hz⟩, hvalue])
  have hq := sO.a4T lV ab9u K hK
    (aVd.mono hKQ.subset) (fun _ hx => aMB (hKQ.subset hx))
    (hKQ.symm ▸ hcomp)
  exact ⟨qH, ⟨q, hKQ ▸ hq, fun z => (abR z).symm⟩, hvalue⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "B" => closedBall (0 : V3) 1
local notation "B0" => closedBall (0 : V3) (7 / 8)
local notation "Q" => sphere (0 : V3) 1
local notation "Q0" => sphere (0 : V3) (7 / 8)
variable {X ι : Type*} [Qc X]
  {e : ι → Qb X V3} {C S : Set X}
theorem adW.rtz (b : adW e C S)
    (β : Q ≃ₜ Q0) (A : B0 ≃ₜ B) (hA : A.f8)
    (hAβ : ∀ z : Q, (A ⟨β z, sphere_subset_closedBall (β z).property⟩ : V3) = z)
    (bso : ∀ x : B0, (A x : V3) ∈ Q ↔ (x : V3) ∈ Q0) :
    ∃ f : V3 → X, e5 e f B0 ∧ InjOn f B0 ∧
      f '' B0 = C ∧ (∀ x ∈ B0, f x ∈ S ↔ x ∈ Q0) ∧
      ∀ z : Q, f (β z) = b.map z := by
  obtain ⟨a, ha, axv⟩ := hA
  have aFg : MapsTo a B0 B := by
    intro x hx
    rw [← axv ⟨x, hx⟩]
    exact (A ⟨x, hx⟩).property
  let f : V3 → X := b.map ∘ a
  have hvalue (x : B0) : f x = (b.parametrization (A x) : X) := by
    change b.map (a x) = _
    rw [← axv x, b.map_eq]
  have ab9v := ha
  obtain ⟨K, hK, hKB, _⟩ := ab9v
  have hf : e5 e f B0 := by
    have h := b.afd.afH K hK
      (hKB.symm ▸ ha) (fun _ hx => aFg (hKB.subset hx))
    exact hKB ▸ h
  have hi : InjOn f B0 := by
    intro x hx y hy hxy
    rw [hvalue ⟨x, hx⟩, hvalue ⟨y, hy⟩] at hxy
    exact congrArg Subtype.val (A.injective (b.parametrization.injective (Subtype.ext hxy)))
  have himage : f '' B0 = C := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [hvalue ⟨z, hz⟩]
      exact (b.parametrization (A ⟨z, hz⟩)).property
    · intro hx
      let z : B0 := A.symm (b.parametrization.symm ⟨x, hx⟩)
      refine ⟨z, z.property, ?_⟩
      rw [hvalue z]
      change (b.parametrization (A (A.symm (b.parametrization.symm ⟨x, hx⟩))) : X) = x
      rw [A.apply_symm_apply, b.parametrization.apply_symm_apply]
  refine ⟨f, hf, hi, himage, ?_, ?_⟩
  · intro x hx
    rw [hvalue ⟨x, hx⟩]
    exact (b.aBy (A ⟨x, hx⟩)).trans (bso ⟨x, hx⟩)
  · intro z
    rw [hvalue ⟨β z, sphere_subset_closedBall (β z).property⟩]
    have hAz : A ⟨β z, sphere_subset_closedBall (β z).property⟩ =
        ⟨z, sphere_subset_closedBall z.property⟩ := Subtype.ext (hAβ z)
    rw [hAz]
    exact (b.map_eq ⟨z, sphere_subset_closedBall z.property⟩).symm
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
open Classical in
theorem j3.i1n
    {X ι : Type*} [Qc X] [T2Space X]
    {e : ι → Qb X V3} {R U : Set X}
    (he : j3 e R) (hR : Qh R) (hne : (interior R).Nonempty)
    (hU : IsOpen U) (hBU : frontier R ⊆ U) :
    ∃ (s : Finset R) (L : SimplicialComplex ℝ (s → ℝ × V3))
      (HB : L.space ≃ₜ frontier R) (c : (s → ℝ × V3) × ℝ → X),
      L.faces.Finite ∧ e5 e c (L.space ×ˢ Icc (0 : ℝ) 1) ∧
      Topology.IsEmbedding
        (fun z : (L.space ×ˢ Icc (0 : ℝ) 1 : Set ((s → ℝ × V3) × ℝ)) => c z) ∧
      MapsTo c (L.space ×ˢ Icc (0 : ℝ) 1) R ∧
      (∀ x : L.space, c ((x : s → ℝ × V3), 0) = HB x) ∧
      (∀ z : (L.space ×ˢ Icc (0 : ℝ) 1 : Set ((s → ℝ × V3) × ℝ)),
        c z ∈ frontier R ↔ (z : (s → ℝ × V3) × ℝ).2 = 0) ∧
      ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 / 2 ∧
        MapsTo c (L.space ×ˢ Icc 0 delta) U ∧
        ∀ eps : ℝ, 0 < eps → eps ≤ delta →
          IsOpen ((Subtype.val : R → X) ⁻¹' (c '' (L.space ×ˢ Ico 0 eps))) := by
  obtain ⟨D, _, hDR, ⟨b⟩⟩ := he.iRl hne
  exact gQ6 hR he
    (hDR.trans interior_subset) b hU hBU
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
theorem rqo
    {X E : Type*} [Qc X] [Qc E]
    {C : Set X} {K : Set E} (H : C ≃ₜ K) (F : X → E) (g : E → C)
    (hHF : ∀ x : C, (H x : E) = F x)
    (hg : ∀ z : K, (g z : X) = (H.symm z : X))
    {j : V2 → X} (hDC : MapsTo j D C) (u : E → V2)
    (hu : ∀ z : D, u (F (j z)) = (z : V2))
    {x : E} (hx : x ∈ F '' (j '' D)) :
    u x ∈ D ∧ j (u x) = (g x : X) := by
  obtain ⟨y, ⟨z, hz, rfl⟩, rfl⟩ := hx
  have huz : u (F (j z)) = z := hu ⟨z, hz⟩
  refine ⟨huz.symm ▸ hz, ?_⟩
  rw [huz]
  let zC : C := ⟨j z, hDC hz⟩
  have h := hg (H zC)
  rw [H.symm_apply_apply, hHF] at h
  exact h.symm
end PoincareMT.aY
end
section
open Set Metric Geometry SignType
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
theorem ab1q
    {X ι : Type*} [Qc X]
    {e : ι → Qb X V3} {R : Set X}
    (he : j3 e R) {j : V2 → X}
    (hj : e5 e j D)
    (hemb : Topology.IsEmbedding (fun z : D => j z))
    (hDR : MapsTo j D R)
    (kZ : ∀ z : D, j z ∈ frontier R ↔ (z : V2) ∈ Q) :
    ∃ (E : D → Qb X C3) (w : D → ℝ),
      (∀ z,
        j z ∈ (E z).source ∧ E z (j z) = 0 ∧
        (∀ i,
          k7 ((e i).symm.trans (E z)) ((e i).symm.trans (E z)).source ∧
          k7 ((E z).symm.trans (e i)) ((E z).symm.trans (e i)).source) ∧
        (((E z).source ⊆ interior R ∧
          ∀ x ∈ (E z).source, x ∈ j '' D ↔ (E z x).2 = 0) ∨
         ((∀ x ∈ (E z).source, x ∈ R ↔ 0 ≤ (E z x).1.1) ∧
          ∀ x ∈ (E z).source, x ∈ j '' D ↔ 0 ≤ (E z x).1.1 ∧ (E z x).2 = 0)) ∧
        w z ≠ 0) ∧
      ∀ i k (z : D), j z ∈ (E i).source ∩ (E k).source →
        ∃ V : Set R, IsOpen V ∧ (⟨j z, hDR z.property⟩ : R) ∈ V ∧
          MapsTo (Subtype.val : R → X) V ((E i).source ∩ (E k).source) ∧
          EqOn (fun y : R => sign (w i * (E i (y : X)).2))
            (fun y : R => sign (w k * (E k (y : X)).2)) V := by
  classical
  obtain ⟨H, q, a, hH, hac, ha⟩ :=
    ab1r he hj hemb hDR kZ
  let B (i : D) : Set D := {z | (z, (0 : ℝ)) ∈ (q i).source}
  have hB (i : D) : IsOpen (B i) :=
    (q i).open_source.preimage (continuous_id.prodMk continuous_const)
  have hchoose (i : D) : ∃ O : Set X,
      IsOpen O ∧ j i ∈ O ∧ O ⊆ (H i).source ∧
      ∀ z : D, j z ∈ O → z ∈ B i ∧ a i z = a i i := by
    obtain ⟨hpoint, _, _, _, _, c7e, _, _, _, _⟩ := hH i
    exact hemb.ab1s (hB i) (hac i)
      c7e (H i).open_source hpoint
  choose O hO hiO hOH hconst using hchoose
  let E (i : D) := (H i).restr (O i)
  let w (i : D) := amA.dHV (a i i)
  have hsource (i : D) : (E i).source = O i := by
    change ((H i).restr (O i)).source = O i
    rw [(H i).restr_source' _ (hO i)]
    exact inter_eq_right.mpr (hOH i)
  have bai (i : D) : (E i).source ⊆ (H i).source := by
    rw [hsource]
    exact hOH i
  refine ⟨E, w, ?_, ?_⟩
  · intro z
    obtain ⟨_, _, hzero, lV, oq, _, _, _, _, _⟩ := hH z
    refine ⟨?_, hzero, ?_, ?_, amA.kcH (a z z)⟩
    · rw [hsource]
      exact hiO z
    · intro i
      constructor
      · change k7 ((e i).symm.trans (H z)) _
        exact (lV i).1.mono ((e i).symm.trans (E z)).open_source
          (fun _ hv => ⟨hv.1, bai z hv.2⟩)
      · change k7 ((H z).symm.trans (e i)) _
        exact (lV i).2.mono ((E z).symm.trans (e i)).open_source
          (fun _ hv => ⟨hv.1.1, hv.2⟩)
    · rcases oq with hi | hb
      · exact Or.inl ⟨fun _ hx => hi.1 (bai z hx),
          fun x hx => hi.2 x (bai z hx)⟩
      · exact Or.inr ⟨fun x hx => hb.1 x (bai z hx),
          fun x hx => hb.2 x (bai z hx)⟩
  · intro i k z hz
    have hzi : z ∈ B i ∧ a i z = a i i :=
      hconst i z (by simpa only [hsource] using hz.1)
    have hzk : z ∈ B k ∧ a k z = a k k :=
      hconst k z (by simpa only [hsource] using hz.2)
    have hs := ha i k z hzi.1 hzk.1
    rw [hzi.2, hzk.2] at hs
    obtain ⟨_, _, _, _, _, _, _, ab1t, ab1u, _⟩ := hH i
    obtain ⟨_, _, _, _, _, _, _, _, ab1v, _⟩ := hH k
    obtain ⟨V, hV, hzV, _, hsign⟩ := hs.ab1w
      (fun y : R => (H i (y : X)).2) (fun y : R => (H k (y : X)).2)
      ab1u ab1v
    have hbase : q i (z, 0) = (⟨j z, hDR z.property⟩ : R) :=
      Subtype.ext (ab1t z hzi.1)
    rw [hbase] at hzV
    refine ⟨V ∩ (Subtype.val : R → X) ⁻¹' ((E i).source ∩ (E k).source),
      hV.inter (((E i).open_source.inter (E k).open_source).preimage
        continuous_subtype_val), ⟨hzV, hz⟩, fun _ hy => hy.2, ?_⟩
    intro y hy
    exact hsign hy.1
end PoincareMT.aY
end
section
open Set Geometry amA
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
theorem m72
    {X ι : Type*} [Qc X]
    {e : ι → Qb X V3} {N O A B : Set X}
    (he : j3 e N) (hO : IsClosed O) (hA : IsClosed A) (hB : IsClosed B)
    (cW : frontier N = O ∪ (A ∪ B)) (hdis : Disjoint A B)
    (aij : ∀ P ∈ ({A, B} : Set (Set X)), ∀ x ∈ P ∩ O,
      ∃ (G : Qb X V3) (psi lambda : V3 →ᴬ[ℝ] ℝ) (w v : V3),
        psi.contLinear w = 1 ∧ psi.contLinear v = 0 ∧ lambda.contLinear v = 1 ∧
        x ∈ G.source ∧
        (∀ y ∈ G.source, y ∈ N ↔ 0 ≤ psi (G y)) ∧
        (∀ y ∈ G.source, y ∈ P ↔ psi (G y) = 0 ∧ lambda (G y) ≤ 0)) :
    ∃ hSN : A ∪ B ⊆ N,
      ∀ x : ↥(A ∪ B),
        ∃ c : Qb (↥(A ∪ B) × Ico (0 : ℝ) 1) N,
          aeM x ∈ c.source ∧
            ∀ y, aeM y ∈ c.source → c (aeM y) = Set.inclusion hSN y := by
  have hSF : A ∪ B ⊆ frontier N := by
    intro x hx
    rw [cW]
    exact Or.inr hx
  have hSN : A ∪ B ⊆ N := hSF.trans he.closed.frontier_subset
  refine ⟨hSN, ?_⟩
  have lW (P Q : Set X) (hPQ : P ∪ Q = A ∪ B) (hQ : IsClosed Q)
      (hPd : Disjoint P Q) (hP : P ∈ ({A, B} : Set (Set X)))
      (x : ↥(A ∪ B)) (hxP : (x : X) ∈ P) (xQ : (x : X) ∈ O) :
      ∃ c : Qb (↥(A ∪ B) × Ico (0 : ℝ) 1) N,
        aeM x ∈ c.source ∧
          ∀ y, aeM y ∈ c.source → c (aeM y) = Set.inclusion hSN y := by
    obtain ⟨G, psi, lambda, w, v, hpw, hpv, hlv, hxG, hN, abVf⟩ :=
      aij P hP x ⟨hxP, xQ⟩
    let G' := G.restr Qᶜ
    have hsource : G'.source = G.source ∩ Qᶜ := G.restr_source' Qᶜ hQ.isOpen_compl
    have gcQ : (x : X) ∈ G'.source := by
      rw [hsource]
      exact ⟨hxG, fun hxQ => Set.disjoint_left.mp hPd hxP hxQ⟩
    apply abVg hSN G' psi lambda w v hpw hpv hlv
      (fun y hy => hN y ((hsource ▸ hy).1)) _ x gcQ
    intro y hy
    have hy' := hsource ▸ hy
    change y ∈ A ∪ B ↔ psi (G y) = 0 ∧ lambda (G y) ≤ 0
    rw [← hPQ, mem_union, abVf y hy'.1]
    exact or_iff_left hy'.2
  intro x
  by_cases xQ : (x : X) ∈ O
  · rcases x.property with hxA | hxB
    · exact lW A B rfl hB hdis (by simp) x hxA xQ
    · exact lW B A (union_comm B A) hA hdis.symm (by simp) x hxB xQ
  · obtain ⟨ell, v, G, hv, hxG, _, _, kF⟩ := he.halfspace x (hSF x.property)
    have hell : ell.toAffineMap.linear ≠ 0 := by
      intro h
      have hval : ell.toAffineMap.linear v = 1 := hv
      rw [h] at hval
      norm_num at hval
    obtain ⟨T, hT⟩ := ell.m03
      (F := Fin 2 → ℝ) v hv (by simp)
    let G' := (G.restr Oᶜ).transHomeomorph T
    have hsource : G'.source = G.source ∩ Oᶜ := G.restr_source' Oᶜ hO.isOpen_compl
    have gcQ : (x : X) ∈ G'.source := by
      rw [hsource]
      exact ⟨hxG, xQ⟩
    apply gWb G' hSN _ _ x gcQ
    · intro y hy
      have hy' := hsource ▸ hy
      change y ∈ A ∪ B ↔ (T (G y)).2 = 0
      rw [hT]
      have hpair := ((G.aN7 ell hell kF).apply_mem_iff
        hy'.1).symm
      rw [cW] at hpair
      exact (or_iff_right hy'.2).symm.trans hpair
    · intro y hy
      change y ∈ N ↔ 0 ≤ (T (G y)).2
      rw [hT]
      exact kF y ((hsource ▸ hy).1)
end PoincareMT.aY.acr
end
