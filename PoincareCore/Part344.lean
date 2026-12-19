/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part333
import PoincareCore.Part335
import PoincareCore.Part336
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => NormedAddCommGroup
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
open Set Filter MeasureTheory Metric
open scoped Manifold ContDiff Topology ENNReal
open Poincare.Analysis.Sobolev.Weak
noncomputable section
namespace PoincareMT.q6
private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Jet (n : ℕ) := E (3 * n)
private abbrev aXT (n : ℕ) := E n × E n
private abbrev Base (n : ℕ) := aW × E n
private abbrev Point (n : ℕ) := Base n × aXT n
local instance aeYN {F : Type*}
    [Qb F] [NormedSpace ℝ F] :
    Qb (F →L[ℝ] F →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance aeYO {F : Type*}
    [Qb F] [NormedSpace ℝ F] :
    NormedSpace ℝ (F →L[ℝ] F →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance jetWeakSystemMixedNormedGroup {n : ℕ} :
    Qb (aXT n →L[ℝ] E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance aeYP {n : ℕ} :
    NormedSpace ℝ (aXT n →L[ℝ] E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem nWV
    {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} {b : M} {alpha : ℝ}
    {u : aW → E n} {V : Fin 2 → aW → E n} {center : aW} {R : ℝ}
    (S : aRJ g b alpha u V center R)
    (G : bB4 u V center R) (H : dM6 u V center G.radius)
    {r : ℝ} (hr : 0 < r) (hrH : r < H.radius / 2)
    {F : (aW × Jet n) → ℝ}
    (hF : ContDiffOn ℝ 1 F
      {z | ajH (0 : Fin 3) z.2 ∈ (extChartAt (𝓡 n) b).target}) :
    MemLp (fun x => F (x, a3Z u x)) 2
        (volume.restrict (ball center (H.radius / 2))) ∧
      ∀ k : Fin 2,
        MemLp (fun x => fderiv ℝ F (x, a3Z u x)
          (EuclideanSpace.single k 1, bp6 V G.k8 k x)) 2
          (volume.restrict (ball center (H.radius / 2))) ∧
        aaK k
          (fun x => fderiv ℝ F (x, a3Z u x)
            (EuclideanSpace.single k 1, bp6 V G.k8 k x))
          (fun x => F (x, a3Z u x)) (ball center r) := by
  let rho := H.radius / 2
  let : IsFiniteMeasure (volume.restrict (ball center (H.radius / 2))) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
      (measure_ball_lt_top : volume (ball center (H.radius / 2)) < ⊤)⟩
  let U (x : aW) := (x, a3Z u x)
  let O : Set (aW × Jet n) :=
    {z | ajH (0 : Fin 3) z.2 ∈ (extChartAt (𝓡 n) b).target}
  let K := U '' closedBall center rho
  obtain ⟨hJ, _, hW, hw⟩ := jiJ G H
  have hU : ContinuousOn U (closedBall center rho) := continuousOn_id.prodMk hJ
  have hO : IsOpen O := (isOpen_extChartAt_target b).preimage
    ((ajH (0 : Fin 3)).continuous.comp continuous_snd)
  have atx : rho < R := (half_lt_self H.radius_pos).trans (H.bgR.trans G.bgR)
  have hmap : MapsTo U (closedBall center rho) O := by
    intro x hx
    change ajH (0 : Fin 3) (a3Z u x) ∈ (extChartAt (𝓡 n) b).target
    rw [dxV]
    exact S.b9b (closedBall_subset_closedBall atx.le hx)
  have hK : IsCompact K := (isCompact_closedBall center rho).image_of_continuousOn hU
  have hKO : K ⊆ O := by
    rintro _ ⟨x, hx, rfl⟩
    exact hmap hx
  have hfc : ContinuousOn (fun x => F (U x)) (closedBall center rho) :=
    hF.continuousOn.comp hU hmap
  have fEG : ContinuousOn (fun x => fderiv ℝ F (U x)) (closedBall center rho) :=
    (hF.continuousOn_fderiv_of_isOpen hO (by norm_num)).comp hU hmap
  refine ⟨bxA hfc, fun k => ⟨?_, ?_⟩⟩
  · exact (ContinuousLinearMap.apply ℝ ℝ (E := aW × Jet n)).memLp_of_bilin
      (p := 2) (q := ⊤) 2 (memLp_prod_iff.mpr ⟨memLp_const _, hW k⟩)
        (bxA fEG)
  · exact nTt hr hrH (bxA hJ) hW hw
      hO hK hKO (fun x hx => mem_image_of_mem U hx) hF k
theorem jiM {n : ℕ} {P : Type*}
    [Qb P] [NormedSpace ℝ P]
    {F : Point n → P →L[ℝ] ℝ} {z : aW × Jet n}
    (hF : DifferentiableAt ℝ F (aVr z)) (v : P)
    (w : aW × Jet n) :
    fderiv ℝ (fun y => F (aVr y) v) z w =
      fderiv ℝ F (aVr z) (aVr w) v := by
  have hp := (@en5 n).differentiable (by simp) z
  have hd := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp z
    (hF.hasFDerivAt.comp z hp.hasFDerivAt)
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    sUy] using congrArg (fun L => L w) hd.fderiv
theorem sUz
    {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} {b : M} {alpha : ℝ}
    {u : aW → E n} {V : Fin 2 → aW → E n} {center : aW} {R : ℝ}
    (S : aRJ g b alpha u V center R) (ha : 1 ≤ alpha)
    (G : bB4 u V center R) (H : dM6 u V center G.radius)
    {r : ℝ} (hr : 0 < r) (hrH : r < H.radius / 2)
    (a : Fin (3 * n)) {phi : aW → ℝ} (hp : ContDiff ℝ ∞ phi)
    (hc : HasCompactSupport phi) (hs : tsupport phi ⊆ ball center r) :
    (∫ x in ball center r, ∑ i : Fin 2,
      (cYy g b alpha).asX (x, a3Z u x)
        (bp6 V G.k8 0 x, bp6 V G.k8 1 x)
        (aVq a i) * fderiv ℝ phi x (EuclideanSpace.single i 1)) =
      ∫ x in ball center r, (cYy g b alpha).source
        (x, a3Z u x)
        (bp6 V G.k8 0 x, bp6 V G.k8 1 x)
        (EuclideanSpace.single a 1) * phi x := by
  classical
  let rho := H.radius / 2
  let J := a3Z u
  let W := bp6 V G.k8
  let U (x : aW) := (x, J x)
  let F (a : Fin n) (i : Fin 2) (z : aW × Jet n) :=
    fEM g b alpha (aVr z) (aVq a i)
  let B (a : Fin n) (z : aW × Jet n) :=
    fEN g b alpha (aVr z) (EuclideanSpace.single a 1)
  let DF (a : Fin n) (k i : Fin 2) (x : aW) :=
    fderiv ℝ (F a i) (U x) (EuclideanSpace.single k 1, W k x)
  let DB (a : Fin n) (k : Fin 2) (x : aW) :=
    fderiv ℝ (B a) (U x) (EuclideanSpace.single k 1, W k x)
  let O : Set (aW × Jet n) :=
    {z | ajH (0 : Fin 3) z.2 ∈ (extChartAt (𝓡 n) b).target}
  have hFs (a : Fin n) (i : Fin 2) : ContDiffOn ℝ 1 (F a i) O := by
    intro z hz
    have hf := (fEO g b alpha (aVr z) hz).1
    exact (((hf.comp z en5.contDiffAt).clm_apply
      contDiffAt_const).of_le (by simp)).contDiffWithinAt
  have hBs (a : Fin n) : ContDiffOn ℝ 1 (B a) O := by
    intro z hz
    have hf := (fEO g b alpha (aVr z) hz).2
    exact (((hf.comp z en5.contDiffAt).clm_apply
      contDiffAt_const).of_le (by simp)).contDiffWithinAt
  have hFd (a : Fin n) (i : Fin 2) := nWV S G H hr hrH (hFs a i)
  have hBd (a : Fin n) := nWV S G H hr hrH (hBs a)
  have g9R : r < H.radius := hrH.trans (half_lt_self H.radius_pos)
  have hrG : r < G.radius := g9R.trans H.bgR
  have hrR : r < R := hrG.trans G.bgR
  let mu := volume.restrict (ball center r)
  let : IsFiniteMeasure mu := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  have hmu : mu ≤ volume.restrict (ball center rho) :=
    Measure.restrict_mono (ball_subset_ball hrH.le) le_rfl
  have hcol (i : Fin 2) : ∀ᵐ x ∂mu, fderiv ℝ u x (EuclideanSpace.single i 1) = V i x :=
    ae_restrict_of_ae_restrict_of_subset (ball_subset_ball g9R.le) (H.jiL i)
  have hsym (i j : Fin 2) : ∀ᵐ x ∂mu, G.k8 i j x = G.k8 j i x :=
    ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hrG.le) (G.nWA i j)
  have hpoint : ∀ᵐ x ∂mu,
      aVr (U x) = ((x, u x), (V 0 x, V 1 x)) := by
    filter_upwards [hcol 0, hcol 1] with x h0 h1
    dsimp only [U, J, aVr]
    have hd0 : ajH (1 : Fin 3) (a3Z u x) =
        fderiv ℝ u x (EuclideanSpace.single 0 1) := by
      simpa using fEH u (0 : Fin 2) x
    have hd1 : ajH (2 : Fin 3) (a3Z u x) =
        fderiv ℝ u x (EuclideanSpace.single 1 1) := by
      simpa using fEH u (1 : Fin 2) x
    rw [dxV, hd0, hd1]
    rw [h0, h1]
  have bBY (a : Fin n) (i : Fin 2) : ∀ᵐ x ∂mu, F a i (U x) = S.asX a i x := by
    filter_upwards [hpoint] with x hx
    dsimp only [F]
    rw [hx]
    change aZp g b alpha (x, u x) (V 0 x, V 1 x) _ = _
    rw [S.jiB]
    fin_cases i <;> simp [aVq]
  have gnz (a : Fin n) : ∀ᵐ x ∂mu, B a (U x) = S.bHV a x := by
    filter_upwards [hpoint] with x hx
    dsimp only [B]
    rw [hx]
    change bsB g b alpha (x, u x) (V 0 x, V 1 x) _ = _
    rw [S.kM6]
    simp
  have heq (a : Fin n) (psi : aW → ℝ) (aad : ContDiff ℝ ∞ psi)
      (hpc : HasCompactSupport psi) (hps : tsupport psi ⊆ ball center r) :
      (∫ x in ball center r, ∑ i : Fin 2,
        F a i (U x) * fderiv ℝ psi x (EuclideanSpace.single i 1)) =
        ∫ x in ball center r, B a (U x) * psi x := by
    have he := S.gnq ha hrR.le a aad hpc hps
    have he' : (∫ x in ball center r, ∑ i : Fin 2,
        S.asX a i x * fderiv ℝ psi x (EuclideanSpace.single i 1)) =
        ∫ x in ball center r, S.bHV a x * psi x := by
      rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
      convert he using 1 <;> congr 1 <;> funext x <;>
        by_cases hx : x ∈ ball center r <;> simp [hx]
    calc
      _ = ∫ x in ball center r, ∑ i : Fin 2,
          S.asX a i x * fderiv ℝ psi x (EuclideanSpace.single i 1) := by
        apply integral_congr_ae
        filter_upwards [ae_all_iff.mpr (bBY a)] with x hx
        simp only [hx]
      _ = _ := he'
      _ = _ := integral_congr_ae ((gnz a).mono fun x hx => by rw [hx])
  have bzV (a : Fin n) (i : Fin 2) : IntegrableOn (fun x => F a i (U x)) (ball center r) :=
    ((hFd a i).1.mono_measure hmu).integrable (by norm_num)
  have kNl (a : Fin n) (k i : Fin 2) : IntegrableOn (DF a k i) (ball center r) :=
    (((hFd a i).2 k).1.mono_measure hmu).integrable (by norm_num)
  obtain ⟨⟨j, a⟩, rfl⟩ := (finProdFinEquiv : Fin 3 × Fin n ≃ Fin (3 * n)).surjective a
  cases j using Fin.cases with
  | zero =>
    have hleft : ∀ᵐ x ∂mu, ∀ i : Fin 2,
        (cYy g b alpha).asX (U x) (W 0 x, W 1 x)
          (aVq (finProdFinEquiv ((0 : Fin 3), a)) i) = F a i (U x) := by
      filter_upwards [hpoint] with x hx i
      apply sUA
      rw [hx]
      exact Prod.ext (faJ V G.k8 0 x)
        (faJ V G.k8 1 x)
    calc
      _ = ∫ x in ball center r, ∑ i : Fin 2,
          F a i (U x) * fderiv ℝ phi x (EuclideanSpace.single i 1) :=
        integral_congr_ae (hleft.mono fun x hx => by
          dsimp only [U, J, W] at hx
          simp only [U, J, hx])
      _ = ∫ x in ball center r, B a (U x) * phi x := heq a phi hp hc hs
      _ = _ := integral_congr_ae (Eventually.of_forall fun x => by
        rw [show (cYy g b alpha).source (U x) (W 0 x, W 1 x)
          (EuclideanSpace.single (finProdFinEquiv ((0 : Fin 3), a)) 1) = B a (U x) from
            sUB g b alpha (U x) (W 0 x, W 1 x) a])
  | succ k =>
    have hdir : ∀ᵐ x ∂mu,
        aVr (EuclideanSpace.single k 1, W k x) =
          ((EuclideanSpace.single k 1, ajH k.succ (J x)),
            ((ajH k.succ).prodMap (ajH k.succ)) (W 0 x, W 1 x)) := by
      filter_upwards [hcol k, hsym 0 k, hsym 1 k] with x hk h0 h1
      dsimp only [aVr, W, J]
      have hd0 : ajH (1 : Fin 3) (bp6 V G.k8 k x) =
          G.k8 0 k x := by
        simpa using faK V G.k8 k (0 : Fin 2) x
      have hd1 : ajH (2 : Fin 3) (bp6 V G.k8 k x) =
          G.k8 1 k x := by
        simpa using faK V G.k8 k (1 : Fin 2) x
      rw [faJ, hd0, hd1, fEH]
      change ((EuclideanSpace.single k (1 : ℝ), V k x), (G.k8 0 k x, G.k8 1 k x)) =
        ((EuclideanSpace.single k 1, fderiv ℝ u x (EuclideanSpace.single k 1)),
          (ajH k.succ (bp6 V G.k8 0 x),
            ajH k.succ (bp6 V G.k8 1 x)))
      rw [faK, faK, hk, h0, h1]
    have hleft (i : Fin 2) : ∀ᵐ x ∂mu,
        (cYy g b alpha).asX (U x) (W 0 x, W 1 x)
          (aVq (finProdFinEquiv (k.succ, a)) i) = DF a k i x := by
      filter_upwards [hdir, ae_restrict_mem measurableSet_ball] with x hx hxr
      have hy : ajH (0 : Fin 3) (J x) ∈ (extChartAt (𝓡 n) b).target := by
        rw [dxV]
        exact S.b9b (ball_subset_closedBall (ball_subset_ball hrR.le hxr))
      change g9X g b alpha (U x) (W 0 x, W 1 x) _ = _
      rw [sUC g b alpha _ _ hy]
      dsimp only [DF, F]
      have hh := (fEO g b alpha
        (aVr (U x)) hy).1.differentiableAt (by simp)
      rw [jiM hh, hx]
    have hright : ∀ᵐ x ∂mu,
        (cYy g b alpha).source (U x) (W 0 x, W 1 x)
          (EuclideanSpace.single (finProdFinEquiv (k.succ, a)) 1) = DB a k x := by
      filter_upwards [hdir, ae_restrict_mem measurableSet_ball] with x hx hxr
      have hy : ajH (0 : Fin 3) (J x) ∈ (extChartAt (𝓡 n) b).target := by
        rw [dxV]
        exact S.b9b (ball_subset_closedBall (ball_subset_ball hrR.le hxr))
      change g9Y g b alpha (U x) (W 0 x, W 1 x) _ = _
      rw [sUD]
      dsimp only [DB, B]
      have hh := (fEO g b alpha
        (aVr (U x)) hy).2.differentiableAt (by simp)
      rw [jiM hh, hx]
    calc
      _ = ∫ x in ball center r, ∑ i : Fin 2,
          DF a k i x * fderiv ℝ phi x (EuclideanSpace.single i 1) := by
        apply integral_congr_ae
        filter_upwards [ae_all_iff.mpr hleft] with x hx
        dsimp only [U, J, W] at hx
        simp only [hx]
      _ = ∫ x in ball center r, DB a k x * phi x :=
        nWB k (bzV a) (kNl a k)
          (fun i => ((hFd a i).2 k).2) ((hBd a).2 k).2 (heq a) hp hc hs
      _ = _ := integral_congr_ae (hright.mono fun x hx => by rw [hx])
theorem sT4
    {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} {b : M} {alpha : ℝ}
    {u : aW → E n} {V : Fin 2 → aW → E n} {center : aW} {R : ℝ}
    (S : aRJ g b alpha u V center R) (ha : 1 ≤ alpha)
    (G : bB4 u V center R) (H : dM6 u V center G.radius) :
    ∃ r, 0 < r ∧ r < H.radius / 2 ∧
      ∃ T : bsC
        (a3Z u) (bp6 V G.k8) center r,
        T.asX = (cYy g b alpha).asX ∧
          T.source = (cYy g b alpha).source := by
  let J := a3Z u
  let W := bp6 V G.k8
  let rho := H.radius / 2
  have jD : 0 < rho := half_pos H.radius_pos
  obtain ⟨hJ, _, hW, hw⟩ := jiJ G H
  let O : Set (Jet n) := {y | ajH (0 : Fin 3) y ∈ (extChartAt (𝓡 n) b).target}
  have hO : IsOpen O := (isOpen_extChartAt_target b).preimage (ajH (0 : Fin 3)).continuous
  have hcenter : J center ∈ O := by
    change ajH (0 : Fin 3) (a3Z u center) ∈ (extChartAt (𝓡 n) b).target
    rw [dxV]
    exact S.b9b (mem_closedBall_self S.radius_pos.le)
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.mp hO (J center) hcenter
  let delta := d / 2
  have hdelta : 0 < delta := half_pos hd
  have hclosed : closedBall (J center) delta ⊆ O :=
    (closedBall_subset_ball (half_lt_self hd)).trans hball
  let K := ajH (0 : Fin 3) '' closedBall (J center) delta
  have hK : IsCompact K :=
    (isCompact_closedBall (J center) delta).image (ajH (0 : Fin 3)).continuous
  have aHh : K ⊆ (extChartAt (𝓡 n) b).target := by
    rintro _ ⟨y, hy, rfl⟩
    exact hclosed hy
  obtain ⟨kappa, _, aaS, _, _, _, d7⟩ := cOI g b hK aHh
  have gnA : ContinuousAt J center := hJ.continuousAt (closedBall_mem_nhds center jD)
  obtain ⟨s, hs, hJs⟩ := Metric.continuousAt_iff.mp gnA (delta / 2) (half_pos hdelta)
  let r := min (rho / 2) (s / 2)
  have hr : 0 < r := lt_min (half_pos jD) (half_pos hs)
  have a2A : r < rho := (min_le_left _ _).trans_lt (half_lt_self jD)
  have hrs : r < s := (min_le_right _ _).trans_lt (half_lt_self hs)
  have hrange : MapsTo J (closedBall center r) (ball (J center) (delta / 2)) := by
    intro x hx
    exact mem_ball.mpr (hJs ((mem_closedBall.mp hx).trans_lt hrs))
  have hcols (i : Fin 2) : MemLp (W i) 2 (volume.restrict (ball center r)) :=
    (hW i).mono_measure (Measure.restrict_mono (ball_subset_ball a2A.le) le_rfl)
  have aaj (i : Fin 2) (a : Fin (3 * n)) :
      aaK i (fun x => W i x a) (fun x => J x a) (ball center r) :=
    (hw i a).restrict isOpen_ball (ball_subset_ball a2A.le)
  let C := cYy g b alpha
  have hsmooth (z : aW × Jet n)
      (hz : z ∈ closedBall center r ×ˢ closedBall (J center) delta) :=
    nWW g b alpha z (hclosed hz.2)
  have atg (z : aW × Jet n)
      (hz : z ∈ closedBall center r ×ˢ closedBall (J center) delta) (q : aXT (3 * n)) :
      (2 * kappa) * ‖q‖ ^ 2 ≤ C.principal z q q := by
    apply kNr (by positivity)
    intro v
    exact nWX g b ha z.1
      (ajH (0 : Fin 3) z.2) aaS
      (d7 _ (mem_image_of_mem _ hz.2)) (aVr z).2 v
  obtain ⟨T, hF, hB⟩ := nWD C hr hdelta (by positivity : 0 < 2 * kappa)
    (hJ.mono (closedBall_subset_closedBall a2A.le)) hcols aaj hrange
    (fun z hz => (hsmooth z hz).1.of_le (by simp))
    (fun z hz => (hsmooth z hz).2.1.of_le (by simp))
    (fun z hz => (hsmooth z hz).2.2.1.of_le (by simp))
    (fun z hz => (hsmooth z hz).2.2.2.of_le (by simp)) atg
    (fun a phi hp hc hs => sUz S ha G H hr a2A a hp hc hs)
  exact ⟨r, hr, a2A, T, hF, hB⟩
end PoincareMT.q6
end
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.af4.Closing
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
local notation "IP" => ModelWithCorners.prod (𝓡 1) 𝓘(Real, Real)
open ahp
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : Qa E2 S2}
private theorem qxr
    {h : S2 → Real} (hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ h)
    {b : Real} {q : S2} (hq : h q < b)
    (hreg : ∀ x, h x = b → mfderiv (𝓡 2) 𝓘(Real, Real) h x ≠ 0) :
    closure (connectedComponentIn (h ⁻¹' Iio b) q) =
      connectedComponentIn (h ⁻¹' Iic b) q := by
  let : LocallyConnectedSpace S2 := ChartedSpace.locallyConnectedSpace E2 S2
  have heq := Poincare.Topology.qw3
    (O := univ) isOpen_univ hh.continuous.continuousOn (mem_univ q) hq
    (subset_univ _) (fun x _ hxb => Or.inr (by
      simpa only [hxb] using
        Poincare.Geometry.Manifold.kF9 hh isOpen_univ
          (mem_univ x) (hreg x hxb)))
  simpa only [univ_inter] using heq.symm
theorem qxs
    (data : ayn M P p e) (i : Fin 3) :
    let H : S2 → Real := fun q => inner Real (M.v : E3)
      (data.toalJ.aa7 q)
    ∃ h : S2 → Real, ∃ b : Real, ∃ q : S2, ∃ C : OpenPartialHomeomorph E2 S2,
      ((h = H ∧ b = data.ends.adT) ∨
        (h = -H ∧ b = -data.ends.adM)) ∧
      ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ h ∧
      q ∈ data.am9 i '' closedBall (0 : E2) 1 ∧ h q < b ∧
      (∀ x ∈ sphere (0 : E2) 1, h (data.am9 i x) = b) ∧
      (∀ x ∈ data.am9 i '' closedBall (0 : E2) 1,
        mfderiv (𝓡 2) 𝓘(Real, Real) h x = 0 → x = q) ∧
      data.am9 i '' closedBall (0 : E2) 1 =
        closure (connectedComponentIn (h ⁻¹' Iio b) (data.aZa i)) ∧
      (∀ x, h x = b → mfderiv (𝓡 2) 𝓘(Real, Real) h x ≠ 0) ∧
      0 ∈ C.source ∧ C 0 = q ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ C C.source ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ C.symm C.target ∧
      ∀ x ∈ C.source, h (C x) = h q + ‖x‖^2 := by
  let H : S2 → Real := fun q => inner Real (M.v : E3)
    (data.toalJ.aa7 q)
  have hH : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ H :=
    (innerSL Real (M.v : E3)).contMDiff.comp
      (data.toalJ.aa7.contMDiff.comp contMDiff_coe_sphere)
  have hab : data.ends.adT ≤ data.ends.adM := by
    rw [data.bYi, data.bYj]
    linarith [data.aIP]
  obtain ⟨q, hqK, hqc, C, hC0, hCq, hC, hCi, hcases⟩ :=
    zOC data i
  have huniq : ∀ x ∈ data.am9 i '' closedBall (0 : E2) 1,
      mfderiv (𝓡 2) 𝓘(Real, Real) H x = 0 → x = q := by
    obtain ⟨r, hr, hru⟩ := qw5 data i
    intro x hx hc
    exact (hru x ⟨data.cir i ▸ hx, hc⟩).trans (hru q ⟨hqK, hqc⟩).symm
  have hqD : q ∈ data.am9 i '' closedBall (0 : E2) 1 := data.cir i ▸ hqK
  rcases hcases with ⟨hlo, zF⟩ | ⟨hhi, zF⟩
  · have hcomp := (f3V data i).resolve_right (by
      rintro ⟨_, heq⟩
      have hle : data.ends.adM ≤ H q :=
        connectedComponentIn_subset (H ⁻¹' Ici data.ends.adM) (data.aZa i) (heq ▸ hqK)
      exact (hlo.not_ge (hab.trans hle)))
    have fq := (f3U data i).resolve_right
      (fun hx => (not_lt_of_ge (hcomp.1.le.trans hab)) hx.1)
    have l7 : ∀ x, H x = data.ends.adT →
        mfderiv (𝓡 2) 𝓘(Real, Real) H x ≠ 0 :=
      fun x hx => iI5 data x (Or.inl hx)
    refine ⟨H, data.ends.adT, q, C, Or.inl ⟨rfl, rfl⟩, hH,
      hqD, hlo, fq.2, huniq, ?_, l7, hC0, hCq, hC, hCi, zF⟩
    rw [data.cir, hcomp.2, qxr hH hcomp.1 l7]
  · have hcomp := (f3V data i).resolve_left (by
      rintro ⟨_, heq⟩
      have hle : H q ≤ data.ends.adT :=
        connectedComponentIn_subset (H ⁻¹' Iic data.ends.adT) (data.aZa i) (heq ▸ hqK)
      exact hhi.not_ge (hle.trans hab))
    have fq := (f3U data i).resolve_left
      (fun hx => (not_lt_of_ge (hab.trans hcomp.1.le)) hx.1)
    have l7 : ∀ x, (-H) x = -data.ends.adM →
        mfderiv (𝓡 2) 𝓘(Real, Real) (-H) x ≠ 0 := by
      intro x hx
      rw [mfderiv_neg]
      exact neg_ne_zero.mpr (iI5 data x (Or.inr (neg_injective hx)))
    refine ⟨-H, -data.ends.adM, q, C, Or.inr ⟨rfl, rfl⟩, hH.neg,
      hqD, neg_lt_neg hhi, (fun x hx => congrArg Neg.neg (fq.2 x hx)),
      ?_, ?_, l7, hC0, hCq, hC, hCi, ?_⟩
    · intro x hx hc
      exact huniq x hx (by simpa only [mfderiv_neg, neg_eq_zero] using hc)
    · rw [data.cir, hcomp.2]
      have heq := qxr (h := -H) hH.neg
        (neg_lt_neg hcomp.1) l7
      simpa only [preimage, mem_Ici, mem_Iic, Pi.neg_apply, neg_le_neg_iff, H] using heq.symm
    · intro x hx
      change -H (C x) = -H q + ‖x‖^2
      have heq : H (C x) = H q - ‖x‖^2 := zF x hx
      rw [heq]
      ring
theorem zOD
    {h : S2 → Real} (hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ h)
    (d : Qa E2 S2) (hds : closedBall 0 1 ⊆ d.source)
    {q : S2} (hq : q ∈ d '' closedBall 0 1) {b : Real} (hqb : h q < b)
    (fq : ∀ x ∈ sphere (0 : E2) 1, h (d x) = b)
    (hunique : ∀ x ∈ d '' closedBall 0 1,
      mfderiv (𝓡 2) 𝓘(Real, Real) h x = 0 → x = q)
    (C : Qa E2 S2) {r : Real} (hr : 0 < r)
    (hCs : closedBall (0 : E2) r ⊆ C.source)
    (zF : ∀ x ∈ C.source, h (C x) = h q + ‖x‖^2)
    (hcb : h q + r^2 < b)
    (F : Qa (S1 × Real) S2) {δ : Real} (hδ : 0 < δ)
    (ju : ∀ z t, t ∈ Ioo (h q + r^2 - δ) (b + δ) → h (F (z, t)) = t)
    (sW : F '' (univ ×ˢ Icc (h q + r^2) b) =
      (d '' closedBall 0 1) \ (C '' ball (0 : E2) r)) :
    range (fun z : S1 => F (z, b)) = d '' sphere (0 : E2) 1 ∧
      ∀ z t, t ∈ Ico (h q + r^2) b → F (z, t) ∈ d '' ball (0 : E2) 1 := by
  obtain ⟨_, _, _, hinterior⟩ :=
    eAs hh d hds hq hqb fq hunique
  have hmem (z : S1) (t : Real) (ht : t ∈ Icc (h q + r^2) b) :
      F (z, t) ∈ d '' closedBall (0 : E2) 1 := by
    have hx := mem_image_of_mem F (show (z, t) ∈ univ ×ˢ Icc (h q + r^2) b from
      ⟨mem_univ _, ht⟩)
    rw [sW] at hx
    exact hx.1
  constructor
  · apply subset_antisymm
    · rintro _ ⟨z, rfl⟩
      obtain ⟨x, hx, hxe⟩ := hmem z b ⟨hcb.le, le_rfl⟩
      refine ⟨x, ?_, hxe⟩
      apply mem_sphere_zero_iff_norm.mpr
      apply le_antisymm (mem_closedBall_zero_iff.mp hx)
      by_contra hnot
      have hxb := mem_ball_zero_iff.mpr (lt_of_not_ge hnot)
      have hlt := hinterior _ (mem_image_of_mem d hxb)
      rw [hxe, ju z b ⟨by linarith, by linarith⟩] at hlt
      exact lt_irrefl _ hlt
    · rintro y ⟨x, hx, rfl⟩
      have hnot : d x ∉ C '' ball (0 : E2) r := by
        rintro ⟨u, hu, hue⟩
        have hlt : ‖u‖^2 < r^2 := (sq_lt_sq₀ (norm_nonneg u) hr.le).mpr
          (mem_ball_zero_iff.mp hu)
        have heq := zF u (hCs (ball_subset_closedBall hu))
        rw [hue, fq x hx] at heq
        linarith
      have hdx : d x ∈ F '' (univ ×ˢ Icc (h q + r^2) b) := by
        rw [sW]
        exact ⟨mem_image_of_mem d (sphere_subset_closedBall hx), hnot⟩
      obtain ⟨⟨z, t⟩, ⟨_, ht⟩, hzt⟩ := hdx
      have htb : t = b := by
        have heq := ju z t ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rw [hzt, fq x hx] at heq
        exact heq.symm
      exact ⟨z, htb ▸ hzt⟩
  · intro z t ht
    obtain ⟨x, hx, hxe⟩ := hmem z t ⟨ht.1, ht.2.le⟩
    refine ⟨x, ?_, hxe⟩
    apply mem_ball_zero_iff.mpr
    apply lt_of_le_of_ne (mem_closedBall_zero_iff.mp hx)
    intro heq
    have hxb := mem_sphere_zero_iff_norm.mpr heq
    have hhx := fq x hxb
    rw [hxe, ju z t ⟨by linarith [ht.1], by linarith [ht.2]⟩] at hhx
    exact ht.2.ne hhx
theorem qxt
    (data : ayn M P p e) (i : Fin 3) :
    let H : S2 → Real := fun q => inner Real (M.v : E3)
      (data.toalJ.aa7 q)
    ∃ h : S2 → Real, ∃ b : Real, ∃ q : S2, ∃ C : OpenPartialHomeomorph E2 S2,
      ((h = H ∧ b = data.ends.adT) ∨
        (h = -H ∧ b = -data.ends.adM)) ∧
      ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ h ∧
      q ∈ data.am9 i '' closedBall (0 : E2) 1 ∧ h q < b ∧
      (∀ x ∈ sphere (0 : E2) 1, h (data.am9 i x) = b) ∧
      (∀ x ∈ data.am9 i '' closedBall (0 : E2) 1,
        mfderiv (𝓡 2) 𝓘(Real, Real) h x = 0 → x = q) ∧
      data.am9 i '' closedBall (0 : E2) 1 =
        closure (connectedComponentIn (h ⁻¹' Iio b) (data.aZa i)) ∧
      (∀ x, h x = b → mfderiv (𝓡 2) 𝓘(Real, Real) h x ≠ 0) ∧
      0 ∈ C.source ∧ C 0 = q ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ C C.source ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ C.symm C.target ∧
      (∀ x ∈ C.source, h (C x) = h q + ‖x‖^2) ∧
      ∃ R : Real, 0 < R ∧ h q + R^2 < b ∧ closedBall (0 : E2) R ⊆ C.source ∧
        ∀ r ∈ Ioc (0 : Real) R, ∃ δ : Real, 0 < δ ∧
          ∃ F : OpenPartialHomeomorph (S1 × Real) S2,
            F.source = univ ×ˢ Ioo (h q + r^2 - δ) (b + δ) ∧
            ContMDiffOn IP (𝓡 2) ∞ F F.source ∧
            ContMDiffOn (𝓡 2) IP ∞ F.symm F.target ∧
            (∀ z t, t ∈ Ioo (h q + r^2 - δ) (b + δ) → h (F (z, t)) = t) ∧
            range (fun z : S1 => F (z, h q + r^2)) = C '' sphere (0 : E2) r ∧
            F '' (univ ×ˢ Icc (h q + r^2) b) =
              (data.am9 i '' closedBall 0 1) \ (C '' ball (0 : E2) r) ∧
            data.am9 i '' closedBall (0 : E2) 1 =
              C '' closedBall (0 : E2) r ∪ F '' (univ ×ˢ Icc (h q + r^2) b) ∧
            range (fun z : S1 => F (z, b)) = data.am9 i '' sphere (0 : E2) 1 ∧
            ∀ z t, t ∈ Ioo (b - δ) b → F (z, t) ∈ data.am9 i '' ball (0 : E2) 1 := by
  obtain ⟨h, b, q, C, aAg, hh, hq, hqb, fq, hunique, xO,
      l7, hC0, hCq, hC, hCi, zF⟩ := qxs data i
  refine ⟨h, b, q, C, aAg, hh, hq, hqb, fq, hunique, xO,
    l7, hC0, hCq, hC, hCi, zF, ?_⟩
  obtain ⟨R, hR, hRb, hRs, acg⟩ := qxp hh
    (data.am9 i) (data.cvS i) hq hqb fq hunique
    (data.aZa i) xO l7 C hC0 hCq zF
  refine ⟨R, hR, hRb, hRs, ?_⟩
  intro r hr
  obtain ⟨δ, hδ, F, hFs, hF, hFi, ju, acR, sW, hcover⟩ := acg r hr
  have hcb : h q + r^2 < b := by
    have hsq := (sq_le_sq₀ hr.1.le hR.le).mpr hr.2
    linarith
  obtain ⟨htop, abH⟩ := zOD hh (data.am9 i)
    (data.cvS i) hq hqb fq hunique C hr.1
    ((closedBall_subset_closedBall hr.2).trans hRs) zF hcb F hδ ju sW
  let ε := min δ (b - (h q + r^2))
  have hε : 0 < ε := lt_min hδ (sub_pos.mpr hcb)
  have hεδ : ε ≤ δ := min_le_left _ _
  have afvF : ε ≤ b - (h q + r^2) := min_le_right _ _
  let U : Set (S1 × Real) := univ ×ˢ Ioo (h q + r^2 - ε) (b + ε)
  have hUs : U ⊆ F.source := by
    rintro ⟨z, t⟩ ⟨_, ht⟩
    rw [hFs]
    exact ⟨mem_univ _, by linarith [ht.1], by linarith [ht.2]⟩
  let F' := F.restrOpen U (isOpen_univ.prod isOpen_Ioo)
  refine ⟨ε, hε, F', inter_eq_right.mpr hUs,
    hF.mono inter_subset_left, hFi.mono inter_subset_left, ?_, acR, sW, hcover, htop, ?_⟩
  · intro z t ht
    exact ju z t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · intro z t ht
    exact abH z t ⟨by linarith [ht.1], ht.2⟩
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.akl.Terminal
open ahp
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : Qa E2 S2}
theorem mqA (d : alJ M P p e)
    (s : eYr d) (i : Fin 2) :
    Icc (d.a i) (d.b i) ×ˢ Icc (-d.delta) d.delta ⊆ (d.strips i).source := by
  intro z hz
  rw [s.source_eq]
  have hdw := s.iHw.trans s.j5Z
  exact ⟨⟨by linarith [hz.1.1, s.anr], by linarith [hz.1.2, s.anr]⟩,
    ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
theorem qp0 (d : alJ M P p e)
    (s : eYr d) (i : Fin 2) (z : Real × Real) (hz : z ∈ (d.strips i).source) :
    bjE d (g (d.strips i z)) 2 = z.2 := by
  rw [f25, s.height i z hz]
  ring
theorem qp1 (d : alJ M P p e)
    (s : eYr d) (i : Fin 2) (x : Real) (hx : x ∈ Icc (d.a i) (d.b i))
    (t : Real) (ht : t ∈ Icc (-d.delta) d.delta) :
    cKS d (bjE d (g (d.strips i (x, t)))) =
      bjE d (g (d.strips i (x, 0))) +
        t • (EuclideanSpace.single 2 1 : E3) := by
  rw [eYs, s.flattening i t
    ⟨by linarith [ht.1, s.iHw], ht.2.trans s.iHw.le⟩ x hx,
    zzm]
def j50 (d : alJ M P p e) : Set E2 :=
  ⋃ i, (fun x => Saddle.toE2 (bjE d (g (d.strips i (x, 0))))) ''
    Icc (d.a i) (d.b i)
private theorem de2 {y : E3} {t : Real} (hy : y 2 = t) :
    Saddle.toE3 (Saddle.toE2 y) t = y := by
  ext i
  fin_cases i <;> simp [Saddle.toE2, Saddle.toE3, hy]
private theorem zzn (y : E3) (t : Real) :
    Saddle.toE2 (y + t • (EuclideanSpace.single 2 1 : E3)) = Saddle.toE2 y := by
  ext i
  fin_cases i <;> simp [Saddle.toE2, PiLp.add_apply, PiLp.smul_apply]
theorem zzo
    (d : alJ M P p e) (s : eYr d)
    (t : Real) (ht : t ∈ Icc (-d.delta) d.delta) :
    range (fun q => cKS d (bjE d (g q))) ∩
        {y : E3 | y 2 = t} =
      ((fun q => cKS d (bjE d (g q))) ''
        (e '' aiU d.r) ∩ {y : E3 | y 2 = t}) ∪
      Saddle.slice (j50 d) t := by
  let F : S2 → E3 := fun q => cKS d (bjE d (g q))
  have bph (q) : F q 2 = inner Real (M.v : E3) (g q) - inner Real (M.v : E3) (g p) := by
    dsimp only [F]
    rw [mqB, f25]
  have htrace (i : Fin 2) (x : Real) (hx : x ∈ Icc (d.a i) (d.b i)) :
      F (d.strips i (x, t)) = Saddle.toE3
        (Saddle.toE2 (bjE d (g (d.strips i (x, 0))))) t := by
    have hz := qp0 d s i (x, t)
      (mqA d s i ⟨hx, ht⟩)
    have hFz : F (d.strips i (x, t)) 2 = t := by
      dsimp only [F]
      rw [mqB]
      exact hz
    have r8 : Saddle.toE2 (F (d.strips i (x, t))) =
        Saddle.toE2 (bjE d (g (d.strips i (x, 0)))) := by
      dsimp only [F]
      rw [qp1 d s i x hx t ht, zzn]
    rw [← r8]
    exact (de2 hFz).symm
  ext y
  constructor
  · rintro ⟨⟨q, rfl⟩, hqt⟩
    have a9a : inner Real (M.v : E3) (g q) = inner Real (M.v : E3) (g p) + t := by
      change F q 2 = t at hqt
      rw [bph] at hqt
      linarith
    have bGH : q ∈ (fun q => inner Real (M.v : E3) (g q)) ⁻¹'
        Icc (inner Real (M.v : E3) (g p) - s.cUn)
          (inner Real (M.v : E3) (g p) + s.cUn) := by
      change inner Real (M.v : E3) (g p) - s.cUn ≤ inner Real (M.v : E3) (g q) ∧
        inner Real (M.v : E3) (g q) ≤ inner Real (M.v : E3) (g p) + s.cUn
      rw [a9a]
      constructor <;> linarith [ht.1, ht.2, s.iHw]
    rcases s.rE_cover bGH with amm | aa9
    · exact Or.inl ⟨mem_image_of_mem F amm, hqt⟩
    · obtain ⟨i, ⟨x, u⟩, ⟨hx, hu⟩, heq⟩ := mem_iUnion.mp aa9
      have hut : u = t := by
        have hsrc : (x, u) ∈ (d.strips i).source := by
          rw [s.source_eq]
          exact ⟨⟨by linarith [hx.1, s.anr], by linarith [hx.2, s.anr]⟩,
            ⟨by linarith [hu.1, s.j5Z],
              by linarith [hu.2, s.j5Z]⟩⟩
        have hh := s.height i (x, u) hsrc
        rw [heq, a9a] at hh
        linarith
      subst u
      apply Or.inr
      change F q ∈ Saddle.slice (j50 d) t
      rw [← heq, htrace i x hx]
      refine ⟨?_, rfl⟩
      change Saddle.toE2 (bjE d (g (d.strips i (x, 0)))) ∈ j50 d
      exact mem_iUnion.mpr ⟨i, x, hx, rfl⟩
  · intro hy
    rcases hy with ⟨⟨q, _, rfl⟩, hz⟩ | hz
    · exact ⟨mem_range_self q, hz⟩
    · obtain ⟨i, u, hu, heq⟩ := mem_iUnion.mp hz.1
      change Saddle.toE2 (bjE d (g (d.strips i (u, 0)))) = Saddle.toE2 y at heq
      refine ⟨⟨d.strips i (u, t), (htrace i u hu).trans ?_⟩, hz.2⟩
      rw [heq]
      exact de2 hz.2
end Poincare.Manifold.kG.akl.Terminal
end
end
