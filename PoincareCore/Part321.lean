/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part312
import PoincareCore.Part315
local notation:max "Qa" => NormedAddCommGroup
local notation:max "Qb" => EuclideanSpace
local notation:max "Qc" => NormedSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [TopologicalSpace X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} (p : zH G T τ₁ τ₂ x y)
  (b : G.jN.index)
  (lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
    G.jN.wA b)
private noncomputable local instance cIM :
    Qa (Qb ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance cA5 :
    Qc ℝ (Qb ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private noncomputable local instance c1t :
    Qa
      (Qb ℝ (Fin n) →L[ℝ] Qb ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance cA6 :
    Qc ℝ
      (Qb ℝ (Fin n) →L[ℝ] Qb ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem oZq (j5 : aaM.{u} n)
    {U : Set G.Point} (hlift : ContMDiffOn (gI n) (gI n) ∞ lift U)
    (hright : ∀ q ∈ U, (G.jN.cylinder b).tol9 (lift q) = q)
    {a c : ℝ} (ha : 0 < a) (hac : a < c) (hAa : τ₁ ≤ a) (hcB : c ≤ τ₂)
    (hsrc : ∀ s ∈ Icc a c, p.curve s ∈ U) :
    let v := fun s => (lift (p.curve s)).2.val
    ContinuousOn v (Icc a c) ∧ (∀ s ∈ Ioo a c, HasDerivAt v (deriv v s) s) ∧
      MemLp (deriv v) 2 (volume.restrict (Icc a c)) := by
  let C := Icc a c
  let θ := fun s => (lift (p.curve s)).1
  let u := fun s => (lift (p.curve s)).2
  let v := fun s => (u s).val
  let x₀ := u a
  let B := fun s => Real.sqrt s • Proofs.M11.bTp
    (G.jN.metric b).metric x₀ ((θ s).val, (u s).val)
  have hsub : C ⊆ Icc τ₁ τ₂ := Icc_subset_Icc hAa hcB
  have cgJ : Ioo a c ⊆ Ioo τ₁ τ₂ := Ioo_subset_Ioo hAa hcB
  have hL := hlift.continuousOn.comp (p.bqM.mono hsub) hsrc
  have hθ : ContinuousOn (fun s => (θ s).val) C :=
    continuous_subtype_val.comp_continuousOn hL.fst
  have hv : ContinuousOn v C := continuous_subtype_val.comp_continuousOn hL.snd
  have csX := (hlift.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp
    (p.a2Y.mono cgJ) (fun s hs => hsrc s (Ioo_subset_Icc_self hs))
  have hu : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓡 n) 1 u (Ioo a c) :=
    fun s hs => (csX s hs).snd
  have hval : ContMDiff (𝓡 n) (𝓡 n) 1
      (Subtype.val : G.jN.wA b → EuclideanSpace ℝ (Fin n)) := contMDiff_subtype_val
  have dmI : ContDiffOn ℝ 1 v (Ioo a c) := (hval.comp_contMDiffOn hu).contDiffOn
  have hB : ContinuousOn B C := by
    apply Real.continuous_sqrt.continuousOn.smul
    apply (Proofs.M11.dCs (G.jN.metric b).metric
      (G.jN.interval b).domain (G.jN.metric b).smooth x₀).continuousOn.comp
        (hθ.prodMk hv)
    intro s _
    refine ⟨(θ s).property, ?_⟩
    change (u s).val ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x₀).target
    rw [(G.jN.wA b).dov]
    exact (u s).property
  have hpos : ∀ s ∈ C, ∀ w : EuclideanSpace ℝ (Fin n), w ≠ 0 → 0 < B s w w := by
    intro s hs w hw
    dsimp only [B]
    rw [smul_apply, smul_apply, smul_eq_mul, dSa]
    exact mul_pos (Real.sqrt_pos.mpr (ha.trans_le hs.1))
      (((G.jN.metric b).metric (θ s).val).pos (u s) w hw)
  have zQ := (oZr p j5).mono_set
    (show uIcc a c ⊆ uIcc τ₁ τ₂ by
      rw [uIcc_of_le hac.le, uIcc_of_le p.ad4.le]
      exact hsub)
  have apV : IntervalIntegrable (fun s => B s (deriv v s) (deriv v s)) volume a c := by
    apply zQ.congr_uIoo
    intro s hs
    rw [uIoo_of_le hac.le] at hs
    have hbase : p.curve =ᶠ[𝓝 s]
        (fun t => (G.jN.cylinder b).tol9 (θ t, u t)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
      exact (hright _ (hsrc t (Ioo_subset_Icc_self ht))).symm
    have htime := ((csX s hs).contMDiffAt (isOpen_Ioo.mem_nhds hs)).fst.mdifferentiableAt
      (by simp)
    have oD := ((hu s hs).contMDiffAt (isOpen_Ioo.mem_nhds hs)).mdifferentiableAt (by simp)
    have hpoint : (G.jN.cylinder b).tol9 (θ s, u s) = p.curve s :=
      hright _ (hsrc s (Ioo_subset_Icc_self hs))
    have z8 := d86 (G := G) hbase
    rw [iiv b θ u htime oD, aD5,
      ← eQK p (cgJ hs), hpoint] at z8
    have aOh := mul_left_cancel₀ (Real.sqrt_pos.mpr (ha.trans hs.1)).ne' z8
    have heq := add_left_cancel aOh
    dsimp only [B, v]
    rw [smul_apply, smul_apply, smul_eq_mul, dSa]
    exact congrArg (fun k : ℝ => Real.sqrt s * k) heq
  refine ⟨hv, ?_, oZs hac.le B hB hpos
    (deriv v) (aestronglyMeasurable_deriv _ _) apV⟩
  intro s hs
  exact ((dmI s hs).contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt
    (by simp) |>.hasDerivAt
end PoincareMT.k6
end
section
open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal
open Poincare.Analysis.Sobolev.Weak
noncomputable section
namespace PoincareMT.q6
private abbrev E (m : ℕ) := Qb ℝ (Fin m)
private abbrev aXT (m : ℕ) := E m × E m
private abbrev Base (m : ℕ) := aW × E m
local instance aeYH {F : Type*}
    [Qa F] [Qc ℝ F] :
    Qa (F →L[ℝ] F →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance aeYI {F : Type*}
    [Qa F] [Qc ℝ F] :
    Qc ℝ (F →L[ℝ] F →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance aeYJ {m : ℕ} :
    Qa (aXT m →L[ℝ] E m →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance aeYK {m : ℕ} :
    Qc ℝ (aXT m →L[ℝ] E m →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem sUn
    {P F : Type*} [Qa P] [Qc ℝ P]
    [Qa F] [Qc ℝ F] {K : Set P}
    (hK : IsCompact K) (hconv : Convex ℝ K) {f : P → F}
    (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f x) :
    ∃ C : ℝ, 0 < C ∧ (∀ x ∈ K, ‖f x‖ ≤ C) ∧
      ∀ x ∈ K, ∀ y ∈ K, ‖f y - f x‖ ≤ C * ‖y - x‖ := by
  obtain ⟨C0, hC0⟩ := hK.exists_bound_of_continuousOn
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
  obtain ⟨C1, hC1⟩ := hK.exists_bound_of_continuousOn
    (fun x hx => ((hf x hx).continuousAt_fderiv (by norm_num)).continuousWithinAt)
  let C := 1 + |C0| + |C1|
  have hC : 0 < C := by dsimp [C]; positivity
  have h0 : C0 ≤ C := by dsimp [C]; linarith [le_abs_self C0, abs_nonneg C1]
  have h1 : C1 ≤ C := by dsimp [C]; linarith [le_abs_self C1, abs_nonneg C0]
  refine ⟨C, hC, fun x hx => (hC0 x hx).trans h0, fun x hx y hy => ?_⟩
  exact Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hf z hz).differentiableAt (by norm_num))
    (fun z hz => (hC1 z hz).trans h1) hconv hx hy
theorem sUo {m : ℕ} {center : aW} {R : ℝ}
    {F : aW → aXT m →L[ℝ] ℝ} {B : aW → E m →L[ℝ] ℝ}
    (hF : MemLp F 2 (volume.restrict (ball center R)))
    (hB : MemLp B 2 (volume.restrict (ball center R)))
    (heq : ∀ (a : Fin m) (phi : aW → ℝ),
      ContDiff ℝ ∞ phi → HasCompactSupport phi → tsupport phi ⊆ ball center R →
      (∫ x in ball center R, ∑ i : Fin 2,
        F x (aVq a i) * fderiv ℝ phi x (EuclideanSpace.single i 1)) =
        ∫ x in ball center R, B x (EuclideanSpace.single a 1) * phi x)
    {phi : aW → E m} (hp : ContDiff ℝ ∞ phi) (hc : HasCompactSupport phi)
    (hs : tsupport phi ⊆ ball center R) :
    (∫ x in ball center R, F x (fderiv ℝ phi x (EuclideanSpace.single 0 1),
      fderiv ℝ phi x (EuclideanSpace.single 1 1))) =
      ∫ x in ball center R, B x (phi x) := by
  classical
  let p (a : Fin m) (x : aW) := phi x a
  have hp' (a : Fin m) : ContDiff ℝ ∞ (p a) := by
    change ContDiff ℝ ∞ ((EuclideanSpace.proj (𝕜 := ℝ) a) ∘ phi)
    exact (EuclideanSpace.proj a).contDiff.comp hp
  have hc' (a : Fin m) : HasCompactSupport (p a) :=
    hc.comp_left (EuclideanSpace.proj a).map_zero
  have hs' (a : Fin m) : tsupport (p a) ⊆ ball center R :=
    (tsupport_comp_subset (g := EuclideanSpace.proj a) (map_zero _) phi).trans hs
  have hd (a : Fin m) (i : Fin 2) (x : aW) :
      fderiv ℝ (p a) x (EuclideanSpace.single i 1) =
        fderiv ℝ phi x (EuclideanSpace.single i 1) a := by
    exact congrArg (fun L => L (EuclideanSpace.single i 1))
      (((EuclideanSpace.proj a).hasFDerivAt.comp x
        (hp.differentiable (by simp) x).hasFDerivAt).fderiv)
  have hFI (a : Fin m) (i : Fin 2) : IntegrableOn
      (fun x => F x (aVq a i) *
        fderiv ℝ (p a) x (EuclideanSpace.single i 1)) (ball center R) := by
    have hv : MemLp (fun x => fderiv ℝ (p a) x (EuclideanSpace.single i 1)) 2
        (volume.restrict (ball center R)) :=
      bxA (((hp' a).continuous_fderiv (by simp)).clm_apply continuous_const
        |>.continuousOn)
    exact memLp_one_iff_integrable.mp
      (hv.mul' ((ContinuousLinearMap.apply ℝ ℝ (aVq a i)).comp_memLp' hF))
  have hBI (a : Fin m) : IntegrableOn
      (fun x => B x (EuclideanSpace.single a 1) * p a x) (ball center R) := by
    have hv : MemLp (p a) 2 (volume.restrict (ball center R)) :=
      bxA (hp' a).continuous.continuousOn
    exact memLp_one_iff_integrable.mp (hv.mul'
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single a (1 : ℝ))).comp_memLp' hB))
  calc
    _ = ∫ x in ball center R, ∑ a : Fin m, ∑ i : Fin 2,
        F x (aVq a i) * fderiv ℝ (p a) x (EuclideanSpace.single i 1) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        simp only [hd]
        exact (jiF (F x)
          (fun i => fderiv ℝ phi x (EuclideanSpace.single i 1))).symm
    _ = ∑ a : Fin m, ∫ x in ball center R, ∑ i : Fin 2,
        F x (aVq a i) * fderiv ℝ (p a) x (EuclideanSpace.single i 1) :=
      integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun i _ => hFI a i))
    _ = ∑ a : Fin m, ∫ x in ball center R, B x (EuclideanSpace.single a 1) * p a x := by
      apply Finset.sum_congr rfl
      intro a _
      exact heq a (p a) (hp' a) (hc' a) (hs' a)
    _ = ∫ x in ball center R, ∑ a : Fin m, B x (EuclideanSpace.single a 1) * p a x :=
      (integral_finsetSum _ (fun a _ => hBI a)).symm
    _ = _ := integral_congr_ae (Eventually.of_forall fun x =>
      g9L (B x) (phi x))
theorem nWD {m : ℕ}
    (C : a8P m) {u : aW → E m}
    {V : Fin 2 → aW → E m} {center : aW} {R delta nu : ℝ}
    (hR : 0 < R) (hdelta : 0 < delta) (hnu : 0 < nu)
    (hu : ContinuousOn u (closedBall center R))
    (hV : ∀ i, MemLp (V i) 2 (volume.restrict (ball center R)))
    (hw : ∀ i a, aaK i (fun x => V i x a) (fun x => u x a)
      (ball center R))
    (hrange : MapsTo u (closedBall center R) (ball (u center) (delta / 2)))
    (hA : ∀ z ∈ closedBall center R ×ˢ closedBall (u center) delta,
      ContDiffAt ℝ 1 C.principal z)
    (hc : ∀ z ∈ closedBall center R ×ˢ closedBall (u center) delta,
      ContDiffAt ℝ 1 C.be5 z)
    (hB : ∀ z ∈ closedBall center R ×ˢ closedBall (u center) delta,
      ContDiffAt ℝ 1 C.boe z)
    (hd : ∀ z ∈ closedBall center R ×ˢ closedBall (u center) delta,
      ContDiffAt ℝ 1 C.bB6 z)
    (atg : ∀ z ∈ closedBall center R ×ˢ closedBall (u center) delta,
      ∀ q, nu * ‖q‖ ^ 2 ≤ C.principal z q q)
    (heq : ∀ (a : Fin m) (phi : aW → ℝ),
      ContDiff ℝ ∞ phi → HasCompactSupport phi → tsupport phi ⊆ ball center R →
      (∫ x in ball center R, ∑ i : Fin 2,
        C.asX (x, u x) (V 0 x, V 1 x) (aVq a i) *
          fderiv ℝ phi x (EuclideanSpace.single i 1)) =
        ∫ x in ball center R,
          C.source (x, u x) (V 0 x, V 1 x) (EuclideanSpace.single a 1) * phi x) :
    ∃ S : bsC u V center R, S.asX = C.asX ∧ S.source = C.source := by
  classical
  let K := closedBall center R ×ˢ closedBall (u center) delta
  let T (z : Base m) := ((C.principal z, C.be5 z),
    (C.boe z, C.bB6 z))
  have hT (z : Base m) (hz : z ∈ K) : ContDiffAt ℝ 1 T z :=
    ((hA z hz).prodMk (hc z hz)).prodMk ((hB z hz).prodMk (hd z hz))
  obtain ⟨L, hL, hval, hlip⟩ := sUn
    ((isCompact_closedBall center R).prod (isCompact_closedBall (u center) delta))
    ((convex_closedBall center R).prod (convex_closedBall (u center) delta)) hT
  have hAv (z : Base m) (hz : z ∈ K) : ‖C.principal z‖ ≤ L :=
    (norm_fst_le (T z).1).trans ((norm_fst_le (T z)).trans (hval z hz))
  have hcv (z : Base m) (hz : z ∈ K) : ‖C.be5 z‖ ≤ L :=
    (norm_snd_le (T z).1).trans ((norm_fst_le (T z)).trans (hval z hz))
  have hBv (z : Base m) (hz : z ∈ K) : ‖C.boe z‖ ≤ L :=
    (norm_fst_le (T z).2).trans ((norm_snd_le (T z)).trans (hval z hz))
  have hdv (z : Base m) (hz : z ∈ K) : ‖C.bB6 z‖ ≤ L :=
    (norm_snd_le (T z).2).trans ((norm_snd_le (T z)).trans (hval z hz))
  have hAl (x : Base m) (hx : x ∈ K) (y : Base m) (hy : y ∈ K) :
      ‖C.principal y - C.principal x‖ ≤ L * ‖y - x‖ :=
    (norm_fst_le (T y - T x).1).trans ((norm_fst_le (T y - T x)).trans (hlip x hx y hy))
  have hcl (x : Base m) (hx : x ∈ K) (y : Base m) (hy : y ∈ K) :
      ‖C.be5 y - C.be5 x‖ ≤ L * ‖y - x‖ :=
    (norm_snd_le (T y - T x).1).trans ((norm_fst_le (T y - T x)).trans (hlip x hx y hy))
  have hBl (x : Base m) (hx : x ∈ K) (y : Base m) (hy : y ∈ K) :
      ‖C.boe y - C.boe x‖ ≤ L * ‖y - x‖ :=
    (norm_fst_le (T y - T x).2).trans ((norm_snd_le (T y - T x)).trans (hlip x hx y hy))
  have hdl (x : Base m) (hx : x ∈ K) (y : Base m) (hy : y ∈ K) :
      ‖C.bB6 y - C.bB6 x‖ ≤ L * ‖y - x‖ :=
    (norm_snd_le (T y - T x).2).trans ((norm_snd_le (T y - T x)).trans (hlip x hx y hy))
  have hbase : MapsTo (fun x => (x, u x)) (closedBall center R) K := by
    intro x hx
    exact ⟨hx, mem_closedBall.mpr ((mem_ball.mp (hrange hx)).le.trans (by linarith))⟩
  have hTc : ContinuousOn (fun x => T (x, u x)) (closedBall center R) :=
    (show ContinuousOn T K from fun z hz => (hT z hz).continuousAt.continuousWithinAt).comp
      (continuousOn_id.prodMk hu) hbase
  let mu := volume.restrict (ball center R)
  have hq : MemLp (fun x => (V 0 x, V 1 x)) 2 mu := memLp_prod_iff.mpr ⟨hV 0, hV 1⟩
  have hFI : MemLp (fun x => C.asX (x, u x) (V 0 x, V 1 x)) 2 mu :=
    ((ContinuousLinearMap.apply ℝ (aXT m →L[ℝ] ℝ) (E := aXT m)).memLp_of_bilin
      (p := 2) (q := ⊤) 2 hq (bxA hTc.fst.fst)).add
        (bxA hTc.fst.snd)
  have hBI : MemLp (fun x => C.source (x, u x) (V 0 x, V 1 x)) 2 mu :=
    ((ContinuousLinearMap.apply ℝ (E m →L[ℝ] ℝ) (E := aXT m)).memLp_of_bilin
      (p := 2) (q := ⊤) 2 hq (bxA hTc.snd.fst)).add
        (bxA hTc.snd.snd)
  have hfg (z : Base m) (q r : aXT m) :
      C.asX z q - C.asX z r = C.principal z (q - r) := by
    simp only [a8P.asX, map_sub]
    abel
  have hbg (z : Base m) (q r : aXT m) :
      C.source z q - C.source z r = C.boe z (q - r) := by
    simp only [a8P.source, map_sub]
    abel
  refine ⟨{
    radius_pos := hR
    a8N := hu
    bHT := bxA hu
    bgN := hV
    aUg := hw
    cky := delta
    nWK := hdelta
    b9b := hrange
    asX := C.asX
    source := C.source
    nu := nu
    constant := 2 * L
    dxT := hnu
    an2 := by positivity
    asX_continuous := ?_
    en7 := ?_
    asX_bound := ?_
    g9M := ?_
    asX_monotone := ?_
    asX_gradient_bound := ?_
    asX_base_bound := ?_
    jiR := ?_
    jiS := ?_
    asX_integrable := ?_
    kNn := ?_
    equation := ?_
  }, rfl, rfl⟩
  · intro z hz
    exact ((((hA z.1 hz.1).continuousAt.comp continuousAt_fst).clm_apply continuousAt_snd).add
      ((hc z.1 hz.1).continuousAt.comp continuousAt_fst)).continuousWithinAt
  · intro z hz
    exact ((((hB z.1 hz.1).continuousAt.comp continuousAt_fst).clm_apply continuousAt_snd).add
      ((hd z.1 hz.1).continuousAt.comp continuousAt_fst)).continuousWithinAt
  · intro z hz q
    have ht := (norm_add_le (C.principal z q) (C.be5 z)).trans
      (add_le_add ((C.principal z).le_opNorm q) (hcv z hz))
    have hm := mul_le_mul_of_nonneg_right (hAv z hz) (norm_nonneg q)
    dsimp only [a8P.asX]
    nlinarith [norm_nonneg q]
  · intro z hz q
    have ht := (norm_add_le (C.boe z q) (C.bB6 z)).trans
      (add_le_add ((C.boe z).le_opNorm q) (hdv z hz))
    have hm := mul_le_mul_of_nonneg_right (hBv z hz) (norm_nonneg q)
    have hq' : 1 + ‖q‖ ≤ 2 * (1 + ‖q‖ ^ 2) := by nlinarith [sq_nonneg (‖q‖ - 1)]
    have hm' := mul_le_mul_of_nonneg_left hq' hL.le
    dsimp only [a8P.source]
    nlinarith
  · intro z hz q r
    rw [hfg]
    exact atg z hz (q - r)
  · intro z hz q r
    rw [hfg]
    exact ((C.principal z).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((hAv z hz).trans (by linarith)) (norm_nonneg _))
  · intro x hx y hy q
    have he : C.asX y q - C.asX x q =
        (C.principal y - C.principal x) q + (C.be5 y - C.be5 x) := by
      simp only [a8P.asX, sub_apply]
      abel
    rw [he]
    have ht := (norm_add_le _ _).trans
      (add_le_add ((C.principal y - C.principal x).le_opNorm q) (hcl x hx y hy))
    have hm := mul_le_mul_of_nonneg_right (hAl x hx y hy) (norm_nonneg q)
    nlinarith [mul_nonneg (norm_nonneg q) (norm_nonneg (y - x)), norm_nonneg (y - x)]
  · intro z hz q r
    rw [hbg]
    have ht := ((C.boe z).le_opNorm (q - r)).trans
      (mul_le_mul_of_nonneg_right (hBv z hz) (norm_nonneg (q - r)))
    exact ht.trans (mul_le_mul_of_nonneg_right
      (by nlinarith [norm_nonneg q, norm_nonneg r]) (norm_nonneg _))
  · intro x hx y hy q
    have he : C.source y q - C.source x q =
        (C.boe y - C.boe x) q +
          (C.bB6 y - C.bB6 x) := by
      simp only [a8P.source, sub_apply]
      abel
    rw [he]
    have ht := (norm_add_le _ _).trans
      (add_le_add ((C.boe y - C.boe x).le_opNorm q) (hdl x hx y hy))
    have hm := mul_le_mul_of_nonneg_right (hBl x hx y hy) (norm_nonneg q)
    have hq' : 1 + ‖q‖ ≤ 2 * (1 + ‖q‖ ^ 2) := by nlinarith [sq_nonneg (‖q‖ - 1)]
    have hm' := mul_le_mul_of_nonneg_left hq' (mul_nonneg hL.le (norm_nonneg (y - x)))
    nlinarith
  · intro phi hp _ _
    have c7M : MemLp (fun x => (fderiv ℝ phi x (EuclideanSpace.single 0 1),
        fderiv ℝ phi x (EuclideanSpace.single 1 1))) 2 mu :=
      bxA
        (((hp.continuous_fderiv (by simp)).clm_apply continuous_const).prodMk
          ((hp.continuous_fderiv (by simp)).clm_apply continuous_const)).continuousOn
    exact memLp_one_iff_integrable.mp
      ((ContinuousLinearMap.apply ℝ ℝ (E := aXT m)).memLp_of_bilin 1 c7M hFI)
  · intro phi hp _ _
    exact memLp_one_iff_integrable.mp
      ((ContinuousLinearMap.apply ℝ ℝ (E := E m)).memLp_of_bilin (p := 2) 1
        (bxA hp.continuous.continuousOn) hBI)
  · intro phi hp hpc hps
    exact sUo hFI hBI heq hp hpc hps
end PoincareMT.q6
end
end
section
open MeasureTheory
open scoped Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface.awe
variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
  [T3Space S] [ChartedSpace Plane S] [IsManifold (𝓡 2) ∞ S] [CompactSpace S]
  (T : awe (M := S))
theorem g88
    {g : RiemannianMetric 2 S} (D : aO g) (hr : T.length < 1) :
    (∫ x, D.aF x ∂g.e6) =
      4 * Real.pi * ((Nat.card (Euler.ali
        T.refinement.coordinates T.refinement.basis) : ℝ) -
          Nat.card (aSA T.refinement.face) + Nat.card T.refinement.Child) := by
  let _ := Fintype.ofFinite (Euler.ali T.refinement.coordinates T.refinement.basis)
  have hv (q : Euler.ali T.refinement.coordinates T.refinement.basis) :
      (∑ i : T.Parent, afF g (T.a7z i)
        (T.refinement.mesh i) q.1) = 2 * Real.pi := by
    rw [← T.cYO]
    exact T.n3b g hr q
  simpa only [hv, sub_self, Finset.sum_const_zero, mul_zero, add_zero] using
    T.s8d D
theorem s6U [ConnectedSpace S]
    {g : RiemannianMetric 2 S} (D : aO g) (hr : T.length < 1) :
    (∫ x, D.aF x ∂g.e6) ≤ 8 * Real.pi := by
  let _ := Fintype.ofFinite (Euler.ali T.refinement.coordinates T.refinement.basis)
  have hv (q : Euler.ali T.refinement.coordinates T.refinement.basis) :
      (∑ i : T.Parent, afF g (T.a7z i)
        (T.refinement.mesh i) q.1) = 2 * Real.pi := by
    rw [← T.cYO]
    exact T.n3b g hr q
  simpa only [hv, sub_self, Finset.sum_const_zero, mul_zero, add_zero] using
    T.s8e D
end PoincareMT.Topology.Surface.awe
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.af4.Closing
private abbrev E2 := Qb Real (Fin 2)
private abbrev E3 := Qb Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
open ahp
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : OpenPartialHomeomorph E2 S2}
theorem qyi
    (data : ayn M P p e) (hg : g ∈ M.tree.leaves) (i : Fin 3) :
    IsCompact (data.toalJ.C i) := by
  have hd : IsCompact (data.aUY i '' closedBall (0 : E2) 1) :=
    (isCompact_closedBall (0 : E2) 1).image_of_continuousOn
      ((data.aUY i).continuousOn.mono (data.dGS i))
  rw [data.ezV] at hd
  exact hd.image ((data.toalJ.flatten.contMDiff.continuous).comp
    (M.tree.bhS hg).contMDiff.continuous)
theorem qyj
    (data : ayn M P p e) (i : Fin 3) :
    IsCompact (data.toalJ.awq i) := by
  have hd : IsCompact (data.am9 i '' closedBall (0 : E2) 1) :=
    (isCompact_closedBall (0 : E2) 1).image_of_continuousOn
      ((data.am9 i).continuousOn.mono (data.cvS i))
  rw [data.cir] at hd
  exact hd.image ((data.toalJ.flatten.contMDiff.continuous).comp
    (data.toalJ.aa7.contMDiff.continuous.comp continuous_subtype_val))
theorem zQC
    (data : ayn M P p e) (hg : g ∈ M.tree.leaves)
    (Φ : Real → Real → Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞)
    (χ : Real → Real) (H : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hH : ∀ y, H y = ayP Φ (χ (y 2)) y)
    (hχ : ∀ z ∈ data.toalJ.I, χ z = 1)
    (apm : ∀ z ∈ data.toalJ.I,
      Φ 1 z '' data.toalJ.A z = data.toalJ.B z)
    (ae0 : ∀ i, ayP Φ 1 ''
      (data.toalJ.C i ∩ data.toalJ.aKX) =
        data.toalJ.awq i ∩ data.toalJ.aqh)
    (i : Fin 3) :
    ∃ N : Set E3, IsOpen N ∧
      data.toalJ.awq i ∩ data.toalJ.aqh ⊆ N ∧
      ∀ j, j ≠ i →
        Disjoint N (H '' data.toalJ.C j) ∧
        Disjoint N (data.toalJ.awq j) := by
  let K : Set E3 := ⋃ j : {j : Fin 3 // j ≠ i},
    (H '' data.toalJ.C j) ∪ data.toalJ.awq j
  have hK : IsClosed K := isClosed_iUnion_of_finite (fun j =>
    (((qyi data hg j).image H.contMDiff.continuous).isClosed).union
      (qyj data j).isClosed)
  refine ⟨Kᶜ, hK.isOpen_compl, ?_, ?_⟩
  · intro z hz hzK
    obtain ⟨j, hj⟩ := mem_iUnion.mp hzK
    rcases hj with hj | hj
    · have zQG : z ∈ H '' data.toalJ.C i :=
        ((iI3 data Φ χ H hH hχ apm ae0 i).symm ▸ hz).1
      exact disjoint_left.mp
        (disjoint_image_of_injective H.injective (data.dWm j.property.symm))
        zQG hj
    · exact disjoint_left.mp (data.de4 j.property.symm) hz.1 hj
  · intro j hji
    constructor
    · apply disjoint_left.mpr
      intro z hzN hzj
      exact hzN (mem_iUnion.mpr ⟨⟨j, hji⟩, Or.inl hzj⟩)
    · apply disjoint_left.mpr
      intro z hzN hzj
      exact hzN (mem_iUnion.mpr ⟨⟨j, hji⟩, Or.inr hzj⟩)
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
