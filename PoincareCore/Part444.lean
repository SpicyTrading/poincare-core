/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Calculus.FDeriv.Affine
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.Data.List.Chain
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Connected.Clopen
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Separation.Connected
import PoincareCore.Part443
local notation:max "Qa" => TopologicalSpace
local notation:max "Qb" => EuclideanSpace
local notation:max "Qc" => MeasurableSpace
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => IsManifold
local notation:max "Qf" => BorelSpace
local notation:max "Qg" => OpenPartialHomeomorph
local notation:max "Qh" => IsCompact
local notation:max "Qi" => Diffeomorph
local notation:max "Qj" => NormedAddCommGroup
local notation:max "Qk" => ContinuousOn
local notation:max "Ql" => Continuous
local notation:max "Qm" => ConnectedSpace
local notation:max "Qn" => ContMDiffOn
local notation:max "Qo" => MDifferentiableAt
local notation:max "Qp" => NormedSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff
open Poincare.Analysis.Sobolev.Weak
namespace PoincareMT
theorem utv {N : ℕ} {R C H beta Lambda lower upper : ℝ}
    (hR : 0 < R) (u : aW → Qb ℝ (Fin N))
    (V : Fin 2 → aW → Qb ℝ (Fin N))
    (hu : MemLp u 2 (volume.restrict (ball (0 : aW) R)))
    (hV : ∀ i, MemLp (V i) 2 (volume.restrict (ball (0 : aW) R)))
    (aaj : ∀ i j, aaK i (fun z => V i z j) (fun z => u z j)
      (ball (0 : aW) R))
    (hsmooth : ContDiffOn ℝ 2 u (ball (0 : aW) R ∩ {z | 0 < z 1}))
    (hc : Qk u (closedBall (0 : aW) (R / 2)))
    (hC : 0 ≤ C) (hH : 0 ≤ H) (aam : 0 < beta) (aA9 : 0 ≤ Lambda)
    (aru : ∀ x ∈ closedBall (0 : aW) (R / 2),
      ∀ z ∈ closedBall (0 : aW) (R / 2), ‖u z - u x‖ ≤ H * dist z x ^ beta)
    (j : Fin N)
    (hzero : ∀ z ∈ closedBall (0 : aW) (R / 2), z 1 = 0 →
      ∀ a : Fin N, a ≠ j → u z a = 0)
    (G : aW → Qb ℝ (Fin N) →L[ℝ] Qb ℝ (Fin N) →L[ℝ] ℝ)
    (jG : 0 < lower) (j4 : 0 ≤ upper)
    (d7 : ∀ z ∈ ball (0 : aW) R ∩ {z | 0 < z 1},
      (∀ v w, G z v w = G z w v) ∧
      (∀ v, lower * ‖v‖ ^ 2 ≤ G z v v) ∧ (∀ v, G z v v ≤ upper * ‖v‖ ^ 2))
    (aD2 : ∀ z ∈ ball (0 : aW) R ∩ {z | 0 < z 1},
      G z (fderiv ℝ u z (EuclideanSpace.single 0 1))
          (fderiv ℝ u z (EuclideanSpace.single 0 1)) =
        G z (fderiv ℝ u z (EuclideanSpace.single 1 1))
          (fderiv ℝ u z (EuclideanSpace.single 1 1)) ∧
      G z (fderiv ℝ u z (EuclideanSpace.single 0 1))
        (fderiv ℝ u z (EuclideanSpace.single 1 1)) = 0)
    (hgrowth : ∀ z ∈ ball (0 : aW) R ∩ {z | 0 < z 1},
      ‖∑ i : Fin 2, fderiv ℝ (fderiv ℝ u) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)‖ ≤
        C * ∑ i : Fin 2, ‖fderiv ℝ u z (EuclideanSpace.single i 1)‖ ^ 2)
    (avF : ∀ x ∈ closedBall (0 : aW) (R / 4),
      ∀ r : ℝ, 0 < r → r ≤ R / 4 →
      (∫ z in closedBall x r, ∑ i : Fin 2, ‖V i z‖ ^ 2) ≤ Lambda * r ^ (2 * beta)) :
    ContDiffOn ℝ 1 (b0M j ∘ u)
      (closedBall (0 : aW) (R / 64) ∩ {z | 0 ≤ z 1}) := by
  classical
  let Y := b0M j ∘ u
  let W := fun i => b0M j ∘ V i
  let U := ball (0 : aW) R ∩ {z : aW | 0 < z 1}
  have hU : IsOpen U := isOpen_ball.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous)
  have hYL : MemLp Y 2 (volume.restrict (ball (0 : aW) R)) :=
    (b0M j).comp_memLp' hu
  have hWL (i : Fin 2) : MemLp (W i) 2 (volume.restrict (ball (0 : aW) R)) :=
    (b0M j).comp_memLp' (hV i)
  have utF (i : Fin 2) (a : Fin N) :
      aaK i (fun z => W i z a) (fun z => Y z a) (ball (0 : aW) R) := by
    by_cases haj : a = j
    · intro phi _ _ _
      simp only [Y, W, Function.comp_apply, guP, if_pos haj,
        zero_mul, integral_zero, neg_zero]
    · simpa only [Y, W, Function.comp_apply, guP, if_neg haj] using
        aaj i a
  have hYs : ContDiffOn ℝ 2 Y U :=
    (b0M j).contDiff.comp_contDiffOn hsmooth
  have hYc : Qk Y (closedBall (0 : aW) (R / 2)) :=
    (b0M j).continuous.comp_continuousOn hc
  have fJJ : ∀ x ∈ closedBall (0 : aW) (R / 2),
      ∀ z ∈ closedBall (0 : aW) (R / 2), ‖Y z - Y x‖ ≤ H * dist z x ^ beta := by
    intro x hx z hz
    calc
      _ = ‖b0M j (u z - u x)‖ := by rw [map_sub]; rfl
      _ ≤ ‖u z - u x‖ := lac j _
      _ ≤ _ := aru x hx z hz
  have d6g : ∀ z ∈ closedBall (0 : aW) (R / 2), z 1 = 0 → Y z = 0 := by
    intro z hz n8
    ext a
    change b0M j (u z) a = 0
    rw [guP]
    split_ifs with haj
    · rfl
    · exact hzero z hz n8 a haj
  have fO (z : aW) (hz : z ∈ U) :
      fderiv ℝ Y z = (b0M j).comp (fderiv ℝ u z) :=
    lad j
      ((hsmooth.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))
  have k5d (z : aW) (hz : z ∈ U) :
      ‖∑ i : Fin 2, fderiv ℝ (fderiv ℝ Y) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)‖ ≤
        (C * (2 * upper / lower)) *
          ∑ i : Fin 2, ‖fderiv ℝ Y z (EuclideanSpace.single i 1)‖ ^ 2 := by
    have cr9 := d7 z hz
    have abP := aD2 z hz
    have adx : (∑ i : Fin 2, ‖fderiv ℝ u z (EuclideanSpace.single i 1)‖ ^ 2) ≤
        (2 * upper / lower) *
          ∑ i : Fin 2, ‖fderiv ℝ Y z (EuclideanSpace.single i 1)‖ ^ 2 := by
      simp only [fO z hz, ContinuousLinearMap.comp_apply, utG]
      simpa only [Fin.sum_univ_two] using
        utH (G z) cr9.1 jG j4 cr9.2.1 cr9.2.2 j
          (fderiv ℝ u z (EuclideanSpace.single 0 1))
          (fderiv ℝ u z (EuclideanSpace.single 1 1)) abP.1 abP.2
    have kJ (i : Fin 2) : fderiv ℝ (fderiv ℝ Y) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) =
        b0M j (fderiv ℝ (fderiv ℝ u) z
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) :=
      utI j hU hsmooth hz _ _
    calc
      _ = ‖b0M j (∑ i : Fin 2, fderiv ℝ (fderiv ℝ u) z
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1))‖ := by
        rw [map_sum]
        simp only [kJ]
      _ ≤ ‖∑ i : Fin 2, fderiv ℝ (fderiv ℝ u) z
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)‖ :=
        lac j _
      _ ≤ C * ∑ i : Fin 2, ‖fderiv ℝ u z (EuclideanSpace.single i 1)‖ ^ 2 := hgrowth z hz
      _ ≤ C * ((2 * upper / lower) *
          ∑ i : Fin 2, ‖fderiv ℝ Y z (EuclideanSpace.single i 1)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left adx hC
      _ = _ := by ring
  have fJK : ∀ x ∈ closedBall (0 : aW) (R / 4),
      ∀ r : ℝ, 0 < r → r ≤ R / 4 →
      (∫ z in closedBall x r, ∑ i : Fin 2, ‖W i z‖ ^ 2) ≤ Lambda * r ^ (2 * beta) := by
    intro x hx r hr hrr
    have hsub : closedBall x r ⊆ ball (0 : aW) R := by
      apply closedBall_subset_ball'
      rw [dist_zero_right]
      have hxn := mem_closedBall_zero_iff.mp hx
      linarith
    have hVI := integrable_finsetSum Finset.univ fun i _ =>
      ((hV i).mono_measure (Measure.restrict_mono_set volume hsub)).norm.integrable_sq
    have hWI := integrable_finsetSum Finset.univ fun i _ =>
      ((hWL i).mono_measure (Measure.restrict_mono_set volume hsub)).norm.integrable_sq
    apply (setIntegral_mono_on hWI hVI measurableSet_closedBall ?_).trans (avF x hx r hr hrr)
    intro z _
    exact Finset.sum_le_sum fun i _ => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (lac j (V i z))
  exact uth hR Y W hYL hWL utF hYs hYc
    (by positivity) hH aam aA9 fJJ d6g k5d fJK
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Manifold ContDiff
namespace PoincareMT.M64
open Proofs.lT
variable {n m : ℕ} {M : Type*} [Qa M] [CompactSpace M] [T2Space M]
  [Qd (Qb ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference auxiliary : ℝ}
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
theorem ovz
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary)
    (e : Q.charts.Point → Qb ℝ (Fin m))
    (he : ContMDiff (𝓡 ((n + 1) + 1)) (𝓡 m) 1 e) (hei : IsClosedEmbedding e)
    (yA : q6.aKE (n := (n + 1) + 1) e)
    (R : Qb ℝ (Fin m) →L[ℝ] aW)
    (hR : ∀ q, R (e q) = aSK q.1.2)
    {c0 c1 : ℝ → Q.charts.Point} {H0 H1 : ℝ ≃o ℝ} {degree : ℝ}
    (A : ah9 (n := (n + 1) + 1)
      e R c0 c1 H0 H1 (c9 / circumference) degree)
    (hc0 : Ql (e ∘ c0)) (hc1 : Ql (e ∘ c1))
    (bO1 : Function.Periodic c0 c9)
    (bLF : Function.Periodic c1 c9)
    (hH0 : ∀ x, H0 (x + c9) = H0 x + degree)
    (hH1 : ∀ x, H1 (x + c9) = H1 x + degree)
    (hdegree : lO ((c9 / circumference) * degree) = lO 0)
    (g : RiemannianMetric ((n + 1) + 1) Q.charts.Point)
    (B : Q.charts.Point → Qb ℝ (Fin m) →L[ℝ]
      Qb ℝ (Fin m) →L[ℝ] ℝ) (hB : Ql B)
    {bound : ℝ} (hb : ∀ q, ‖B q‖ ≤ bound) (hpos : ∀ q v, 0 ≤ B q v v)
    (hdiag : ∀ (q : Q.charts.Point) (v : TangentSpace (𝓡 ((n + 1) + 1)) q),
      B q (mfderiv (𝓡 ((n + 1) + 1)) (𝓡 m) e q v)
        (mfderiv (𝓡 ((n + 1) + 1)) (𝓡 m) e q v) = g.inner q v v)
    {r : ℝ} (hr : 0 < r)
    (ai4 : ∀ s : ℝ, 0 < s →
      ∀ C : ah9 (n := (n + 1) + 1)
          e R c0 c1 H0 H1 (c9 / circumference) degree,
        A.annulus.anI B r ≤ C.annulus.anI B s)
    (hA : Qk A.annulus.map S) :
    ∀ p ∈ S,
      r * xZ g A.annulus.map p 0 0 =
        r⁻¹ * xZ g A.annulus.map p 1 1 ∧
      xZ g A.annulus.map p 0 1 = 0 := by
  have hsm := fKf P Q e he hei.isEmbedding yA R hR A
    g B hB hb hdiag hr (ai4 r hr) hA
  have hz := upU P Q e he hei yA R hR A
    hc0 hc1 bO1 bLF hH0 hH1 hdegree g B hB hb hpos hdiag hr ai4
  have heq := A.annulus.oxX g he B hdiag
    (hsm.of_le (by simp)) r
  have hc : ∀ᵐ p ∂mu,
      r * xZ g A.annulus.map p 0 0 =
        r⁻¹ * xZ g A.annulus.map p 1 1 ∧
      xZ g A.annulus.map p 0 1 = 0 := by
    filter_upwards [heq, hz.1, hz.2] with p hp hU hV
    refine ⟨sub_eq_zero.mp (hp.1.symm.trans hU), ?_⟩
    exact (mul_eq_zero.mp (hp.2.symm.trans hV)).resolve_left
      (mul_ne_zero (by norm_num) (inv_ne_zero hr.ne'))
  have hcont (i j : Fin 2) : Qk (fun p => xZ g A.annulus.map p i j) S :=
    fun p hp => (eqY
      (hsm.contMDiffAt (isOpen_interior.mem_nhds hp)) i j).continuousAt.continuousWithinAt
  have upV := Measure.eqOn_open_of_ae_eq (hc.mono fun _ h => h.1) isOpen_interior
    (continuousOn_const.mul (hcont 0 0)) (continuousOn_const.mul (hcont 1 1))
  have upW := Measure.eqOn_open_of_ae_eq (hc.mono fun _ h => h.2) isOpen_interior
    (hcont 0 1) continuousOn_const
  exact fun p hp => ⟨upV hp, upW hp⟩
end PoincareMT.M64
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Cover" => ℝ × ℝ
private theorem oxB
    {f : ℝ → ℝ} {a c : ℝ} (hd : HasDerivWithinAt f a (Ioi 0) 0)
    (hf0 : f 0 = 0) (hb : ∀ᶠ t in 𝓝[>] (0 : ℝ), c * t ≤ f t) : c ≤ a := by
  apply ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope'
    (by simp : (0 : ℝ) ∉ Ioi 0)).mp hd)
  filter_upwards [hb, self_mem_nhdsWithin] with t ht htpos
  change 0 < t at htpos
  simp only [slope_def_field, hf0, sub_zero]
  exact (le_div_iff₀ htpos).mpr ht
variable {g : RiemannianMetric 2 Plane} (D : aO g)
theorem ukP
    {H : Plane → ℝ} {J : Plane → Plane →L[ℝ] ℝ} (hHc : Ql H)
    (hHs : Qn (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (ab7 : ∀ x ∈ aaP, D.laplacian H x = 0)
    (hinner : ∀ x : Plane, ‖x‖ = 1 → H x = 0)
    (o9 : ∀ x : Plane, ‖x‖ = 2 → H x = 1)
    (hJc : Qk J (closure aaP))
    (bi1 : EqOn J (fderiv ℝ H) aaP)
    {r : ℝ} (hr : r = 1 ∨ r = 2) (t : ℝ) :
    0 < fex J (r, t) (1, 0) := by
  obtain ⟨c, hc, hsep⟩ :=
    k7V D hHc hHs ab7 hinner o9
  have cQ : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
    inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one))
  rcases hr with rfl | rfl
  · have hz : (1, t) ∈ closure ajY := by
      rw [erb]
      norm_num
    have hD := k8E hHc hHs hJc bi1 hz
    let b : ℝ → Cover := fun s => (1 + s, t)
    have hb : HasDerivAt b (1, 0) 0 := by
      simpa only [b, id_eq] using
        ((hasDerivAt_id (0 : ℝ)).const_add 1).prodMk (hasDerivAt_const (0 : ℝ) t)
    have hmap : MapsTo b (Ioo 0 1) (closure ajY) := by
      intro s hs
      rw [erb]
      change 1 + s ∈ Icc (1 : ℝ) 2
      constructor <;> linarith [hs.1, hs.2]
    have hd : HasDerivWithinAt ((H ∘ afM) ∘ b)
        (fex J (1, t) (1, 0)) (Ioi 0) 0 :=
      (hD.comp_hasDerivWithinAt_of_eq 0 hb.hasDerivWithinAt hmap
        (by simp [b])).mono_of_mem_nhdsWithin cQ
    apply hc.trans_le (oxB hd ?_ ?_)
    · change H (afM (1 + 0, t)) = 0
      apply hinner
      norm_num [afM, csN]
    · filter_upwards [cQ] with s hs
      have hn : ‖afM (1 + s, t)‖ = 1 + s := by
        rw [afM, csN, abs_of_pos (by linarith [hs.1])]
      have hmem : 0 ≤ a2T (afM (1 + s, t)) := by
        rw [dPU, hn]
        constructor <;> linarith [hs.1, hs.2]
      have h := (hsep _ hmem).1
      rw [hn] at h
      change c * s ≤ H (afM (1 + s, t))
      nlinarith
  · have hz : (2, t) ∈ closure ajY := by
      rw [erb]
      norm_num
    have hD := k8E hHc hHs hJc bi1 hz
    let b : ℝ → Cover := fun s => (2 - s, t)
    have hb : HasDerivAt b (-1, 0) 0 := by
      simpa only [b, id_eq, zero_sub, Pi.sub_apply] using!
        ((hasDerivAt_const (0 : ℝ) 2).sub (hasDerivAt_id (0 : ℝ))).prodMk
          (hasDerivAt_const (0 : ℝ) t)
    have hmap : MapsTo b (Ioo 0 1) (closure ajY) := by
      intro s hs
      rw [erb]
      change 2 - s ∈ Icc (1 : ℝ) 2
      constructor <;> linarith [hs.1, hs.2]
    have hd0 := (hD.comp_hasDerivWithinAt_of_eq 0 hb.hasDerivWithinAt hmap
      (by simp [b])).mono_of_mem_nhdsWithin cQ
    have hd : HasDerivWithinAt (fun s : ℝ => 1 - H (afM (2 - s, t)))
        (fex J (2, t) (1, 0)) (Ioi 0) 0 := by
      have h := (hasDerivWithinAt_const (0 : ℝ) (Ioi 0) 1).sub hd0
      have hneg : ((-1, 0) : ℝ × ℝ) = -(1, 0) := by ext <;> norm_num
      simpa only [b, Function.comp_apply, hneg, map_neg, zero_sub, neg_neg, Pi.sub_apply] using! h
    apply hc.trans_le (oxB hd ?_ ?_)
    · have hh := o9 (afM (2, t)) (by
        norm_num [afM, csN])
      simp only [sub_zero, hh, sub_self]
    · filter_upwards [cQ] with s hs
      have hn : ‖afM (2 - s, t)‖ = 2 - s := by
        rw [afM, csN, abs_of_pos (by linarith [hs.2])]
      have hmem : 0 ≤ a2T (afM (2 - s, t)) := by
        rw [dPU, hn]
        constructor <;> linarith [hs.1, hs.2]
      have h := (hsep _ hmem).2
      rw [hn] at h
      nlinarith
end PoincareMT.agK
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ContDiff Manifold
open Poincare.Topology.Plane.Curves PoincareMT.Topology.Surface
open aeO
namespace PoincareMT
theorem oFF
    {gamma : ℝ → d6} (hg : ContDiff ℝ ∞ gamma) {T r : ℝ}
    (hr : 0 < r) (hrT : r < T)
    (hinj : InjOn gamma (Icc 0 T))
    (l7 : ∀ t ∈ Ioo (0 : ℝ) T, deriv gamma t ≠ 0)
    {K U V : Set d6} (hK : IsCompact K)
    (kO : ∀ t ∈ Ioo (0 : ℝ) T, gamma t ∉ K)
    (hU : IsOpen U) (hV : IsOpen V) (hdisj : Disjoint U V)
    (hfU : frontier U = gamma '' Icc 0 T ∪ K)
    (hfV : frontier V = gamma '' Icc 0 T ∪ K)
    (H : OpenPartialHomeomorph (ℝ × ℝ) d6)
    (F : Bool × Bool → OpenPartialHomeomorph (ℝ × ℝ) d6)
    (hsource : ∀ i,
      {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} ⊆ (F i).source)
    (hF : ∀ i, ContDiffOn ℝ ∞ (F i) (F i).source)
    (hFi : ∀ i, ContDiffOn ℝ ∞ (F i).symm (F i).target)
    (fO : ∀ i, ∀ s ∈ Icc (0 : ℝ) r,
      F i (s, 0) = H (aey 0 i (s, 0)))
    (kJ : ∀ i, ∀ s ∈ Icc (0 : ℝ) r,
      F i (0, s) = H (aey 0 i (0, s)))
    (ahd : ∀ i t, F i ((1 - t) * r, t * r) =
      (1 - t) • F i (r, 0) + t • F i (0, r))
    (aus : ∀ i,
      F i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} ⊆
        H '' (H.source ∩ (aey 0 i) ''
          {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}))
    (positive terminal vertical : Bool)
    (mJ : ∀ s : ℝ, H (if vertical then (0, s) else (s, 0)) =
      gamma (if terminal then T - s else s))
    (leQ : (if vertical then ((0 : ℝ), r) else (r, 0)) ∈ H.source)
    (d : d6)
    (ldd : (⋃ i, ⋃ (_ : if positive then i = (true, true) else i ≠ (true, true)),
      F i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r}) ⊆ closure U) :
    let selected := if vertical then (positive, true) else (true, positive)
    let cap := F selected '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r}
    let caps := ⋃ i, ⋃ (_ : if positive then i = (true, true) else i ≠ (true, true)),
      F i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r}
    ∃ delta > 0, ∀ ell : ℝ, 0 < ell → ell ≤ delta →
      ∀ (L : (ℝ × ℝ) ≃L[ℝ] d6)
        (lo : ℝ → ℝ) (a b ua wa ub wb ra rb : ℝ)
        (B : ajc
          (m8.trans L).toHomeomorph.toOpenPartialHomeomorph
          lo a b ua wa ub wb ra rb),
        (B.ajE terminal).map 0 = gamma (if terminal then T - r else r) →
        (B.ajE terminal).map '' Icc (0 : ℝ) 1 =
          (fun u : ℝ => gamma (if terminal then T - r else r) + u • d) '' Icc 0 ell →
        (B.ajE terminal).map '' Icc (0 : ℝ) 1 ⊆ caps →
        caps ∩ B.carrier ⊆ B.akV ∪ B.ajW →
        B.carrier ⊆ closure U → B.carrier \ B.akz ⊆ U →
        B.akz ⊆ gamma '' Icc 0 T →
        ∃ W : Set d6, IsOpen W ∧
          gamma (if terminal then T - r else r) ∈ W ∧ W ∩ closure U ⊆ cap ∪ B.carrier := by
  classical
  dsimp only
  let selected := if vertical then (positive, true) else (true, positive)
  let caps := ⋃ i, ⋃ (_ : if positive then i = (true, true) else i ≠ (true, true)),
    F i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r}
  have lde :
      if positive then selected = (true, true) else selected ≠ (true, true) := by
    cases positive <;> cases vertical <;> simp [selected]
  have cs8 : (F selected ''
      {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r}) ⊆ caps :=
    fun _ hz => mem_iUnion.mpr ⟨selected, mem_iUnion.mpr ⟨lde, hz⟩⟩
  obtain ⟨N, hN, hpN, ldf, aXc, h9t⟩ :=
    uIk hr hrT H F
      hsource hF hFi fO kJ aus positive terminal vertical mJ leQ
  obtain ⟨delta, hdelta, tO⟩ :=
    oEE (gamma (if terminal then T - r else r)) d hN hpN
  obtain ⟨face, hc, hz, _, _, D, basis, _, _, hs, o7, fq⟩ :=
    d61 (F selected) hr
      (hsource selected) (hF selected) (hFi selected)
  have fLn : face.carrier ⊆ caps := hc ▸ cs8
  have ldg (t : ℝ) : (face.boundary 0).map t =
      (1 - t) • (face.boundary 0).map 0 + t • (face.boundary 0).map 1 := by
    rw [hz t, hz 0, hz 1]
    simpa only [sub_zero, one_mul, zero_mul, sub_self] using ahd selected t
  have htip : (face.boundary 0).map (if vertical then 1 else 0) =
      gamma (if terminal then T - r else r) := by
    rw [hz]
    cases vertical
    · calc
        F selected ((1 - 0) * r, 0 * r) = H (r, 0) := by
          simpa [selected, awP] using
            fO (true, positive) r ⟨hr.le, le_rfl⟩
        _ = gamma (if terminal then T - r else r) := mJ r
    · calc
        F selected ((1 - 1) * r, 1 * r) = H (0, r) := by
          simpa [selected, awP] using
            kJ (positive, true) r ⟨hr.le, le_rfl⟩
        _ = gamma (if terminal then T - r else r) := mJ r
  have acH : (face.boundary 0).map (if vertical then 0 else 1) ∉ N := by
    rw [hz]
    cases vertical <;> simpa only [selected, ↓reduceIte, Bool.false_eq_true, sub_zero,
      one_mul, zero_mul, sub_self] using h9t
  have cW : N ∩ frontier face.carrier ⊆ gamma '' Icc 0 T ∪
      (face.boundary 0).map '' Icc (0 : ℝ) 1 := by
    rw [hc]
    rw [show (face.boundary 0).map =
      (fun t : ℝ => F selected ((1 - t) * r, t * r)) from funext hz]
    exact aXc
  have hp : (if terminal then T - r else r) ∈ Ioo (0 : ℝ) T := by
    cases terminal
    · exact ⟨hr, hrT⟩
    · exact ⟨sub_pos.mpr hrT, sub_lt_self T hr⟩
  have d62 : Disjoint U (gamma '' Icc 0 T) := by
    have h : Disjoint (interior U) (frontier U) := disjoint_interior_frontier
    have h' : Disjoint U (gamma '' Icc 0 T ∪ K) := by
      simpa only [hU.interior_eq, hfU] using h
    exact h'.mono_right subset_union_left
  refine ⟨delta, hdelta, ?_⟩
  intro ell _ hell L lo a b ua wa ub wb ra rb B aVK j8 ldh hinter hBU h9u jG
  have dap : (B.ajE terminal).map '' Icc (0 : ℝ) 1 ⊆ N := by
    rw [j8]
    exact (image_mono (Icc_subset_Icc le_rfl hell)).trans tO
  have h9v : (B.ajE terminal).map 0 =
      (face.boundary 0).map (if vertical then 1 else 0) := aVK.trans htip.symm
  have aLO := oEF B face terminal h9u
    d62 fLn hinter (hc ▸ ldf) cW dap ldh
    ⟨if vertical then 1 else 0, by cases vertical <;> norm_num, h9v.symm⟩
  have ldi := h9k B fLn hinter
  obtain ⟨W, hW, hpW, hcover⟩ := uH8 hg hinj
    l7 hp hK (kO _ hp) hU hV hdisj hfU hfV
      face D basis hs o7 fq ldg L B
      terminal vertical h9v aVK (fLn.trans ldd) hBU jG ldi
      hN hpN cW acH dap aLO
  exact ⟨W, hW, hpW, hc ▸ hcover⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ContDiff
open Poincare.Topology.Plane.Curves PoincareMT.Topology.Surface
namespace PoincareMT
structure daz (gamma : Bool → ℝ → d6)
    (T b : Bool → ℝ) (U : Set d6) where
  frame : Bool → (ℝ × ℝ) ≃L[ℝ] d6
  graph : Bool → ℝ → ℝ
  left : Bool → ℝ
  right : Bool → ℝ
  increasing : ∀ e, left e < right e
  direction : d6
  cfV : ℝ
  d68 : ℝ
  cfW : ℝ
  rE : ∀ e : Bool, ajc
    (m8.trans (frame e)).toHomeomorph.toOpenPartialHomeomorph
    (graph e) (left e) (right e)
    ((frame e).symm direction).1 ((frame e).symm direction).2
    ((frame e).symm direction).1 ((frame e).symm direction).2
    (if e then d68 else cfV) (if e then cfW else d68)
  b4l : ∀ e : Bool, frame e (left e, graph e (left e)) =
    if e then gamma false (T false) else gamma false (b false)
  b4m : ∀ e : Bool, frame e (right e, graph e (right e)) =
    if e then gamma true (b true) else gamma false (T false)
  transverse : ∀ e, 0 < inner ℝ (ajJ (deriv (gamma e) (b e))) direction
  tangent : ∀ e : Bool, ∃ v : ℝ, 0 < v ∧ deriv (gamma e) (b e) =
    v • frame e (1, deriv (graph e) (if e then right e else left e))
  dAN : ∀ e : Bool, (rE e).akz =
    if e then gamma e '' Icc 0 (b e) else gamma e '' Icc (b e) (T e)
  occupied : ∀ e, (rE e).carrier ⊆ closure U
  cQP : ∀ e, (rE e).carrier \ (rE e).akz ⊆ U
  intersection : (rE false).carrier ∩ (rE true).carrier =
    segment ℝ (gamma false (T false)) (gamma false (T false) + d68 • direction)
namespace daz
variable {gamma : Bool → ℝ → d6} {T b : Bool → ℝ}
  {U : Set d6} (P : daz gamma T b U)
theorem oFs (e : Bool) : 0 < (if e then P.cfW else P.cfV) := by
  cases e
  · exact (P.rE false).dNY
  · exact (P.rE true).erL
theorem uHw (e : Bool) :
    P.frame e (if e then P.right e else P.left e,
      P.graph e (if e then P.right e else P.left e)) = gamma e (b e) := by
  cases e
  · exact P.b4l false
  · exact P.b4m true
theorem uG0 (e : Bool) : (if e then (P.rE e).ajW else (P.rE e).akV) =
    segment ℝ (gamma e (b e))
      (gamma e (b e) + (if e then P.cfW else P.cfV) • P.direction) := by
  cases e
  · change (P.rE false).akV = _
    rw [dmT (P.frame false) (P.rE false), P.b4l]
    simp only [Bool.false_eq_true, if_false, Prod.eta, ContinuousLinearEquiv.apply_symm_apply]
  · change (P.rE true).ajW = _
    rw [dau (P.frame true) (P.rE true), P.b4m]
    simp only [if_true, Prod.eta, ContinuousLinearEquiv.apply_symm_apply]
theorem h9N (e : Bool) : (if e then (P.rE e).akV else (P.rE e).ajW) =
    segment ℝ (gamma false (T false))
      (gamma false (T false) + P.d68 • P.direction) := by
  cases e
  · change (P.rE false).ajW = _
    rw [dau (P.frame false) (P.rE false), P.b4m]
    simp only [Bool.false_eq_true, if_false, Prod.eta, ContinuousLinearEquiv.apply_symm_apply]
  · change (P.rE true).akV = _
    rw [dmT (P.frame true) (P.rE true), P.b4l]
    simp only [if_true, Prod.eta, ContinuousLinearEquiv.apply_symm_apply]
theorem uHx (e : Bool) :
    ((P.rE e).ajE e).map 0 = gamma e (b e) := by
  cases e
  · rw [erC]
    exact P.b4l false
  · rw [d65]
    exact P.b4m true
end daz
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Topology ContDiff Manifold Bundle
open PoincareMT.Topology.Surface
namespace PoincareMT
open Classical in
theorem h9n
    {I : Type*} [Fintype I] (face : I → auq d6)
    (F : I → OpenPartialHomeomorph d6 d6)
    (b : I → AffineBasis (Fin 3) ℝ d6)
    (hF : ∀ i, ContMDiffOn (𝓡 2) (𝓡 2) ∞ (F i) (F i).source)
    (hFi : ∀ i, ContMDiffOn (𝓡 2) (𝓡 2) ∞ (F i).symm (F i).target)
    (hsource : ∀ i, convexHull ℝ (range (b i)) ⊆ (F i).source)
    (o7 : ∀ i, (face i).carrier = F i '' convexHull ℝ (range (b i)))
    (fq : ∀ i k, ((face i).boundary k).map = F i ∘
      adz (b i (k.succAbove 0)) (b i (k.succAbove 1)))
    (hinter : ∀ i j, i ≠ j →
      (∃ k l : Fin 3, (face i).carrier ∩ (face j).carrier =
          ((face i).boundary k).map '' Icc (0 : ℝ) 1 ∧
        ((face i).boundary k).map '' Icc (0 : ℝ) 1 =
          ((face j).boundary l).map '' Icc (0 : ℝ) 1) ∨
      ∃ v : Fin 3, (face i).carrier ∩ (face j).carrier ⊆ {F i (b i v)})
    (cW : ∀ i j, i ≠ j →
      (face i).carrier ∩ (face j).carrier ⊆ frontier (face i).carrier)
    {gamma : ℝ → d6} {T : ℝ} (hT : 0 < T)
    (kN : ContinuousOn gamma (Icc 0 T)) (j6 : gamma 0 = gamma T)
    (hginj : InjOn gamma (Ico 0 T))
    (htrace : frontier (⋃ i, (face i).carrier) = gamma '' Icc 0 T)
    {g : RiemannianMetric 2 d6} (D : aO g)
    (Q : ∀ i, RiemannianMetric.a5j g (awf (F i) (b i))) :
    let _ := Fintype.ofFinite (Euler.ali F b)
    (∫ x in ⋃ i, (face i).carrier, D.aF x ∂g.e6) +
      2 * (∑ p : I × Fin 3, if ∀ q : I × Fin 3,
          au9 face q.1 q.2 = au9 face p.1 p.2 → q = p then
        a31 D (F p.1) (b p.1) (Q p.1) (p.2 + 1) ((p.2 + 1) + 1)
        else 0) +
      2 * (∑ v : Euler.ali F b,
        ((if v.1 ∈ gamma '' Icc 0 T then Real.pi else 2 * Real.pi) -
          avo g F b v.1)) =
      4 * Real.pi * ((Nat.card (Euler.ali F b) : ℝ) -
        Nat.card (aSA face) + Nat.card I) := by
  classical
  let _ := Fintype.ofFinite (Euler.ali F b)
  let degree (v : Euler.ali F b) := Nat.card
    {e : {e : aSA face // Nat.card {p : I × Fin 3 //
        au9 face p.1 p.2 = e} = 1} //
      (Euler.bx8 face F b e.1).1 = v ∨
        (Euler.bx8 face F b e.1).2 = v}
  have aB6 (v : Euler.ali F b) :
      (2 - (degree v : ℝ) / 2) * Real.pi =
        if v.1 ∈ gamma '' Icc 0 T then Real.pi else 2 * Real.pi := by
    by_cases hv : v.1 ∈ gamma '' Icc 0 T
    · have hdegree : degree v = 2 :=
        uKo face F b hsource o7
          fq hinter cW hT kN j6 hginj htrace v (htrace.symm ▸ hv)
      norm_num [hdegree, hv]
    · have eN0 : v.1 ∈ ⋃ i, (face i).carrier := by
        obtain ⟨⟨i, k⟩, hik⟩ := v.2
        apply mem_iUnion.mpr
        refine ⟨i, ?_⟩
        rw [o7]
        exact ⟨b i k, subset_convexHull ℝ _ (mem_range_self k), hik⟩
      have hvint : v.1 ∈ interior (⋃ i, (face i).carrier) := by
        by_contra h
        exact hv (htrace ▸ ⟨subset_closure eN0, h⟩)
      have hdegree : degree v = 0 :=
        uKh face F b hsource fq hinter v hvint
      norm_num [hdegree, hv]
  have hgb := uJq face F b hF hFi hsource o7
    fq cW D Q
  change _ + 2 * (∑ v : Euler.ali F b,
    ((2 - (degree v : ℝ) / 2) * Real.pi - avo g F b v.1)) = _ at hgb
  simp_rw [aB6] at hgb
  exact hgb
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold
open PoincareMT.Topology.Surface
namespace PoincareMT
theorem uQb
    (F : Qg d6 d6)
    (b : AffineBasis (Fin 3) ℝ d6)
    (hF : Qn (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qn (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    {q : d6} (hq : q ∈ F.target) (k : Fin 3) :
    fderiv ℝ (fun x => b.coord k (F.symm x)) q ≠ 0 := by
  let c : d6 →ᴬ[ℝ] ℝ :=
    { toAffineMap := b.coord k, cont := (b.coord k).continuous_of_finiteDimensional }
  have hD : F.MDifferentiable (𝓡 2) (𝓡 2) :=
    ⟨hF.mdifferentiableOn (by simp), hFi.mdifferentiableOn (by simp)⟩
  have hsurj : Function.Surjective (fderiv ℝ F.symm q) := by
    have h := hD.symm.mfderiv_surjective hq
    simp only [mfderiv_eq_fderiv, TangentSpace] at h
    exact h
  have hdi : DifferentiableAt ℝ F.symm q :=
    (((contMDiffOn_iff_contDiffOn.mp hFi) q hq).contDiffAt
      (F.open_target.mem_nhds hq)).differentiableAt (by simp)
  have hderiv : fderiv ℝ (fun x => b.coord k (F.symm x)) q =
      c.contLinear.comp (fderiv ℝ F.symm q) := by
    exact (c.hasFDerivAt.comp q hdi.hasFDerivAt).fderiv
  obtain ⟨j, hjk⟩ := exists_ne k
  obtain ⟨w, hw⟩ := hsurj (b k - b j)
  have hval : fderiv ℝ (fun x => b.coord k (F.symm x)) q w = 1 := by
    rw [hderiv, ContinuousLinearMap.comp_apply, hw]
    change (b.coord k).linear (b k - b j) = 1
    have hl : (b.coord k).linear (b k - b j) = b.coord k (b k) - b.coord k (b j) :=
      (b.coord k).linearMap_vsub _ _
    rw [hl, b.coord_apply_eq, b.coord_apply_ne hjk.symm]
    norm_num
  intro hzero
  rw [hzero, zero_apply] at hval
  norm_num at hval
theorem lcM
    (F : Qg d6 d6)
    (b : AffineBasis (Fin 3) ℝ d6)
    (hF : Qn (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qn (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    {q : d6} (hq : q ∈ F.target) (k : Fin 3) :
    volume {w : d6 | fderiv ℝ (fun x => b.coord k (F.symm x)) q w = 0} = 0 := by
  let L := fderiv ℝ (fun x => b.coord k (F.symm x)) q
  have hne : L ≠ 0 := uQb F b hF hFi hq k
  change volume (LinearMap.ker L.toLinearMap : Set d6) = 0
  apply Measure.addHaar_submodule
  rw [Ne, LinearMap.ker_eq_top]
  intro hzero
  apply hne
  ext w
  have h := congrArg (fun A : d6 →ₗ[ℝ] ℝ => A w) hzero
  change L.toLinearMap w = 0 at h
  exact h
theorem uIt
    {I : Type*} [Finite I]
    (F : I → Qg d6 d6)
    (b : I → AffineBasis (Fin 3) ℝ d6)
    (hF : ∀ i, Qn (𝓡 2) (𝓡 2) ∞ (F i) (F i).source)
    (hFi : ∀ i, Qn (𝓡 2) (𝓡 2) ∞ (F i).symm (F i).target)
    (hsource : ∀ i, convexHull ℝ (range (b i)) ⊆ (F i).source)
    (cW : ∀ i j, i ≠ j →
      (F i '' convexHull ℝ (range (b i))) ∩ (F j '' convexHull ℝ (range (b j))) ⊆
        frontier (F i '' convexHull ℝ (range (b i)))) {q : d6}
    (hq : q ∈ interior (⋃ i, F i '' convexHull ℝ (range (b i)))) :
    ∀ᵐ w : d6, ∃! i, q ∈ F i '' convexHull ℝ (range (b i)) ∧
      ∀ k, (b i).coord k ((F i).symm q) = 0 →
        0 < fderiv ℝ (fun x => (b i).coord k ((F i).symm x)) q w := by
  have a95 (i : I) : ∀ᵐ w : d6,
      q ∈ F i '' convexHull ℝ (range (b i)) →
      ∀ k, (b i).coord k ((F i).symm q) = 0 →
        fderiv ℝ (fun x => (b i).coord k ((F i).symm x)) q w ≠ 0 := by
    by_cases hqi : q ∈ F i '' convexHull ℝ (range (b i))
    · have hqt : q ∈ (F i).target := by
        obtain ⟨z, hz, rfl⟩ := hqi
        exact (F i).map_source (hsource i hz)
      have hk (k : Fin 3) : ∀ᵐ w : d6,
          fderiv ℝ (fun x => (b i).coord k ((F i).symm x)) q w ≠ 0 := by
        rw [ae_iff]
        simpa only [not_not] using
          lcM (F i) (b i) (hF i) (hFi i) hqt k
      filter_upwards [ae_all_iff.mpr hk] with w hw
      exact fun _ k _ => hw k
    · exact Eventually.of_forall (fun _ h => (hqi h).elim)
  filter_upwards [ae_all_iff.mpr a95] with w hw
  exact uP5 F b hFi hsource cW hq hw
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ContDiff Manifold
open Poincare.Topology.Plane.Curves PoincareMT.Topology.Surface
open aeO
namespace PoincareMT
theorem uFj
    {gamma : ℝ → d6} (hg : ContDiff ℝ ∞ gamma) {T r : ℝ}
    (hr : 0 < r) (hrT : r < T)
    (j6 : gamma 0 = gamma T) (hinj : InjOn gamma (Ico 0 T))
    (l7 : ∀ t ∈ Ioo (0 : ℝ) T, deriv gamma t ≠ 0)
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V) (hfU : frontier U = gamma '' Icc 0 T)
    (hfV : frontier V = gamma '' Icc 0 T)
    (H : OpenPartialHomeomorph (ℝ × ℝ) d6) (hbase : H 0 = gamma 0)
    (mJ : ∀ s : ℝ, H (s, 0) = gamma s)
    (aEv : ∀ s : ℝ, H (0, s) = gamma (T - s))
    (F : Bool × Bool → OpenPartialHomeomorph (ℝ × ℝ) d6)
    (hsource : ∀ i,
      {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} ⊆ (F i).source)
    (hF : ∀ i, ContDiffOn ℝ ∞ (F i) (F i).source)
    (hFi : ∀ i, ContDiffOn ℝ ∞ (F i).symm (F i).target)
    (fO : ∀ i, ∀ s ∈ Icc (0 : ℝ) r,
      F i (s, 0) = H (aey 0 i (s, 0)))
    (kJ : ∀ i, ∀ s ∈ Icc (0 : ℝ) r,
      F i (0, s) = H (aey 0 i (0, s)))
    (ahd : ∀ i t, F i ((1 - t) * r, t * r) =
      (1 - t) • F i (r, 0) + t • F i (0, r))
    (aus : ∀ i,
      F i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} ⊆
        H '' (H.source ∩ (aey 0 i) ''
          {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}))
    (positive terminal : Bool) (d : d6)
    (ldd : (⋃ i, ⋃ (_ : if positive then i = (true, true) else i ≠ (true, true)),
      F i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r}) ⊆ closure U) :
    let selected := if terminal then (positive, true) else (true, positive)
    let cap := F selected '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r}
    let caps := ⋃ i, ⋃ (_ : if positive then i = (true, true) else i ≠ (true, true)),
      F i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r}
    ∃ delta > 0, ∀ ell : ℝ, 0 < ell → ell ≤ delta →
      ∀ (L : (ℝ × ℝ) ≃L[ℝ] d6)
        (lo : ℝ → ℝ) (a b ua wa ub wb ra rb : ℝ)
        (B : ajc
          (m8.trans L).toHomeomorph.toOpenPartialHomeomorph
          lo a b ua wa ub wb ra rb),
        (B.ajE terminal).map 0 = gamma (if terminal then T - r else r) →
        (B.ajE terminal).map '' Icc (0 : ℝ) 1 =
          (fun u : ℝ => gamma (if terminal then T - r else r) + u • d) '' Icc 0 ell →
        (B.ajE terminal).map '' Icc (0 : ℝ) 1 ⊆ caps →
        caps ∩ B.carrier ⊆ B.akV ∪ B.ajW →
        B.carrier ⊆ closure U → B.carrier \ B.akz ⊆ U →
        B.akz ⊆ gamma '' Icc 0 T →
        ∃ W : Set d6, IsOpen W ∧
          gamma (if terminal then T - r else r) ∈ W ∧ W ∩ closure U ⊆ cap ∪ B.carrier := by
  classical
  dsimp only
  let selected := if terminal then (positive, true) else (true, positive)
  let caps := ⋃ i, ⋃ (_ : if positive then i = (true, true) else i ≠ (true, true)),
    F i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r}
  have lde :
      if positive then selected = (true, true) else selected ≠ (true, true) := by
    cases positive <;> cases terminal <;> simp [selected]
  have cs8 : (F selected ''
      {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r}) ⊆ caps :=
    fun _ hz => mem_iUnion.mpr ⟨selected, mem_iUnion.mpr ⟨lde, hz⟩⟩
  obtain ⟨N, hN, hpN, ldf, aXc, h9t⟩ :=
    uFk hr hrT hinj H hbase mJ aEv F
      hsource hF hFi fO kJ aus positive terminal
  obtain ⟨delta, hdelta, tO⟩ :=
    oEE (gamma (if terminal then T - r else r)) d hN hpN
  obtain ⟨face, hc, hz, _, _, D, basis, _, _, hs, o7, fq⟩ :=
    d61 (F selected) hr
      (hsource selected) (hF selected) (hFi selected)
  have fLn : face.carrier ⊆ caps := hc ▸ cs8
  have ldg (t : ℝ) : (face.boundary 0).map t =
      (1 - t) • (face.boundary 0).map 0 + t • (face.boundary 0).map 1 := by
    rw [hz t, hz 0, hz 1]
    simpa only [sub_zero, one_mul, zero_mul, sub_self] using ahd selected t
  have htip : (face.boundary 0).map (if terminal then 1 else 0) =
      gamma (if terminal then T - r else r) := by
    rw [hz]
    cases terminal
    · simpa [selected, awP, mJ] using
        fO (true, positive) r ⟨hr.le, le_rfl⟩
    · simpa [selected, awP, aEv] using
        kJ (positive, true) r ⟨hr.le, le_rfl⟩
  have acH : (face.boundary 0).map (if terminal then 0 else 1) ∉ N := by
    rw [hz]
    cases terminal <;> simpa only [selected, ↓reduceIte, Bool.false_eq_true, sub_zero,
      one_mul, zero_mul, sub_self] using h9t
  have cW : N ∩ frontier face.carrier ⊆ gamma '' Icc 0 T ∪
      (face.boundary 0).map '' Icc (0 : ℝ) 1 := by
    rw [hc]
    rw [show (face.boundary 0).map =
      (fun t : ℝ => F selected ((1 - t) * r, t * r)) from funext hz]
    exact aXc
  have hp : (if terminal then T - r else r) ∈ Ioo (0 : ℝ) T := by
    cases terminal
    · exact ⟨hr, hrT⟩
    · exact ⟨sub_pos.mpr hrT, sub_lt_self T hr⟩
  have d62 : Disjoint U (gamma '' Icc 0 T) := by
    have h : Disjoint (interior U) (frontier U) := disjoint_interior_frontier
    simpa only [hU.interior_eq, hfU] using h
  refine ⟨delta, hdelta, ?_⟩
  intro ell _ hell L lo a b ua wa ub wb ra rb B aVK j8 ldh hinter hBU h9u jG
  have dap : (B.ajE terminal).map '' Icc (0 : ℝ) 1 ⊆ N := by
    rw [j8]
    exact (image_mono (Icc_subset_Icc le_rfl hell)).trans tO
  have h9v : (B.ajE terminal).map 0 =
      (face.boundary 0).map (if terminal then 1 else 0) := aVK.trans htip.symm
  have aLO := oEF B face terminal h9u
    d62 fLn hinter (hc ▸ ldf) cW dap ldh
    ⟨if terminal then 1 else 0, by cases terminal <;> norm_num, h9v.symm⟩
  have ldi := h9k B fLn hinter
  obtain ⟨W, hW, hpW, hcover⟩ := uFl hg j6 hinj
    l7 hp hU hV hdisj hfU hfV face D basis hs o7 fq ldg L B
      terminal terminal h9v aVK (fLn.trans ldd) hBU jG ldi
      hN hpN cW acH dap aLO
  exact ⟨W, hW, hpW, hc ▸ hcover⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open Poincare.Topology.Plane.Curves PoincareMT.Topology.Surface
namespace PoincareMT
theorem uKS
    {alpha beta sigma : ℝ → d6}
    (ha : ContDiff ℝ ∞ alpha) (hb : ContDiff ℝ ∞ beta) (hs : Continuous sigma)
    {A B T r0 r1 c : ℝ} (hA : 0 < A) (hB : 0 < B) (hT : 0 < T) (hc : 0 < c)
    (hr0 : r0 ≤ min A T / 3) (hr1 : r1 ≤ min B T / 3)
    (hai : InjOn alpha (Icc 0 A)) (hbi : InjOn beta (Icc 0 B))
    (j6 : alpha A = beta 0) (hreg : deriv alpha A ≠ 0)
    (aks : deriv beta 0 = c • deriv alpha A)
    (hab : ∀ x ∈ Icc 0 A, ∀ y ∈ Icc 0 B,
      alpha x = beta y → x = A ∧ y = 0)
    (has : ∀ x ∈ Icc 0 A, ∀ y ∈ Icc 0 T,
      alpha x = sigma y → x = 0 ∧ y = 0)
    (hbs : ∀ x ∈ Icc 0 B, ∀ y ∈ Icc 0 T,
      beta x = sigma y → x = B ∧ y = T)
    (l7 : ∀ t ∈ Ioo (0 : ℝ) A, deriv alpha t ≠ 0)
    {U V D0 D1 : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : Disjoint U V)
    (cW : frontier U = alpha '' Icc 0 A ∪ beta '' Icc 0 B ∪ sigma '' Icc 0 T)
    (hfV : frontier V = frontier U)
    (acX : ∀ t ∈ Ioo (0 : ℝ) A, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      alpha t + r • ajJ (deriv alpha t) ∈ U)
    (hD0 : IsCompact D0) (hD1 : IsCompact D1)
    (cQX : D0 ∩ frontier U ⊆ alpha '' Icc 0 r0 ∪ sigma '' Icc 0 r0)
    (cQY : D1 ∩ frontier U ⊆
      (fun s => beta (B - s)) '' Icc 0 r1 ∪
      (fun s => sigma (T - s)) '' Icc 0 r1) :
    let w := ajJ (deriv alpha A)
    Disjoint D0 (beta '' Icc 0 B) ∧ Disjoint D1 (alpha '' Icc 0 A) ∧
    ∃ epsilon > 0, r0 < A - epsilon ∧ epsilon < B - r1 ∧
      0 < A - epsilon ∧ epsilon < B ∧
      ∃ (L R : (ℝ × ℝ) ≃L[ℝ] d6) (f g : ℝ → ℝ) (a b s t : ℝ),
        a < b ∧ s < t ∧
        L (a, f a) = alpha (A - epsilon) ∧ L (b, f b) = alpha A ∧
        R (s, g s) = alpha A ∧ R (t, g t) = beta epsilon ∧
        0 < inner ℝ (ajJ (deriv alpha (A - epsilon))) w ∧
        0 < inner ℝ (ajJ (deriv beta epsilon)) w ∧
        (∃ v : ℝ, 0 < v ∧ deriv alpha (A - epsilon) = v • L (1, deriv f a)) ∧
        (∃ v : ℝ, 0 < v ∧ deriv beta epsilon = v • R (1, deriv g t)) ∧
        ∃ cutoff > 0, ∀ ra ∈ Ioo (0 : ℝ) cutoff, ∀ r ∈ Ioo (0 : ℝ) cutoff,
          ∀ rb ∈ Ioo (0 : ℝ) cutoff,
            ∃ (C : ajc
              (m8.trans L).toHomeomorph.toOpenPartialHomeomorph
              f a b (L.symm w).1 (L.symm w).2 (L.symm w).1 (L.symm w).2 ra r)
              (D : ajc
              (m8.trans R).toHomeomorph.toOpenPartialHomeomorph
              g s t (R.symm w).1 (R.symm w).2 (R.symm w).1 (R.symm w).2 r rb),
              C.akz = alpha '' Icc (A - epsilon) A ∧
              D.akz = beta '' Icc 0 epsilon ∧
              C.carrier ⊆ (D0 ∪ D1 ∪ sigma '' Icc 0 T)ᶜ ∧
              D.carrier ⊆ (D0 ∪ D1 ∪ sigma '' Icc 0 T)ᶜ ∧
              C.carrier ⊆ closure U ∧ D.carrier ⊆ closure U ∧
              C.carrier \ C.akz ⊆ U ∧ D.carrier \ D.akz ⊆ U ∧
              C.akV = segment ℝ (alpha (A - epsilon)) (alpha (A - epsilon) + ra • w) ∧
              C.ajW = segment ℝ (alpha A) (alpha A + r • w) ∧
              D.akV = segment ℝ (alpha A) (alpha A + r • w) ∧
              D.ajW = segment ℝ (beta epsilon) (beta epsilon + rb • w) ∧
              C.carrier ∩ D.carrier = segment ℝ (alpha A) (alpha A + r • w) ∧
              ∃ W : Set d6, IsOpen W ∧ alpha A ∈ W ∧
                W ∩ closure U ⊆ C.carrier ∪ D.carrier := by
  intro w
  obtain ⟨cHy, czM, hO, hpO⟩ := oGw hs hA hB hT
    hr0 hr1 j6 hab has hbs cW hD0 hD1 cQX cQY
  have gv2 : r0 < A := by
    have := hr0.trans (div_le_div_of_nonneg_right (min_le_left A T) (by norm_num : (0 : ℝ) ≤ 3))
    linarith
  have oGC : r1 < B := by
    have := hr1.trans (div_le_div_of_nonneg_right (min_le_left B T) (by norm_num : (0 : ℝ) ≤ 3))
    linarith
  have hpK : alpha A ∉ sigma '' Icc 0 T := by
    rintro ⟨s, hs, he⟩
    exact hA.ne' (has A ⟨hA.le, le_rfl⟩ s hs he.symm).1
  obtain ⟨epsilon, hepsilon, eJu, heA, heB, amm⟩ :=
    uK0 ha hb hA hB hc
      (lt_min (sub_pos.mpr gv2) (sub_pos.mpr oGC)) hai hbi j6 hreg aks hab l7
      (isCompact_Icc.image hs) hpK hU hV hUV cW hfV acX hO hpO
  have he0 : epsilon < A - r0 := eJu.trans_le (min_le_left _ _)
  have he1 : epsilon < B - r1 := eJu.trans_le (min_le_right _ _)
  refine ⟨cHy, czM, epsilon, hepsilon, by linarith, he1, heA, ?_, ?_⟩
  · simpa only [zero_add] using heB
  · simpa only [zero_add] using amm
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace PoincareMT
theorem tQ6
    {M : Type*} [Qa M] [Qd lQ M]
    [Qe (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    (g : RiemannianMetric 3 M) (connection : aO g)
    (gamma : yW (M := M))
    (hsmooth : ContMDiff (𝓘(ℝ, ℝ)) (𝓡 3) ∞ (qo gamma))
    (l7 : ∀ t, jV (n := 3) (qo gamma) t ≠ 0)
    (kN : Function.Injective (gamma : q9 → M))
    (aAc : Nonempty (aok g gamma)) :
    Nonempty (aAy g connection gamma) := by
  obtain ⟨N, e, he, hemb, hinj⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 3) (M := M)
  let a : q9 := ⟨Complex.orthonormalBasisOneI.repr 1, by simp⟩
  let b : q9 := ⟨Complex.orthonormalBasisOneI.repr (-1), by simp⟩
  let c : q9 := ⟨Complex.orthonormalBasisOneI.repr Complex.I, by simp⟩
  have hab : a ≠ b := by
    intro h
    have hh := congrArg (fun z : q9 => Complex.orthonormalBasisOneI.repr.symm z) h
    norm_num [a, b] at hh
  have hac : a ≠ c := by
    intro h
    have hh := congrArg (fun z : q9 =>
      (Complex.orthonormalBasisOneI.repr.symm z).re) h
    norm_num [a, c] at hh
  have hbc : b ≠ c := by
    intro h
    have hh := congrArg (fun z : q9 =>
      (Complex.orthonormalBasisOneI.repr.symm z).re) h
    norm_num [b, c] at hh
  have aDY : qo gamma = gamma ∘ al7 := by
    funext t
    exact gamma.boundary (al7 t)
  have hs : ContMDiff (𝓘(ℝ, ℝ)) (𝓡 3) ∞ (gamma ∘ al7) := aDY ▸ hsmooth
  have hr : ∀ t, jV (n := 3) (gamma ∘ al7) t ≠ 0 := aDY ▸ l7
  exact tYr g connection e gamma a b c he hinj
    (tYs g e he hinj hemb.isEmbedding isCompact_univ
      gamma kN aAc a b c hab hac hbc)
    (fun F hmin => tYt g he hinj
      hemb.isEmbedding isCompact_univ gamma.continuous F hab hac hbc hmin)
    (tX4 connection e he hinj hemb.isEmbedding
      isCompact_univ gamma a b c)
    (tYu g connection e he hinj hemb.isEmbedding
      isCompact_univ gamma hs hr a b c hab hac hbc)
    (tQ1 g connection e he hemb.injective hinj gamma kN hs hr a b c)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.a0P
variable {M : Type u} [Qa M]
  [Qd (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qc M] [Qf M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
private theorem wd6
    (N P : d9 g) (hε : N.epsilon ≤ 1 / 1000)
    (jg : P.scale ≤ (1.01 : ℝ) * N.scale)
    {x : M} (hxP : x ∈ P.lK)
    (hx : x ∈ N.cO '' (univ ×ˢ
      Icc (-(3 / 4 : ℝ) * N.epsilon⁻¹) ((3 / 4 : ℝ) * N.epsilon⁻¹))) :
    P.lK ⊆ N.carrier := by
  obtain ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩ := hx
  have he := N.epsilon_pos
  have hs := N.iO
  have hsP := P.iO
  have hR := inv_pos.mpr he
  have ht' : t ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    constructor <;> linarith [ht.1, ht.2]
  have hzero : (0 : ℝ) ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    constructor <;> linarith
  have igB : |t| ≤ (3 / 4 : ℝ) * N.epsilon⁻¹ :=
    abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
  have pef : (1000 : ℝ) ≤ N.epsilon⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ he).mpr
    linarith
  have hroot : Real.sqrt (1 + N.epsilon) ≤ (1.01 : ℝ) := by
    have hh := Real.sq_sqrt (show 0 ≤ 1 + N.epsilon by linarith)
    nlinarith [Real.sqrt_nonneg (1 + N.epsilon)]
  have agO : N.cO (q, 0) ∈ N.lK := by
    rw [← N.bkT]
    exact mem_range_self q
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have mJ := N.dCf q hzero ht'
  simp only [sub_zero] at mJ
  have wd7 : N.scale * Real.sqrt (1 + N.epsilon) * |t| ≤
      (0.76 : ℝ) * N.scale * N.epsilon⁻¹ := by
    have hh := mul_le_mul
      (mul_le_mul_of_nonneg_left hroot hs.le) igB (abs_nonneg t) (by positivity)
    nlinarith [mul_pos hs hR]
  have hcenter : g.edist N.center (N.cO (q, t)) ≤
      ENNReal.ofReal ((2 * Real.pi) * N.scale +
        (0.76 : ℝ) * N.scale * N.epsilon⁻¹) := by
    calc
      _ ≤ g.edist N.center (N.cO (q, 0)) +
          g.edist (N.cO (q, 0)) (N.cO (q, t)) :=
        Manifold.riemannianEDist_triangle
      _ ≤ ENNReal.ofReal ((2 * Real.pi) * N.scale) +
          ENNReal.ofReal ((0.76 : ℝ) * N.scale * N.epsilon⁻¹) :=
        add_le_add (N.bR1
          N.aay agO)
          (mJ.trans (ENNReal.ofReal_le_ofReal wd7))
      _ = _ := (ENNReal.ofReal_add (by positivity) (by positivity)).symm
  intro y hy
  by_contra hout
  have jG := N.dbv hε hout
  have j4 : g.edist N.center y ≤
      ENNReal.ofReal ((2 * Real.pi) * N.scale +
        (0.76 : ℝ) * N.scale * N.epsilon⁻¹ + (2 * Real.pi) * P.scale) := by
    calc
      _ ≤ g.edist N.center (N.cO (q, t)) +
          g.edist (N.cO (q, t)) y := Manifold.riemannianEDist_triangle
      _ ≤ _ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity)]
        exact add_le_add hcenter (P.bR1 hxP hy)
  have hnum : (2 * Real.pi) * N.scale +
      (0.76 : ℝ) * N.scale * N.epsilon⁻¹ + (2 * Real.pi) * P.scale <
      (0.99 : ℝ) * N.scale * N.epsilon⁻¹ := by
    have h₁ := mul_le_mul_of_nonneg_right Real.pi_le_four hs.le
    have h₂ := mul_le_mul_of_nonneg_right Real.pi_le_four P.iO.le
    have h₃ := mul_le_mul_of_nonneg_left pef hs.le
    nlinarith
  exact (not_lt_of_ge (jG.trans j4))
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hnum)
theorem wd8 :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qa M]
        [Qd (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qc M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {ε : ℝ} (T : aaz g ε),
        ε ≤ ε₀ → T.fS8 → ∀ a b : ℤ, T.shape = .finite a b →
        ∀ P : d9 g, P.epsilon = ε →
        P.lK ⊆ (T.aeA : Set M) →
        ∃ i ∈ T.shape.active, P.lK ⊆ (T.b9 i).carrier := by
  obtain ⟨ε₁, hε₁, _, jg⟩ := d9.fS9.{u}
  obtain ⟨ε₂, hε₂, _, bfI⟩ := aaz.lE6.{u}
  refine ⟨min ε₁ (min ε₂ (1 / 1000)), lt_min hε₁ (lt_min hε₂ (by norm_num)),
    (min_le_right _ _).trans (min_le_right _ _), ?_⟩
  intro M _ _ _ _ _ _ _ g ε T hε w7 a b hshape P hP hsub
  have cQ := hε.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h₁ := hε.trans (min_le_left _ _)
  have h₂ := hε.trans ((min_le_right _ _).trans (min_le_left _ _))
  classical
  by_cases nZ : ∃ i ∈ T.shape.active, ∃ x ∈ P.lK,
      x ∈ (T.b9 i).cO '' (univ ×ˢ
        Icc (-(3 / 4 : ℝ) * (T.b9 i).epsilon⁻¹)
          ((3 / 4 : ℝ) * (T.b9 i).epsilon⁻¹))
  · obtain ⟨i, hi, x, hxP, hx⟩ := nZ
    have hiε := T.aaX i hi
    have hxN : x ∈ (T.b9 i).carrier := by
      have hR := inv_pos.mpr (T.b9 i).epsilon_pos
      apply (T.b9 i).bAR
        (r := (3 / 4 : ℝ) * (T.b9 i).epsilon⁻¹) (by linarith)
      simpa only [d9.bTF, neg_mul] using hx
    have hs := (jg (T.b9 i) P (hiε.symm ▸ h₁) (hP.symm ▸ h₁)
      ⟨x, subset_closure hxN, subset_closure (P.abQ hxP)⟩).2
    exact ⟨i, hi, wd6
      (T.b9 i) P (hiε.symm ▸ cQ) hs hxP hx⟩
  have aaD : T.shape.active = Icc a b := by rw [hshape]; rfl
  have hab : a ≤ b := by
    obtain ⟨i, hi⟩ := T.aBj
    rw [aaD] at hi
    exact hi.1.trans hi.2
  have ha : a ∈ T.shape.active := aaD.symm ▸ ⟨le_rfl, hab⟩
  have hb : b ∈ T.shape.active := aaD.symm ▸ ⟨hab, le_rfl⟩
  let A := (T.b9 a).region (-ε⁻¹) (-ε⁻¹ / 2)
  let B := (T.b9 b).region (ε⁻¹ / 2) ε⁻¹
  have hcover : P.lK ⊆ A ∪ B := by
    intro x hx
    obtain ⟨⟨i, hi⟩, hxi⟩ := mem_iUnion.mp (hsub hx)
    rcases T.lE7 w7 hi hxi with
      ⟨j, hj, hxj⟩ | ⟨aeH, eSx⟩ | ⟨hnext, aPb⟩
    · exact (nZ ⟨j, hj, x, hx, hxj⟩).elim
    · have heq : i = a := by rw [aaD] at hi aeH; simp only [mem_Icc] at *; omega
      exact Or.inl (by simpa only [A, heq] using eSx)
    · have heq : i = b := by rw [aaD] at hi hnext; simp only [mem_Icc] at *; omega
      exact Or.inr (by simpa only [B, heq] using aPb)
  have hdis : Disjoint A B := by
    rcases lt_or_eq_of_le hab with hlt | heq
    · exact (bfI T h₂ a ha b hb hlt).mono_left
        ((T.b9 a).bW9 _ _)
    · subst b
      apply disjoint_left.mpr
      intro x hx hy
      have he : 0 < ε := T.aaX a ha ▸ (T.b9 a).epsilon_pos
      have hR := inv_pos.mpr he
      change x ∈ (T.b9 a).region (-ε⁻¹) (-ε⁻¹ / 2) at hx
      change x ∈ (T.b9 a).region (ε⁻¹ / 2) ε⁻¹ at hy
      linarith [hx.2.2, hy.2.1]
  rcases P.e9t.isPreconnected.subset_or_subset
    ((T.b9 a).a5F _ _) ((T.b9 b).a5F _ _) hdis hcover with hA | hB
  · exact ⟨a, ha, hA.trans ((T.b9 a).bW9 _ _)⟩
  · exact ⟨b, hb, hB.trans ((T.b9 b).bW9 _ _)⟩
omit [Qc M] [Qf M] [T3Space M] in
private theorem lE8 (N : d9 g)
    {U : Set M} (hNU : N.carrier ⊆ U)
    {r : ℝ} (hr : 0 < r) (hrN : r < N.epsilon⁻¹)
    (h : aZ → ℝ) (hh : Ql h) (hbound : ∀ q, |h q| < r) :
    N.bv1 hr hrN h hh hbound '' U = U := by
  let e := N.bv1 hr hrN h hh hbound
  have hfix : EqOn e id Uᶜ := by
    intro x hx
    exact N.bXx hr hrN h hh hbound
      (fun hy => hx (hNU (N.bAR hrN hy)))
  have hi := hfix.image_eq_self
  rw [e.image_compl] at hi
  exact compl_injective hi
omit [Qd (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qc M] [Qf M] [T2Space M] [T3Space M] in
private theorem eat {U A B C : Set M} (e f : M ≃ₜ M)
    (heU : e '' U = U) (hfU : f '' U = U)
    (he : e '' A = B) (hf : f '' B = C) :
    (e.trans f) '' U = U ∧ (e.trans f) '' A = C := by
  constructor
  · change (f ∘ e) '' U = U
    rw [image_comp, heU, hfU]
  · change (f ∘ e) '' A = C
    rw [image_comp, he, hf]
omit [Qd (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qc M] [Qf M] [T2Space M] [T3Space M] in
private theorem peg {U A B : Set M} (e : M ≃ₜ M)
    (heU : e '' U = U) (he : e '' A = B) :
    e.symm '' U = U ∧ e.symm '' B = A := by
  constructor
  · calc
      e.symm '' U = e.symm '' (e '' U) := congrArg (e.symm '' ·) heU.symm
      _ = U := e.toEquiv.symm_image_image U
  · rw [← he]
    exact e.toEquiv.symm_image_image A
theorem wd9 :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qd (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qc M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {ε : ℝ} (T : aaz g ε),
        ε ≤ ε₀ → ∀ i ∈ T.shape.active, ∀ j ∈ T.shape.active,
        ∃ e : M ≃ₜ M, e '' (T.aeA : Set M) = T.aeA ∧
          e '' (T.b9 i).lK = (T.b9 j).lK := by
  obtain ⟨ε₀, hε₀, cQ, r7⟩ := d9.gDf.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g ε T hε
  have hsub (i : ℤ) (hi : i ∈ T.shape.active) :
      (T.b9 i).carrier ⊆ (T.aeA : Set M) :=
    fun x hx => mem_iUnion.mpr ⟨⟨i, hi⟩, hx⟩
  have hadj (i : ℤ) (hi : i ∈ T.shape.active) (hj : i + 1 ∈ T.shape.active) :
      ∃ e : M ≃ₜ M, e '' (T.aeA : Set M) = T.aeA ∧
        e '' (T.b9 i).lK = (T.b9 (i + 1)).lK := by
    let A := T.b9 i
    let B := T.b9 (i + 1)
    have hA : A.epsilon = ε := T.aaX i hi
    have hB : B.epsilon = ε := T.aaX (i + 1) hj
    let s := -(3 / 4 : ℝ) * B.epsilon⁻¹
    have hs : s ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹ := by
      dsimp [s]; constructor <;> linarith [inv_pos.mpr B.epsilon_pos]
    have aRG (q : aZ) : B.cO (q, s) ∈ A.carrier := by
      apply (T.aBY i hi hj).2
      refine ⟨B.acj ⟨mem_univ _, hs⟩, ?_⟩
      rw [B.aib ⟨mem_univ _, hs⟩, ← hB]
      dsimp [s]
      constructor <;> linarith [inv_pos.mpr B.epsilon_pos]
    obtain ⟨h, hh, hdom, heq, _⟩ := r7 A B (hA.symm ▸ hε) (hB.symm ▸ hε)
      hs aRG
    obtain ⟨r, hr, hrA, hbound⟩ := A.bPw h hh.continuous hdom
    obtain ⟨t, ht, htB, a0p⟩ := B.bPw (fun _ => s)
      continuous_const (fun _ => hs)
    let e := A.bv1 hr hrA h hh.continuous hbound
    let f := B.bv1 ht htB (fun _ => s) continuous_const a0p
    have heU : e '' (T.aeA : Set M) = T.aeA :=
      lE8 A (hsub i hi) hr hrA h hh.continuous hbound
    have hfU : f '' (T.aeA : Set M) = T.aeA :=
      lE8 B (hsub (i + 1) hj) ht htB
        (fun _ => s) continuous_const a0p
    have heS : e '' A.lK = range (fun q => B.cO (q, s)) :=
      (A.b1S hr hrA h hh.continuous hbound).trans heq.symm
    have hfS : f '' B.lK = range (fun q => B.cO (q, s)) :=
      B.b1S ht htB (fun _ => s) continuous_const a0p
    have hfi := peg f hfU hfS
    exact ⟨e.trans f.symm, eat e f.symm heU hfi.1 heS hfi.2⟩
  have hle (i j : ℤ) (hi : i ∈ T.shape.active) (hj : j ∈ T.shape.active) (hij : i ≤ j) :
      ∃ e : M ≃ₜ M, e '' (T.aeA : Set M) = T.aeA ∧
        e '' (T.b9 i).lK = (T.b9 j).lK := by
    have hn : ∀ n : ℕ, i + (n : ℤ) ∈ T.shape.active →
        ∃ e : M ≃ₜ M, e '' (T.aeA : Set M) = T.aeA ∧
          e '' (T.b9 i).lK = (T.b9 (i + (n : ℤ))).lK := by
      intro n
      induction n with
      | zero =>
        intro _
        exact ⟨Homeomorph.refl M, by simp, by simp⟩
      | succ n ih =>
        intro hn
        have hmid : i + (n : ℤ) ∈ T.shape.active :=
          T.shape.cIw.out hi hn ⟨by omega, by omega⟩
        have hnext : i + (n : ℤ) + 1 ∈ T.shape.active := by simpa [add_assoc] using hn
        obtain ⟨e, heU, he⟩ := ih hmid
        obtain ⟨f, hfU, hf⟩ := hadj (i + (n : ℤ)) hmid hnext
        exact ⟨e.trans f, (eat e f heU hfU he hf).1,
          by simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using
            (eat e f heU hfU he hf).2⟩
    have heq : i + ((j - i).toNat : ℤ) = j := by omega
    simpa only [heq] using hn (j - i).toNat (heq.symm ▸ hj)
  intro i hi j hj
  rcases le_total i j with hij | hji
  · exact hle i j hi hj hij
  · obtain ⟨e, heU, he⟩ := hle j i hj hi hji
    exact ⟨e.symm, peg e heU he⟩
omit [Qe (𝓡 3) ∞ M] [Qc M] [Qf M]
  [T2Space M] [T3Space M] in
private theorem wea
    {U K : Set M} (W : ae2 U) (hKU : K ⊆ U)
    (cW : frontier K = W.asu) (hint : (interior K).Nonempty) :
    ¬ Qh K := by
  intro hK
  have kF : (1 / 2 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  have agG {x : M} (hx : x ∈ W.asu) : (W.inverse x).2 = 1 / 2 := by
    obtain ⟨z, ⟨_, hz⟩, rfl⟩ := hx
    have hz' : z.2 = 1 / 2 := hz
    rw [W.tA ⟨mem_univ _, hz'.symm ▸ kF⟩, hz']
  have kO (side : Bool) : Disjoint (W.tail side (1 / 2)) (frontier K) := by
    rw [cW]
    apply disjoint_left.mpr
    intro x hx hxm
    have ht := ((W.a3d side kF).mp hx).2
    rw [agG hxm] at ht
    cases side <;> exact lt_irrefl _ ht
  have aAc (side : Bool) {x : M} (hx : x ∈ W.tail side (1 / 2))
      (hxK : x ∈ interior K) : W.tail side (1 / 2) ⊆ K :=
    (Poincare.Topology.beV
      (W.bJe side kF).isPreconnected (kO side)
      ⟨x, hx, hxK⟩).trans interior_subset
  obtain ⟨r, hr, abH, mo, _, _⟩ := W.cSx hK hKU
  have fTa : r ∈ Ioo (0 : ℝ) 1 := ⟨hr.1, by linarith [hr.2]⟩
  have hrc : 1 - r ∈ Ioo (0 : ℝ) 1 := by constructor <;> linarith [hr.1, hr.2]
  obtain ⟨x, hx⟩ := hint
  have hxU := hKU (interior_subset hx)
  have hne : (W.inverse x).2 ≠ 1 / 2 := by
    intro heq
    have hxm : x ∈ W.asu :=
      ⟨W.inverse x, ⟨mem_univ _, heq⟩, W.z7 hxU⟩
    exact (cW.symm ▸ hxm).2 hx
  rcases lt_or_gt_of_ne hne with hlo | hhi
  · have hsub := aAc false ((W.a3d false kF).mpr ⟨hxU, hlo⟩) hx
    obtain ⟨y, hy⟩ := (W.bJe false fTa).nonempty
    have hy' := (W.a3d false fTa).mp hy
    exact disjoint_left.mp abH hy
      (hsub ((W.a3d false kF).mpr ⟨hy'.1, hy'.2.trans hr.2⟩))
  · have hsub := aAc true ((W.a3d true kF).mpr ⟨hxU, hhi⟩) hx
    obtain ⟨y, hy⟩ := (W.bJe true hrc).nonempty
    have hy' := (W.a3d true hrc).mp hy
    have hylt : 1 - r < (W.inverse y).2 := by simpa using hy'.2
    exact disjoint_left.mp mo hy
      (hsub ((W.a3d true kF).mpr ⟨hy'.1, by dsimp; linarith [hr.2]⟩))
theorem wec :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qd (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qc M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {ε : ℝ} (T : aaz g ε),
        ε ≤ ε₀ → ∀ a b : ℤ, T.shape = .finite a b →
        ∀ i ∈ T.shape.active, ∀ K : Set M, K ⊆ (T.aeA : Set M) →
        frontier K = (T.b9 i).lK → (interior K).Nonempty → ¬ Qh K := by
  obtain ⟨ε₁, hε₁, cQ, hfinite⟩ :=
    aaz.lE9.{u}
  obtain ⟨ε₂, hε₂, _, aeF⟩ := wd9.{u}
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, (min_le_left _ _).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g ε T hε a b hshape i hi K hKU cW hint hK
  obtain ⟨D, j, hj, c, hc, asP⟩ := hfinite T (hε.trans (min_le_left _ _)) a b hshape
  obtain ⟨E, bqq⟩ := (T.b9 j).etU
  let q₀ := ((T.b9 j).dD (T.b9 j).center).1
  let W : ae2 (T.aeA : Set M) :=
    ae2.dCe T.aeA (E.trans D) q₀
  have agG : W.asu =
      range (fun q : aZ => (T.b9 j).cO (q, c)) := by
    dsimp only [W]
    rw [ae2.fPw, ← asP]
    congr 1
    funext q
    change (D (E ⟨(q, 1 / 2), mem_univ _, by norm_num⟩) : M) = _
    rw [bqq q]
  obtain ⟨e, heU, he⟩ := aeF T (hε.trans (min_le_right _ _)) i hi j hj
  have hc' : c ∈ Ioo (-(T.b9 j).epsilon⁻¹) (T.b9 j).epsilon⁻¹ := by
    simpa only [T.aaX j hj] using hc
  obtain ⟨r, hr, hrN, hbound⟩ := (T.b9 j).bPw
    (fun _ => c) continuous_const (fun _ => hc')
  let f := (T.b9 j).bv1 hr hrN (fun _ => c) continuous_const hbound
  have hfU : f '' (T.aeA : Set M) = T.aeA :=
    lE8 (T.b9 j)
      (fun x hx => mem_iUnion.mpr ⟨⟨j, hj⟩, hx⟩)
      hr hrN (fun _ => c) continuous_const hbound
  have hf : f '' (T.b9 j).lK = W.asu :=
    ((T.b9 j).b1S hr hrN
      (fun _ => c) continuous_const hbound).trans agG.symm
  let k := e.trans f
  have hk := eat e f heU hfU he hf
  apply wea W
    ((image_mono hKU).trans hk.1.subset)
  · rw [← k.image_frontier, cW]
    exact hk.2
  · rw [← k.image_interior]
    exact hint.image k
  · exact hK.image k.continuous
theorem pcS :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qa M]
        [Qd (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qc M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {ε : ℝ} (T : aaz g ε),
        ε ≤ ε₀ → T.fS8 → ∀ a b : ℤ, T.shape = .finite a b →
        ∀ C : nJ g, C.epsilon = ε → ¬ C.vQ ⊆ (T.aeA : Set M) := by
  obtain ⟨ε₁, hε₁, cQ, aaW⟩ := wd8.{u}
  obtain ⟨ε₂, hε₂, _, wee⟩ := wec.{u}
  obtain ⟨ε₃, hε₃, _, aeF⟩ := d9.peh.{u}
  refine ⟨min ε₁ (min ε₂ ε₃), lt_min hε₁ (lt_min hε₂ hε₃),
    (min_le_left _ _).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g ε T hε w7 a b hshape C hC hsub
  have fq : C.tZ.lK ⊆ (T.aeA : Set M) := by
    rw [← C.ar5]
    exact C.boX.trans hsub
  obtain ⟨i, hi, hiC⟩ := aaW T (hε.trans (min_le_left _ _)) w7 a b hshape
    C.tZ (C.aA0.trans hC) fq
  have hpos : 0 < ε := hC ▸ C.epsilon_pos
  obtain ⟨e, L, _, hL, hfix, _, he⟩ := aeF hpos
    (hε.trans ((min_le_right _ _).trans (min_le_right _ _)))
    (T.b9 i) C.tZ (T.aaX i hi)
    (C.aA0.trans hC) hiC
  have lP : e.symm '' C.vQ ⊆ (T.aeA : Set M) := by
    rintro _ ⟨x, hx, rfl⟩
    by_contra hout
    have h := hfix (e.symm x)
      (fun hy => hout (mem_iUnion.mpr ⟨⟨i, hi⟩, hL hy⟩))
    rw [e.apply_symm_apply] at h
    exact hout (h ▸ hsub hx)
  have cW : frontier (e.symm '' C.vQ) = (T.b9 i).lK := by
    rw [← e.symm.image_frontier, C.aFw,
      C.ar5, ← he]
    exact e.toEquiv.symm_image_image (T.b9 i).lK
  have hint : (interior (e.symm '' C.vQ)).Nonempty := by
    rw [← e.symm.image_interior, ← C.ar6]
    exact C.aA1.image e.symm
  exact wee T (hε.trans ((min_le_right _ _).trans (min_le_left _ _)))
    a b hshape i hi (e.symm '' C.vQ) lP cW hint
    (C.aCB.image e.symm.continuous)
end PoincareMT.a0P
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set TopologicalSpace
open scoped Manifold ContDiff
universe u
namespace PoincareMT.a0P
theorem wdE :
    ∃ atS : ℝ, 0 < atS ∧ atS ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qa M]
        [Qd (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qc M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ (C D : nJ g), D.epsilon ≤ atS →
          ∀ (U : Opens M) (T : ae2 (U : Set M)),
            C.j9.carrier ⊆ U → Disjoint C.vQ (U : Set M) →
            Disjoint C.vQ D.carrier →
            Qh (C.carrier ∪ (U : Set M) ∪ D.carrier) →
            (frontier (C.carrier ∪ (U : Set M)) ∩ D.carrier).Nonempty →
            Nonempty (ae2 (D.carrier ∩ (U : Set M))) := by
  obtain ⟨aLZ, h₁, cQ, htail⟩ :=
    nJ.pd4.{u}
  obtain ⟨a9d, h₂, -, bTE⟩ :=
    nJ.dTm.{u}
  refine ⟨min aLZ a9d, lt_min h₁ h₂, (min_le_left _ _).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g C D he U T j6 fO hCD hcompact kS
  obtain ⟨x, ag8, hxD⟩ := kS
  obtain ⟨a, ha, wdF⟩ := htail C D (he.trans (min_le_left _ _))
    U.isOpen j6 hCD hcompact
  have hR : 0 < D.epsilon⁻¹ := inv_pos.mpr D.epsilon_pos
  obtain ⟨t, hat, htR, hxt⟩ : ∃ t : ℝ, a < t ∧ t < D.epsilon⁻¹ ∧
      x ∈ D.vQ ∪ D.j9.region (-D.epsilon⁻¹) t := by
    rcases D.b1R ▸ hxD with aj8 | arW
    · obtain ⟨t, hat, htR⟩ := exists_between ha.2
      exact ⟨t, hat, htR, Or.inl aj8⟩
    · have beQ := (D.j9.aa3 x arW).2
      rw [D.afa] at beQ
      obtain ⟨t, ht, htR⟩ := exists_between (max_lt ha.2 beQ.2)
      exact ⟨t, (le_max_left _ _).trans_lt ht, htR,
        Or.inr ⟨arW, beQ.1, (le_max_right _ _).trans_lt ht⟩⟩
  let s := (t + D.epsilon⁻¹) / 2
  let delta := (D.epsilon⁻¹ - t) / 4
  have hs : s ∈ Ioo 0 D.epsilon⁻¹ := by
    dsimp [s]
    constructor <;> linarith [ha.1]
  have hdelta : 0 < delta := by dsimp [delta]; linarith
  have htl : t < s - delta := by dsimp [s, delta]; linarith
  have hlo : 0 < s - delta := ha.1.trans (hat.trans htl)
  have hhi : s + delta < D.epsilon⁻¹ := by dsimp [s, delta]; linarith
  have hs' : s ∈ Ioo (-D.j9.epsilon⁻¹) D.j9.epsilon⁻¹ := by
    rw [D.afa]
    exact ⟨(neg_lt_zero.mpr hR).trans hs.1, hs.2⟩
  obtain ⟨hK, hKD, hint, cW, -, lP⟩ :=
    bTE D (he.trans (min_le_right _ _)) s
      ⟨(neg_lt_zero.mpr hR).trans hs.1, hs.2⟩
  let K := D.vQ ∪ closure (D.j9.region (-D.epsilon⁻¹) s)
  have cfi : D.j9.region (s - delta) D.epsilon⁻¹ ⊆ U := by
    intro y hy
    exact wdF ⟨hy.1, (hat.trans htl).trans hy.2.1, hy.2.2⟩
  have ad6 : D.j9.region (s - delta) (s + delta) ⊆ U :=
    fun _ hy => cfi ⟨hy.1, hy.2.1, hy.2.2.trans hhi⟩
  have hxK : x ∈ interior K := by
    rw [hint]
    rcases hxt with hc | ht
    · exact Or.inl hc
    · exact Or.inr ⟨ht.1, ht.2.1, ht.2.2.trans (by linarith)⟩
  have hunion : D.carrier ∩ (U : Set M) = ((U : Set M) ∩ interior K) ∪
      D.j9.region (s - delta) D.epsilon⁻¹ := by
    rw [hint]
    apply Subset.antisymm
    · rintro y ⟨hyD, hyU⟩
      rcases D.b1R ▸ hyD with hc | j6
      · exact Or.inl ⟨hyU, Or.inl hc⟩
      · have hh := (D.j9.aa3 y j6).2
        rw [D.afa] at hh
        by_cases hys : (D.j9.dD y).2 < s
        · exact Or.inl ⟨hyU, Or.inr ⟨j6, hh.1, hys⟩⟩
        · exact Or.inr ⟨j6, by linarith [le_of_not_gt hys], hh.2⟩
    · rintro y (⟨hyU, hc | j6⟩ | j6)
      · exact ⟨D.a3e hc, hyU⟩
      · exact ⟨D.aoh j6.1, hyU⟩
      · exact ⟨D.aoh j6.1, cfi j6⟩
  have hinter : ((U : Set M) ∩ interior K) ∩
      D.j9.region (s - delta) D.epsilon⁻¹ =
        D.j9.region (s - delta) s := by
    rw [hint]
    apply Subset.antisymm
    · rintro y ⟨⟨-, hc | j6⟩, ht⟩
      · exact (disjoint_left.mp D.byD hc ht.1).elim
      · exact ⟨j6.1, ht.2.1, j6.2.2⟩
    · intro y hy
      have hh := (D.j9.aa3 y hy.1).2
      rw [D.afa] at hh
      have ht : y ∈ D.j9.region (s - delta) D.epsilon⁻¹ :=
        ⟨hy.1, hy.2.1, hh.2⟩
      exact ⟨⟨cfi ht, Or.inr ⟨hy.1, hh.1, hy.2.2⟩⟩, ht⟩
  have alQ : ∀ L : Set M, Qh L → L ⊆ U →
      ¬ (U : Set M) ∩ interior K ⊆ L ∧ ¬ (U : Set M) \ K ⊆ L := by
    have atQ := ((C.rO.union U.isOpen).frontier_eq ▸ ag8).2
    have an3 : x ∈ closure (U : Set M) := by
      have hx := frontier_subset_closure ag8
      have hCU : C.carrier ∪ (U : Set M) = C.vQ ∪ (U : Set M) := by
        rw [C.b1R, union_assoc, union_eq_right.mpr j6]
      rw [hCU, closure_union, C.eSu.closure_eq] at hx
      exact hx.resolve_left (fun h => atQ (Or.inl (C.a3e h)))
    have byb : x ∈ closure ((U : Set M) ∩ interior K) := by
      apply mem_closure_iff.mpr
      intro V hV hxV
      obtain ⟨y, hy, hyU⟩ := mem_closure_iff.mp an3 (V ∩ interior K)
        (hV.inter isOpen_interior) ⟨hxV, hxK⟩
      exact ⟨y, hy.1, hyU, hy.2⟩
    have hcB : C.tZ.center ∈ C.aa4 :=
      C.ar5.symm ▸ C.tZ.aay
    have pd5 := C.boX hcB
    have cJf : C.tZ.center ∉ U :=
      fun hc => disjoint_left.mp fO pd5 hc
    have hcK : C.tZ.center ∉ K :=
      fun hc => disjoint_left.mp hCD pd5 (hKD hc)
    have lEX : C.tZ.center ∈ closure (U : Set M) :=
      closure_mono ((C.j9.bW9 _ _).trans j6)
        (C.aUy hcB)
    have dTn : C.tZ.center ∈ closure ((U : Set M) \ K) := by
      apply mem_closure_iff.mpr
      intro V hV hcV
      obtain ⟨y, hy, hyU⟩ := mem_closure_iff.mp lEX (V ∩ Kᶜ)
        (hV.inter hK.isClosed.isOpen_compl) ⟨hcV, hcK⟩
      exact ⟨y, hy.1, hyU, hy.2⟩
    intro L hL hLU
    constructor
    · intro hsub
      exact atQ (Or.inr (hLU (hL.isClosed.closure_eq ▸ closure_mono hsub byb)))
    · intro hsub
      exact cJf (hLU (hL.isClosed.closure_eq ▸ closure_mono hsub dTn))
  have hlo' : -D.epsilon⁻¹ < s - delta := (neg_lt_zero.mpr hR).trans hlo
  obtain ⟨hcA, hcB, hcover, -, -⟩ := D.lEY U.isOpen
    T.aNT hK.isClosed hdelta hlo' hhi ad6 hint cW
  have wdG : -D.j9.epsilon⁻¹ < s - delta := by rwa [D.afa]
  have wdH : s + delta < D.j9.epsilon⁻¹ := by rwa [D.afa]
  obtain ⟨c, hcs, hct, hc, hci, azf⟩ := D.j9.lEZ wdG wdH
  obtain ⟨E, -⟩ := D.j9.etU
  let T' := E.symm.trans (T.toDiffeomorph U)
  have hS : range (fun q : aZ => c (q, 0)) =
      range (fun q : aZ => D.j9.cO (q, s)) := by
    congr 1
    funext q
    simpa only [add_zero] using azf (q, 0)
  obtain ⟨eta, jh, ae6i, F, hF⟩ :=
    Poincare.lE0 U T' hdelta c hcs
      (hct ▸ ad6) hc hci ((U : Set M) ∩ interior K) ((U : Set M) \ K)
      (U.isOpen.inter isOpen_interior) (U.isOpen.inter hK.isClosed.isOpen_compl) hcA hcB
      (disjoint_left.mpr fun _ hy hz => hz.2 (interior_subset hy.2))
      (by rw [hS, ← cW]; exact hcover) alQ
  have aos (p : e8) (hp : |p.2| < eta) :
      (F p : M) = D.j9.cO (p.1, s + p.2) :=
    (hF p hp).trans (azf p)
  have avB : range (fun q : aZ => (F (q, 0) : M)) = frontier K := by
    rw [cW]
    congr 1
    funext q
    simpa only [add_zero] using aos (q, 0) (by simpa using jh)
  let q := (D.j9.dD D.j9.center).1
  let p₀ : e8 := (q, -eta / 2)
  have hp₀ : p₀.2 < 0 := by dsimp [p₀]; linarith
  have ju4 : |p₀.2| < eta := by rw [abs_of_neg hp₀]; dsimp [p₀]; linarith
  have aqD : (F p₀ : M) ∈ (U : Set M) ∩ interior K := by
    have hdom : (q, s + p₀.2) ∈ D.j9.acG := by
      rw [d9.acG, D.afa]
      refine ⟨mem_univ _, ?_, ?_⟩ <;> dsimp [p₀] <;> linarith
    have hr : (F p₀ : M) ∈ D.j9.region (s - delta) s := by
      rw [aos p₀ ju4]
      refine ⟨D.j9.acj hdom, ?_⟩
      rw [D.j9.aib hdom]
      constructor <;> dsimp [p₀] <;> linarith
    exact (hinter.ge hr).1
  let : Qm aZ := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num))
  obtain ⟨-, hright⟩ := Poincare.Topology.lE1 U
    F.toHomeomorph (U.isOpen.inter isOpen_interior) (U.isOpen.inter hK.isClosed.isOpen_compl)
    hcA.isPreconnected (disjoint_left.mpr fun _ hy hz => hz.2 (interior_subset hy.2))
    (avB.symm ▸ hcover) hp₀ aqD
  have gDe (p : e8) : (F p : M) ∈ K ↔ p.2 ≤ 0 := by
    have h : (F p : M) ∉ K ↔ 0 < p.2 :=
      (and_iff_right (F p).property).symm.trans (hright p)
    simpa only [not_not, not_lt] using not_congr h
  obtain ⟨r, G, hr, -, in2, bCT⟩ :=
    D.j9.dRT (fun _ => s) contMDiff_const (fun _ => hs')
  have hG (p : e8) (hp : |p.2| < r) :
      (G p : M) = D.j9.cO (p.1, s + p.2) := by
    have h := D.j9.aif (G p).property
    rw [in2 p hp] at h
    exact h.symm
  have hpos (p : e8) (hp : 0 < p.2) :
      (G p : M) ∈ D.j9.region s D.epsilon⁻¹ := by
    refine ⟨(G p).property, ?_, ?_⟩
    · exact lt_of_not_ge fun h => (not_le_of_gt hp) ((bCT p).mp h)
    · simpa only [D.afa] using
        (D.j9.aa3 _ (G p).property).2.2
  have kO : Disjoint K (D.j9.region s D.epsilon⁻¹) := by
    have hcl : closure (D.j9.region (-D.epsilon⁻¹) s) ⊆
        (D.j9.region s D.epsilon⁻¹)ᶜ := by
      apply closure_minimal _ (D.j9.a5F s D.epsilon⁻¹).isClosed_compl
      exact fun _ hy hz => lt_asymm hy.2.2 hz.2.1
    apply disjoint_left.mpr
    intro y hy hz
    rcases hy with hc | j6
    · exact disjoint_left.mp D.byD hc hz.1
    · exact hcl j6 hz
  obtain ⟨W, P, -, hW⟩ := Poincare.fPu U D.j9.aeb
    F G (min eta r) (lt_min jh hr)
    (fun p hp => (aos p (hp.trans_le (min_le_left _ _))).trans
      (hG p (hp.trans_le (min_le_right _ _))).symm)
    (fun p q hp hq heq => disjoint_left.mp kO ((gDe p).mpr hp)
      (heq.symm ▸ hpos q hq))
  have k1I : (W : Set M) = D.carrier ∩ (U : Set M) := by
    rw [hW]
    apply Subset.antisymm
    · rintro y (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact ⟨hKD ((gDe p).mpr hp), (F p).property⟩
      · have hy := hpos p hp
        exact ⟨D.aoh hy.1, cfi ⟨hy.1, by linarith [hy.2.1], hy.2.2⟩⟩
    · intro y hy
      by_cases hyK : y ∈ K
      · left
        obtain ⟨p, hp⟩ := F.surjective ⟨y, hy.2⟩
        have hp' : (F p : M) = y := congrArg Subtype.val hp
        refine ⟨p, (gDe p).mp ?_, congrArg Subtype.val hp⟩
        change (F p : M) ∈ K
        rw [hp']
        exact hyK
      · right
        have eSv : y ∈ D.j9.region (s - delta) D.epsilon⁻¹ :=
          (hunion.le hy).resolve_left fun hi => hyK (interior_subset hi.2)
        have lE2 : s < (D.j9.dD y).2 := by
          by_contra hn
          rcases lt_or_eq_of_le (le_of_not_gt hn) with hl | heq
          · exact hyK (interior_subset (hinter.ge ⟨eSv.1, eSv.2.1, hl⟩).1.2)
          · have hys : y ∈ frontier K := by
              rw [cW]
              refine ⟨(D.j9.dD y).1, ?_⟩
              rw [← heq]
              exact D.j9.aif eSv.1
            exact hyK (hK.isClosed.frontier_subset hys)
        obtain ⟨p, hp⟩ := G.surjective ⟨y, eSv.1⟩
        have hp' : (G p : M) = y := congrArg Subtype.val hp
        refine ⟨p, ?_, congrArg Subtype.val hp⟩
        have hnot : ¬ (D.j9.dD (G p)).2 ≤ s := by
          rw [hp']
          exact not_le.mpr lE2
        exact lt_of_not_ge fun h => hnot ((bCT p).mpr h)
  have model : ae2 (W : Set M) :=
    ae2.dCe W (E.trans P)
      (D.j9.dD D.j9.center).1
  exact ⟨k1I ▸ model⟩
end PoincareMT.a0P
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT.nF
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Bilin" => E →L[ℝ] E →L[ℝ] ℝ
theorem u7G
    {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace E N]
    [IsManifold (𝓡 3) ∞ N]
    (g : RiemannianMetric 3 N) (U : TopologicalSpace.Opens N)
    (hfinite : ∀ p q : U, adk g (U : Set N) (p : N) (q : N) ≠ ⊤)
    (q : ℕ → U) (R : ℕ → ℝ) (hR : ∀ i, 0 < R i)
    {a : ℝ} (ha : 0 < a)
    (Psi : ℕ → PartialDiffeomorph (𝓡 3) (𝓡 3) E N ∞)
    (hsource : ∀ i, Metric.ball (0 : E) a ⊆ (Psi i).source)
    (hcenter : ∀ i, Psi i 0 = (q i : N))
    (lU : ∀ᶠ i in atTop, Psi i '' Metric.ball (0 : E) a ⊆ (U : Set N))
    (A : E → Bilin) (B : ℕ → E → Bilin)
    (hA : ∀ z ∈ Metric.ball (0 : E) a, ∀ v,
      (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ A z v v)
    (hB : ∀ i z, z ∈ Metric.ball (0 : E) a → ∀ v,
      (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ B i z v v ∧ B i z v v ≤ (9 / 4 : ℝ) * ‖v‖ ^ 2)
    (abE : TendstoUniformlyOn B A atTop (Metric.ball (0 : E) a))
    (lower upper : ℕ → ℝ)
    (jG : Tendsto lower atTop (𝓝 1)) (j4 : Tendsto upper atTop (𝓝 1))
    (jA7 : ∀ᶠ i in atTop, ∀ z ∈ Metric.ball (0 : E) a, ∀ v,
      lower i * B i z v v ≤
        RiemannianMetric.c7 (M13.ado g (R i) (hR i))
          (Psi i) z v v ∧
      RiemannianMetric.c7 (M13.ado g (R i) (hR i))
          (Psi i) z v v ≤
        upper i * B i z v v) :
    let V : TopologicalSpace.Opens E := ⟨Metric.ball 0 a, Metric.isOpen_ball⟩
    let K : Set E := Metric.closedBall 0 (a / 64)
    let k : K → V := fun z => ⟨z, Metric.closedBall_subset_ball (by linarith) z.property⟩
    letI : Nonempty V := ⟨⟨0, Metric.mem_ball_self ha⟩⟩
    letI := V.isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := V.isOpen.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 3) (n := ∞)
    ∀ h : RiemannianMetric 3 V,
      (∀ (z : V) v w, h.inner z v w = A z v w) →
    letI := aD6 g U hfinite
    ∃ x : ℕ → K → U,
      (∀ᶠ i in atTop, ∀ z : K, (x i z : N) = Psi i z) ∧
      (∀ z w : K, h.edist (k z) (k w) ≠ ⊤) ∧
      TendstoUniformlyOn
        (fun i (p : K × K) => Real.sqrt (R i) * dist (x i p.1) (x i p.2))
        (fun p => (h.edist (k p.1) (k p.2)).toReal) atTop univ ∧
      ∀ᶠ i in atTop, ∀ z : K,
        Real.sqrt (R i) * dist (x i z) (q i) ≤ 3 * a / 64 := by
  classical
  intro V K k
  let : Nonempty V := ⟨⟨0, Metric.mem_ball_self ha⟩⟩
  let := V.isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := V.isOpen.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 3) (n := ∞)
  intro h d7
  let := aD6 g U hfinite
  let aa1 : ℕ → RiemannianMetric 3 V := fun i =>
    idJ (M13.ado g (R i) (hR i))
      (Psi i) V (hsource i)
  let SK : Set V := {z | z.val ∈ K}
  have acM : ∀ c : ℝ, 1 < c → ∀ᶠ i in atTop, ∀ (z : V) (v : E),
      (aa1 i).inner z v v ≤ c ^ 2 * h.inner z v v ∧
        h.inner z v v ≤ c ^ 2 * (aa1 i).inner z v v := by
    intro c hc
    have hcomp := ContinuousLinearMap.u7H
      A B (fun i => RiemannianMetric.c7
        (M13.ado g (R i) (hR i)) (Psi i))
      (by norm_num : (0 : ℝ) < 1 / 4) hA abE lower upper jG j4 jA7 c hc
    filter_upwards [hcomp] with i hi
    intro z v
    simpa only [aa1, u7I, d7] using hi z z.property v
  have hcoeff : ∀ᶠ i in atTop, ∀ z ∈ Metric.ball (0 : E) a, ∀ v,
      (1 / 8 : ℝ) * ‖v‖ ^ 2 ≤
        RiemannianMetric.c7 (M13.ado g (R i) (hR i))
          (Psi i) z v v ∧
      RiemannianMetric.c7 (M13.ado g (R i) (hR i))
          (Psi i) z v v ≤
        (9 / 2 : ℝ) * ‖v‖ ^ 2 := by
    filter_upwards [(tendsto_order.mp jG).1 (1 / 2) (by norm_num),
      (tendsto_order.mp j4).2 2 (by norm_num), jA7] with i hlo hup hsq
    intro z hz v
    have hnonneg : 0 ≤ B i z v v :=
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (sq_nonneg ‖v‖)).trans
        (hB i z hz v).1
    constructor
    · calc
        (1 / 8 : ℝ) * ‖v‖ ^ 2 = (1 / 2 : ℝ) * ((1 / 4 : ℝ) * ‖v‖ ^ 2) := by ring
        _ ≤ (1 / 2 : ℝ) * B i z v v :=
          mul_le_mul_of_nonneg_left (hB i z hz v).1 (by norm_num)
        _ ≤ lower i * B i z v v := mul_le_mul_of_nonneg_right hlo.le hnonneg
        _ ≤ _ := (hsq z hz v).1
    · calc
        _ ≤ upper i * B i z v v := (hsq z hz v).2
        _ ≤ 2 * B i z v v := mul_le_mul_of_nonneg_right hup.le hnonneg
        _ ≤ 2 * ((9 / 4 : ℝ) * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hB i z hz v).2 (by norm_num)
        _ = (9 / 2 : ℝ) * ‖v‖ ^ 2 := by ring
  have azo : ∀ᶠ i in atTop, ∀ z ∈ SK, ∀ w ∈ SK,
      (aa1 i).edist z w ≤
        ENNReal.ofReal (Real.sqrt (9 / 2 : ℝ)) * edist (z : E) (w : E) := by
    filter_upwards [lU, hcoeff] with i hin hb
    intro z hz w hw
    exact (oPc
      (M13.ado g (R i) (hR i)) (Psi i) U ha
      (hsource i) hin hb z w hz hw).2.1
  have yT : Real.sqrt (9 / 2 : ℝ) ≤ 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 9 / 2),
      Real.sqrt_nonneg (9 / 2 : ℝ)]
  have hdiam : ∀ z ∈ SK, ∀ w ∈ SK, h.edist z w ≤ ENNReal.ofReal (3 * a / 16) := by
    obtain ⟨i, hi, hd⟩ := ((acM 2 (by norm_num)).and azo).exists
    intro z hz w hw
    have ano : h.edist z w ≤ ENNReal.ofReal 2 * (aa1 i).edist z w := by
      simpa only [id_eq] using (aa1 i).bSm h
        (F := id) contMDiff_id (by norm_num : (0 : ℝ) < 2)
        (fun x v => by
          simpa only [id_eq, mfderiv_id, ContinuousLinearMap.id_apply] using (hi x v).2) z w
    have hzw : dist (z : E) (w : E) ≤ a / 32 := by
      have hz0 : dist (z : E) 0 ≤ a / 64 := hz
      have hw0 : dist (w : E) 0 ≤ a / 64 := hw
      have ht := dist_triangle (z : E) 0 (w : E)
      rw [dist_comm (0 : E) (w : E)] at ht
      linarith
    have u7J : ENNReal.ofReal 2 * (aa1 i).edist z w ≤
        ENNReal.ofReal 2 * (ENNReal.ofReal (Real.sqrt (9 / 2 : ℝ)) *
          edist (z : E) (w : E)) := by
      gcongr
      exact hd z hz w hw
    refine (ano.trans u7J).trans ?_
    rw [edist_dist, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply ENNReal.ofReal_le_ofReal
    calc
      2 * (Real.sqrt (9 / 2 : ℝ) * dist (z : E) (w : E)) ≤
          2 * (3 * (a / 32)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul yT hzw (dist_nonneg) (by norm_num)) (by norm_num)
      _ = 3 * a / 16 := by ring
  have huniform := u7K
    h aa1 SK (by positivity : (0 : ℝ) ≤ 3 * a / 16) hdiam acM
  have u7L : TendstoUniformlyOn
      (fun i (p : K × K) => ((aa1 i).edist (k p.1) (k p.2)).toReal)
      (fun p => (h.edist (k p.1) (k p.2)).toReal) atTop univ :=
    (huniform.comp (fun p : K × K => (k p.1, k p.2))).mono
      (fun p _ => ⟨p.1.property, p.2.property⟩)
  let x : ℕ → K → U := fun i z =>
    if hin : Psi i '' Metric.ball (0 : E) a ⊆ (U : Set N) then
      ⟨Psi i z, hin ⟨z, (k z).property, rfl⟩⟩
    else q i
  have hx : ∀ᶠ i in atTop, ∀ z : K, (x i z : N) = Psi i z := by
    filter_upwards [lU] with i hi
    intro z
    simp only [x, dif_pos hi]
  have hreal : ∀ᶠ i in atTop, ∀ z w : K,
      Real.sqrt (R i) * dist (x i z) (x i w) =
        ((aa1 i).edist (k z) (k w)).toReal := by
    filter_upwards [lU, hcoeff] with i hin hb
    intro z w
    have hdist := (oPc
      (M13.ado g (R i) (hR i)) (Psi i) U ha
      (hsource i) hin hb (k z) (k w) z.property w.property).1
    have hxz : x i z = ⟨Psi i z, hin ⟨z, (k z).property, rfl⟩⟩ := by
      simp only [x, dif_pos hin]
    have hxw : x i w = ⟨Psi i w, hin ⟨w, (k w).property, rfl⟩⟩ := by
      simp only [x, dif_pos hin]
    rw [hxz, hxw, u7M, ← a2Z,
      ← u7N g U (R i) (hR i)]
    exact congrArg ENNReal.toReal hdist
  refine ⟨x, hx, ?_, ?_, ?_⟩
  · intro z w
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (hdiam (k z) z.property (k w) w.property)
  · apply u7L.congr
    exact hreal.mono fun i hi p _ => (hi p.1 p.2).symm
  · let z0 : K := ⟨0, Metric.mem_closedBall_self (by positivity)⟩
    filter_upwards [hx, hreal, azo] with i hi hre hd
    intro z
    have hz0 : x i z0 = q i := Subtype.ext ((hi z0).trans (hcenter i))
    rw [← hz0, hre z z0]
    have hbound := hd (k z) z.property (k z0) z0.property
    rw [edist_dist, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)] at hbound
    have oPd := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
    rw [ENNReal.toReal_ofReal (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)] at oPd
    refine oPd.trans ?_
    have hz : dist (z : E) 0 ≤ a / 64 := z.property
    calc
      Real.sqrt (9 / 2 : ℝ) * dist (k z : E) (k z0 : E) ≤ 3 * (a / 64) :=
        mul_le_mul yT hz dist_nonneg (by norm_num)
      _ = 3 * a / 64 := by ring
end PoincareMT.nF
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.nF
theorem vql :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qd (Qb ℝ (Fin 3)) M]
        [Qe (𝓡 3) ∞ M] [Qc M] [Qf M]
        [T3Space M] {g : RiemannianMetric 3 M},
        ∀ (H : axp g) (L : d9 g),
          H.epsilon ≤ oB → L.epsilon ≤ oB →
          L.IsSeparating → L.center ∈ closure H.X →
          ∀ N ∈ H.vP, N.center ∈ H.X → N.IsSeparating := by
  obtain ⟨cHi, alq, igv, agN⟩ :=
    axp.lrp.{u}
  obtain ⟨bL6, agt, _, hagree⟩ :=
    d9.oVK.{u}
  refine ⟨min cHi bL6, lt_min alq agt,
    (min_le_left _ _).trans igv, ?_⟩
  intro M _ _ _ _ _ ePg g H L hH hL hsep hclosure
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ ePg)
  obtain ⟨label, agN⟩ := agN H (hH.trans (min_le_left _ _))
  have agG : L.center ∈ L.region (-(1 : ℝ) / 2) (1 / 2) := by
    obtain ⟨hc, hz⟩ := (L.aDr L.center).mp L.aay
    refine ⟨hc, ?_⟩
    rw [hz]
    norm_num
  obtain ⟨x, fPj, hx⟩ := mem_closure_iff.mp hclosure
    (L.region (-(1 : ℝ) / 2) (1 / 2)) (L.a5F _ _) agG
  obtain ⟨N0, hN0, hcenter⟩ := H.bCK x hx
  have vqm : N0.epsilon ≤ bL6 := by
    rw [H.aR8 N0 hN0]
    exact hH.trans (min_le_right _ _)
  have iJ : N0.center ∈ L.region (-(1 : ℝ) / 2) (1 / 2) := by
    rw [hcenter]
    exact fPj
  have lpN : N0.IsSeparating :=
    (hagree L N0 (hL.trans (min_le_right _ _)) vqm iJ).mp hsep
  have hx0 : N0.center ∈ H.X := hcenter.symm ▸ hx
  have aRU := (agN N0 hN0 hx0).mpr lpN
  let : PreconnectedSpace H.X := Subtype.preconnectedSpace H.bho.isPreconnected
  intro N hN hxN
  apply (agN N hN hxN).mp
  exact (label.apply_eq_of_preconnectedSpace ⟨N.center, hxN⟩ ⟨N0.center, hx0⟩).trans aRU
theorem vl7 :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qd (Qb ℝ (Fin 3)) M]
        [Qe (𝓡 3) ∞ M] [Qc M] [Qf M]
        [T3Space M] {g : RiemannianMetric 3 M},
        ∀ (H : axp g) (L : d9 g),
          H.epsilon ≤ oB → L.epsilon ≤ oB →
          L.IsSeparating → L.center ∈ closure H.X →
          (∀ N ∈ H.vP, N.center ∈ H.X) →
          ∃ hsep : ∀ N ∈ H.vP, N.IsSeparating, lrq g H hsep := by
  obtain ⟨avU, aAO, cIk, aDB⟩ := vql.{u}
  obtain ⟨byq, aIi, _, ajU⟩ :=
    axp.jDV.{u}
  refine ⟨min avU byq, lt_min aAO aIi,
    (min_le_left _ _).trans cIk, ?_⟩
  intro M _ _ _ _ _ _ g H L hH hL hsep hclosure akf
  have hall : ∀ N ∈ H.vP, N.IsSeparating := fun N hN =>
    aDB H L (hH.trans (min_le_left _ _)) (hL.trans (min_le_left _ _))
      hsep hclosure N hN (akf N hN)
  exact ⟨hall, ajU H (hH.trans (min_le_right _ _)) hall⟩
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
open PoincareMT.d9
structure cgz {epsilon C A D₀ D : ℝ}
    {E : amR.{u} epsilon C A D₀ D}
    (S : a70 E) where
  nodes : List (ℝ × d9 (E.flow.metric E.time))
  nonempty : nodes ≠ []
  jC5 : (nodes.head nonempty).1 = S.lower
  terminal : MapsTo S.path (Icc (nodes.getLast nonempty).1 S.upper)
    (nodes.getLast nonempty).2.carrier
  vertex : ∀ p ∈ nodes, p.1 ∈ Icc S.lower S.upper ∧
    ∃ N ∈ S.cover.vP, (p.2 = N ∨ p.2 = N.reversed) ∧ S.path p.1 = p.2.center
  edges : nodes.IsChain (fun p q => p.1 < q.1 ∧
    ∃ P ∈ S.cover.vP,
      b1s p.2 P q.2 (γ := S.path) p.1 q.1 ∧
      d8v p.2 q.2 epsilon)
  covers : MapsTo S.path (Icc S.lower S.upper)
    {x | ∃ p ∈ nodes, x ∈ p.2.carrier}
theorem vom :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 10000 : ℝ) ∧
      ∀ {epsilon C A D₀ D : ℝ} (E : amR.{u} epsilon C A D₀ D)
        (S : a70 E),
        0 < E.flow.scalar ⟨E.time, E.basepoint⟩ → epsilon ≤ l8 →
          Nonempty (cgz S) := by
  obtain ⟨cIl, hEpos, dbq, hE⟩ :=
    vop.{u}
  obtain ⟨aLY, aja, _, hR⟩ := etF.{u}
  refine ⟨min cIl aLY, lt_min hEpos aja,
    (min_le_left _ _).trans dbq, ?_⟩
  intro epsilon C A D₀ D E S hbase cQ
  obtain ⟨n, hn, tail, avE, hchain, hlast, hcover⟩ := S.vm7
  let times := S.lower :: tail
  let choice (s : ℝ) (N : d9 (E.flow.metric E.time)) :=
    N = n s ∨ N = (n s).reversed
  let R (s t : ℝ) := s < t ∧ S.path t ∈ frontier (n s).carrier ∧
    MapsTo S.path (Ico s t) (n s).carrier
  let edge (s : ℝ) (N : d9 (E.flow.metric E.time))
      (t : ℝ) (Q : d9 (E.flow.metric E.time)) :=
    choice s N ∧ s < t ∧
      b1s N (n t) Q (γ := S.path) s t ∧
      d8v N Q epsilon
  have agu (s : ℝ) (_hs : s ∈ times) : ∃ N, choice s N :=
    ⟨n s, Or.inl rfl⟩
  have u6 (s : ℝ) (hs : s ∈ times) (t : ℝ) (ht : t ∈ times) (hst : R s t) :
      ∃ N Q, choice s N ∧ choice t Q ∧ edge s N t Q := by
    have hs' := avE s hs
    have ht' := avE t ht
    obtain ⟨N, Q, hN, H, eP3⟩ := hE E S hbase
      (cQ.trans (min_le_left _ _)) (n s) (hn s hs').1 (n t) (hn t ht').1
      s hs' t ht' hst.1 (hn s hs').2.symm (hn t ht').2.symm hst.2.2
      (by simpa only [(hn t ht').2] using hst.2.1)
    exact ⟨N, Q, hN, H.choice, hN, hst.1, H, eP3⟩
  have wD := (hR E S hbase (cQ.trans (min_le_right _ _))).2.1
  have lV (a : ℝ) (ha : a ∈ times) (b : ℝ) (_hb : b ∈ times)
      (c : ℝ) (hc : c ∈ times)
      (N Q W T : d9 (E.flow.metric E.time)) (_hab : R a b) (_hbc : R b c)
      (H₀ : edge a N b Q) (H₁ : edge b W c T) : Q = W := by
    have ha' := avE a ha
    have hc' := avE c hc
    have hNε : N.epsilon = epsilon := by
      have h := (S.cover.aR8 (n a) (hn a ha').1).trans S.byi
      rcases H₀.1 with hN | hN <;> simpa only [hN, a26] using h
    have hNU : N.carrier ⊆ S.aGk.carrier := by
      have hsub : (n a).carrier ⊆ S.aGk.carrier :=
        fun _ hx => wD ⟨n a, (hn a ha').1, hx⟩
      rcases H₀.1 with hN | hN <;> simpa only [hN, bkQ] using hsub
    exact vnv H₀.2.2.1 H₁.2.2.1 H₁.1
      (by
        rw [hNε]
        exact ((cQ.trans (min_le_left _ _)).trans dbq).trans (by norm_num))
      hNU (S.cRH.le.trans ha'.1) H₀.2.1
      (hc'.2.trans S.cRI.le) S.byp S.aGk.cmc
      S.aGk.etP S.aGk.minimizing
  obtain ⟨q, hmap, atG, voq⟩ :=
    List.vc3 times choice R edge hchain agu u6 lV
  have hmem (p : ℝ × d9 (E.flow.metric E.time)) (hp : p ∈ q) :
      p.1 ∈ times := by
    rw [← hmap]
    exact List.mem_map.mpr ⟨p, hp, rfl⟩
  have a7I : q ≠ [] := by
    intro hnil
    simp only [hnil, List.map_nil] at hmap
    change ([] : List ℝ) = S.lower :: tail at hmap
    cases hmap
  refine ⟨{ nodes := q
            nonempty := a7I
            jC5 := ?_
            terminal := ?_
            vertex := ?_
            edges := ?_
            covers := ?_ }⟩
  · cases q with
    | nil => exact False.elim (a7I rfl)
    | cons p ps => exact (List.cons.inj hmap).1
  · have jDK : (q.getLast a7I).1 =
        (S.lower :: tail).getLast (List.cons_ne_nil _ _) := by
      have hmne : q.map Prod.fst ≠ [] := by
        rw [hmap]
        exact List.cons_ne_nil _ _
      simpa only [hmap] using
        (List.getLast_map (f := Prod.fst) (l := q) hmne).symm
    intro t ht
    have hx := hlast (show t ∈ Icc
      ((S.lower :: tail).getLast (List.cons_ne_nil _ _)) S.upper from
        by simpa only [← jDK] using ht)
    rcases atG (q.getLast a7I) (List.getLast_mem a7I) with h | h <;>
      simpa only [h, bkQ, jDK] using hx
  · intro p hp
    have hs := avE p.1 (hmem p hp)
    refine ⟨hs, n p.1, (hn p.1 hs).1, atG p hp, ?_⟩
    have hcenter := (hn p.1 hs).2.symm
    rcases atG p hp with h | h <;> simpa only [h, gyD] using hcenter
  · apply voq.imp_of_mem_imp
    intro p q hp hq hpq
    exact ⟨hpq.2.1, n q.1, (hn q.1 (avE q.1 (hmem q hq))).1, hpq.2.2⟩
  · intro t ht
    obtain ⟨s, hs, hx⟩ := hcover ht
    have hs' : s ∈ q.map Prod.fst := hmap.symm ▸ hs
    obtain ⟨p, hp, hps⟩ := List.mem_map.mp hs'
    refine ⟨p, hp, ?_⟩
    have hx' : S.path t ∈ (n p.1).carrier := by simpa only [hps] using hx
    rcases atG p hp with h | h <;> simpa only [h, bkQ] using hx'
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
open PoincareMT.d9
theorem voP :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 1000 : ℝ) ∧
      ∀ {epsilon C A D₀ D : ℝ} (E : amR.{u} epsilon C A D₀ D)
        (S : a70 E),
        0 < E.flow.scalar ⟨E.time, E.basepoint⟩ → epsilon ≤ l8 →
        ∀ N₀ ∈ S.cover.vP, ∀ P₀ ∈ S.cover.vP,
        ∀ (N P Q R T V : d9 (E.flow.metric E.time)),
          (N = N₀ ∨ N = N₀.reversed) → (P = P₀ ∨ P = P₀.reversed) →
        ∀ tN ∈ Icc S.lower S.upper, ∀ tP ∈ Icc S.lower S.upper,
        ∀ tQ tR : ℝ, tN < tQ → tQ < tR → tR ≤ tP →
          b1s N R Q (γ := S.path) tN tQ →
          b1s Q V T (γ := S.path) tQ tR →
          S.path tP = P.center →
          Disjoint P.carrier (N.region (-epsilon⁻¹) (-epsilon⁻¹ / 2)) := by
  obtain ⟨bFO, bxp, fhE, hF⟩ := voT.{u}
  obtain ⟨bL6, agt, _, hA⟩ := oVo.{u}
  obtain ⟨aLY, aja, _, hR⟩ := etF.{u}
  let l8 := min bFO (min bL6 aLY)
  refine ⟨l8, lt_min bxp (lt_min agt aja),
    (min_le_left _ _).trans fhE, ?_⟩
  intro epsilon C A D₀ D E S hbase cQ N₀ hN₀ P₀ hP₀ N P Q R T V
    gy3 gy4 tN htN tP htP tQ tR hNQ hQR hRP H₀ H₁ hcP
  let g := E.flow.metric E.time
  have hNε : N.epsilon = epsilon := by
    have h := (S.cover.aR8 N₀ hN₀).trans S.byi
    rcases gy3 with rfl | rfl <;> simpa only [a26] using h
  have hPε : P.epsilon = epsilon := by
    have h := (S.cover.aR8 P₀ hP₀).trans S.byi
    rcases gy4 with rfl | rfl <;> simpa only [a26] using h
  have bSY : N.scale = N₀.scale := by
    rcases gy3 with rfl | rfl <;> simp only [jDL]
  have fhF : N.carrier = N₀.carrier := by
    rcases gy3 with rfl | rfl <;> simp only [bkQ]
  have ign : P.carrier = P₀.carrier := by
    rcases gy4 with rfl | rfl <;> simp only [bkQ]
  have voU : S.path tN = N₀.center := by
    have h := H₀.etL
    rcases gy3 with rfl | rfl <;> simpa only [gyD] using h
  obtain ⟨t₁, ht₁, _, _, voV, _⟩ := hA E S hbase
    (cQ.trans ((min_le_right _ _).trans (min_le_left _ _))) N₀ hN₀ tN htN voU
  have axB : g.pathELength S.path t₁ tN =
      ENNReal.ofReal ((0.3 : ℝ) * N.scale * N.epsilon⁻¹) := by
    simpa only [bSY, hNε, S.cover.aR8 N₀ hN₀, S.byi]
      using voV
  have wD := (hR E S hbase
    (cQ.trans ((min_le_right _ _).trans (min_le_right _ _)))).2.1
  have hNU : N.carrier ⊆ S.aGk.carrier := by
    rw [fhF]
    exact fun _ hx => wD ⟨N₀, hN₀, hx⟩
  have hPU : P.carrier ⊆ S.aGk.carrier := by
    rw [ign]
    exact fun _ hx => wD ⟨P₀, hP₀, hx⟩
  have hNP : tN < tP := hNQ.trans (hQR.trans_le hRP)
  have hP1 : tP < 1 := htP.2.trans_lt S.cRI
  have hN0 : 0 < tN := S.cRH.trans_le htN.1
  have hεF : N.epsilon ≤ bFO := by
    rw [hNε]
    exact cQ.trans (min_le_left _ _)
  obtain ⟨v, hv, oW, _, _⟩ := H₀.transition
  have hγN : MapsTo S.path (Icc tN v) N.carrier :=
    fun _ ht => H₀.edge ⟨ht.1, ht.2.trans_lt hv.2⟩
  have hsign := vjA N
    (hεF.trans fhE) hNU ht₁.1.le ht₁.2 hv.1
    (hv.2.le.trans ((hQR.le.trans hRP).trans hP1.le))
    S.byp S.aGk.cmc S.aGk.etP
    S.aGk.minimizing H₀.etL hγN oW axB
  have acH := voW H₀ H₁ hNQ hQR hRP
    (S.byp.mono (Icc_subset_Icc hN0.le hP1.le))
  have j8 := hF N P hεF (hPε.trans hNε.symm) hNU hPU ht₁.2 hNP
    (S.byp.mono (Icc_subset_Icc ht₁.1.le hP1.le)) H₀.etL hcP
    (fun a b ha hab hb => etC g
      (ht₁.1.le.trans ha) hab (hb.trans hP1.le) S.byp S.aGk.cmc
      S.aGk.etP S.aGk.minimizing)
    axB (by simpa only [neg_mul] using hsign.2) hsign.1 acH
  simpa only [hNε] using j8
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
open PoincareMT.d9
private theorem oVw
    {M : Type u} [Qa M]
    [Qd (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} {Q W : d9 g}
    (atG : Q = W ∨ Q = W.reversed) {x : M}
    (hx : x ∈ Q.region (-(3 * Q.epsilon⁻¹ / 4)) (3 * Q.epsilon⁻¹ / 4)) :
    x ∈ W.carrier ∧ |(W.dD x).2| ≤ 3 * W.epsilon⁻¹ / 4 := by
  have h : x ∈ Q.carrier ∧
      |(Q.dD x).2| ≤ 3 * Q.epsilon⁻¹ / 4 :=
    ⟨hx.1, abs_le.mpr ⟨hx.2.1.le, hx.2.2.le⟩⟩
  rcases atG with hQ | hQ <;>
    simpa only [hQ, bkQ, bL8, a26,
      abs_neg] using h
theorem vjP (P : kD.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 1000 : ℝ) ∧
      ∀ {epsilon C A D₀ D : ℝ} (E : amR.{u} epsilon C A D₀ D)
        (S : a70 E),
        0 < E.flow.scalar ⟨E.time, E.basepoint⟩ → epsilon ≤ l8 →
        ∀ N ∈ S.cover.vP, ∀ x ∈ N.carrier,
          ∃ W : d9 (E.flow.metric E.time), ∃ t ∈ Ioo (0 : ℝ) 1,
            W.epsilon = epsilon ∧ S.path t = W.center ∧
              W.carrier ⊆ S.aGk.carrier ∧
              S.path 0 ∉ W.carrier ∧ S.path 1 ∉ W.carrier ∧
              x ∈ W.carrier ∧
              |(W.dD x).2| ≤ 3 * W.epsilon⁻¹ / 4 := by
  obtain ⟨bPd, am1, fOQ, nNd⟩ := vnx P
  obtain ⟨jDN, lq1, _, aAg⟩ :=
    vpi.{u}
  obtain ⟨aLY, aja, _, wD⟩ := etF.{u}
  obtain ⟨cIl, hEpos, _, bOB⟩ :=
    jDj.{u}
  let l8 := min bPd (min jDN (min aLY cIl))
  refine ⟨l8, lt_min am1 (lt_min lq1 (lt_min aja hEpos)),
    (min_le_left _ _).trans fOQ, ?_⟩
  intro epsilon C A D₀ D E S hQ cQ N hN x hx
  have hεB : epsilon ≤ bPd := cQ.trans (min_le_left _ _)
  have hεO : epsilon ≤ jDN :=
    cQ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεR : epsilon ≤ aLY :=
    cQ.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have hεE : epsilon ≤ cIl :=
    cQ.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  have hε : epsilon ≤ 1 / 1000 := hεB.trans fOQ
  have hNε : N.epsilon = epsilon :=
    (S.cover.aR8 N hN).trans S.byi
  have hNU : N.carrier ⊆ S.aGk.carrier :=
    fun y hy => (wD E S hQ hεR).2.1 ⟨N, hN, hy⟩
  obtain ⟨hzero, hone⟩ := bOB E S hQ hεE
  have c9f : S.path 0 ∉ N.carrier := fun h => hzero ⟨N, hN, h⟩
  have vpk : S.path 1 ∉ N.carrier := fun h => hone ⟨N, hN, h⟩
  have hcenter := S.gyT N hN
  rw [S.cgA] at hcenter
  obtain ⟨t, ht, hcenter⟩ := hcenter
  have ht0 : 0 < t := S.cRH.trans_le ht.1
  have ht1 : t < 1 := ht.2.trans_lt S.cRI
  by_cases lP : |(N.dD x).2| ≤ 3 * N.epsilon⁻¹ / 4
  · exact ⟨N, t, ⟨ht0, ht1⟩, hNε, hcenter, hNU, c9f, vpk, hx, lP⟩
  obtain ⟨u, v, hu0, hut, htv, hv1, etN, etM, hleft, hright, dRI⟩ :=
    nNd E S hQ hεB N hN t ht hcenter
  obtain ⟨vpl, lq6, ePn, cqO, g6B, _⟩ :=
    dRI u (Or.inl rfl)
  obtain ⟨vpm, lq7, d75, cx8, cx1, _⟩ :=
    dRI v (Or.inr rfl)
  let dn0 := bPt vpl S.aiJ
  let a27 := bPt vpm S.aiJ
  have lq8 : dn0.epsilon = N.epsilon := hNε.symm
  have igr : a27.epsilon = N.epsilon := hNε.symm
  obtain ⟨aQA, gy5, cmj, gy6, aeB, aec, cbc, dRM, atY⟩ :=
    aAg N dn0 a27 (by rw [hNε]; exact hεO) lq8 igr hNU
      hu0.le hut htv hv1.le S.byp S.aGk.cmc
      S.aGk.etP S.aGk.minimizing hcenter
      lq6.symm lq7.symm hleft hright
      (by simpa only [dn0, bPt, lq6] using etN)
      (by simpa only [a27, bPt, lq7] using etM)
  have vpn : aQA.epsilon = epsilon := by
    rcases aeB with h | h <;> simpa only [h, a26] using hNε
  have vpo : cmj.epsilon = epsilon := by
    rcases aec with h | h <;> simpa only [h, a26] using hNε
  have dbe : x ∈ aQA.carrier := by
    rcases aeB with h | h <;> simpa only [h, bkQ] using hx
  have abo : 3 * aQA.epsilon⁻¹ / 4 < |(aQA.dD x).2| := by
    have h := lt_of_not_ge lP
    rcases aeB with hp | hp <;>
      simpa only [hp, a26, bL8, abs_neg] using h
  by_cases mo : aQA.epsilon⁻¹ / 2 < (aQA.dD x).2
  · have cRz : x ∈ aQA.region (aQA.epsilon⁻¹ / 2) aQA.epsilon⁻¹ :=
      ⟨dbe, mo, (aQA.aa3 x dbe).2.2⟩
    have hxQ := cbc.lpJ (by rw [vpn]; exact hε) cRz
    obtain ⟨hxP, lq9⟩ := oVw cbc.choice hxQ
    exact ⟨a27, v, ⟨ht0.trans htv, hv1⟩, rfl, lq7.symm,
      d75.trans S.aGk.gy1, cx8, cx1, hxP, lq9⟩
  · have ju : (aQA.dD x).2 < -aQA.epsilon⁻¹ / 2 := by
      have hA : 0 < aQA.epsilon⁻¹ := inv_pos.mpr aQA.epsilon_pos
      have hle := le_of_not_gt mo
      rcases le_total 0 (aQA.dD x).2 with hnonneg | atw
      · rw [abs_of_nonneg hnonneg] at abo
        linarith only [abo, hle, hA]
      · rw [abs_of_nonpos atw] at abo
        linarith only [abo, hA]
    have es8 : x ∈ cmj.carrier := by
      simpa only [atY, bkQ] using dbe
    have cRz : x ∈ cmj.region (cmj.epsilon⁻¹ / 2) cmj.epsilon⁻¹ := by
      refine ⟨es8, ?_, (cmj.aa3 x es8).2.2⟩
      simp only [atY, a26, bL8]
      linarith only [ju]
    have hxQ := dRM.lpJ (by rw [vpo]; exact hε) cRz
    obtain ⟨hxP, lq9⟩ := oVw dRM.choice hxQ
    exact ⟨dn0, u, ⟨hu0, hut.trans ht1⟩, rfl, lq6.symm,
      ePn.trans S.aGk.gy1, cqO, g6B, hxP, lq9⟩
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qa X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
theorem vwC
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (cQ : jEC G) :
    Nonempty (esO G) := by
  classical
  refine ⟨{
    lxV := ?_
    jAJ := ?_
    oOP := ?_ }⟩
  · intro T x E B δ hδ ko hcompact _ aJ2 K hK kq
    obtain ⟨τ₀, hτ₀, jGt, hbase⟩ := cQ T x E (B 0) (K 0) δ hδ ko
      (hcompact 0) (hK 0).1 (hK 0).2.1 (hK 0).2.2 kq
    let H := fun τ hτ cIS => Classical.choose (hbase τ hτ cIS)
    obtain ⟨b, hb⟩ := fh7 G x
    let A := fun τ hτ cIS =>
      o2B v8 jo j5 E (H τ hτ cIS) b hb
    have aR7 (k : ℕ) : ∃ η : ℝ, 0 < η ∧ η ≤ τ₀ ∧
        ∀ (τ : ℝ) (hτ : 0 < τ) (cIS : τ < τ₀), τ < η →
          B k ⊆ (H τ hτ cIS).carrier ∧
            ∀ Z ∈ B k, ∀ s ∈ Icc 0 τ, E.gamma Z (Real.sqrt s) ∈ K k := by
      obtain ⟨η, hη, _, hk⟩ := cQ T x E (B k) (K k) δ hδ ko
        (hcompact k) (hK k).1 (hK k).2.1 (hK k).2.2 kq
      refine ⟨min η τ₀, lt_min hη hτ₀, min_le_right _ _, ?_⟩
      intro τ hτ cIS hτη
      obtain ⟨Hk, hBk, w7⟩ := hk τ hτ (hτη.trans_le (min_le_left _ _))
      refine ⟨?_, w7⟩
      intro Z hZ
      exact ((H τ hτ cIS).bAB Z).mpr ((Hk.bAB Z).mp (hBk hZ))
    have hcover (Z : G.Horizontal x) : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
        ∃ hτ : 0 < τ, ∃ cIS : τ < τ₀, Z ∈ (H τ hτ cIS).carrier := by
      obtain ⟨k, hZ⟩ := aJ2 Z
      obtain ⟨η, hη, vLf, hk⟩ := aR7 k
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hη)] with τ hτ hτη
      have cIS : τ < τ₀ := hτη.trans_le vLf
      exact ⟨hτ, cIS, (hk τ hτ cIS hτη).1 hZ⟩
    refine ⟨τ₀, hτ₀, jGt, H, A, ?_, aR7, ?_⟩
    · intro τ hτ cIS
      exact gAI (H τ hτ cIS) (A τ hτ cIS)
    · have hlim := vLc v8 jo j5 E b hb
        hτ₀ H hcover
      apply hlim.congr'
      apply Eventually.of_forall
      intro τ
      dsimp only
      split_ifs with hτ cIS
      · exact (gAI (H τ hτ cIS) (A τ hτ cIS)).symm
      · rfl
      · rfl
  · intro T τ x E H A
    exact vLe H A
  · intro T iE x E τ₀ _ _ H₀ A₀ W hopen hne hm hW l₀ V _ _ hl hV
    exact vLg H₀ A₀
      (fun _ Hσ => ltF v8 jo j5 E Hσ)
      hW hne hopen hm hl hV
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace PoincareMT.bY
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
theorem phS
    {n : ℕ} (hn : 2 ≤ n) {M : Type u}
    [Qa M] [T3Space M] [SecondCountableTopology M]
    [Qm M] [NoncompactSpace M] [Qc M] [Qf M]
    [Qd (Qb ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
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
    (aBm : ∃ q, 0 < (F.connection 0).aF q) :
    ∀ t ≤ 0, ∀ p : M, (F.metric t).aEt p = 0 ∧
      Tendsto (fun r : ℝ =>
        ((F.metric t).e6 ((F.metric t).ball p r)).toReal / r ^ n)
        atTop (𝓝 0) := by
  apply wpD hC ?_ hn F
    hcomplete yZ hK hbound hκ ark aBm
  intro d hd C hNC G hc hop K hK hb κ hκ bJg hflat t ht p hbounded
  let : Qm C.carrier := connectedSpace_iff_univ.mpr C.connected
  let : NoncompactSpace C.carrier := hNC
  obtain ⟨A, hA⟩ := hbounded
  obtain ⟨x, _, hx⟩ := G.wpI hd hC hc hop
    hK hb hflat hκ bJg t ht.le p 0 A
  have hle := hA (mem_range_self x)
  exact (not_lt_of_ge hle) (by simpa only [mul_comm] using hx)
end PoincareMT.bY
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
open Proofs.je
local notation "Ic" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
private theorem xF7
    {F : kW.{u}} {C : l5.{u}}
    {g : RiemannianMetric 3 C.carrier} (N : d9 g)
    (U : TopologicalSpace.Opens C.carrier) {origin q s H : ℝ} {I : Set ℝ}
    (e : rJ F C origin q I U) (hs : s ∈ I)
    (gU : RiemannianMetric 3 U)
    (d7 : ∀ x : U, ∀ v w : TangentSpace (𝓡 3) x,
      gU.inner x v w = H * e.abL s hs x.val
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x w))
    {g0 : RiemannianMetric 3 U} (N0 : d9 g0)
    (hepsilon : N0.epsilon = N.epsilon)
    (apV : ∀ z : e8,
      z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ → (N0.cO z).val = N.cO z)
    (z : e8) (hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (v w : aiK z) :
    oP gU N0.cO z v w =
      H * azP e N.cO s z v w := by
  have hz0 : z.2 ∈ Ioo (-N0.epsilon⁻¹) N0.epsilon⁻¹ := hepsilon.symm ▸ hz
  have hN0 := (N0.acz.contMDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hz0⟩)).mdifferentiableAt (by simp)
  have hsub : Qo (𝓡 3) (𝓡 3)
      (Subtype.val : U → C.carrier) (N0.cO z) :=
    contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)
  have heq : (Subtype.val : U → C.carrier) ∘ N0.cO =ᶠ[𝓝 z] N.cO := by
    filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds
      (show z ∈ univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ from ⟨mem_univ _, hz⟩)] with p hp
    exact apV p hp.2
  have hderiv := (mfderiv_comp z hsub hN0).symm.trans heq.mfderiv_eq
  have hv := congrArg (fun L => L v) hderiv
  have hw := congrArg (fun L => L w) hderiv
  change mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) (N0.cO z)
    (mfderiv Ic (𝓡 3) N0.cO z v) = mfderiv Ic (𝓡 3) N.cO z v at hv
  change mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) (N0.cO z)
    (mfderiv Ic (𝓡 3) N0.cO z w) = mfderiv Ic (𝓡 3) N.cO z w at hw
  have hr := d7 (N0.cO z)
    (mfderiv Ic (𝓡 3) N0.cO z v) (mfderiv Ic (𝓡 3) N0.cO z w)
  rw [hv, hw, apV z hz] at hr
  simpa only [oP, azP, dif_pos hs,
    rJ.abL] using hr
theorem xAp
    (P : alX.{u}) {F : kW.{u}} {C : l5.{u}}
    {g : RiemannianMetric 3 C.carrier} (N : d9 g)
    {T q k H tau dr : ℝ} (hk : 0 < k) (hH : 0 < H) (kB : 0 < tau)
    (jg : N.scale⁻¹ ^ 2 = q * k)
    (lB : MapsTo (fun u : ℝ => u / k) (Icc (-1 : ℝ) 0) (Icc (-tau) 0))
    (e : rJ F C T q (Icc (-tau) 0) N.carrier)
    (hzero : ∀ hz, ∀ x ∈ N.carrier, ∀ v w : TangentSpace (𝓡 3) x,
      e.abL 0 hz x v w = q * g.inner x v w)
    (acg : aiP N.epsilon (Icc (-1 : ℝ) 0)
      (fun u z v w => k * azP e N.cO (u / k) z v w)) :
    let U : TopologicalSpace.Opens C.carrier := ⟨N.carrier, N.rO⟩
    ∃ G : bY 3 U (Ioc (-(dr + H * tau)) (-dr)),
      ∃ older : jMX (cJW U) G (-dr) N.epsilon,
        older.b9.center.val = N.center ∧ older.b9.carrier = univ ∧
        older.b9.scale ^ 2 = H / k ∧
        (∀ z : e8, z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
          (older.b9.cO z).val = N.cO z) ∧
        ∀ u ∈ Icc (-(dr + H * tau)) (-dr), ∀ hu : (u + dr) / H ∈ Icc (-tau) 0,
          ∀ x : U, ∀ v w : TangentSpace (𝓡 3) x,
            (G.metric u).inner x v w = H * e.abL ((u + dr) / H) hu x.val
              (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x v)
              (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x w) := by
  let U : TopologicalSpace.Opens C.carrier := ⟨N.carrier, N.rO⟩
  have hne : (U : Set C.carrier).Nonempty :=
    ⟨N.center, N.abQ N.aay⟩
  obtain ⟨G0, hG0⟩ := lWT P kB U hne e
  let I : mO := {
    domain := Icc (-tau) 0
    ordConnected := G0.interval
    nontrivial := G0.nontrivial }
  obtain ⟨R⟩ := M13.fNN I G0 H hH (dr / H)
  have pK7 (u : ℝ) : am6 H (dr / H) u = (u + dr) / H := by
    dsimp only [am6]
    ring
  have avE : MapsTo (fun u : ℝ => (u + dr) / H)
      (Icc (-(dr + H * tau)) (-dr)) (Icc (-tau) 0) := by
    intro u hu
    constructor
    · apply (le_div_iff₀ hH).mpr
      nlinarith only [hu.1]
    · exact div_nonpos_of_nonpos_of_nonneg (by linarith only [hu.2]) hH.le
  have hsub : Ioc (-(dr + H * tau)) (-dr) ⊆ (alD H hH (dr / H) I).domain := by
    intro u hu
    apply (a4i H hH (dr / H) I u).mpr
    rw [pK7]
    exact avE ⟨hu.1.le, hu.2⟩
  have hspan : 0 < H * tau := mul_pos hH kB
  let G : bY 3 U (Ioc (-(dr + H * tau)) (-dr)) := {
    metric := R.flow.metric
    connection := R.flow.connection
    interval := ordConnected_Ioc
    nontrivial := ⟨-dr - H * tau / 2, ⟨by linarith only [hspan], by linarith only [hspan]⟩,
      -dr, ⟨by linarith only [hspan], le_rfl⟩, by linarith only [hspan]⟩
    smooth := R.flow.smooth.mono (Set.prod_mono hsub Subset.rfl)
    equation := fun t ht x v w => (R.flow.equation t (hsub ht) x v w).mono hsub }
  have yA (u : ℝ) (hu : u ∈ Icc (-(dr + H * tau)) (-dr))
      (z8 : (u + dr) / H ∈ Icc (-tau) 0) (x : U) (v w : TangentSpace (𝓡 3) x) :
      (G.metric u).inner x v w = H * e.abL ((u + dr) / H) z8 x.val
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x w) := by
    have hm := R.ahN u x v w
    rw [pK7, (hG0 _ (avE hu) x).1 v w] at hm
    exact hm
  have hq : 0 < q := e.iO
  have hQ : 0 < q * H := mul_pos hq hH
  let scaled := N.cJC (q * H) hQ
  have hjoin : (-dr : ℝ) ∈ Icc (-(dr + H * tau)) (-dr) :=
    ⟨by linarith only [hspan], le_rfl⟩
  have xF8 : (0 : ℝ) ∈ Icc (-tau) 0 := ⟨by linarith only [kB], le_rfl⟩
  have iws (x : U) (v w : TangentSpace (𝓡 3) x) :
      (G.metric (-dr)).inner x v w = (M13.ado g (q * H) hQ).inner x.val
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x w) := by
    have hm := yA (-dr) hjoin (avE hjoin) x v w
    simp only [neg_add_cancel, zero_div] at hm
    rw [hm, hzero xF8 x.val x.property, M13.bHZ]
    ring
  obtain ⟨N0, hepsilon, bSY, aeS, hcenter, o7, apV⟩ :=
    gHG scaled U rfl (G.metric (-dr)) (G.connection (-dr)) iws
  have gza : N0.scale ^ 2 = H / k := by
    rw [bSY]
    change (Real.sqrt (q * H) * N.scale) ^ 2 = H / k
    rw [mul_pow, Real.sq_sqrt hQ.le]
    have hprod : N.scale ^ 2 * (q * k) = 1 := by
      rw [← jg, ← mul_pow, mul_inv_cancel₀ N.iO.ne', one_pow]
    apply (eq_div_iff hk.ne').mpr
    calc
      (q * H * N.scale ^ 2) * k = H * (N.scale ^ 2 * (q * k)) := by ring
      _ = H := by rw [hprod, mul_one]
  have xF9 : N0.scale⁻¹ ^ 2 = k / H := by rw [inv_pow, gza, inv_div]
  have acR : 1 / k ≤ tau := by
    have h := (lB (show (-1 : ℝ) ∈ Icc (-1 : ℝ) 0 from ⟨le_rfl, by norm_num⟩)).1
    change -tau ≤ -1 / k at h
    rw [neg_div] at h
    linarith only [h]
  have aEm : Ioc (-dr - N0.scale ^ 2) (-dr) ⊆ Ioc (-(dr + H * tau)) (-dr) := by
    intro t ht
    rw [gza] at ht
    have hmul := mul_le_mul_of_nonneg_left acR hH.le
    have hdiv : H * (1 / k) = H / k := by ring
    rw [hdiv] at hmul
    exact ⟨by linarith only [ht.1, hmul], ht.2⟩
  have mK : aiP N.epsilon (Ioc (-1 : ℝ) 0)
      (fun s z v w => N0.scale⁻¹ ^ 2 *
        oP (G.metric (-dr + s * N0.scale ^ 2)) N0.cO z v w) := by
    have hf : aiP N.epsilon (Ioc (-1 : ℝ) 0)
        (fun u z v w => k * azP e N.cO (u / k) z v w) := by
      obtain ⟨hs, bound, hb, hbound⟩ := acg
      exact ⟨fun u hu => hs u ⟨hu.1.le, hu.2⟩, bound, hb,
        fun u hu => hbound u ⟨hu.1.le, hu.2⟩⟩
    apply hf.congr_cylinder
    intro s hs z hz v w
    have ht : -dr + s * N0.scale ^ 2 ∈ Icc (-(dr + H * tau)) (-dr) := by
      have ht' := aEm (show -dr + s * N0.scale ^ 2 ∈ Ioc (-dr - N0.scale ^ 2) (-dr) from
        ⟨by nlinarith only [hs.1, sq_pos_of_pos N0.iO],
          by nlinarith only [hs.2, sq_nonneg N0.scale]⟩)
      exact ⟨ht'.1.le, ht'.2⟩
    have htime : ((-dr + s * N0.scale ^ 2) + dr) / H = s / k := by
      rw [gza]
      field_simp
      ring
    have hm : ∀ x : U, ∀ a b : TangentSpace (𝓡 3) x,
        (G.metric (-dr + s * N0.scale ^ 2)).inner x a b = H *
          e.abL (s / k) (lB ⟨hs.1.le, hs.2⟩) x.val
            (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x a)
            (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x b) := by
      intro x a b
      have h := yA _ ht (avE ht) x a b
      simpa only [htime] using h
    have hn := xF7 N U e (lB ⟨hs.1.le, hs.2⟩)
      (G.metric (-dr + s * N0.scale ^ 2)) hm N0 hepsilon apV z hz v w
    rw [hn, xF9]
    field_simp
  let older : jMX (cJW U) G (-dr) N.epsilon := {
    b9 := N0
    aaX := hepsilon
    a9U := aeS
    jMY := aEm
    comparison := mK }
  exact ⟨G, older, hcenter, o7, gza, apV, yA⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
open Proofs.je
local notation "Ic" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
variable {F : kW.{u}} {T : ℝ} {hT : T ∈ F.lG}
  [Nonempty (F.slice T).carrier] {i : Fin (F.event T hT).w6} {A : ℝ}
  {S : anL F.n5} {eta : ℝ}
  {J : Set ℝ} {V : Set (F.slice T).carrier}
  (e : rJ F (F.slice T) T ((F.parameters.h T)⁻¹ ^ 2) J V)
  (initial : asT F T hT i A)
  (comparison : atT F S A eta e initial.chart)
  (hh : 0 < F.parameters.h T) {g : RiemannianMetric 3 cZ}
  (N : d9 g) {epsilon s H c : ℝ}
  (hsource : N.carrier ⊆ F.n5.metric.ball 0 A)
  (hdomain : ∀ r ∈ Ioo (-epsilon⁻¹) epsilon⁻¹,
    r + c ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
  (lB : MapsTo (fun u : ℝ => s + u / H) (Icc (-H * s) 0) J)
  (U : TopologicalSpace.Opens (F.slice T).carrier) {x : U}
  (patch : cTq (cJW U) epsilon⁻¹ x)
  (apV : ∀ z : e8, z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ →
    (patch.coordinate z).val = initial.chart (N.cO (ayO 1 c z)))
  {I : Set ℝ} (G : bY 3 U I)
  (d7 : ∀ u (hu : u ∈ Icc (-H * s) 0) (y : U) (v w : TangentSpace (𝓡 3) y),
    (G.metric u).inner y v w = H * e.abL (s + u / H) (lB hu) y.val
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → (F.slice T).carrier) y v)
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → (F.slice T).carrier) y w))
include hsource hdomain apV d7
theorem xHx
    (u : ℝ) (hu : u ∈ Icc (-H * s) 0) (z : e8)
    (hz : z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹) (v w : aiK z) :
    oP (G.metric u) patch.coordinate z v w =
      dUO e initial comparison hh N s H c lB u z v w := by
  let phi := aXu e initial comparison (s + u / H) (lB hu)
  let q := (F.parameters.h T)⁻¹ ^ 2
  let g' := aEY (F.metric (T + (s + u / H) / q)) q
    (sq_pos_of_pos (inv_pos.mpr hh))
  let caq := ayO 1 c
  let f := initial.chart ∘ N.cO ∘ caq
  have hAz : (caq z).2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    simpa only [caq, ayO, one_mul] using hdomain z.2 hz
  have hpoint := hsource (N.a4z hAz)
  have hN := (N.acz.contMDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hAz⟩)).mdifferentiableAt (by simp)
  have hA : Qo Ic Ic caq z :=
    (eUV 1 c).mdifferentiableAt (by simp)
  have xHy := initial.a4n.contMDiffAt
    ((Proofs.wI.aVT initial).open_source.mem_nhds hpoint)
  have ahL := xHy.mdifferentiableAt (by simp)
  have hf : Qo Ic (𝓡 3) f z := (ahL.comp (caq z) hN).comp z hA
  have amm : Qo Ic (𝓡 3) (patch.coordinate : e8 → U) z :=
    (patch.av5.contMDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hz⟩)).mdifferentiableAt (by simp)
  have hsub : Qo (𝓡 3) (𝓡 3)
      (Subtype.val : U → (F.slice T).carrier) (patch.coordinate z) :=
    contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)
  have heq : (Subtype.val : U → (F.slice T).carrier) ∘ patch.coordinate =ᶠ[𝓝 z] f := by
    filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds
      (show z ∈ univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹ from ⟨mem_univ _, hz⟩)] with p hp
    exact apV p hp.2
  have hd := (mfderiv_comp z hsub amm).symm.trans heq.mfderiv_eq
  have hv := congrArg (fun L => L v) hd
  have hw := congrArg (fun L => L w) hd
  change mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → (F.slice T).carrier) (patch.coordinate z)
    (mfderiv Ic (𝓡 3) patch.coordinate z v) = mfderiv Ic (𝓡 3) f z v at hv
  change mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → (F.slice T).carrier) (patch.coordinate z)
    (mfderiv Ic (𝓡 3) patch.coordinate z w) = mfderiv Ic (𝓡 3) f z w at hw
  have yA := d7 u hu (patch.coordinate z)
    (mfderiv Ic (𝓡 3) patch.coordinate z v) (mfderiv Ic (𝓡 3) patch.coordinate z w)
  rw [hv, hw, apV z hz] at yA
  have hV : IsOpen V := comparison.choose_spec.2.2.2.1 ▸
    (Proofs.wI.aVT initial).open_target
  have hfV : f z ∈ V := comparison.choose_spec.2.2.2.1 ▸
    mem_image_of_mem initial.chart hpoint
  have he := (e.aa6 (s + u / H) (lB hu) |>.contMDiffAt
    (hV.mem_nhds hfV)).mdifferentiableAt (by simp)
  have aar := mfderiv_comp z he hf
  have xHz : N.cO (caq z) ∈ phi.source := by
    rw [ddz]
    exact hpoint
  have jw := (phi.contMDiffOn.contMDiffAt
    (phi.open_source.mem_nhds xHz)).mdifferentiableAt (by simp)
  have oq := mfderiv_comp z (jw.comp (caq z) hN) hA
  have axC : oP g' ((phi ∘ N.cO) ∘ caq) z v w =
      awJ 1 c (oP g' (phi ∘ N.cO)) z v w := by
    unfold oP awJ
    rw [oq]
    simp only [ContinuousLinearMap.comp_apply, Function.comp_apply, caq,
      ivT]
  calc
    oP (G.metric u) patch.coordinate z v w =
        H * e.abL (s + u / H) (lB hu) (f z)
          (mfderiv Ic (𝓡 3) f z v) (mfderiv Ic (𝓡 3) f z w) := yA
    _ = H * oP g' (e.forward (s + u / H) (lB hu) ∘ f) z v w := by
      unfold oP
      rw [aar]
      rfl
    _ = dUO e initial comparison hh N s H c lB u z v w := by
      simp only [dUO, dif_pos hu]
      rw [← axC]
      rfl
theorem pJu
    (acg : aiP epsilon (Icc (-H * s) 0)
      (dUO e initial comparison hh N s H c lB)) :
    aiP epsilon (Icc (-H * s) 0)
      (fun u => oP (G.metric u) patch.coordinate) := by
  apply acg.congr_cylinder
  intro u hu z hz v w
  exact (xHx e initial comparison hh N hsource hdomain lB
    U patch apV G d7 u hu z hz v w).symm
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ENNReal Manifold ContDiff Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Bilin" => E →L[ℝ] E →L[ℝ] ℝ
private noncomputable local instance aff5 :
    Qj (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance aff6 :
    Qp ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private noncomputable local instance aff7 :
    Qj Bilin := ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance aff8 :
    Qp ℝ Bilin := ContinuousLinearMap.toNormedSpace
variable {S : aew.{u}} {H : ℝ≥0∞}
  (G : ab9 S (acV H))
private local instance aff9 : Qa G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance afga : Qd E G.limit.carrier.carrier :=
  G.limit.carrier.chartedSpace
private local instance afgb : Qe (𝓡 3) ∞ G.limit.carrier.carrier :=
  G.limit.carrier.isManifold
local notation "U" => (fun j : ℕ => TopologicalSpace.Opens.mk
  (G.exhaustion.space j) (G.exhaustion.ak0 j))
theorem xN1
    (F : ℕ → kW.{u}) (base Q : ℕ → ℝ) (hQ : ∀ k, 0 < Q k)
    (j N : ℕ → ℕ) (d : ℕ → ℝ) (hd : ∀ m, 0 < d m)
    (hc : ∀ m, -H.toReal + d m / 4 ≤ 0)
    (A : ∀ m, ℕ → bY 3 (U (j m)) (Icc (-(H.toReal + d m / 2)) 0))
    (σ η : ℕ → ℕ) (hη : StrictMono η)
    (ψ : ∀ k, PartialDiffeomorph (𝓡 3) (𝓡 3) G.limit.rS.carrier
      ((F (G.subsequence (σ (η k)))).slice
        (base (G.subsequence (σ (η k))) + -H.toReal / Q (G.subsequence (σ (η k))))).carrier ∞)
    (aar : ∀ m, ∀ᶠ k in atTop,
      ∃ b, ∃ ht : -H.toReal ∈ Icc b 0,
        ∃ e : rJ (F (G.subsequence (σ (η k)))) G.limit.rS
            (base (G.subsequence (σ (η k)))) (Q (G.subsequence (σ (η k))))
            (Icc b 0) (U (j m)),
          EqOn (ψ k) (e.forward (-H.toReal) ht) (U (j m)) ∧
          ∀ (x : U (j m)) (v w : E), ((A m (σ (η k))).metric (-H.toReal)).inner x v w =
            e.abL (-H.toReal) ht x.val
              (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U (j m) → G.limit.rS.carrier) x v)
              (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U (j m) → G.limit.rS.carrier) x w))
    (R ρ : ∀ m, Fin (N m + 1) → ℝ) (hρR : ∀ m i, ρ m i < R m i)
    (Φ : ∀ m, Fin (N m + 1) → PartialDiffeomorph (𝓡 3) (𝓡 3) E (U (j m)) ∞)
    (hsource : ∀ m i, (Φ m i).source = Metric.ball 0 (R m i))
    (hcover : ∀ m, closure (G.exhaustion.space m) ⊆
      ⋃ i, (fun z : E => (Φ m i z).val) '' Metric.ball 0 (ρ m i))
    (B : ∀ m, Fin (N m + 1) → ℝ × E → Bilin)
    (hB : ∀ m i, ContDiffOn ℝ ∞ (B m i)
      (Ioo (-((3 * d m / 4) / 2)) 0 ×ˢ Metric.ball 0 (ρ m i)))
    (qO : ∀ m i r C, Qh C →
      C ⊆ Ioo (-((3 * d m / 4) / 2)) 0 ×ˢ Metric.ball 0 (ρ m i) →
        TendstoUniformlyOn (fun k => iteratedFDeriv ℝ r (fun p : ℝ × E =>
          ((A m (σ k)).metric (p.1 + (-H.toReal + d m / 4))).c7 (Φ m i) p.2))
          (iteratedFDeriv ℝ r (B m i)) atTop C)
    (gE : RiemannianMetric 3 G.limit.rS.carrier)
    (ao4 : ∀ m i, EqOn (fun z => B m i (-d m / 4, z))
      (gE.c7 (fun z : E => (Φ m i z).val)) (Metric.ball 0 (ρ m i))) :
    ∃ c : (Σ m, Fin (N m + 1)) →
        PartialDiffeomorph (𝓡 3) (𝓡 3) G.limit.rS.carrier E ∞,
      (∀ p, ((c p).symm : E → G.limit.rS.carrier) =
        fun z => (Φ p.1 p.2 z).val) ∧
      (∀ p, (c p).source = (fun z : E => (Φ p.1 p.2 z).val) '' Metric.ball 0 (ρ p.1 p.2) ∧
        (c p).target = Metric.ball 0 (ρ p.1 p.2)) ∧
      (∀ x, ∃ p, x ∈ (c p).source) ∧
      ∀ p r C, Qh C → C ⊆ (c p).target → TendstoUniformlyOn
        (fun k => iteratedFDeriv ℝ r
          ((ac3 ((F (G.subsequence (σ (η k)))).metric
              (base (G.subsequence (σ (η k))) + -H.toReal / Q (G.subsequence (σ (η k)))))
              (Q (G.subsequence (σ (η k)))) (hQ (G.subsequence (σ (η k))))).c7
            (ψ k ∘ (c p).symm)))
        (iteratedFDeriv ℝ r (gE.c7 (c p).symm)) atTop C := by
  classical
  let Wb := fun p : Σ m, Fin (N m + 1) => Metric.ball (0 : E) (ρ p.1 p.2)
  have hsub (p : Σ m, Fin (N m + 1)) : Wb p ⊆ (Φ p.1 p.2).source := by
    rw [hsource p.1 p.2]
    exact Metric.ball_subset_ball (hρR p.1 p.2).le
  have l11 (x : G.limit.rS.carrier) :
      ∃ p : Σ m, Fin (N m + 1), x ∈ (fun z : E => (Φ p.1 p.2 z).val) '' Wb p := by
    have hx : x ∈ ⋃ m, G.exhaustion.space m := by
      rw [G.exhaustion.bDj]
      exact mem_univ _
    obtain ⟨m, hm⟩ := mem_iUnion.mp hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover m (subset_closure hm))
    exact ⟨⟨m, i⟩, hi⟩
  obtain ⟨c, yQ, lC, aJM⟩ := xN2
    (fun p : Σ m, Fin (N m + 1) => U (j p.1)) Wb
    (fun _ => Metric.isOpen_ball) (fun p => Φ p.1 p.2) hsub l11
  refine ⟨c, yQ, lC, aJM, ?_⟩
  intro p r C hC hCW
  have hball : C ⊆ Metric.ball 0 (ρ p.1 p.2) := by
    simpa only [(lC p).2] using hCW
  have h := xN3
    (fun k => F (G.subsequence (σ (η k))))
    (fun k => base (G.subsequence (σ (η k)))) (fun k => Q (G.subsequence (σ (η k))))
    (fun k => hQ (G.subsequence (σ (η k)))) (U (j p.1))
    (hd p.1) (hc p.1) (hρR p.1 p.2) (A p.1) (Φ p.1 p.2) (hsource p.1 p.2)
    σ η hη ψ (aar p.1) (B p.1 p.2) (hB p.1 p.2) (qO p.1 p.2)
    gE (ao4 p.1 p.2) r C hC hball
  simpa only [yQ p] using h
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ENNReal Manifold ContDiff Topology
universe u
namespace PoincareMT.je
local notation "Euc" => EuclideanSpace ℝ (Fin 3)
variable (F : ℕ → kW.{u}) (W : ∀ k, al9 (F k))
  (history : ∀ k, apc (W k)) (zG : ℕ → ℝ)
  (ajo : ∀ k, zG k ∈ (history k).generalized.interval)
  (ajD : ∀ k, ((history k).generalized.slice (zG k)).carrier)
  (al4 : ∀ k, 0 < ((F k).connection (zG k)).aF
    ((history k).history.forward (zG k) (ajo k) (ajD k)))
  (alf : Tendsto (fun k => ((F k).connection (zG k)).aF
    ((history k).history.forward (zG k) (ajo k) (ajD k))) atTop atTop)
variable {H : ℝ≥0∞} (G : ab9
  (aDa F W history zG ajo ajD al4 alf)
  (acV H))
private local instance afhE : Qa G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance afhF : Qd Euc G.limit.carrier.carrier :=
  G.limit.carrier.chartedSpace
private local instance afhG : Qe (𝓡 3) ∞ G.limit.carrier.carrier :=
  G.limit.carrier.isManifold
local notation "U" => (fun j : ℕ => TopologicalSpace.Opens.mk
  (G.exhaustion.space j) (G.exhaustion.ak0 j))
theorem xOA
    (hfinite : H ≠ ⊤) (d K : ℕ → ℝ) (hd : ∀ j, 0 < d j)
    (hc : ∀ j, -H.toReal + d j / 4 ∈ acV H)
    (A : ∀ j, ℕ → bY 3 (U j) (Icc (-(H.toReal + d j / 2)) 0))
    (adD :
      let seq := aDa F W history zG ajo
        ajD al4 alf
      ∀ j, ∀ᶠ k : ℕ in atTop,
        ∃ hI : Icc (-H.toReal + d j / 4) 0 ⊆ Icc (-G.exhaustion.time k) 0,
          G.exhaustion.space j ⊆ G.exhaustion.space k ∧
          ∃ (b : ℝ) (hb : b < -(H.toReal + d j / 2)),
            ∃ e : rJ (F (G.subsequence k)) G.limit.rS
                (zG (G.subsequence k)) (seq.scale (G.subsequence k))
                (Icc b 0) (G.exhaustion.space j),
              (∀ s (hs : s ∈ Icc (-H.toReal + d j / 4) 0) (hs' : s ∈ Icc b 0),
                ∀ x ∈ G.exhaustion.space j,
                  e.forward s hs' x = (history (G.subsequence k)).history.forward
                    (zG (G.subsequence k) + s / seq.scale (G.subsequence k))
                    (bei G k s (hI hs))
                    ((G.embedding k).forward s (hI hs) x)) ∧
              (∀ s (hs : s ∈ Icc b 0), ∀ x ∈ G.exhaustion.space j,
                |((F (G.subsequence k)).connection (zG (G.subsequence k) +
                  s / seq.scale (G.subsequence k))).iQ (e.forward s hs x)| ≤
                    K j * seq.scale (G.subsequence k)) ∧
              (∀ s ∈ Icc (-(H.toReal + d j / 2)) 0, ∀ x : U j,
                |((A j k).connection s).iQ x| ≤ K j) ∧
              (∀ s (hs : s ∈ Icc (-(H.toReal + d j / 2)) 0) (x : U j),
                ∀ v w : TangentSpace (𝓡 3) x,
                  ((A j k).metric s).inner x v w = e.abL s
                    ⟨hb.le.trans hs.1, hs.2⟩ x.val
                    (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U j → G.limit.rS.carrier) x v)
                    (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U j → G.limit.rS.carrier) x w)) ∧
              ∀ s (_hs : s ∈ Icc (-(H.toReal + d j / 2)) 0)
                (hs' : s ∈ Icc (-G.exhaustion.time k) 0) (x : U j),
                ∀ v w : TangentSpace (𝓡 3) x,
                  ((A j k).metric s).inner x v w = (G.embedding k).abL s hs' x.val
                    (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U j → G.limit.rS.carrier) x v)
                    (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U j → G.limit.rS.carrier) x w))
    (j : ℕ → ℕ) (hj : ∀ m, closure (G.exhaustion.space m) ⊆ G.exhaustion.space (j m))
    (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    let seq := aDa F W history zG ajo
      ajD al4 alf
    let Z : ∀ k, G.limit.rS.carrier →
        ((F (G.subsequence k)).slice
          (zG (G.subsequence k) + 0 / seq.scale (G.subsequence k))).carrier :=
      fun k x => (history (G.subsequence k)).history.forward
        (zG (G.subsequence k) + 0 / seq.scale (G.subsequence k))
        (bei G k 0
          ⟨neg_nonpos.mpr (G.exhaustion.af7 k).le, le_rfl⟩)
        ((G.embedding k).forward 0
          ⟨neg_nonpos.mpr (G.exhaustion.af7 k).le, le_rfl⟩ x)
    ∃ η : ℕ → ℕ, StrictMono η ∧
      StrictMono (fun k => G.subsequence (σ (η k))) ∧
      ∃ ψ : ∀ k, PartialDiffeomorph (𝓡 3) (𝓡 3) G.limit.rS.carrier
          ((F (G.subsequence (σ (η k)))).slice
            (zG (G.subsequence (σ (η k))) +
              -H.toReal / seq.scale (G.subsequence (σ (η k))))).carrier ∞,
        (∀ k, (ψ k).source = G.exhaustion.space k) ∧
        (∀ k, 0 < seq.scale (G.subsequence (σ (η k))) ∧
          zG (G.subsequence (σ (η k))) + -H.toReal / seq.scale (G.subsequence (σ (η k))) ∈
            (F (G.subsequence (σ (η k)))).vO ∧
          zG (G.subsequence (σ (η k))) + -H.toReal / seq.scale (G.subsequence (σ (η k))) ∈
            Ico 0 (zG (G.subsequence (σ (η k))))) ∧
        (∀ k, ∃ b, ∃ _hb : b ≤ -(H.toReal + d (j k) / 2),
          ∃ e : rJ (F (G.subsequence (σ (η k)))) G.limit.rS
              (zG (G.subsequence (σ (η k)))) (seq.scale (G.subsequence (σ (η k))))
              (Icc b 0) (G.exhaustion.space (j k)),
            ∀ ht : -H.toReal ∈ Icc b 0,
              ((ψ k : G.limit.rS.carrier → _) = e.forward (-H.toReal) ht) ∧
              (((ψ k).symm : _ → G.limit.rS.carrier) = e.inverse (-H.toReal) ht)) ∧
        ∀ m, ∀ᶠ k : ℕ in atTop,
          ∃ b, ∃ _hb : b ≤ -(H.toReal + d (j m) / 2),
            ∃ ht : -H.toReal ∈ Icc b 0,
              ∃ e : rJ (F (G.subsequence (σ (η k)))) G.limit.rS
                  (zG (G.subsequence (σ (η k)))) (seq.scale (G.subsequence (σ (η k))))
                  (Icc b 0) (U (j m)),
                EqOn (ψ k) (e.forward (-H.toReal) ht) (U (j m)) ∧
                (∀ s (hs : s ∈ Icc b 0), ∀ x ∈ U (j m),
                  |((F (G.subsequence (σ (η k)))).connection
                    (zG (G.subsequence (σ (η k))) +
                      s / seq.scale (G.subsequence (σ (η k))))).iQ
                    (e.forward s hs x)| ≤ K (j m) * seq.scale (G.subsequence (σ (η k)))) ∧
                (∀ s (_hs : s ∈ Icc (-(H.toReal + d (j m) / 2)) 0)
                  (hs' : s ∈ Icc b 0) (x : U (j m)) (v w : Euc),
                    ((A (j m) (σ (η k))).metric s).inner x v w = e.abL s hs' x.val
                      (mfderiv (𝓡 3) (𝓡 3)
                        (Subtype.val : U (j m) → G.limit.rS.carrier) x v)
                      (mfderiv (𝓡 3) (𝓡 3)
                        (Subtype.val : U (j m) → G.limit.rS.carrier) x w)) ∧
                (∀ hzero : 0 ∈ Icc b 0, ∀ x ∈ U (j m),
                  e.forward 0 hzero x = Z (σ (η k)) x) := by
  classical
  let seq := aDa F W history zG ajo
    ajD al4 alf
  dsimp only
  let h0 : ∀ k, (0 : ℝ) ∈ Icc (-G.exhaustion.time k) 0 :=
    fun k => ⟨neg_nonpos.mpr (G.exhaustion.af7 k).le, le_rfl⟩
  let Z : ∀ k, G.limit.rS.carrier →
      ((F (G.subsequence k)).slice
        (zG (G.subsequence k) + 0 / seq.scale (G.subsequence k))).carrier :=
    fun k x => (history (G.subsequence k)).history.forward
      (zG (G.subsequence k) + 0 / seq.scale (G.subsequence k))
      (bei G k 0 (h0 k))
      ((G.embedding k).forward 0 (h0 k) x)
  let data := fun m k b (e : rJ (F (G.subsequence (σ k))) G.limit.rS
      (zG (G.subsequence (σ k))) (seq.scale (G.subsequence (σ k)))
      (Icc b 0) (G.exhaustion.space (j m))) =>
    (∀ hzero : 0 ∈ Icc b 0, ∀ x ∈ U (j m), e.forward 0 hzero x = Z (σ k) x) ∧
    (∀ s (hs : s ∈ Icc b 0), ∀ x ∈ U (j m),
      |((F (G.subsequence (σ k))).connection
        (zG (G.subsequence (σ k)) + s / seq.scale (G.subsequence (σ k)))).iQ
          (e.forward s hs x)| ≤ K (j m) * seq.scale (G.subsequence (σ k))) ∧
    ∀ s (_hs : s ∈ Icc (-(H.toReal + d (j m) / 2)) 0)
      (hs' : s ∈ Icc b 0) (x : U (j m)) (v w : Euc),
        ((A (j m) (σ k)).metric s).inner x v w = e.abL s hs' x.val
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U (j m) → G.limit.rS.carrier) x v)
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U (j m) → G.limit.rS.carrier) x w)
  have ewX (m : ℕ) : ∀ᶠ k : ℕ in atTop,
      ∃ b, b ≤ -(H.toReal + d (j m) / 2) ∧
        ∃ e : rJ (F (G.subsequence (σ k))) G.limit.rS
            (zG (G.subsequence (σ k))) (seq.scale (G.subsequence (σ k)))
            (Icc b 0) (G.exhaustion.space (j m)), data m k b e := by
    filter_upwards [hσ.tendsto_atTop.eventually (adD (j m))] with k hk
    obtain ⟨_hI, _hspace, b, hb, e, hmap, hnorm, _hbound, yA, _hold⟩ := hk
    refine ⟨b, hb.le, e, ?_, hnorm, ?_⟩
    · intro hzero x hx
      exact hmap 0 ⟨(hc (j m)).1, le_rfl⟩ hzero x hx
    · intro s hs hs' x v w
      exact yA s hs x v w
  obtain ⟨η, hη, b, hb, E, hE⟩ := xO1 F
    (fun k => G.subsequence (σ k)) zG seq.scale G.exhaustion.space j H.toReal
    (fun m => d (j m)) data ewX
  let n := fun k => G.subsequence (σ (η k))
  have hT : 0 < H.toReal :=
    ecM (by simpa using G.limit.zero_mem.2) hfinite
  obtain ⟨ψ, hsource, yQ, htime, hrow⟩ := xO2
    (fun k => F (n k)) (fun k => zG (n k)) (fun k => seq.scale (n k))
    G.exhaustion.space G.exhaustion.ak0 G.exhaustion.avu j
    (fun k _ hx => hj k (subset_closure hx)) hT (fun m => d (j m)) (fun m => hd (j m))
    (fun k => b k k le_rfl) (fun k => hb k k le_rfl)
    (fun k => E k k le_rfl) (fun k => Z (σ (η k)))
    (fun k hz x hx => (hE k k le_rfl).1 hz x hx)
  refine ⟨η, hη, G.ahP.comp (hσ.comp hη), ψ, hsource, htime, ?_, ?_⟩
  · intro k
    exact ⟨b k k le_rfl, hb k k le_rfl, E k k le_rfl, yQ k⟩
  · intro m
    filter_upwards [eventually_ge_atTop (max m (j m))] with k hk
    have hmk : m ≤ k := (le_max_left _ _).trans hk
    have hjk : j m ≤ k := (le_max_right _ _).trans hk
    have ht : -H.toReal ∈ Icc (b k m hmk) 0 :=
      ⟨by linarith [hb k m hmk, hd (j m)], neg_nonpos.mpr hT.le⟩
    refine ⟨b k m hmk, hb k m hmk, ht, E k m hmk,
      hrow m k hjk _ (hb k m hmk) (E k m hmk) (hE k m hmk).1 ht,
      (hE k m hmk).2.1, (hE k m hmk).2.2, (hE k m hmk).1⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
universe u
namespace PoincareMT.Proofs.je
theorem xLJ
    (P : alX.{u}) (S : afB.{u})
    (N : aKm S)
    (p : afC S.constants) (hp : S.avL p) :
    ∃ k : ℝ, 0 < k ∧ ∀ nO : ℝ, 0 < nO → nO ≤ p.r (Fin.last p.i) →
      ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
        cutoff ≤ (Classical.choice (N.induction p hp)).cutoff nO ∧
        ∀ (F : kW.{u}) (O : adG F),
          bMw p O → apF p F O →
          ayj F → ai7 F →
          aIo F (abg O) →
          aJk p F O nO cutoff →
          (∀ t ∈ abg O ∩
            Ico (wO (p.i - 1)) O.H, F.parameters.delta t ≤ cutoff) →
          ∀ T : ℝ, T ∈ Ico (wO p.i) O.H →
            apl F (Ico 0 T) nO →
            cu2 F (Icc (wO p.i - 1 / 128) T) k
              (fun _ _ => True) := by
  obtain ⟨fX7, l0c, later⟩ := xIa P S N p hp
  obtain ⟨cnM, dFc, earlier⟩ := xKU P S p hp
  let k := min fX7 cnM
  refine ⟨k, lt_min l0c dFc, ?_⟩
  intro nO hr akr
  obtain ⟨iw4, eVj, l0d, hQ, l0e⟩ := later nO hr akr
  obtain ⟨dFa, fX8, _hlastOld, l0f⟩ := earlier nO hr akr
  let cutoff := min iw4 dFa
  have eVk : cutoff ≤ iw4 := min_le_left _ _
  have iw5 : cutoff ≤ dFa := min_le_right _ _
  refine ⟨cutoff, lt_min eVj fX8, eVk.trans l0d, eVk.trans hQ, ?_⟩
  intro F O hnext old admissible amQ policy scales overlap T ht past
  have newer := l0e F O hnext old admissible amQ policy
    (scales.bwg eVk) (fun t h => (overlap t h).trans eVk) T ht past
  intro t htime htF x hx r aao hepsilon test based curvature
  by_cases cTs : t ≤ wO p.i
  · have b61 : r ≤ p.setup.epsilon := by rwa [old.aaX] at hepsilon
    have hv := l0f F O hnext old admissible amQ policy
      (scales.bwg iw5)
      (fun s hs => (overlap s ⟨hs.1, hs.2.1, hs.1.2⟩).trans iw5)
      t ⟨htime.1, cTs⟩ x r aao b61 test based curvature
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (min_le_right fX7 cnM) (pow_nonneg aao.le 3))).trans hv
  · have hv := newer t ⟨(lt_of_not_ge cTs).le, htime.2⟩ htF x hx
      r aao hepsilon test based curvature
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (min_le_left fX7 cnM) (pow_nonneg aao.le 3))).trans hv
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.d9
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem ycq :
    ∀ {M : Type u} [Qa M]
        [Qd (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qc M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} (A : d9 g) (xs : List (d9 g)),
        (∀ N ∈ A :: xs, N.epsilon ≤ (1 / 200)) →
        ∀ b ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹, b < -A.epsilon⁻¹ / 2 →
        ∀ (U : Opens M) (L K S : Set M), A.carrier ⊆ U →
        ∀ (F : Qi CylModel (𝓡 3) e8 U ∞)
          (T : Qi CylModel (𝓡 3) e8 A.aeb ∞),
        (∀ p : e8, 0 < p.2 → (F p : M) = T p) →
        (∀ p : e8, b < (A.dD (T p)).2 ↔ 0 < p.2) →
        Qh K →
        frontier K ⊆ S ∪ range (fun q : aZ => A.cO (q, b)) →
        (U : Set M) = (L ∪ K) ∪ A.region b A.epsilon⁻¹ →
        Disjoint (A.region b A.epsilon⁻¹) K →
        ∀ r : ℝ, 0 < r →
        (∀ q t, t ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹ →
          b - r < t → t ≤ b → A.cO (q, t) ∈ K) →
        List.IsChain (fun A B : d9 g =>
          (B.region (-B.epsilon⁻¹) (-B.epsilon⁻¹ / 2) ⊆ A.carrier) ∧
          A.carrier ∩ B.carrier ⊆
            A.region (-A.epsilon⁻¹ / 2) A.epsilon⁻¹ ∩
              B.region (-B.epsilon⁻¹) (B.epsilon⁻¹ / 2)) (A :: xs) →
        (∀ B ∈ xs, Disjoint B.carrier S ∧ Disjoint B.carrier L) →
        ∃ (N : d9 g) (c : ℝ)
          (D : Qi CylModel (𝓡 3)
            e8 ↥(U ⊔ dd4 xs) ∞)
          (T' : Qi CylModel (𝓡 3) e8 N.aeb ∞),
          N ∈ A :: xs ∧ c ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ ∧
          (∀ p : e8, 0 < p.2 → (D p : M) = T' p) ∧
          (∀ p : e8, c < (N.dD (T' p)).2 ↔ 0 < p.2) ∧
          N = (A :: xs).getLast (by simp) ∧
          (xs ≠ [] → Disjoint (U : Set M) (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹)) := by
  intro M _ _ _ _ _ _ _ g A xs cQ b hb hbq U L K S hAU F T cgF aX6
    hK cW hdecomp j4 r hr ad6 hchain kO
  induction xs generalizing A b U K r with
  | nil =>
    have hU : U = U ⊔ dd4 (g := g) [] := by rw [pWA, sup_bot_eq]
    have hout : ∃ (N : d9 g) (c : ℝ)
        (D : Qi CylModel (𝓡 3) e8 U ∞)
        (T' : Qi CylModel (𝓡 3) e8 N.aeb ∞),
        N ∈ [A] ∧ c ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ ∧
        (∀ p : e8, 0 < p.2 → (D p : M) = T' p) ∧
        (∀ p : e8, c < (N.dD (T' p)).2 ↔ 0 < p.2) ∧
        N = [A].getLast (by simp) ∧
        (([] : List (d9 g)) ≠ [] →
          Disjoint (U : Set M) (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹)) :=
      ⟨A, b, F, T, by simp, hb, cgF, aX6, rfl, by simp⟩
    exact hU ▸ hout
  | cons B xs ih =>
    obtain ⟨hAB, hrest⟩ := List.isChain_cons_cons.mp hchain
    let s := -(3 / 4 : ℝ) * B.epsilon⁻¹
    have hi := inv_pos.mpr B.epsilon_pos
    have hs : s ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹ := by
      dsimp [s]
      constructor <;> linarith
    have hsq : s < -B.epsilon⁻¹ / 2 := by dsimp [s]; linarith
    obtain ⟨D, T', K', r', _, hr', hK', arA, dbB, bp0, cgE,
      bMb, igX, _, _, dbC⟩ :=
      pWx A B (cQ A (by simp)) (cQ B (by simp)) hAB.1 hAB.2 b s hb hs hbq hsq
        U L K S hAU F T cgF aX6 hK cW hdecomp
        (kO B (by simp)).1 (kO B (by simp)).2 j4 r hr ad6
    obtain ⟨N, c, D', T'', hN, hc, igY, igZ, hlast, bfI⟩ :=
      ih B (fun N hN => cQ N (List.mem_cons_of_mem A hN))
      s hs hsq (U ⊔ B.aeb) K' subset_union_right D T' bMb igX
      hK' arA dbB bp0 r' hr' cgE hrest
      (fun N hN => kO N (List.mem_cons_of_mem B hN))
    rw [l7L, ← sup_assoc]
    refine ⟨N, c, D', T'', List.mem_cons_of_mem A hN, hc, igY, igZ,
      by simpa only [List.getLast_cons_cons] using hlast, ?_⟩
    intro _
    by_cases hxs : xs = []
    · subst xs
      have hNB : N = B := by simpa using hlast
      rw [hNB]
      exact dbC
    · exact (bfI hxs).mono_left subset_union_left
theorem pWy :
    ∀ {M : Type u} [Qa M]
        [Qd (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qc M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} (A : d9 g) (xs : List (d9 g)),
        (∀ N ∈ A :: xs, N.epsilon ≤ (1 / 200)) →
        ∀ a b : ℝ, a ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹ →
        b ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹ → a < b → b < -A.epsilon⁻¹ / 2 →
        List.IsChain (fun A B : d9 g =>
          (B.region (-B.epsilon⁻¹) (-B.epsilon⁻¹ / 2) ⊆ A.carrier) ∧
          A.carrier ∩ B.carrier ⊆
            A.region (-A.epsilon⁻¹ / 2) A.epsilon⁻¹ ∩
              B.region (-B.epsilon⁻¹) (B.epsilon⁻¹ / 2)) (A :: xs) →
        (∀ B ∈ xs, Disjoint B.carrier (A.region (-A.epsilon⁻¹) a)) →
        ∃ (D : Qi CylModel (𝓡 3)
          e8 (dd4 (A :: xs)) ∞)
          (N : d9 g) (c : ℝ), N ∈ A :: xs ∧
          c ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ ∧
          range (fun q : aZ => (D (q, 0) : M)) =
            range (fun q : aZ => N.cO (q, c)) ∧
          N = (A :: xs).getLast (by simp) ∧
          (xs ≠ [] → Disjoint A.carrier (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹)) := by
  intro M _ _ _ _ _ _ _ g A xs cQ a b ha hb hab hbq hchain kO
  let K := A.b6u (fun _ => a) (fun _ => b)
  let L := A.region (-A.epsilon⁻¹) a
  let S := range (fun q : aZ => A.cO (q, a))
  have hK : Qh K := A.fjT (fun _ => a) (fun _ => b)
    continuous_const continuous_const (fun _ => ha) (fun _ => hb) (fun _ => hab)
  have cW : frontier K ⊆ S ∪ range (fun q : aZ => A.cO (q, b)) :=
    A.iAw (fun _ => a) (fun _ => b)
      continuous_const continuous_const (fun _ => ha) (fun _ => hb) (fun _ => hab)
  have hdecomp : A.carrier = (L ∪ K) ∪ A.region b A.epsilon⁻¹ := by
    ext x
    constructor
    · intro hx
      have ht := (A.aa3 x hx).2
      by_cases nW : (A.dD x).2 < a
      · exact Or.inl (Or.inl ⟨hx, ht.1, nW⟩)
      by_cases tW : b < (A.dD x).2
      · exact Or.inr ⟨hx, tW, ht.2⟩
      exact Or.inl (Or.inr ⟨hx, le_of_not_gt nW, le_of_not_gt tW⟩)
    · rintro ((hx | hx) | hx) <;> exact hx.1
  have j4 : Disjoint (A.region b A.epsilon⁻¹) K := by
    apply disjoint_left.mpr
    exact fun x hx hk => not_lt_of_ge hk.2.2 hx.2.1
  have ad6 (q : aZ) (t : ℝ) (ht : t ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹)
      (nW : b - (b - a) < t) (tW : t ≤ b) : A.cO (q, t) ∈ K :=
    (A.iAy (fun _ => a) (fun _ => b) ht).mpr
      ⟨by linarith, tW⟩
  obtain ⟨_, T, _, _, _, aX6⟩ := A.dRT (fun _ => b)
    contMDiff_const (fun _ => hb)
  have aIi (p : e8) : b < (A.dD (T p)).2 ↔ 0 < p.2 := by
    simpa only [not_le] using not_congr (aX6 p)
  have dmP : ∀ B ∈ xs, Disjoint B.carrier S ∧ Disjoint B.carrier L := by
    intro B hB
    refine ⟨((kO B hB).closure_right B.rO).mono_right ?_, kO B hB⟩
    rintro x ⟨q, rfl⟩
    have h := A.gJR (fun _ => a) (fun _ => ha) q
    have hEq : A.bUg (fun _ => a) = A.region (-A.epsilon⁻¹) a := by
      ext x
      exact ⟨fun hx => ⟨hx.1, (A.aa3 x hx.1).2.1, hx.2⟩,
        fun hx => ⟨hx.1, hx.2.2⟩⟩
    rwa [hEq] at h
  obtain ⟨N, c, D, T', hN, hc, bMb, ig0, hlast, bfI⟩ :=
    ycq A xs cQ b hb hbq A.aeb L K S subset_rfl T T
    (fun _ _ => rfl) aIi hK cW hdecomp j4 (b - a) (sub_pos.mpr hab)
      ad6 hchain dmP
  exact ⟨D, N, c, hN, hc, N.ig1 _ c hc D T' bMb ig0,
    hlast, bfI⟩
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace
open scoped ContDiff Manifold Topology
universe u
namespace PoincareMT.d9
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem pWs :
    ∀ {M : Type u} [Qa M]
        [Qd (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qc M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} (N : ℕ → d9 g),
        (∀ n, (N n).epsilon ≤ (1 / 200)) →
        (∀ n, (N (n + 1)).region (-(N (n + 1)).epsilon⁻¹)
          (-(N (n + 1)).epsilon⁻¹ / 2) ⊆ (N n).carrier) →
        (∀ n, (N n).carrier ∩ (N (n + 1)).carrier ⊆
          (N n).region (-(N n).epsilon⁻¹ / 2) (N n).epsilon⁻¹ ∩
            (N (n + 1)).region (-(N (n + 1)).epsilon⁻¹)
              ((N (n + 1)).epsilon⁻¹ / 2)) →
        (∀ n, Disjoint (N (n + 1)).carrier
          ((N 0).region (-(N 0).epsilon⁻¹) (-(7 / 8 : ℝ) * (N 0).epsilon⁻¹))) →
        ∃ (F : ∀ n, Qi CylModel (𝓡 3) e8 (bpc N n) ∞)
          (T : ∀ n, Qi CylModel (𝓡 3) e8 (N n).aeb ∞)
          (E : ℕ → Qi CylModel CylModel e8 e8 ∞),
          (∀ n (p : e8), 0 < p.2 → (F n p : M) = T n p) ∧
          (∀ n (p : e8),
            -(3 / 4 : ℝ) * (N n).epsilon⁻¹ < ((N n).dD (T n p)).2 ↔
              0 < p.2) ∧
          (∀ n (p : e8), p.2 ≤ 0 →
            (F (n + 1) ((E n).symm p) : M) = F n p) ∧
          (∀ n (p : e8), p.2 ≤ 0 → ((E n).symm p).2 < 0) ∧
          (∀ n, Disjoint (bpc N n : Set M)
            ((N (n + 1)).region ((N (n + 1)).epsilon⁻¹ / 2) (N (n + 1)).epsilon⁻¹)) ∧
          (∀ p : e8, (F 0 p : M) = T 0 p) ∧
          range (fun q : aZ => (F 0 (q, 0) : M)) =
            range (fun q : aZ =>
              (N 0).cO (q, -(3 / 4 : ℝ) * (N 0).epsilon⁻¹)) ∧
          (∀ p : e8, ((N 0).dD (T 0 p)).1 = p.1) ∧
          ∃ r : ℝ, 0 < r ∧ ∀ p : e8, |p.2| < r →
            (N 0).dD (T 0 p) =
              (p.1, -(3 / 4 : ℝ) * (N 0).epsilon⁻¹ + p.2) := by
  classical
  intro M _ _ _ _ _ _ _ g N hε hneg ars kO
  let b (n : ℕ) : ℝ := -(3 / 4 : ℝ) * (N n).epsilon⁻¹
  let a : ℝ := -(7 / 8 : ℝ) * (N 0).epsilon⁻¹
  have hb (n : ℕ) : b n ∈ Ioo (-(N n).epsilon⁻¹) (N n).epsilon⁻¹ := by
    have hi := inv_pos.mpr (N n).epsilon_pos
    dsimp [b]
    constructor <;> linarith
  have hbq (n : ℕ) : b n < -(N n).epsilon⁻¹ / 2 := by
    have hi := inv_pos.mpr (N n).epsilon_pos
    dsimp [b]
    linarith
  have ha : a ∈ Ioo (-(N 0).epsilon⁻¹) (N 0).epsilon⁻¹ := by
    have hi := inv_pos.mpr (N 0).epsilon_pos
    dsimp [a]
    constructor <;> linarith
  have hab : a < b 0 := by
    have hi := inv_pos.mpr (N 0).epsilon_pos
    dsimp [a, b]
    linarith
  let L := (N 0).region (-(N 0).epsilon⁻¹) a
  let S := range (fun q : aZ => (N 0).cO (q, a))
  let Data (n : ℕ) :=
    Qi CylModel (𝓡 3) e8 (bpc N n) ∞ ×
    Qi CylModel (𝓡 3) e8 (N n).aeb ∞ × Set M × ℝ
  let Good (n : ℕ) (d : Data n) : Prop :=
    0 < d.2.2.2 ∧ Qh d.2.2.1 ∧
    frontier d.2.2.1 ⊆ S ∪ range (fun q : aZ => (N n).cO (q, b n)) ∧
    (bpc N n : Set M) = (L ∪ d.2.2.1) ∪ (N n).region (b n) (N n).epsilon⁻¹ ∧
    Disjoint ((N n).region (b n) (N n).epsilon⁻¹) d.2.2.1 ∧
    (∀ q t, t ∈ Ioo (-(N n).epsilon⁻¹) (N n).epsilon⁻¹ →
      b n - d.2.2.2 < t → t ≤ b n → (N n).cO (q, t) ∈ d.2.2.1) ∧
    (∀ p : e8, 0 < p.2 → (d.1 p : M) = d.2.1 p) ∧
    (∀ p : e8, b n < ((N n).dD (d.2.1 p)).2 ↔ 0 < p.2)
  let State (n : ℕ) := {d : Data n // Good n d}
  have l7F (n : ℕ) : Disjoint (N (n + 1)).carrier S := by
    apply ((kO n).closure_right (N (n + 1)).rO).mono_right
    rintro x ⟨q, rfl⟩
    have h := (N 0).gJR (fun _ => a) (fun _ => ha) q
    have hEq : (N 0).bUg (fun _ => a) = L := by
      ext x
      exact ⟨fun hx => ⟨hx.1, ((N 0).aa3 x hx.1).2.1, hx.2⟩,
        fun hx => ⟨hx.1, hx.2.2⟩⟩
    rwa [hEq] at h
  have hnext (n : ℕ) (d : State n) :
      ∃ d' : State (n + 1),
        ∃ E : Qi CylModel CylModel e8 e8 ∞,
          (∀ p : e8, p.2 ≤ 0 → (d'.1.1 (E.symm p) : M) = d.1.1 p) ∧
          (∀ p : e8, p.2 ≤ 0 → (E.symm p).2 < 0) ∧
          Disjoint (bpc N n : Set M)
            ((N (n + 1)).region ((N (n + 1)).epsilon⁻¹ / 2) (N (n + 1)).epsilon⁻¹) := by
    rcases d with ⟨⟨F, T, K, r⟩, hr, hK, cW, hdecomp, j4, ad6, htail, kH⟩
    obtain ⟨F', T', K', r', E, hr', hK', arA, dbB, bp0, cgE, cfi,
      bCC, l7G, hE', dbC⟩ := pWx (N n) (N (n + 1)) (hε n) (hε (n + 1))
      (hneg n) (ars n) (b n) (b (n + 1)) (hb n) (hb (n + 1)) (hbq n) (hbq (n + 1))
      (bpc N n) L K S (l7H N n) F T htail kH
      hK cW hdecomp (l7F n) (kO n) j4 r hr ad6
    exact ⟨⟨⟨F', T', K', r'⟩, hr', hK', arA, dbB, bp0, cgE, cfi, bCC⟩,
      E, l7G, hE', dbC⟩
  let K₀ := (N 0).b6u (fun _ => a) (fun _ => b 0)
  have hK₀ : Qh K₀ := (N 0).fjT (fun _ => a) (fun _ => b 0)
    continuous_const continuous_const (fun _ => ha) (fun _ => hb 0) (fun _ => hab)
  have aJg : frontier K₀ ⊆ S ∪
      range (fun q : aZ => (N 0).cO (q, b 0)) :=
    (N 0).iAw (fun _ => a) (fun _ => b 0)
      continuous_const continuous_const (fun _ => ha) (fun _ => hb 0) (fun _ => hab)
  have l7I : (N 0).carrier = (L ∪ K₀) ∪ (N 0).region (b 0) (N 0).epsilon⁻¹ := by
    ext x
    constructor
    · intro hx
      have ht := ((N 0).aa3 x hx).2
      by_cases nW : ((N 0).dD x).2 < a
      · exact Or.inl (Or.inl ⟨hx, ht.1, nW⟩)
      by_cases tW : b 0 < ((N 0).dD x).2
      · exact Or.inr ⟨hx, tW, ht.2⟩
      exact Or.inl (Or.inr ⟨hx, le_of_not_gt nW, le_of_not_gt tW⟩)
    · rintro ((hx | hx) | hx) <;> exact hx.1
  have gJS : Disjoint ((N 0).region (b 0) (N 0).epsilon⁻¹) K₀ := by
    apply disjoint_left.mpr
    exact fun x hx hk => not_lt_of_ge hk.2.2 hx.2.1
  have iAx (q : aZ) (t : ℝ)
      (ht : t ∈ Ioo (-(N 0).epsilon⁻¹) (N 0).epsilon⁻¹)
      (nW : b 0 - (b 0 - a) < t) (tW : t ≤ b 0) : (N 0).cO (q, t) ∈ K₀ :=
    ((N 0).iAy (fun _ => a) (fun _ => b 0) ht).mpr
      ⟨by linarith, tW⟩
  obtain ⟨r₀, T₀, hr₀, l7J, l7K, cml⟩ :=
    (N 0).dRT (fun _ => b 0)
    contMDiff_const (fun _ => hb 0)
  have iAz (p : e8) : b 0 < ((N 0).dD (T₀ p)).2 ↔
      0 < p.2 := by simpa only [not_le] using not_congr (cml p)
  let d₀ : State 0 := ⟨⟨T₀, T₀, K₀, b 0 - a⟩, sub_pos.mpr hab, hK₀, aJg,
    l7I, gJS, iAx, fun _ _ => rfl, iAz⟩
  let d : ∀ n, State n := Nat.rec d₀ (fun n d => (hnext n d).choose)
  let E (n : ℕ) := (hnext n (d n)).choose_spec.choose
  have hstep (n : ℕ) :
      (∀ p : e8, p.2 ≤ 0 → ((d (n + 1)).1.1 ((E n).symm p) : M) = (d n).1.1 p) ∧
      (∀ p : e8, p.2 ≤ 0 → ((E n).symm p).2 < 0) ∧
      Disjoint (bpc N n : Set M)
        ((N (n + 1)).region ((N (n + 1)).epsilon⁻¹ / 2) (N (n + 1)).epsilon⁻¹) :=
    (hnext n (d n)).choose_spec.choose_spec
  refine ⟨fun n => (d n).1.1, fun n => (d n).1.2.1, E, ?_, ?_,
    fun n => (hstep n).1, fun n => (hstep n).2.1, fun n => (hstep n).2.2,
    fun _ => rfl, ?_, l7J, r₀, hr₀, l7K⟩
  · intro n
    exact (d n).property.2.2.2.2.2.2.1
  · intro n
    exact (d n).property.2.2.2.2.2.2.2
  · exact (N 0).ig1 _ (b 0) (hb 0) T₀ T₀
      (fun _ _ => rfl) iAz
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.M32
theorem xYs
    (P : c2Y.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 200 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ l8 →
      ∀ r₀ C cnS rho delta clP : ℝ,
        0 < r₀ → 0 < C → 0 < cnS → 0 < rho → 0 < delta → 0 < clP →
      ∀ cnR : aKf.{u},
        anJ * epsilon ≤ cnR.l8 →
      ∃ h : ℝ, 0 < h ∧ h ≤ clP ∧
        ∀ {F : uO.{u}} {T : ℝ}
          {M : Type u} [Qa M]
          [Qd (Qb ℝ (Fin 3)) M]
          [Qe (𝓡 3) ∞ M] [Qc M] [Qf M]
          [T2Space M] [T3Space M] [SecondCountableTopology M]
          (H : zX F T M),
          H.r₀ = r₀ → H.epsilon = epsilon → H.constant = C →
          H.awW = cnS →
        ∀ (Q : arM H)
          (horn : apt Q.extension (anJ * H.epsilon)),
          cJ9 horn (rho / (2 * H.constant)) →
          ∀ x ∈ horn.carrier,
            h⁻¹ ^ 2 ≤ (Q.extension.extended.connection T).aF x →
            ∃ N : aIR Q.extension delta,
              N.center = x ∧ N.carrier ⊆ horn.carrier := by
  classical
  obtain ⟨l8, xYt, jV1, inp⟩ :=
    xWf P
  refine ⟨l8, xYt, jV1, ?_⟩
  intro epsilon hepsilon cQ r₀ C cnS rho delta clP
    aao hC baZ _hrho hdelta l4a cnR hTop
  by_contra xYu
  have hbad (h : ℝ) (hh : 0 < h) (xYv : h ≤ clP) :
      ∃ (ref : l5.{u}) (F : uO.{u})
        (T : ℝ) (H : zX F T ref.carrier)
        (Q : arM H)
        (horn : apt Q.extension (anJ * H.epsilon))
        (x : (Q.extension.extended.slice T).carrier),
        H.r₀ = r₀ ∧ H.epsilon = epsilon ∧ H.constant = C ∧
        H.awW = cnS ∧
        cJ9 horn (rho / (2 * H.constant)) ∧ x ∈ horn.carrier ∧
        h⁻¹ ^ 2 ≤ (Q.extension.extended.connection T).aF x ∧
        ¬ ∃ N : aIR Q.extension delta,
          N.center = x ∧ N.carrier ⊆ horn.carrier := by
    by_contra hnone
    push Not at hnone
    apply xYu
    refine ⟨h, hh, xYv, ?_⟩
    intro F T M _ _ _ _ _ _ _ _ H hr he hc ha Q horn hb x hx hR
    let ref : l5.{u} := {
      carrier := M
      topologicalSpace := inferInstance
      measurableSpace := inferInstance
      borelSpace := inferInstance
      chartedSpace := inferInstance
      isManifold := inferInstance
      t2Space := inferInstance
      t3Space := inferInstance
      abd := inferInstance }
    exact hnone ref F T H Q horn x hr he hc ha hb hx hR
  let height (n : ℕ) : ℝ := min clP (min (r₀ / 2) (1 / ((n : ℝ) + 1)))
  have iy1 (n : ℕ) : 0 < height n :=
    lt_min l4a (lt_min (half_pos aao) (by positivity))
  have xYw (n : ℕ) : height n ≤ clP := min_le_left _ _
  have xYx (n : ℕ) : height n ≤ r₀ / 2 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have pRq (n : ℕ) : height n ≤ 1 / ((n : ℝ) + 1) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have _hHeightZero : Tendsto height atTop (𝓝 0) :=
    squeeze_zero (fun n => (iy1 n).le) pRq
      tendsto_one_div_add_atTop_nhds_zero_nat
  choose ref F terminal H Q horn x czB bm6 iwW dUL
    ecY hx bau xYy using
      fun n => hbad (height n) (iy1 n) (xYw n)
  let M (n : ℕ) : Type u := (ref n).carrier
  let : ∀ n, Qa (M n) := fun n => (ref n).topologicalSpace
  let : ∀ n, Qd (Qb ℝ (Fin 3)) (M n) :=
    fun n => (ref n).chartedSpace
  let : ∀ n, Qe (𝓡 3) ∞ (M n) := fun n => (ref n).isManifold
  let : ∀ n, Qc (M n) := fun n => (ref n).measurableSpace
  let : ∀ n, Qf (M n) := fun n => (ref n).borelSpace
  let : ∀ n, T2Space (M n) := fun n => (ref n).t2Space
  let : ∀ n, T3Space (M n) := fun n => (ref n).t3Space
  let : ∀ n, SecondCountableTopology (M n) := fun n => (ref n).abd
  let scalar (n : ℕ) :=
    ((Q n).extension.extended.connection (terminal n)).aF (x n)
  have hpos (n : ℕ) : 0 < scalar n :=
    (sq_pos_of_pos (inv_pos.mpr (iy1 n))).trans_le (bau n)
  have jg (n : ℕ) : (H n).r₀⁻¹ ^ 2 < 4 * scalar n := by
    rw [czB n]
    have hlt : height n < r₀ := (xYx n).trans_lt (half_lt_self aao)
    have hinv : r₀⁻¹ < (height n)⁻¹ :=
      (inv_lt_inv₀ aao (iy1 n)).mpr hlt
    have hsq : r₀⁻¹ ^ 2 < (height n)⁻¹ ^ 2 :=
      pow_lt_pow_left₀ hinv (inv_nonneg.mpr aao.le) (by norm_num)
    have afky : r₀⁻¹ ^ 2 < scalar n := hsq.trans_le (bau n)
    linarith [hpos n]
  have xYz (n : ℕ) : (n : ℝ) ≤ scalar n := by
    have hinv : (1 / ((n : ℝ) + 1))⁻¹ ≤ (height n)⁻¹ :=
      (inv_le_inv₀ (by positivity) (iy1 n)).mpr (pRq n)
    have hn : (n : ℝ) + 1 ≤ (height n)⁻¹ := by
      simpa only [one_div, inv_inv] using hinv
    have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) hn 2
    have hle : ((n : ℝ) + 1) ^ 2 ≤ scalar n := hsq.trans (bau n)
    nlinarith [Nat.cast_nonneg (α := ℝ) n, sq_nonneg (n : ℝ)]
  have hdiv : Tendsto scalar atTop atTop :=
    tendsto_atTop_mono xYz tendsto_natCast_atTop_atTop
  let bA4 : ℝ := max (r₀⁻¹ ^ 2 + 1) ((rho / (2 * C))⁻¹ ^ 2)
  have b64 : 0 < bA4 :=
    (by positivity : 0 < r₀⁻¹ ^ 2 + 1).trans_le (le_max_left _ _)
  have aix (n : ℕ) : (H n).r₀⁻¹ ^ 2 < bA4 := by
    rw [czB n]
    exact (lt_add_one _).trans_le (le_max_left _ _)
  have fq (n : ℕ) (y) (hy : y ∈ (horn n).aa4) :
      ((Q n).extension.extended.connection (terminal n)).aF y ≤ bA4 := by
    have hb := ecY n y hy
    rw [iwW n] at hb
    exact hb.trans (le_max_right _ _)
  obtain ⟨phi, jw, G, dQ, q, hcenter, oq⟩ :=
    inp epsilon C cnS bA4 hepsilon cQ hC baZ b64 cnR hTop
      (M := M) (F := F) (terminal := terminal) H Q x hpos hdiv
      bm6 iwW dUL aix jg horn hx fq
  have hJI : Icc (-1 : ℝ) 0 ⊆ acV ⊤ :=
    fun _ hs => ⟨hs.2, ENNReal.ofReal_lt_top⟩
  have aHH := xWK
    (M := fun k => M (phi k)) (F := fun k => F (phi k))
    (T := fun k => terminal (phi k))
    (fun k => H (phi k)) (fun k => Q (phi k)) (fun k => x (phi k))
    (fun k => hpos (phi k)) (hdiv.comp jw.tendsto_atTop)
    G.convergence hJI dQ q hcenter hdelta (fun t ht => oq t ht.2)
    P.m04 b64 baZ (fun k => aix (phi k)) (fun k => dUL (phi k))
    (fun k => horn (phi k)) (fun k => hx (phi k)) (fun k => fq (phi k))
  obtain ⟨k, hk⟩ := aHH.exists
  exact xYy (phi (G.convergence.subsequence k)) hk
end PoincareMT.M32
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.zX
variable {M : Type u} [Qa M]
  [Qd (Qb ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qc M] [Qf M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem x4l
    (H : zX F T M) (g9 : kD.{u})
    {A : Set (H.aej g9)} (hA : Qh A)
    (x₀ : H.aej g9)
    (hx₀ : 0 < (H.agV g9).aF x₀) :
    ∀ᶠ t in 𝓝[<] T, ∀ ht : t ∈ Ico H.reference.kQ T,
      ∀ N : nJ (F.metric t),
        N.epsilon ≤ min nJ.fZk.{u}
          nJ.gJi.{u} →
        N.aan ≤ H.constant → N.connection = F.connection t →
        H.reference.inverse t ht '' N.carrier ⊆ Subtype.val '' A →
        H.reference.forward t ht x₀ ∈ N.core →
        ∀ x : H.aej g9, H.reference.forward t ht x ∈ N.core →
        ∀ b : ℝ, -N.epsilon⁻¹ + 40 ≤ b →
          ∃ r : ℝ, 0 < r ∧
            aem (H.awp g9) (H.agV g9)
              ((H.awp g9).ball x r) = r⁻¹ ^ 2 ∧
            closure ((H.awp g9).ball x r) ⊆ H.aWF g9 t ht
              (N.vQ ∪ N.j9.region (-N.epsilon⁻¹) b) ∧
            Qh (closure ((H.awp g9).ball x r)) ∧
            ENNReal.ofReal ((3 / (4 * H.constant)) * r ^ 3) ≤
              m7 (H.awp g9) ((H.awp g9).ball x r) := by
  let m := (H.agV g9).aF x₀ / 2
  have hm : 0 < m := half_pos hx₀
  let L := H.constant / m + 1
  have hL : 0 < L := by dsimp [L]; positivity [H.an2]
  have jg : H.constant ≤ m * L ^ 2 := by
    have hcancel : m * (H.constant / m) = H.constant := mul_div_cancel₀ _ hm.ne'
    have hnonneg := mul_nonneg hm.le (sq_nonneg (H.constant / m))
    dsimp only [L]
    nlinarith [H.an2]
  obtain ⟨cnU, aNQ, z9⟩ :=
    H.x4m g9 hA x₀ hx₀
  obtain ⟨c₁, hc₁, x4n, aor⟩ :=
    H.x4a g9 hA x₀ hx₀ L aNQ
  obtain ⟨c, hc, pTd, l5A⟩ :=
    H.x2I g9 hA x₀ hx₀ hc₁
  have hbase : ∀ᶠ t in 𝓝[<] T, m < H.reference.scalar t x₀ :=
    (H.cTE g9 x₀).eventually (Ioi_mem_nhds (half_lt_self hx₀))
  filter_upwards [hbase, aor, l5A, z9 c hc (pTd.trans x4n)]
    with t hbase aor l5A z9
  intro ht N hε hconstant aeS w7 cb8 x aj8 b hb
  have aYT : m ≤ N.connection.aF (H.reference.forward t ht x₀) := by
    rw [aeS, H.reference.aBH]
    exact hbase.le
  have hrL := (N.l5i hconstant hm hL jg
    (N.aWy cb8) aYT aj8).le
  have lU := aor ht N (hε.trans (min_le_right _ _))
    hconstant aeS w7 cb8 x aj8 hrL b hb
  obtain ⟨r, hr, cIB, cIC, atI, hcompact⟩ :=
    l5A ht N hconstant aeS w7 cb8 x aj8
  refine ⟨r, hr, atI, ?_, hcompact, ?_⟩
  · apply Subset.trans (closure_mono ?_) lU
    intro y hy
    exact hy.trans_le (ENNReal.ofReal_le_ofReal (cIC.trans
      (mul_le_mul_of_nonneg_right pTd.le (N.aOC _ aj8).le)))
  · exact z9 ht N (hε.trans (min_le_left _ _))
      hconstant aeS w7 cb8 x aj8 r cIB cIC
end PoincareMT.zX
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.zX
open adY
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [Qa M] [Qd E M]
  [Qe (𝓡 3) ∞ M] [Qc M] [Qf M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem x5h
    (H : zX F T M) (g9 : kD.{u})
    (hΩ : H.reference.anV.Nonempty) (hε : H.epsilon ≤ 1 / 200)
    (x₀ : H.aej g9) (hQ : 0 < (H.agV g9).aF x₀)
    {A : Set (H.aej g9)} (hA : Qh A)
    (m : ℕ) (hm : m ≤ ⌊H.epsilon⁻¹⌋₊) :
    ∃ s B : ℝ, H.reference.kQ < s ∧ s < T ∧ 0 ≤ B ∧
      ∀ t (ht : t ∈ Ioo H.reference.kQ T), s ≤ t →
        ∀ N : zS F t H.epsilon,
          N.center = H.reference.forward t ⟨ht.1.le, ht.2⟩ x₀ →
          H.reference.inverse t ⟨ht.1.le, ht.2⟩ '' N.carrier ⊆ Subtype.val '' A →
          ∀ hR : (F.connection t).aF N.center <
            (H.agV g9).aF x₀,
          ∀ {δ : ℝ} (hεδ : H.epsilon ≤ δ),
          ∀ τ ∈ Ioc (-1 : ℝ) 0,
            T + τ / (H.agV g9).aF x₀ ∈ Icc t T →
          ∀ z : e8, z.2 ∈ Ioo (-δ⁻¹) δ⁻¹ →
          ∀ j ≤ m, ∀ a b : Fin 3,
            ‖iteratedFDeriv ℝ j (fun y =>
              vh
                  (H.eVX g9 hΩ ht N x₀ hR hεδ τ)
                  (chartAt (Qb ℝ (Fin 2)) z.1) y a b -
                vh (fun z v w =>
                  ((H.agV g9).aF x₀ /
                    (F.connection t).aF N.center) *
                    avJ N.alC N.cO 0 z v w)
                  (chartAt (Qb ℝ (Fin 2)) z.1) y a b) (0, z.2)‖ ≤ B * (T - t) := by
  obtain ⟨s, B, hs, hsT, hB, htime⟩ :=
    H.x5u g9 hε x₀ hQ hA m hm
  obtain ⟨C, hC, hcoeff⟩ := l5M m
  let Q := (H.agV g9).aF x₀
  refine ⟨s, C * Q * B, hs, hsT, by positivity, ?_⟩
  intro t ht hst N hcenter hNA hR δ hεδ τ hτ hr z hz j hj a b
  have kF : H.epsilon < 1 / 2 := by linarith
  have w7 : MapsTo (H.reference.inverse t ⟨ht.1.le, ht.2⟩)
      N.carrier H.reference.anV := by
    intro y hy
    obtain ⟨w, _, hw⟩ := hNA (mem_image_of_mem _ hy)
    exact hw ▸ w.property
  let r := T + τ / Q
  let f := H.cKd g9 ⟨ht.1.le, ht.2⟩ N kF x₀ z
  let g₁ := ((H.am8 g9).metric r).c7 f
  let g₀ := ((H.am8 g9).metric t).c7 f
  let B₁ := H.eVX g9 hΩ ht N x₀ hR hεδ τ
  let B₀ : abl := fun y v w =>
    (Q / (F.connection t).aF N.center) *
      avJ N.alC N.cO 0 y v w
  have hz' := aEd.bC8 H.epsilon_pos hεδ hz
  have hf := (H.jWO g9 ⟨ht.1.le, ht.2⟩ N kF x₀ w7 z).contMDiffAt
    ((bjo (N.atU kF) z.2).mem_nhds
      (bmU (N.atU kF) hz'))
  have hg₁ : ContDiffAt ℝ ∞ g₁ 0 := ((H.am8 g9).metric r).aii hf
  have hg₀ : ContDiffAt ℝ ∞ g₀ 0 := ((H.am8 g9).metric t).aii hf
  have hlocal : (fun p : E => amj B₁ z.1 z.2 p -
      amj B₀ z.1 z.2 p) =ᶠ[𝓝 0] fun p => Q • (g₁ p - g₀ p) := by
    have hn : {p : E | ahr p + z.2 ∈ Ioo (-δ⁻¹) δ⁻¹} ∈ 𝓝 0 :=
      (isOpen_Ioo.preimage (ahr.continuous.add continuous_const)).mem_nhds
        (by simpa only [mem_preimage, Pi.add_apply, map_zero, zero_add] using hz)
    filter_upwards [hn] with p hp
    rw [H.x6M g9 hΩ ht N kF x₀ hR hεδ w7
        hτ ⟨ht.1.trans_le hr.1, hr.2⟩ z hp,
      H.x6N g9 ht N kF x₀ w7 z
        (aEd.bC8 H.epsilon_pos hεδ hp), smul_sub]
  have hD : ContDiffAt ℝ ∞ (fun p : E => amj B₁ z.1 z.2 p -
      amj B₀ z.1 z.2 p) 0 :=
    ((hg₁.sub hg₀).const_smul Q).congr_of_eventuallyEq hlocal
  have qO : ∀ k ≤ m, ‖iteratedFDeriv ℝ k (fun p : E =>
      amj B₁ z.1 z.2 p - amj B₀ z.1 z.2 p) 0‖ ≤
        Q * (B * (T - t)) := by
    intro k hk
    rw [(hlocal.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds,
      iteratedFDeriv_const_smul_apply' (𝕜 := ℝ) ((hg₁.sub hg₀).of_le (by exact_mod_cast le_top)),
      fun_iteratedFDeriv_sub_apply (hg₁.of_le (by exact_mod_cast le_top))
        (hg₀.of_le (by exact_mod_cast le_top)), norm_smul, Real.norm_eq_abs, abs_of_pos hQ]
    have aI4 := htime t ⟨ht.1.le, ht.2⟩ hst N hcenter hNA z hz' r hr k hk
    exact (mul_le_mul_of_nonneg_left aI4 hQ.le).trans
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sub_le_sub_right hr.2 t) hB) hQ.le)
  have hbound := hcoeff B₁ B₀ z.1 z.2 hD (Q * (B * (T - t)))
    (by exact mul_nonneg hQ.le (mul_nonneg hB (sub_nonneg.mpr ht.2.le))) qO j hj a b
  simpa only [mul_assoc] using hbound
end PoincareMT.zX
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem wWn :
    ∀ (n : ℕ) (N : Type u) [Qa N] [T2Space N]
      [SecondCountableTopology N]
      [Qd (Qb ℝ (Fin n)) N]
      [Qe (𝓡 n) ∞ N] [CompactSpace N],
      a6O n N := by
  intro n N _ _ _ _ _ _
  exact gAR (n := n) (M := N)
theorem wWo
    (hP : ∀ {N : Type u} [Qa N]
      [Qd (Qb ℝ (Fin 2)) N]
      [Qe (𝓡 2) ∞ N] [Qc N] [Qf N]
      [T2Space N] [T3Space N] [SecondCountableTopology N] [Qm N],
      fl3 (M := N)) :
    ∀ {N : Type u} [Qa N]
      [Qd (Qb ℝ (Fin 2)) N]
      [Qe (𝓡 2) ∞ N] [Qc N] [Qf N]
      [T2Space N] [T3Space N] [SecondCountableTopology N] [Qm N],
      lPr (M := N) := by
  intro N _ _ _ _ _ _ _ _ _
  exact isw hP
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.nJ
theorem adtn :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qa M]
        [Qd (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qc M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ C : nJ g, C.epsilon ≤ ε₀ →
        ∀ (T : aaz g C.epsilon) (a b : ℤ),
          T.shape = .finite a b → T.b9 a = C.j9 →
          (∀ j ∈ T.shape.active, a < j → (T.b9 j).center ∉ C.carrier) →
          ∃ A : aKh g, A.cap = C ∧
            A.iG.epsilon = C.epsilon ∧ HEq A.iG.chain T ∧
            A.carrier = C.carrier ∪ (T.aeA : Set M) := by
  obtain ⟨ε₁, hε₁, cQ, aph⟩ :=
    rWy.{u}
  obtain ⟨ε₂, hε₂, -, ajU⟩ :=
    aaz.pd7.{u}
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, (min_le_left _ _).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g C hε T a b hshape fO akf
  obtain ⟨j, hj⟩ := T.aBj
  have hj' : j ∈ Icc a b := by simpa only [hshape, ae6.active] using hj
  have ha : a ∈ T.shape.active := by
    simpa only [hshape, ae6.active, mem_Icc] using
      (show a ≤ a ∧ a ≤ b from ⟨le_rfl, hj'.1.trans hj'.2⟩)
  have asM : ∀ j ∈ T.shape.active, a ≤ j := by
    intro j hj
    exact (show j ∈ Icc a b by simpa only [hshape, ae6.active] using hj).1
  obtain ⟨iG, hepsilon, hchain, o7⟩ := ajU T
    (hε.trans (min_le_right _ _)) a b hshape ∅ (empty_subset _)
  obtain ⟨side, ⟨aJb⟩⟩ := aph C (hε.trans (min_le_left _ _))
    T a ha fO asM akf iG o7
  have j6 : C.j9.carrier ⊆ iG.carrier := by
    rw [o7]
    intro x hx
    exact mem_iUnion.mpr ⟨⟨a, ha⟩, fO.symm ▸ hx⟩
  have hcenter : C.j9.center ∈ C.j9.carrier :=
    C.j9.abQ C.j9.aay
  let A : aKh g :=
    { carrier := C.carrier ∪ iG.carrier
      cap := C
      iG := iG
      dbn := subset_union_left
      iG_subset := subset_union_right
      aCZ_union := rfl
      connected := C.aNT.union
        ⟨C.j9.center, C.aoh hcenter, j6 hcenter⟩
        iG.cylinder.aNT
      aJb_side := side
      aJb := aJb }
  exact ⟨A, rfl, hepsilon, hchain, congrArg (C.carrier ∪ ·) o7⟩
end PoincareMT.nJ
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set TopologicalSpace
open scoped Manifold ContDiff
universe u
namespace PoincareMT.baL
theorem adsT :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [TopologicalSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        [MeasurableSpace M] [BorelSpace M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {X : Set M},
        ∀ {C : nJ g} {T : auu g X} {side : Bool},
          baL C T side → C.epsilon ≤ ε₀ →
          let U : Opens M := ⟨C.carrier ∩ T.carrier, C.rO.inter T.rO⟩
          ∃ s ∈ Ioo 0 C.epsilon⁻¹, ∃ δ : ℝ,
            0 < δ ∧ 0 < s - δ ∧ s + δ < C.epsilon⁻¹ ∧
            C.j9.region (s - δ) C.epsilon⁻¹ ⊆ U ∧
            ∃ η : ℝ, 0 < η ∧ η < δ ∧
            ∃ F : Diffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e8 U ∞,
              (∀ p : e8, |p.2| < η →
                (F p : M) = C.j9.cO (p.1, s + p.2)) ∧
              let K := C.vQ ∪ closure (C.j9.region (-C.epsilon⁻¹) s)
              IsCompact K ∧ K ⊆ C.carrier ∧ C.vQ ⊆ interior K ∧
                frontier K = range (fun q : aZ => C.j9.cO (q, s)) ∧
                (U : Set M) \ K = C.j9.region s C.epsilon⁻¹ ∧
                (∀ p : e8, (F p : M) ∈ interior K ↔ p.2 < 0) ∧
                (∀ p : e8, (F p : M) ∈ K ↔ p.2 ≤ 0) ∧
                ∀ p : e8,
                  (F p : M) ∈ C.j9.region s C.epsilon⁻¹ ↔ 0 < p.2 := by
  obtain ⟨ε₀, hε₀, cQ, sO⟩ := adtl.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g X C T side A hC
  let U : Opens M := ⟨C.carrier ∩ T.carrier, C.rO.inter T.rO⟩
  obtain ⟨s, hs, δ, hδ, hlo, hhi, htail, hK, hKC, hint, cW, lP,
      e6G, hcA, hcB, hcover, _, _, alQ⟩ := sO A hC
  have hR : 0 < C.epsilon⁻¹ := inv_pos.mpr C.epsilon_pos
  have hlo' : -C.j9.epsilon⁻¹ < s - δ := by
    rw [C.afa]
    exact (neg_lt_zero.mpr hR).trans hlo
  have bZX : s + δ < C.j9.epsilon⁻¹ := by rwa [C.afa]
  obtain ⟨c, hcs, hct, hc, hci, azf⟩ := C.j9.lEZ hlo' bZX
  obtain ⟨E, _⟩ := C.j9.etU
  let G := E.symm.trans (A.b1q.toDiffeomorph U)
  have hS : range (fun q : aZ => c (q, 0)) =
      range (fun q : aZ => C.j9.cO (q, s)) := by
    congr 1
    funext q
    simpa only [add_zero] using azf (q, 0)
  have hctU : c.target ⊆ U := by
    rw [hct]
    intro x hx
    exact htail ⟨hx.1, hx.2.1, hx.2.2.trans hhi⟩
  let K := C.vQ ∪ closure (C.j9.region (-C.epsilon⁻¹) s)
  obtain ⟨η, hη, hηδ, F, hF⟩ := Poincare.lE0
    U G hδ c hcs hctU hc hci ((U : Set M) ∩ interior K) ((U : Set M) \ K)
    (U.isOpen.inter isOpen_interior) (U.isOpen.inter hK.isClosed.isOpen_compl)
    hcA hcB (disjoint_left.mpr fun _ hx hy => hy.2 (interior_subset hx.2))
    (by rw [hS, ← cW]; exact hcover) alQ
  have aos (p : e8) (hp : |p.2| < η) :
      (F p : M) = C.j9.cO (p.1, s + p.2) :=
    (hF p hp).trans (azf p)
  have avB : range (fun q : aZ => (F (q, 0) : M)) = frontier K := by
    rw [cW]
    congr 1
    funext q
    simpa only [add_zero] using aos (q, 0) (by simpa using hη)
  let q := (C.j9.dD C.j9.center).1
  let p₀ : e8 := (q, -η / 2)
  have hp₀ : p₀.2 < 0 := by dsimp [p₀]; linarith
  have hpη : |p₀.2| < η := by rw [abs_of_neg hp₀]; dsimp [p₀]; linarith
  have aqD : (F p₀ : M) ∈ (U : Set M) ∩ interior K := by
    refine ⟨(F p₀).property, ?_⟩
    rw [hint]
    apply Or.inr
    rw [aos p₀ hpη]
    have hdom : (q, s + p₀.2) ∈ C.j9.acG := by
      rw [d9.acG, C.afa]
      refine ⟨mem_univ _, ?_, ?_⟩ <;> dsimp [p₀] <;> linarith
    refine ⟨C.j9.acj hdom, ?_⟩
    rw [C.j9.aib hdom]
    constructor <;> dsimp [p₀] <;> linarith
  let : ConnectedSpace aZ := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num))
  obtain ⟨hleft, hright⟩ := Poincare.Topology.lE1
    U F.toHomeomorph (U.isOpen.inter isOpen_interior)
    (U.isOpen.inter hK.isClosed.isOpen_compl) hcA.isPreconnected
    (disjoint_left.mpr fun _ hx hy => hy.2 (interior_subset hx.2))
    (avB.symm ▸ hcover) hp₀ aqD
  refine ⟨s, hs, δ, hδ, hlo, hhi, htail, η, hη, hηδ, F, aos,
    hK, hKC, lP, cW, e6G, ?_, ?_, ?_⟩
  · intro p
    exact (and_iff_right (F p).property).symm.trans (hleft p)
  · intro p
    have h : (F p : M) ∉ K ↔ 0 < p.2 :=
      (and_iff_right (F p).property).symm.trans (hright p)
    simpa only [not_not, not_lt] using not_congr h
  · intro p
    rw [← e6G]
    exact hright p
end PoincareMT.baL
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.nJ
variable {M : Type u} [Qa M]
  [Qd (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qc M] [Qf M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
omit [Qc M] [Qf M] [T2Space M] [T3Space M] in
private theorem adtR (N : d9 g) {a b : ℝ}
    (hab : a < b) {x : M} (hx : x ∈ N.carrier) :
    x ∈ closure (N.region a b) ↔
      a ≤ (N.dD x).2 ∧ (N.dD x).2 ≤ b := by
  have himage : N.aMz.symm.IsImage
      (N.region a b) ((univ : Set aZ) ×ˢ Ioo a b) := by
    intro y hy
    change (N.dD y).1 ∈ univ ∧
      (N.dD y).2 ∈ Ioo a b ↔
        y ∈ N.carrier ∧ a < (N.dD y).2 ∧
          (N.dD y).2 < b
    simp only [mem_univ, true_and, mem_Ioo, show y ∈ N.carrier from hy]
  have h := himage.closure.apply_mem_iff hx
  change N.dD x ∈ closure ((univ : Set aZ) ×ˢ Ioo a b) ↔
    x ∈ closure (N.region a b) at h
  simpa only [closure_prod_eq, closure_univ, closure_Ioo hab.ne,
    mem_prod, mem_univ, true_and, mem_Icc] using h.symm
theorem adsM :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qa M]
        [Qd (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qc M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ C : nJ g, C.epsilon ≤ ε₀ →
        ∀ (H : avV g) (T : aaz g C.epsilon),
          C.boW H T →
          ∀ b : ℤ, T.shape = .finite 0 b →
          ∀ {S : Set M}, Qh S → S ⊆ C.carrier ∪ (T.aeA : Set M) →
            ∃ U : Set M, IsOpen U ∧ Qh (closure U) ∧
              closure U ⊆ C.carrier ∪ (T.aeA : Set M) ∧
              S ⊆ U ∧ IsConnected (frontier U) := by
  obtain ⟨ε₀, hε₀, cQ, lOf⟩ := rWr.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g C hε H T hT b hshape S hS hSA
  classical
  let R := C.epsilon⁻¹
  have hR : 0 < R := inv_pos.mpr C.epsilon_pos
  have cGP : 0 ≤ b := by
    have h := hT.bJc
    simpa only [hshape, ae6.active, mem_Icc, le_refl, true_and] using h
  have hb : b ∈ T.shape.active := by
    simp only [hshape, ae6.active, mem_Icc]
    exact ⟨cGP, le_rfl⟩
  let N := T.b9 b
  have heN : N.epsilon = C.epsilon := T.aaX b hb
  let A := C.carrier ∪ (T.aeA : Set M)
  let K (t : Ioo (R / 2) R) := A \ N.region t R
  let U (t : Ioo (R / 2) R) := interior (K t)
  have j8 (t : Ioo (R / 2) R) := lOf C hε H T hT b hshape t t.property
  have hNA : N.carrier ⊆ A := fun x hx => Or.inr (mem_iUnion.mpr ⟨⟨b, hb⟩, hx⟩)
  have jG (t : Ioo (R / 2) R) : N.region (-R) t ⊆ U t := by
    apply (N.a5F _ _).subset_interior_iff.mpr
    intro x hx
    exact ⟨hNA hx.1, fun hp => (not_lt_of_ge hx.2.2.le) hp.2.1⟩
  have hs : (3 / 4 : ℝ) * R ∈ Ioo (R / 2) R := by constructor <;> linarith
  let s : Ioo (R / 2) R := ⟨_, hs⟩
  let : Nonempty (Ioo (R / 2) R) := ⟨s⟩
  have hcover : A ⊆ ⋃ t, U t := by
    intro x hx
    by_cases hxs : x ∈ U s
    · exact mem_iUnion.mpr ⟨s, hxs⟩
    have hxN : x ∈ N.carrier := by
      by_cases hp : x ∈ N.region s R
      · exact hp.1
      have ag8 : x ∈ frontier (K s) :=
        ⟨subset_closure ⟨hx, hp⟩, hxs⟩
      rw [(j8 s).2.2.2.1] at ag8
      obtain ⟨q, rfl⟩ := ag8
      apply N.acj
      exact ⟨mem_univ _, by rw [heN]; change -R < s.val; linarith [s.property.1],
        by rw [heN]; exact s.property.2⟩
    have a7N := (N.aa3 x hxN).2
    rw [heN] at a7N
    obtain ⟨t, bya, bPg⟩ := exists_between
      (max_lt (show R / 2 < R by linarith) a7N.2)
    let t' : Ioo (R / 2) R := ⟨t, (le_max_left _ _).trans_lt bya, bPg⟩
    refine mem_iUnion.mpr ⟨t', jG t' ?_⟩
    exact ⟨hxN, a7N.1, (le_max_right _ _).trans_lt bya⟩
  have hmono {s t : Ioo (R / 2) R} (hst : s.val ≤ t.val) : U s ⊆ U t := by
    apply interior_mono
    intro x hx
    refine ⟨hx.1, fun hp => hx.2 ?_⟩
    exact ⟨hp.1, hst.trans_lt hp.2.1, hp.2.2⟩
  have hdir : Directed (· ⊆ ·) U := by
    intro s t
    refine ⟨⟨max s.val t.val,
      s.property.1.trans_le (le_max_left _ _), max_lt s.property.2 t.property.2⟩,
      hmono (le_max_left _ _), hmono (le_max_right _ _)⟩
  obtain ⟨t, hSt⟩ := hS.elim_directed_cover U (fun _ => isOpen_interior)
    (hSA.trans hcover) hdir
  have hcompact : Qh (K t) := (j8 t).1
  have cW : frontier (K t) =
      range (fun q : aZ => N.cO (q, t)) := (j8 t).2.2.2.1
  have rWH : -N.epsilon⁻¹ < t.val ∧ t.val < N.epsilon⁻¹ := by
    rw [heN]
    exact ⟨by change -R < t.val; linarith [t.property.1], t.property.2⟩
  have l7 : closure (U t) = K t := by
    apply Subset.antisymm
    · exact closure_minimal interior_subset hcompact.isClosed
    · intro x hx
      by_cases hxi : x ∈ U t
      · exact subset_closure hxi
      have hxf : x ∈ frontier (K t) := ⟨subset_closure hx, hxi⟩
      rw [cW] at hxf
      obtain ⟨q, rfl⟩ := hxf
      have hdom : (q, t.val) ∈ (univ : Set aZ) ×ˢ
          Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := ⟨mem_univ _, rWH⟩
      apply closure_mono (jG t)
      rw [adtR N (show -R < t.val by linarith [t.property.1])
        (N.acj hdom), N.aib hdom]
      exact ⟨by linarith [t.property.1], le_rfl⟩
  have a6F : frontier (U t) =
      range (fun q : aZ => N.cO (q, t)) := by
    change frontier (interior (K t)) = _
    rw [frontier, interior_interior, show closure (interior (K t)) = K t from l7]
    simpa only [frontier, hcompact.isClosed.closure_eq] using cW
  refine ⟨U t, isOpen_interior, l7 ▸ hcompact,
    l7 ▸ (j8 t).2.1, hSt, ?_⟩
  rw [a6F]
  let : Qm aZ := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num))
  rw [← image_univ]
  apply isConnected_univ.image
  apply N.acz.continuousOn.comp
    (continuous_id.prodMk continuous_const).continuousOn
  intro q _
  exact ⟨mem_univ _, rWH⟩
end PoincareMT.nJ
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qa M]
  [Qd (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [T2Space M]
  {g : RiemannianMetric 3 M}
theorem v8K (N : d9 g)
    {K : Set M} {t : ℝ} {x : M} (hx : x ∈ N.carrier)
    (hK : ∀ y ∈ N.carrier, y ∈ K ↔ (N.dD y).2 ≤ t) :
    ∃ e : Qg M (Qb ℝ (Fin 3)),
      x ∈ e.source ∧
      Qn (𝓡 3) (𝓡 3) ∞ e e.source ∧
      Qn (𝓡 3) (𝓡 3) ∞ e.symm e.target ∧
      e.IsImage K {y | 0 ≤ y 0} := by
  let f : M → ℝ := fun y => -(N.dD y).2
  have hf : Qn (𝓡 3) 𝓘(ℝ, ℝ) ∞ f N.carrier :=
    (contMDiff_snd.comp_contMDiffOn N.afX).neg
  obtain ⟨F, hF, hFeq⟩ :=
    Poincare.Manifold.cXY N.rO hf hx
  have hreg : Function.Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F x) := by
    rw [hFeq.mfderiv_eq]
    intro r
    let z := N.dD x
    let v : aiK z := (0, -r)
    refine ⟨mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z v, ?_⟩
    have hinv := (N.afX.contMDiffAt
      (N.rO.mem_nhds hx)).mdifferentiableAt (by simp)
    have hleft := N.lCT (N.aa3 x hx) v
    rw [N.aif hx] at hleft
    change mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (-(Prod.snd ∘ N.dD)) x _ = r
    rw [mfderiv_neg, mfderiv_comp x mdifferentiableAt_snd hinv, mfderiv_snd]
    change -(mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) N.dD x
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z v)).2 = r
    convert congrArg (fun w => -w.2) hleft using 1 <;>
      simp [z, v, TangentSpace]
  obtain ⟨e, hxe, he, hei, c63, _⟩ :=
    Poincare.Manifold.kFY
      (n := 2) (by simp) hF x (-t) hreg
  obtain ⟨V, asj, hV, hxV⟩ :=
    mem_nhds_iff.mp (inter_mem (N.rO.mem_nhds hx) hFeq)
  refine ⟨e.restrOpen V hV, ⟨hxe, hxV⟩,
    he.mono (fun y hy => hy.1), hei.mono (fun y hy => hy.1), ?_⟩
  intro y hy
  change 0 ≤ e y 0 ↔ y ∈ K
  rw [c63 y hy.1, (asj hy.2).2, hK y (asj hy.2).1]
  change 0 ≤ -(N.dD y).2 - -t ↔ (N.dD y).2 ≤ t
  constructor <;> intro h <;> linarith
end PoincareMT.d9
namespace PoincareMT.nJ
end PoincareMT.nJ
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.nJ
variable {M : Type u} [Qa M]
  [Qd (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qc M] [Qf M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem adsl (D : nJ g)
    {r : ℝ} (hr : 0 < r) (hrB : r < D.tZ.epsilon⁻¹)
    (h : aZ → ℝ) (hh : Ql h) (hbound : ∀ q, |h q| < r)
    (lP : ∀ q, D.tZ.cO (q, h q) ∈ D.core) :
    D.tZ.bv1 hr hrB h hh hbound '' D.vQ ⊆ D.vQ := by
  let B := D.tZ
  let e := B.bv1 hr hrB h hh hbound
  have cBv : e '' D.core ⊆ D.core := by
    rintro _ ⟨y, hy, rfl⟩
    by_cases hyB : y ∈ B.carrier
    · let q := (B.dD y).1
      let t := (B.dD y).2
      have hdom := B.aa3 y hyB
      have cXs : (q, h q) ∈ B.acG :=
        ⟨mem_univ _, abs_lt.mp ((hbound q).trans hrB)⟩
      have hz : (q, t) ∈ B.acG := hdom
      have aJy : Homeomorph.Vertical.move r (h q) t ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹ :=
        (Homeomorph.Vertical.gzj hr hrB.le (hbound q)).mpr hz.2
      have hmap : e y = B.cO (q, Homeomorph.Vertical.move r (h q) t) := by
        rw [← B.aif hyB]
        exact B.rOQ hr hrB h hh hbound hdom
      have hnew : B.cO (q, Homeomorph.Vertical.move r (h q) t) ∈ B.carrier :=
        B.acj ⟨mem_univ _, aJy⟩
      have ju : (B.dD
          (B.cO (q, Homeomorph.Vertical.move r (h q) t))).2 =
          Homeomorph.Vertical.move r (h q) t :=
        congrArg Prod.snd (B.aib ⟨mem_univ _, aJy⟩)
      rcases D.fZX with ⟨hn, hp⟩ | ⟨hp, hn⟩
      · have abH {x : M} (hx : x ∈ D.core) (hxB : x ∈ B.carrier) :
            x ∈ B.region (-B.epsilon⁻¹) 0 := by
          rcases B.c01 hxB with
            (hneg | aaW) | hpos
          · exact hneg
          · exact (disjoint_left.mp D.edj hx
              (D.ar5.symm ▸ aaW)).elim
          · exact (disjoint_left.mp D.byD
              (D.aUF hx) (hp hpos)).elim
        have ht : t < 0 := (abH hy hyB).2.2
        have ime : h q < 0 := by
          have hi := (abH (lP q) (B.acj cXs)).2.2
          rwa [B.aib cXs] at hi
        have hm := Homeomorph.Vertical.fhP hr (hbound q) ht
        rw [Homeomorph.Vertical.etT hr] at hm
        rw [hmap]
        apply hn
        exact ⟨hnew, by rw [ju]; exact ⟨aJy.1, hm.trans ime⟩⟩
      · have mo {x : M} (hx : x ∈ D.core) (hxB : x ∈ B.carrier) :
            x ∈ B.region 0 B.epsilon⁻¹ := by
          rcases B.c01 hxB with
            (hneg | aaW) | hpos
          · exact (disjoint_left.mp D.byD
              (D.aUF hx) (hn hneg)).elim
          · exact (disjoint_left.mp D.edj hx
              (D.ar5.symm ▸ aaW)).elim
          · exact hpos
        have ht : 0 < t := (mo hy hyB).2.1
        have bxO : 0 < h q := by
          have hi := (mo (lP q) (B.acj cXs)).2.1
          rwa [B.aib cXs] at hi
        have hm := Homeomorph.Vertical.fhP hr (hbound q) ht
        rw [Homeomorph.Vertical.etT hr] at hm
        rw [hmap]
        apply hp
        exact ⟨hnew, by rw [ju]; exact ⟨bxO.trans hm, aJy.2⟩⟩
    · have hfix : e y = y := B.bXx hr hrB h hh hbound
        (fun hc => hyB (B.bAR hrB hc))
      rwa [hfix]
  simpa only [D.dKV, ← e.image_closure] using closure_mono cBv
omit [Qd (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qc M] [Qf M] [T2Space M] [T3Space M] in
private theorem adsm {S U : Set M}
    (hS : IsConnected S) (hU : IsOpen U) (nZ : (U ∩ S).Nonempty)
    (hdis : Disjoint S (frontier U)) : S ⊆ U := by
  let : Qm S := isConnected_iff_connectedSpace.mp hS
  have hclopen := isClopen_preimage_val hU hdis.symm
  obtain ⟨x, hxU, hxS⟩ := nZ
  have kL := hclopen.eq_univ ⟨⟨x, hxS⟩, hxU⟩
  intro y hy
  exact (show (⟨y, hy⟩ : S) ∈ Subtype.val ⁻¹' U from kL ▸ mem_univ _)
private theorem adsn
    (C D : nJ g) {A K : Set M} (hA : IsConnected A) (hAopen : IsOpen A)
    (hK : Qh K) (hKA : K ⊆ A) (a89 : IsConnected (interior K))
    (hC : C.vQ ⊆ interior K) (e : M ≃ₜ M)
    (fq : frontier K = e '' D.aa4)
    (o7 : e '' D.carrier = D.carrier)
    (cri : e '' D.vQ ⊆ D.vQ)
    (hdis : Disjoint D.vQ C.carrier)
    (kS : (frontier A ∩ D.core).Nonempty) :
    (frontier A ∩ (e '' D.vQ)).Nonempty := by
  have adso : e '' connectedComponent D.tZ.center =
      connectedComponent (e D.tZ.center) := by
    have hi := e.image_connectedComponentIn (s := univ)
      (x := D.tZ.center) (mem_univ _)
    simpa only [image_univ, e.surjective.range_eq, connectedComponentIn_univ] using hi
  have hcenter : e D.tZ.center ∈ A := by
    apply hKA
    apply hK.isClosed.closure_eq ▸ frontier_subset_closure
    rw [fq]
    exact mem_image_of_mem e
      (D.ar5.symm ▸ D.tZ.aay)
  have fc4 : A ⊆ e '' connectedComponent D.tZ.center := by
    rw [adso]
    exact hA.subset_connectedComponent hcenter
  let V := e.symm '' interior K
  have hVopen : IsOpen V := e.symm.isOpenMap _ isOpen_interior
  have aNL : IsConnected V := a89.image e.symm e.symm.continuous.continuousOn
  have hVcomp : V ⊆ connectedComponent D.tZ.center := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := fc4 (hKA (interior_subset hy))
    simpa only [e.symm_apply_apply] using hz
  have fyl : Disjoint V D.aa4 := by
    rw [disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ hb
    have hyb : y ∈ frontier K := by
      rw [fq]
      exact ⟨e.symm y, hb, e.apply_symm_apply y⟩
    exact hyb.2 hy
  have adsp : V ⊆ connectedComponent D.tZ.center \ D.vQ := by
    rcases D.e6E aNL.isPreconnected fyl with hc | he
    · obtain ⟨p, hp⟩ := C.aA1
      have hpK := hC (C.aUF hp)
      have hpV : e.symm p ∈ V := mem_image_of_mem e.symm hpK
      have hpD : p ∈ D.vQ := cri
        ⟨e.symm p, D.aUF (hc hpV), e.apply_symm_apply p⟩
      exact (disjoint_left.mp hdis hpD (C.aWy hp)).elim
    · exact fun _ hx => ⟨hVcomp hx, he hx⟩
  have a80 : frontier V ⊆ D.aa4 := by
    rw [← e.symm.image_frontier]
    rintro _ ⟨y, hy, rfl⟩
    have hyb := frontier_interior_subset hy
    rw [fq] at hyb
    obtain ⟨z, hz, rfl⟩ := hyb
    simpa only [e.symm_apply_apply] using hz
  have adsq : connectedComponent D.tZ.center \ D.vQ ⊆ V := by
    apply adsm
      D.iAG hVopen
    · obtain ⟨p, hp⟩ := aNL.nonempty
      exact ⟨p, hp, adsp hp⟩
    · exact disjoint_left.mpr (fun _ hx hf => hx.2 (D.boX (a80 hf)))
  have adsr : e '' closure (connectedComponent D.tZ.center \ D.vQ) ⊆ K := by
    rw [e.image_closure]
    apply hK.isClosed.closure_subset_iff.mpr
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hzy⟩ := adsq hy
    have : e y = z := by rw [← hzy, e.apply_symm_apply]
    exact this.symm ▸ interior_subset hz
  obtain ⟨x, ag8, hxD⟩ := kS
  have cIG : x ∈ e '' connectedComponent D.tZ.center := by
    have bDp : x ∈ e '' D.carrier := o7.symm ▸ D.aWy hxD
    exact image_mono D.dd5 bDp
  have asY : e '' D.vQ ∪
      e '' closure (connectedComponent D.tZ.center \ D.vQ) =
      e '' connectedComponent D.tZ.center := by
    rw [← image_union, D.ggU]
  rw [← asY] at cIG
  rcases cIG with aj8 | iXF
  · exact ⟨x, ag8, aj8⟩
  · exact ((hAopen.frontier_eq ▸ ag8).2 (hKA (adsr iXF))).elim
private theorem adss (C : nJ g) (N : d9 g)
    {A K : Set M} (hNA : N.carrier ⊆ A) (kO : Disjoint C.vQ N.carrier)
    (hK : Qh K) (hKA : K ⊆ A) (a89 : IsConnected (interior K))
    (hC : C.vQ ⊆ interior K)
    {t : ℝ} (ht : t ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (cW : frontier K = range (fun q : aZ => N.cO (q, t)))
    (h : aZ → ℝ) (hh : Ql h)
    (hdom : ∀ q, h q ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    ∃ L : Set M, Qh L ∧ L ⊆ A ∧ IsConnected (interior L) ∧
      C.vQ ⊆ interior L ∧
      frontier L = range (fun q => N.cO (q, h q)) := by
  obtain ⟨r, hr, hrN, hbound⟩ := N.bPw h hh hdom
  obtain ⟨s, hs, hsN, a0p⟩ :=
    N.bPw (fun _ => t) continuous_const (fun _ => ht)
  let e := N.bv1 hr hrN h hh hbound
  let f := N.bv1 hs hsN (fun _ => t) continuous_const a0p
  let k := f.symm.trans e
  have hfix {x : M} (hx : x ∉ N.carrier) : k x = x := by
    have he : e x = x := N.bXx hr hrN h hh hbound
      (fun h => hx (N.bAR hrN h))
    have hf : f x = x := N.bXx hs hsN (fun _ => t) continuous_const a0p
      (fun h => hx (N.bAR hsN h))
    have hfi : f.symm x = x := by apply f.injective; rw [f.apply_symm_apply, hf]
    change e (f.symm x) = x
    rw [hfi, he]
  have hA : k '' A = A := by
    have ho : EqOn k id Aᶜ := fun x hx => hfix (fun hy => hx (hNA hy))
    have hi := ho.image_eq_self
    rw [k.image_compl] at hi
    exact compl_injective hi
  have hfeq : f '' N.lK =
      range (fun q : aZ => N.cO (q, t)) :=
    N.b1S hs hsN (fun _ => t) continuous_const a0p
  have heeq : e '' N.lK = range (fun q => N.cO (q, h q)) :=
    N.b1S hr hrN h hh hbound
  refine ⟨k '' K, hK.image k.continuous, ?_, ?_, ?_, ?_⟩
  · exact (image_mono hKA).trans (subset_of_eq hA)
  · rw [← k.image_interior]
    exact a89.image k k.continuous.continuousOn
  · rw [← k.image_interior]
    exact fun x hx => ⟨x, hC hx, hfix (disjoint_left.mp kO hx)⟩
  · rw [← k.image_frontier, cW, ← hfeq]
    change (e ∘ f.symm) '' (f '' N.lK) = _
    have hi : f.symm '' (f '' N.lK) = N.lK :=
      f.toEquiv.symm_image_image N.lK
    rw [image_comp, hi, heeq]
private theorem adsu (D : nJ g) {a : ℝ}
    (ha : a ∈ Ioo (-D.tZ.epsilon⁻¹) D.tZ.epsilon⁻¹)
    (hne : a ≠ 0) :
    (∀ q : aZ, D.tZ.cO (q, a) ∈ D.core) ∨
      (∀ q : aZ, D.tZ.cO (q, a) ∈ D.j9.carrier) := by
  have hmem {b c : ℝ} (hbc : a ∈ Ioo b c) (q : aZ) :
      D.tZ.cO (q, a) ∈ D.tZ.region b c := by
    refine ⟨D.tZ.acj ⟨mem_univ _, ha⟩, ?_⟩
    rwa [D.tZ.aib ⟨mem_univ _, ha⟩]
  rcases D.fZX with ⟨hn, hp⟩ | ⟨hp, hn⟩
  · rcases lt_or_gt_of_ne hne with hneg | hpos
    · exact Or.inl (fun q => hn (hmem ⟨ha.1, hneg⟩ q))
    · exact Or.inr (fun q => hp (hmem ⟨hpos, ha.2⟩ q))
  · rcases lt_or_gt_of_ne hne with hneg | hpos
    · exact Or.inr (fun q => hn (hmem ⟨ha.1, hneg⟩ q))
    · exact Or.inl (fun q => hp (hmem ⟨hpos, ha.2⟩ q))
theorem adsv :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 10000 ∧
      ∀ {M : Type u} [Qa M]
        [Qd (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qc M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ (C D : nJ g), C.epsilon ≤ ε₀ → D.epsilon = C.epsilon →
        ∀ (H : avV g) (T : aaz g C.epsilon),
          C.boW H T → ∀ b : ℤ, T.shape = .finite 0 b →
          Disjoint D.vQ C.carrier →
          (frontier (C.carrier ∪ (T.aeA : Set M)) ∩ D.core).Nonempty →
          ∃ e : M ≃ₜ M,
            e '' D.aa4 ⊆ C.carrier ∪ (T.aeA : Set M) ∧
            e '' D.carrier = D.carrier ∧
            (frontier (C.carrier ∪ (T.aeA : Set M)) ∩ (e '' D.vQ)).Nonempty := by
  obtain ⟨ε₁, hε₁, cQ, hshift⟩ :=
    adsw.{u}
  obtain ⟨ε₂, hε₂, -, r7⟩ := d9.lFE.{u}
  obtain ⟨ε₃, hε₃, -, bTE⟩ := rWr.{u}
  obtain ⟨ε₄, hε₄, -, a8f⟩ := jKk.{u}
  refine ⟨min ε₁ (min ε₂ (min ε₃ ε₄)),
    lt_min hε₁ (lt_min hε₂ (lt_min hε₃ hε₄)),
    (min_le_left _ _).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g C D hε hDC H T hT b hshape hdis kS
  have h₁ := hε.trans (min_le_left _ _)
  have hrest := hε.trans (min_le_right _ _)
  have h₂ := hrest.trans (min_le_left _ _)
  have hrest := hrest.trans (min_le_right _ _)
  have h₃ := hrest.trans (min_le_left _ _)
  have h₄ := hrest.trans (min_le_right _ _)
  let A := C.carrier ∪ (T.aeA : Set M)
  have hAopen : IsOpen A := C.rO.union T.aeA.isOpen
  by_cases aRG : D.aa4 ⊆ A
  · refine ⟨Homeomorph.refl M, ?_, ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact aRG hy
    · exact image_id D.carrier
    · obtain ⟨x, hx, hxD⟩ := kS
      exact ⟨x, hx, mem_image_of_mem _ (D.aUF hxD)⟩
  have nZ := C.adsx D H T hT hdis kS
  obtain ⟨_, -, -, -, a, habs, ha, tW, -⟩ :=
    hshift C D h₁ hDC H T hT b hshape nZ aRG
  have cGP : 0 ≤ b := by
    have hz := hT.bJc
    simpa only [hshape, ae6.active, mem_Icc, le_refl, true_and] using hz
  have hb : b ∈ T.shape.active := by
    simpa only [hshape, ae6.active, mem_Icc] using And.intro cGP (le_refl b)
  let N := T.b9 b
  have hNε : N.epsilon = C.epsilon := T.aaX b hb
  have hNA : N.carrier ⊆ A := fun x hx => Or.inr (mem_iUnion.mpr ⟨⟨b, hb⟩, hx⟩)
  have hR : 0 < C.epsilon⁻¹ := inv_pos.mpr C.epsilon_pos
  have hane : a ≠ 0 := by
    intro hz
    rw [hz, abs_zero] at habs
    nlinarith
  obtain ⟨r, hr, hrD, aHQ⟩ := D.tZ.bPw
    (fun _ => a) continuous_const (fun _ => ha)
  let e := D.tZ.bv1 hr hrD (fun _ => a) continuous_const aHQ
  have heB : e '' D.aa4 =
      range (fun q : aZ => D.tZ.cO (q, a)) := by
    rw [D.ar5]
    exact D.tZ.b1S hr hrD
      (fun _ => a) continuous_const aHQ
  have adsy : e '' D.aa4 ⊆ A := by
    rw [heB]
    exact tW.trans ((N.bW9 _ _).trans hNA)
  have heD : e '' D.carrier = D.carrier := by
    have hfix : EqOn e id D.carrierᶜ := by
      intro x hx
      exact D.tZ.bXx hr hrD (fun _ => a) continuous_const aHQ
        (fun hy => hx (D.aEz
          (D.tZ.bAR hrD hy)))
    have hi := hfix.image_eq_self
    rw [e.image_compl] at hi
    exact compl_injective hi
  refine ⟨e, adsy, heD, ?_⟩
  rcases adsu D ha hane with lP | j6
  · have cri := D.adsl
      hr hrD (fun _ => a) continuous_const aHQ lP
    obtain ⟨h, hh, hdom, heq⟩ := r7 N D.tZ
      (hNε.trans_le h₂) ((D.aA0.trans hDC).trans_le h₂) ha
      (fun q => (tW (mem_range_self q)).1)
    let t := (0.75 : ℝ) * C.epsilon⁻¹
    have ht : t ∈ Ioo (C.epsilon⁻¹ / 2) C.epsilon⁻¹ := by
      dsimp only [t]
      constructor <;> linarith
    obtain ⟨hK, hKA, -, cW, hC, a89⟩ := bTE C h₃ H T hT b hshape t ht
    obtain ⟨-, kO, -⟩ := a8f C h₄ T 0 hT.bJc hT.bPP
      hT.nonnegative (fun j hj hjpos => (hT.centers j hj hjpos).2)
    have adsz : Disjoint C.vQ N.carrier :=
      kO.mono_right (fun _ hx => mem_iUnion.mpr ⟨⟨b, hb⟩, hx⟩)
    have htN : t ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
      rw [hNε]
      exact ⟨by linarith [ht.1], ht.2⟩
    obtain ⟨L, hL, hLA, bQU, hCL, dGN⟩ :=
      adss C N hNA adsz hK hKA a89 hC htN cW h hh hdom
    have hcenter : C.j9.center ∈ C.j9.carrier :=
      C.j9.abQ C.j9.aay
    have hA : IsConnected A := C.aNT.union
      ⟨C.j9.center, C.aoh hcenter,
        mem_iUnion.mpr ⟨⟨0, hT.bJc⟩, hT.bPP.symm ▸ hcenter⟩⟩ T.exT
    apply adsn
      C D hA hAopen hL hLA bQU hCL e _ heD cri hdis kS
    exact dGN.trans (heq.symm.trans heB.symm)
  · obtain ⟨x, hx, hxD⟩ := kS
    exact ⟨x, hx, D.l7V
      hr hrD (fun _ => a) continuous_const aHQ j6 (D.aUF hxD)⟩
end PoincareMT.nJ
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
namespace M25
def moD : Prop :=
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
      [Qd (Qb ℝ (Fin 3)) M]
      [Qe (𝓡 3) ∞ M] [Qc M] [Qf M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (H : axp g), H.epsilon ≤ oB → H.X = Set.univ →
      (∀ N ∈ H.vP, N.bAz) →
      Qh (Set.univ : Set M) →
      ∃ F : bW5 g H.X,
        F.carrier = Set.univ ∧ F.epsilon = H.epsilon
end M25
theorem ztP
    (hF : M25.moD.{u}) :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
      [Qd (Qb ℝ (Fin 3)) M]
      [Qe (𝓡 3) ∞ M] [Qc M] [Qf M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (H : axp g), H.epsilon ≤ oB → H.X = Set.univ →
      (∀ N ∈ H.vP, N.bAz) →
      ∃ F : bW5 g H.X,
        F.carrier = Set.univ ∧ F.epsilon = H.epsilon := by
  obtain ⟨εc, hcpos, dnB, hcompact⟩ :=
    axp.rOS.{u}
  obtain ⟨εf, hfpos, _, hF2⟩ :=
    hF
  refine ⟨min εc εf, lt_min hcpos hfpos, (min_le_left _ _).trans dnB, ?_⟩
  intro M _ _ _ _ _ _ g H he oL hnon
  obtain ⟨x0, hx0⟩ := H.bho.nonempty
  obtain ⟨N, hN, _⟩ := H.bCK x0 hx0
  have hM : Qh (Set.univ : Set M) := by
    obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, bxj⟩ :=
      hcompact H (he.trans (min_le_left _ _)) oL N hN (hnon N hN)
    exact bxj
  exact hF2 H (he.trans (min_le_right _ _)) oL hnon hM
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem aaz.adhO :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
      [T3Space M] {g : RiemannianMetric 3 M} {epsilon : ℝ},
      ∀ (C : aaz g epsilon), epsilon ≤ oB →
      ∀ a b : ℤ, C.shape = ae6.finite a b →
        let L := epsilon⁻¹
        let N := C.b9 a
        let B := C.b9 b
        let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
        ∀ (R Rh Q : d9 g), R.epsilon = epsilon →
          (Rh = R ∨ Rh = R.reverse) → Q.epsilon = epsilon →
          R.center ∈ closure (B.region 0 L) → R.center ∉ U →
          ∀ (f hN hR : aZ → ℝ),
            Continuous f → Continuous hN → Continuous hR →
            (∀ q, -(3 * L / 10) < f q ∧ f q < -(L / 5)) →
            (∀ q, -(9 * L / 10) < hN q ∧ hN q < -(4 * L / 5)) →
            (∀ q, -(L / 5) < hR q ∧ hR q < 19 * L / 20) →
            Set.range (fun q : aZ =>
              B.cO (q, 3 * L / 4)) =
              Set.range (fun q : aZ =>
                Rh.cO (q, f q)) →
            Set.range (fun q : aZ =>
              N.cO (q, hN q)) =
              Set.range (fun q : aZ => Q.cO (q, 0)) →
            Set.range (fun q : aZ =>
              Rh.cO (q, hR q)) =
              Set.range (fun q : aZ => Q.cO (q, -L / 4)) →
            (∀ (q : aZ) (s : ℝ),
              s ∈ Set.Icc (-L / 40) (L / 40) →
              Q.cO (q, s) ∈ N.carrier ∧
              (N.dD (Q.cO (q, s))).2 ∈
                Set.Ioo (-(9 * L / 10)) (-(4 * L / 5)) ∧
              0 < N.scale * mvfderiv (𝓡 3)
                (fun x => (N.dD x).2) (Q.cO (q, s))
                (Q.aMA (Q.cO (q, s)))) →
            (∀ (q : aZ) (s : ℝ),
              s ∈ Set.Icc (-(13 * L / 50)) (-(6 * L / 25)) →
              Q.cO (q, s) ∈ Rh.carrier ∧
              (Rh.dD (Q.cO (q, s))).2 ∈
                Set.Ioo (-(L / 5)) (19 * L / 20) ∧
              0 < Rh.scale * mvfderiv (𝓡 3)
                (fun x => (Rh.dD x).2) (Q.cO (q, s))
                (Q.aMA (Q.cO (q, s)))) →
            let Sm : Set M := Set.range (fun q => N.cO (q, hN q))
            let Sp : Set M := Set.range (fun q : aZ =>
              B.cO (q, 3 * L / 4))
            let S2 : Set M := Set.range (fun q : aZ =>
              Q.cO (q, -L / 4))
            let bzy : Set M := N.cO ''
              {z : e8 | -L < z.2 ∧ z.2 < hN z.1}
            let a27 : Set M := connectedComponentIn (U \ Sp)
              (B.cO ((B.dD B.center).1, 7 * L / 8))
            let K : Set M := U \ (bzy ∪ a27)
            let DR : Set M := Rh.cO ''
              {z : e8 | f z.1 < z.2 ∧ z.2 < hR z.1}
            let DQ : Set M := Q.region (-L / 4) 0
            let W : Set M := (U ∪ R.carrier) ∪ Q.carrier
            IsCompact K ∧ frontier K = Sm ∪ Sp ∧
            IsOpen DR ∧ IsConnected DR ∧ IsOpen DQ ∧ IsConnected DQ ∧
            closure DR = Rh.cO ''
              {z : e8 | f z.1 ≤ z.2 ∧ z.2 ≤ hR z.1} ∧
            closure DQ = Q.cO '' (Set.univ ×ˢ Set.Icc (-L / 4) 0) ∧
            IsCompact (closure DR) ∧ IsCompact (closure DQ) ∧
            frontier DR = Sp ∪ S2 ∧ frontier DQ = S2 ∪ Sm ∧
            K ∩ closure DR = Sp ∧ K ∩ closure DQ = Sm ∧
            closure DR ∩ closure DQ = S2 ∧
            (K ∪ closure DR) ∪ closure DQ = W ∧
            (Rh.cO ''
              {z : e8 | -L < z.2 ∧ z.2 < f z.1}) ⊆ interior K ∧
            Q.region 0 (L / 40) ⊆ interior K ∧
            Q.region (-(13 * L / 50)) (-L / 4) ⊆ DR := by
  obtain ⟨eA, hAp, aZD, avoid⟩ :=
    aaz.adhM.{u}
  obtain ⟨eK, hKp, _, cut⟩ :=
    aaz.noH.{u}
  obtain ⟨eJ, hJp, _, initial⟩ :=
    aaz.gfP.{u}
  obtain ⟨eW, hWp, _, cNg⟩ := d9.e55.{u}
  obtain ⟨eO, hOp, _, orient⟩ :=
    d9.e56.{u}
      (η := (1 / 1000 : ℝ)) (by constructor <;> norm_num)
  refine ⟨min eA (min eK (min eJ (min eW eO))), by positivity,
    (min_le_left _ _).trans aZD, ?_⟩
  intro M _ _ _ _ _ _ g epsilon C oQ a b hshape
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let : ConnectedSpace aZ := by
    apply isConnected_iff_connectedSpace.mp
    exact isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num)
  rcases le_min_iff.mp oQ with ⟨heA, oQ⟩
  rcases le_min_iff.mp oQ with ⟨heK, oQ⟩
  rcases le_min_iff.mp oQ with ⟨heJ, oQ⟩
  rcases le_min_iff.mp oQ with ⟨heW, heO⟩
  let L : ℝ := epsilon⁻¹
  let N := C.b9 a
  let B := C.b9 b
  let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
  dsimp only
  intro R Rh Q heR hRh heQ hy hout f hN hR hf hhN hhR bf bN bR gSp gSm gS2 cjJ cjK
  let Sm : Set M := range (fun q => N.cO (q, hN q))
  let Sp : Set M := range (fun q : aZ => B.cO (q, 3 * L / 4))
  let S2 : Set M := range (fun q : aZ => Q.cO (q, -L / 4))
  let bzy : Set M := N.cO '' {z | -L < z.2 ∧ z.2 < hN z.1}
  let a27 : Set M := connectedComponentIn (U \ Sp)
    (B.cO ((B.dD B.center).1, 7 * L / 8))
  let K : Set M := U \ (bzy ∪ a27)
  let DR : Set M := Rh.cO '' {z | f z.1 < z.2 ∧ z.2 < hR z.1}
  let DQ : Set M := Q.region (-L / 4) 0
  let W : Set M := (U ∪ R.carrier) ∪ Q.carrier
  let height (A : d9 g) (x : M) := (A.dD x).2
  let cross (A D : d9 g) (x : M) := D.scale * mvfderiv (𝓡 3)
    (fun y => (D.dD y).2) x (A.aMA x)
  let F : M → ℝ := fun x => if x ∈ N.carrier then height N x else L
  change IsCompact K ∧ frontier K = Sm ∪ Sp ∧ _
  have aaD (i : ℤ) : i ∈ C.shape.active ↔ i ∈ Icc a b := by rw [hshape]; rfl
  have hab : a ≤ b := by
    obtain ⟨i, hi⟩ := C.aBj
    exact ((aaD i).mp hi).1.trans ((aaD i).mp hi).2
  have ha := (aaD a).mpr ⟨le_rfl, hab⟩
  have hb := (aaD b).mpr ⟨hab, le_rfl⟩
  have heN : N.epsilon = epsilon := C.aaX a ha
  have heB : B.epsilon = epsilon := C.aaX b hb
  have noJ : Rh.epsilon = epsilon ∧ Rh.center = R.center ∧ Rh.carrier = R.carrier := by
    rcases hRh with rfl | rfl <;> exact ⟨heR, rfl, rfl⟩
  rcases noJ with ⟨amY, ekI, eFb⟩
  have hL : 0 < L := inv_pos.mpr (heR ▸ R.epsilon_pos)
  have dom (A : d9 g) (he : A.epsilon = epsilon)
      {z : e8} (hz : z.2 ∈ Ioo (-L) L) : z ∈ A.acG :=
    ⟨mem_univ _, by simpa only [he] using hz⟩
  have coord (A : d9 g) (he : A.epsilon = epsilon) {x : M}
      (hx : x ∈ A.carrier) : height A x ∈ Ioo (-L) L := by
    simpa only [he] using (A.aa3 x hx).2
  have point (A : d9 g) (he : A.epsilon = epsilon)
      (q : aZ) {s : ℝ} (hs : s ∈ Ioo (-L) L) :
      A.cO (q, s) ∈ A.carrier ∧ height A (A.cO (q, s)) = s :=
    ⟨A.acj (dom A he hs),
      congrArg Prod.snd (A.aib (dom A he hs))⟩
  have hNU : N.carrier ⊆ U := fun _ hx => mem_iUnion₂.mpr ⟨a, ha, hx⟩
  have hBU : B.carrier ⊆ U := fun _ hx => mem_iUnion₂.mpr ⟨b, hb, hx⟩
  have bfg (q : aZ) : f q < hR q := (bf q).2.trans (bR q).1
  have cXq (q : aZ) : f q ∈ Ioo (-L) L := by
    constructor <;> linarith only [hL, (bf q).1, (bf q).2]
  have i5O (q : aZ) : hN q ∈ Ioo (-L) L := by
    constructor <;> linarith only [hL, (bN q).1, (bN q).2]
  have dKM (q : aZ) : hR q ∈ Ioo (-L) L := by
    constructor <;> linarith only [hL, (bR q).1, (bR q).2]
  have ekJ (A : d9 g) (he : A.epsilon = epsilon)
      (h : aZ → ℝ) (hd : ∀ q, h q ∈ Ioo (-L) L) (x : M) :
      x ∈ range (fun q => A.cO (q, h q)) ↔
        x ∈ A.carrier ∧ height A x = h (A.dD x).1 := by
    constructor
    · rintro ⟨q, rfl⟩
      refine ⟨(point A he q (hd q)).1, ?_⟩
      dsimp only [height]
      rw [A.aib (dom A he (hd q))]
    · rintro ⟨hx, hs⟩
      refine ⟨(A.dD x).1, ?_⟩
      change A.cO ((A.dD x).1,
        h (A.dD x).1) = x
      dsimp only [height] at hs
      rw [← hs]
      exact A.an7 hx
  have i5P (A : d9 g) (he : A.epsilon = epsilon)
      {c d : ℝ} (hc : -L ≤ c) (hd : d ≤ L) :
      A.region c d = A.cO '' {z : e8 | c < z.2 ∧ z.2 < d} := by
    ext x
    constructor
    · rintro ⟨hx, hs⟩
      exact ⟨A.dD x, hs, A.an7 hx⟩
    · rintro ⟨z, hz, rfl⟩
      have aa9 : z.2 ∈ Ioo (-L) L :=
        ⟨hc.trans_lt hz.1, hz.2.trans_le hd⟩
      have hp := point A he z.1 aa9
      refine ⟨hp.1, ?_⟩
      change c < z.2 ∧ z.2 < d at hz
      simpa only [A.aib (dom A he aa9)] using hz
  have gf5 (A : d9 g) (l r : aZ → ℝ)
      (hl : Continuous l) (hr : Continuous r) (hlt : ∀ q, l q < r q)
      (hdom : {z : e8 | l z.1 < z.2 ∧ z.2 < r z.1} ⊆ A.acG) :
      IsOpen (A.cO '' {z | l z.1 < z.2 ∧ z.2 < r z.1}) ∧
      IsConnected (A.cO '' {z | l z.1 < z.2 ∧ z.2 < r z.1}) :=
    ⟨A.aMz.isOpen_image_of_subset_source
      ((isOpen_lt (hl.comp continuous_fst) continuous_snd).inter
        (isOpen_lt continuous_snd (hr.comp continuous_fst))) hdom,
      (bW2 hl hr hlt).image A.cO
        (A.acz.continuousOn.mono hdom)⟩
  have i5Q (A : d9 g) (he : A.epsilon = epsilon)
      {c d : ℝ} (hc : -L ≤ c) (hd : d ≤ L) (hcd : c < d) : IsConnected (A.region c d) := by
    rw [i5P A he hc hd]
    exact (gf5 A (fun _ => c) (fun _ => d) continuous_const continuous_const
      (fun _ => hcd) (fun _ hz => dom A he ⟨hc.trans_lt hz.1, hz.2.trans_le hd⟩)).2
  obtain ⟨hUopen, _, _, _, _, _, hKcompact, hKU, bSL, cN5,
      aUt, adb5, hKN, noK, hKB, noL⟩ := cut C hshape heK hN hhN bN
  change IsCompact K at hKcompact
  change closure (interior K) = K at bSL
  change interior K = K \ (Sm ∪ Sp) at cN5
  change frontier K = Sm ∪ Sp at aUt
  have aB9 := hKcompact.isClosed
  have gf6 : Sm ⊆ K := fun _ hx =>
    aB9.closure_eq ▸ frontier_subset_closure (aUt.symm ▸ Or.inl hx)
  have dKN : Sp ⊆ K := fun _ hx =>
    aB9.closure_eq ▸ frontier_subset_closure (aUt.symm ▸ Or.inr hx)
  have hJ := initial C heJ a b hshape Rh amY
    (by rw [ekI]; exact hy) (by rw [ekI]; exact hout) f bf gSp
  change (∀ q, 7 * L / 10 < F (B.cO (q, 3 * L / 4))) ∧ _ at hJ
  have noM (x : M) (hx : x ∈ Sp) : 7 * L / 10 < F x := by
    obtain ⟨q, rfl⟩ := hx
    exact hJ.1 q
  have dSu (x : M) (hx : x ∈ Sm) : F x < -(4 * L / 5) := by
    obtain ⟨hxN, hs⟩ := (ekJ N heN hN i5O x).mp hx
    simpa only [F, if_pos hxN, hs] using (bN (N.dD x).1).2
  have i5R := avoid C heA a b hshape Rh Q amY heQ
    (by rw [ekI]; exact hy) (by rw [ekI]; exact hout) f hN hR bf bN bR gSp gSm gS2
    (fun q => (cjJ q 0 (by constructor <;> linarith only [hL])).2.2)
    (fun q => (cjK q (-L / 4) (by constructor <;> linarith only [hL])).2.2)
  have i5S := Rh.aMz.kwU f hR hf hhR bfg
    (c := -(3 * L / 10)) (d := 19 * L / 20)
    (fun q => ⟨(bf q).1.le, (bR q).2.le⟩)
    (fun z hz => dom Rh amY ⟨(cXq z.1).1.trans_le hz.1, hz.2.trans_lt (dKM z.1).2⟩)
  change IsOpen DR ∧ IsConnected DR ∧ closure DR = _ ∧ IsCompact (closure DR) ∧ _ at i5S
  rcases i5S with ⟨ekK, gf7, i5T, gf8, diH⟩
  change frontier DR =
    range (fun q => Rh.cO (q, f q)) ∪
      range (fun q => Rh.cO (q, hR q)) at diH
  rw [← gSp, gS2] at diH
  have noN := i5P Q heQ (c := -L / 4) (d := 0)
    (by linarith only [hL]) (by linarith only [hL])
  have gf9 := Q.aMz.kwU
    (fun _ => -L / 4) (fun _ => 0) continuous_const continuous_const
    (fun _ => by linarith only [hL])
    (c := -L / 4) (d := 0) (fun _ => ⟨le_rfl, le_rfl⟩)
    (fun z hz => dom Q heQ (by constructor <;> linarith only [hL, hz.1, hz.2]))
  change
    IsOpen (Q.cO '' {z : e8 | -L / 4 < z.2 ∧ z.2 < 0}) ∧
      IsConnected (Q.cO '' {z : e8 | -L / 4 < z.2 ∧ z.2 < 0}) ∧
        closure (Q.cO '' {z : e8 |
          -L / 4 < z.2 ∧ z.2 < 0}) =
            Q.cO '' {z : e8 | -L / 4 ≤ z.2 ∧ z.2 ≤ 0} ∧
          IsCompact (closure (Q.cO '' {z : e8 |
            -L / 4 < z.2 ∧ z.2 < 0})) ∧
            frontier (Q.cO '' {z : e8 |
              -L / 4 < z.2 ∧ z.2 < 0}) =
              range (fun q => Q.cO (q, -L / 4)) ∪
                range (fun q => Q.cO (q, 0)) at gf9
  rw [← noN] at gf9
  rcases gf9 with ⟨e6k, i5U, i5V, gga, dKO⟩
  have noO : {z : e8 | -L / 4 ≤ z.2 ∧ z.2 ≤ 0} =
      (univ : Set aZ) ×ˢ Icc (-L / 4) 0 := by
    ext z
    simp
  rw [noO] at i5V
  have ggb : closure DQ = Q.cO '' (univ ×ˢ Icc (-L / 4) 0) := by
    exact i5V
  change frontier DQ = S2 ∪ _ at dKO
  rw [← gSm] at dKO
  have i5W (x : M) : x ∈ Sp ↔
      x ∈ Rh.carrier ∧ height Rh x = f (Rh.dD x).1 := by
    change x ∈ range (fun q => B.cO (q, 3 * L / 4)) ↔ _
    rw [gSp]; exact ekJ Rh amY f cXq x
  have smQ (x : M) : x ∈ Sm ↔ x ∈ Q.carrier ∧ height Q x = 0 := by
    change x ∈ range (fun q => N.cO (q, hN q)) ↔ _
    rw [gSm]
    exact ekJ Q heQ (fun _ => 0) (fun _ => by constructor <;> linarith only [hL]) x
  have s2Q (x : M) : x ∈ S2 ↔ x ∈ Q.carrier ∧ height Q x = -L / 4 :=
    ekJ Q heQ (fun _ => -L / 4) (fun _ => by constructor <;> linarith only [hL]) x
  have small (A : d9 g) (he : A.epsilon = epsilon) {e : ℝ}
      (h : epsilon ≤ e) : A.epsilon ≤ e := by rw [he]; exact h
  let line (A D : d9 g) (heA : A.epsilon = epsilon)
      (heD : D.epsilon = epsilon) := cNg A D (small A heA heW) (heD.trans heA.symm)
  have cNh (A D : d9 g) (heA : A.epsilon = epsilon)
      (heD : D.epsilon = epsilon) (x : M) (hxA : x ∈ A.carrier) (hxD : x ∈ D.carrier) :
      ∃ sigma : ℝ, (sigma = 1 ∨ sigma = -1) ∧ 0 < sigma * cross A D x := by
    obtain ⟨sigma, oO, hc⟩ := orient A D (small A heA heO) (small D heD heO)
      {A.dD x} isPreconnected_singleton (by
        intro z hz; rw [mem_singleton_iff.mp hz]
        refine ⟨A.aa3 x hxA, ?_⟩
        change A.cO (A.dD x) ∈ D.carrier
        rw [A.an7 hxA]; exact hxD)
    have h := hc (A.dD x) (mem_singleton _)
    rw [A.an7 hxA] at h
    have hh : |1 - sigma * cross A D x| < (1 / 1000 : ℝ) := by
      simpa only [cross, mul_assoc] using h
    exact ⟨sigma, oO, by linarith only [(abs_lt.mp hh).2]⟩
  have step (A D : d9 g) (heA : A.epsilon = epsilon)
      (heD : D.epsilon = epsilon) (q : aZ) (s t : ℝ)
      (hs : s ∈ Ioo (-L) L) (ht : t ∈ Ioo (-L) L)
      (hx : A.cO (q, s) ∈ D.carrier)
      (hp : 0 < cross A D (A.cO (q, s)))
      (hv : height D (A.cO (q, s)) ∈ Ioo (-(9 * L / 10)) (19 * L / 20))
      (hlen : |t - s| ≤ L / 100) :
      A.cO (q, t) ∈ D.carrier ∧
        |height D (A.cO (q, t)) - height D (A.cO (q, s)) -
          (t - s)| ≤ (1 / 100 : ℝ) * |t - s| := by
    have h := line A D heA heD q s t 1 (-(23 * L / 25)) (97 * L / 100)
      (by simpa only [heA] using hs) (by simpa only [heA] using ht) (Or.inl rfl) hx
      (by simpa only [one_mul] using hp)
      (by rw [heD]; change -L < _; linarith only [hL])
      (by rw [heD]; change _ < L; linarith only [hL]) (by
        intro u hu
        have habs := (abs_sub_left_of_mem_uIcc hu).trans hlen
        change -(23 * L / 25) ≤ height D (A.cO (q, s)) +
            1 * (u - s) - (1 / 100 : ℝ) * |u - s| ∧
          height D (A.cO (q, s)) + 1 * (u - s) +
            (1 / 100 : ℝ) * |u - s| ≤ 97 * L / 100
        rw [one_mul]
        constructor <;> linarith only [hv.1, hv.2, habs,
          le_abs_self (u - s), neg_abs_le (u - s), hL])
    exact ⟨(h t right_mem_uIcc).1, by simpa only [one_mul] using
      (h                               t right_mem_uIcc).2.2.1⟩
  have stay {A D : Set M} (hA : IsPreconnected A) (hD : IsOpen D)
      (kO : ∀ x ∈ A, x ∉ frontier D) (nZ : (A ∩ D).Nonempty) : A ⊆ D := by
    apply hA.subset_of_closure_inter_subset hD nZ
    rintro x ⟨hx, hAx⟩
    by_contra hn
    exact kO x hAx (by rw [hD.frontier_eq]; exact ⟨hx, hn⟩)
  have ggc {D : Set M} (hD : IsOpen D) {x : M} (hx : x ∈ D) :
      x ∉ frontier D := fun hf => (hD.frontier_eq ▸ hf).2 hx
  have dKP (x : M) (hx : x ∈ DR) : x ∉ Sm ∧ x ∉ Sp ∧ x ∉ S2 :=
    ⟨fun hm => disjoint_left.mp i5R.1 hx hm,
      fun hp => ggc ekK hx (diH.symm ▸ Or.inl hp),
      fun h2 => ggc ekK hx (diH.symm ▸ Or.inr h2)⟩
  have e6n (x : M) (hx : x ∈ closure DQ) : x ∉ Sp := by
    rw [ggb] at hx
    exact fun hp => disjoint_left.mp i5R.2 hx hp
  have noP (x : M) (hx : x ∈ DR) : x ∉ frontier K := by
    rw [aUt]; exact fun h => h.elim (dKP x hx).1 (dKP x hx).2.1
  have noQ (x : M) (hx : x ∈ DQ) : x ∉ frontier K := by
    rw [aUt]
    exact fun h => h.elim
      (fun hm => ggc e6k hx (dKO.symm ▸ Or.inr hm))
      (e6n x (subset_closure hx))
  let qc := (Rh.dD Rh.center).1
  let v := f qc
  have cUr : v ∈ Ioo (-L) L := cXq qc
  have cXr : Rh.cO (qc, v) ∈ Sp := by
    change Rh.cO (qc, f qc) ∈ range (fun q => B.cO (q, 3 * L / 4))
    rw [gSp]; exact mem_range_self qc
  have hxB : Rh.cO (qc, v) ∈ B.carrier ∧
      height B (Rh.cO (qc, v)) = 3 * L / 4 :=
    (ekJ B heB (fun _ => 3 * L / 4)
      (fun _ => by constructor <;> linarith only [hL]) _).mp cXr
  have mo : 0 < cross Rh B (Rh.cO (qc, v)) := by
    obtain ⟨sigma, oO, hp⟩ := cNh Rh B amY heB _
      (point Rh amY qc cUr).1 hxB.1
    rcases oO with rfl | rfl
    · simpa only [one_mul] using hp
    · have h := line Rh B amY heB qc v 0 (-1) (2 * L / 5) (4 * L / 5)
        (by simpa only [amY] using cUr)
        (by rw [amY]; constructor <;> linarith only [hL])
        (Or.inr rfl) hxB.1 hp
        (by rw [heB]; change -L < _; linarith only [hL])
        (by rw [heB]; change _ < L; linarith only [hL]) (by
          intro t ht
          rw [uIcc_of_le (show v ≤ 0 by linarith only [(bf qc).2, hL])] at ht
          change 2 * L / 5 ≤ height B (Rh.cO (qc, v)) +
              (-1) * (t - v) - (1 / 100 : ℝ) * |t - v| ∧
            height B (Rh.cO (qc, v)) + (-1) * (t - v) +
              (1 / 100 : ℝ) * |t - v| ≤ 4 * L / 5
          rw [hxB.2, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          dsimp only [v] at ht ⊢
          constructor <;> linarith only [hL, (bf qc).1, ht.1, ht.2])
      have hc := (Rh.aDr Rh.center).mp Rh.aay
      have hz : Rh.cO (qc, 0) = Rh.center := by
        change Rh.cO ((Rh.dD Rh.center).1, 0) = Rh.center
        rw [← hc.2]; exact Rh.an7 hc.1
      have hcU := hBU (h 0 right_mem_uIcc).1
      rw [hz, ekI] at hcU
      exact (hout hcU).elim
  have anchor (t : ℝ) (ht : t ∈ Ioo (-L) L) (hlen : |t - v| ≤ L / 100) :=
    step Rh B amY heB qc v t cUr ht hxB.1 mo
      (by rw [hxB.2]; constructor <;> linarith only [hL]) hlen
  have nW := anchor (v - L / 100)
    (by dsimp only [v]; constructor <;> linarith only [hL, (bf qc).1, (bf qc).2])
    (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity : 0 < L / 100)])
  have ggd := nW.2
  rw [hxB.2, sub_sub_cancel_left, abs_neg,
    abs_of_pos (by positivity : 0 < L / 100)] at ggd
  have noR : height B (Rh.cO (qc, v - L / 100)) ∈
      Ioo (5 * L / 8) (3 * L / 4) := by
    constructor <;> linarith only [hL, (abs_le.mp ggd).1, (abs_le.mp ggd).2]
  have gPE : Rh.cO (qc, v - L / 100) ∈ interior K := by
    have hm : Rh.cO (qc, v - L / 100) ∈ B.region (5 * L / 8) (3 * L / 4) :=
      ⟨nW.1, noR⟩
    exact (noL.symm ▸ hm).1
  let delta := min (L / 100) ((hR qc - v) / 2)
  have akF : 0 < delta := lt_min (by positivity)
    (by dsimp only [v]; linarith only [bfg qc])
  have bOo : delta ≤ L / 100 := min_le_left _ _
  have hdh : delta ≤ (hR qc - v) / 2 := min_le_right _ _
  have tW := anchor (v + delta)
    (by constructor <;> linarith only [cUr.1, akF, hdh, (dKM qc).2])
    (by rw [add_sub_cancel_left, abs_of_pos akF]; exact bOo)
  have gge := tW.2
  rw [hxB.2, add_sub_cancel_left, abs_of_pos akF] at gge
  have ggf : height B (Rh.cO (qc, v + delta)) ∈ Ioo (3 * L / 4) L := by
    constructor <;> linarith only [hL, akF, bOo,
      (abs_le.mp gge).1, (abs_le.mp gge).2]
  have noS : Rh.cO (qc, v + delta) ∈ DR := by
    refine ⟨(qc, v + delta), ?_, rfl⟩
    change f qc < v + delta ∧ v + delta < hR qc
    dsimp only [v] at akF hdh ⊢; constructor <;> linarith only [akF, hdh, bfg qc]
  have noT : Rh.cO (qc, v + delta) ∉ K := by
    intro hk
    have hm : Rh.cO (qc, v + delta) ∈ K ∩ B.region (5 * L / 8) L :=
      ⟨hk, tW.1, by constructor <;> linarith only [hL, ggf.1, ggf.2]⟩
    rw [hKB] at hm
    obtain ⟨⟨q, s⟩, ⟨_, bkN, btx⟩, heq⟩ := hm
    have hv := (point B heB q
      ⟨by nlinarith [hL, bkN], by nlinarith [hL, btx]⟩).2
    have hv' : height B (Rh.cO (qc, v + delta)) = s := by
      calc
        height B (Rh.cO (qc, v + delta)) = height B (B.cO (q, s)) :=
          congrArg (fun x : M => height B x) heq.symm
        _ = s := hv
    linarith only [hv', btx, ggf.1]
  have i5X : DR ⊆ Kᶜ := stay gf7.2 aB9.isOpen_compl
    (fun x hx => by rw [frontier_compl]; exact noP x hx)
    ⟨_, noS, noT⟩
  obtain ⟨cDw, _, hmin⟩ := isCompact_univ.exists_isMinOn
    (Set.univ_nonempty : (univ : Set aZ).Nonempty) hhN.continuousOn
  obtain ⟨dWM, _, hmax⟩ := isCompact_univ.exists_isMaxOn
    (Set.univ_nonempty : (univ : Set aZ).Nonempty) hhN.continuousOn
  have rS3 (q : aZ) : ∃ p : aZ,
      height N (Q.cO (p, 0)) = hN q := by
    have hm : N.cO (q, hN q) ∈ range (fun p => Q.cO (p, 0)) := by
      rw [← gSm]; exact mem_range_self q
    obtain ⟨p, hp⟩ := hm
    refine ⟨p, ?_⟩
    calc
      height N (Q.cO (p, 0)) = height N (N.cO (q, hN q)) :=
        congrArg (fun x : M => height N x) hp
      _ = hN q := (point N heN q (i5O q)).2
  obtain ⟨pmin, hpmin⟩ := rS3 cDw
  obtain ⟨cqi, diI⟩ := rS3 dWM
  have rS4 (p q : aZ) (heq : height N (Q.cO (p, 0)) = hN q)
      (t : ℝ) (ht : t ∈ Ioo (-L) L) (hlen : |t| ≤ L / 100) :=
    step Q N heQ heN p 0 t (by constructor <;> linarith only [hL]) ht
      (cjJ p 0 (by constructor <;> linarith only [hL])).1
      (cjJ p 0 (by constructor <;> linarith only [hL])).2.2
      (by rw [heq]; exact ⟨(bN q).1, by linarith only [(bN q).2, hL]⟩)
      (by simpa only [sub_zero] using hlen)
  have hn := rS4 pmin cDw hpmin (-L / 100)
    (by constructor <;> linarith only [hL])
    (by rw [abs_of_neg (by linarith only [hL] : -L / 100 < 0)]; linarith)
  have i5Y := hn.2
  rw [hpmin, sub_zero, abs_of_neg (by linarith only [hL] : -L / 100 < 0)] at i5Y
  have hnlt : height N (Q.cO (pmin, -L / 100)) <
      hN (N.dD (Q.cO (pmin, -L / 100))).1 := by
    have hm := hmin (mem_univ (N.dD (Q.cO (pmin, -L / 100))).1)
    have j4 := (abs_le.mp i5Y).2
    norm_num at j4
    have hdec : height N (Q.cO (pmin, -L / 100)) < hN cDw := by
      linarith only [hL, j4]
    exact hdec.trans_le hm
  have noU : Q.cO (pmin, -L / 100) ∈ DQ := by
    have hp := point Q heQ pmin (s := -L / 100) (by constructor <;> linarith only [hL])
    have hp2 := hp.2
    change (Q.dD (Q.cO (pmin, -L / 100))).2 = -L / 100 at hp2
    exact ⟨hp.1, by rw [hp2]; constructor <;> linarith only [hL]⟩
  have noV : DQ ⊆ Kᶜ := by
    apply stay i5U.2 aB9.isOpen_compl
      (fun x hx => by rw [frontier_compl]; exact noQ x hx)
    refine ⟨_, noU, fun hk => hk.2 (Or.inl ?_)⟩
    exact ⟨N.dD _, ⟨(coord N heN hn.1).1, hnlt⟩,
      N.an7 hn.1⟩
  have ekL : closure DR = DR ∪ (Sp ∪ S2) := by
    rw [closure_eq_self_union_frontier, diH]
  have ekM : closure DQ = DQ ∪ (S2 ∪ Sm) := by
    rw [closure_eq_self_union_frontier, dKO]
  have eFg : Sp ⊆ closure DR := fun _ hx => ekL.symm ▸ Or.inr (Or.inl hx)
  have e6o : S2 ⊆ closure DR ∩ closure DQ := fun _ hx =>
    ⟨ekL.symm ▸ Or.inr (Or.inr hx), ekM.symm ▸ Or.inr (Or.inl hx)⟩
  have ggh : Sm ⊆ closure DQ := fun _ hx => ekM.symm ▸ Or.inr (Or.inr hx)
  have noW (x : M) (hx : x ∈ S2) : x ∉ Sm := by
    intro hm; have h1 := (smQ x).mp hm; have h2 := (s2Q x).mp hx
    linarith only [hL, h1.2, h2.2]
  have i5Z (x : M) (hx : x ∈ S2) : x ∉ K := by
    intro hk
    have hi : x ∈ interior K := by
      rw [cN5]; exact ⟨hk, fun h => h.elim (noW x hx) (e6n x (e6o hx).2)⟩
    obtain ⟨y, hyi, hyd⟩ := mem_closure_iff.mp (e6o hx).1 (interior K) isOpen_interior hi
    exact i5X hyd (interior_subset hyi)
  have hKR : K ∩ closure DR = Sp := by
    rw [ekL]; ext x
    constructor
    · rintro ⟨hk, hd | hp | h2⟩
      · exact (i5X hd hk).elim
      · exact hp
      · exact (i5Z x h2 hk).elim
    · exact fun hp => ⟨dKN hp, Or.inr (Or.inl hp)⟩
  have hKQ : K ∩ closure DQ = Sm := by
    rw [ekM]; ext x
    constructor
    · rintro ⟨hk, hd | h2 | hm⟩
      · exact (noV hd hk).elim
      · exact (i5Z x h2 hk).elim
      · exact hm
    · exact fun hm => ⟨gf6 hm, Or.inr (Or.inr hm)⟩
  have noX : Disjoint DR DQ := by
    apply disjoint_left.mpr
    intro x hxr hxq
    have hs : DR ⊆ DQ := stay gf7.2 e6k (fun y hy => by
      rw [dKO]; exact fun h => h.elim (dKP y hy).2.2 (dKP y hy).1) ⟨x, hxr, hxq⟩
    exact e6n _ (closure_mono hs (eFg cXr)) cXr
  have hRQ : closure DR ∩ closure DQ = S2 := by
    rw [ekL]; ext x
    constructor
    · rintro ⟨hd | hp | h2, hq⟩
      · rw [ekM] at hq
        exact (hq.elim (fun h => disjoint_left.mp noX hd h)
          (fun h => h.elim (dKP x hd).2.2 (dKP x hd).1)).elim
      · exact (e6n x hq hp).elim
      · exact h2
    · exact fun hx => ⟨Or.inr (Or.inr hx), (e6o hx).2⟩
  let E : Set M := Rh.cO '' {z : e8 | -L < z.2 ∧ z.2 < f z.1}
  have diJ : IsConnected E := (gf5 Rh (fun _ => -L) f continuous_const hf
    (fun q => (cXq q).1) (fun z hz => dom Rh amY ⟨hz.1, hz.2.trans (cXq z.1).2⟩)).2
  have g03 (x : M) (hx : x ∈ E) : x ∉ frontier K := by
    obtain ⟨⟨q, s⟩, hs, rfl⟩ := hx
    have hj := hJ.2 q s hs.1 (by linarith only [hs.2, (bf q).2, hL])
    rw [aUt]
    rintro (hm | hp)
    · have hlo := dSu _ hm; linarith only [hlo, hj.2, hL]
    · have heq := ((i5W _).mp hp).2
      dsimp only [height] at heq
      rw [Rh.aib
        (dom Rh amY ⟨hs.1, hs.2.trans (cXq q).2⟩)] at heq
      exact (ne_of_lt hs.2) heq
  have hEK : E ⊆ interior K := stay diJ.2 isOpen_interior
    (fun x hx hf => g03 x hx (frontier_interior_subset hf))
    ⟨_, ⟨(qc, v - L / 100), by dsimp only [v]; constructor <;>
      linarith only [hL, (bf qc).1], rfl⟩, gPE⟩
  have hp := rS4 cqi dWM diI (L / 100)
    (by constructor <;> linarith only [hL]) (by rw [abs_of_pos (by positivity : 0 < L / 100)])
  have eW8 := hp.2
  rw [diI, sub_zero, abs_of_pos (by positivity : 0 < L / 100)] at eW8
  have dao : hN (N.dD (Q.cO (cqi, L / 100))).1 <
      height N (Q.cO (cqi, L / 100)) := by
    have hm := hmax (mem_univ (N.dD (Q.cO (cqi, L / 100))).1)
    have jG := (abs_le.mp eW8).1
    norm_num at jG
    have hinc : hN dWM < height N (Q.cO (cqi, L / 100)) := by
      linarith only [hL, jG]
    exact hm.trans_lt hinc
  have eBZ : height N (Q.cO (cqi, L / 100)) < -L / 2 := by
    linarith only [hL, (bN dWM).2, (abs_le.mp eW8).2]
  have hpK : Q.cO (cqi, L / 100) ∈ interior K := by
    have hm : Q.cO (cqi, L / 100) ∈ N.cO ''
        {z : e8 | -L < z.2 ∧ hN z.1 < z.2 ∧ z.2 < -L / 2} :=
      ⟨N.dD _, ⟨(coord N heN hp.1).1, dao, eBZ⟩,
        N.an7 hp.1⟩
    exact (noK.symm ▸ hm).1
  have i50 : Q.region 0 (L / 40) ⊆ interior K := by
    apply stay (i5Q Q heQ (c := 0) (d := L / 40)
      (by linarith only [hL]) (by linarith only [hL])
      (by linarith only [hL])).2 isOpen_interior
    · intro x hx cW
      have hfK := frontier_interior_subset cW
      rw [aUt] at hfK
      have sW := cjJ (Q.dD x).1 (height Q x)
        ⟨by linarith only [hx.2.1, hL], hx.2.2.le⟩
      have heq : Q.cO ((Q.dD x).1, height Q x) = x :=
        Q.an7 hx.1
      rw [heq] at sW
      rcases hfK with hm | hs
      · exact (ne_of_gt hx.2.1) ((smQ x).mp hm).2
      · have hv := noM x hs
        change 7 * L / 10 < (if x ∈ N.carrier then height N x else L) at hv
        rw [if_pos sW.1] at hv
        linarith only [hv, sW.2.1.2, hL]
    · have hpt := point Q heQ cqi (s := L / 100) (by constructor <;> linarith only [hL])
      have ekN := hpt.2
      change (Q.dD (Q.cO (cqi, L / 100))).2 = L / 100 at ekN
      exact ⟨_, ⟨hpt.1, by rw [ekN]; constructor <;> linarith only [hL]⟩, hpK⟩
  obtain ⟨cdM, _, bhb⟩ := isCompact_univ.exists_isMinOn
    (Set.univ_nonempty : (univ : Set aZ).Nonempty) hhR.continuousOn
  have hm2 : Rh.cO (cdM, hR cdM) ∈
      range (fun p : aZ => Q.cO (p, -L / 4)) := by
    rw [← gS2]; exact mem_range_self cdM
  obtain ⟨b3Z, i51⟩ := hm2
  change Q.cO (b3Z, -L / 4) = Rh.cO (cdM, hR cdM) at i51
  have b0I : height Rh (Q.cO (b3Z, -L / 4)) = hR cdM := by
    rw [i51]; exact (point Rh amY cdM (dKM cdM)).2
  have i52 : 0 < L / 200 := by positivity
  have hm := step Q Rh heQ amY b3Z (-L / 4) (-L / 4 - L / 200)
    (by constructor <;> linarith only [hL]) (by constructor <;> linarith only [hL])
    (cjK b3Z (-L / 4) (by constructor <;> linarith only [hL])).1
    (cjK b3Z (-L / 4) (by constructor <;> linarith only [hL])).2.2
    (by rw [b0I]; exact ⟨by linarith only [(bR cdM).1, hL], (bR cdM).2⟩)
    (by
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos i52]
      linarith only [hL])
  have i53 := hm.2
  rw [b0I, sub_sub_cancel_left, abs_neg, abs_of_pos i52] at i53
  have noY : Q.cO (b3Z, -L / 4 - L / 200) ∈ DR := by
    have aq1 := cjK b3Z (-L / 4 - L / 200) (by constructor <;> linarith only [hL])
    refine ⟨Rh.dD _, ⟨?_, ?_⟩, Rh.an7 hm.1⟩
    · linarith only [(bf (Rh.dD
        (Q.cO (b3Z, -L / 4 - L / 200))).1).2, aq1.2.1.1]
    · have hmin' := bhb (mem_univ (Rh.dD
        (Q.cO (b3Z, -L / 4 - L / 200))).1)
      have j4 := (abs_le.mp i53).2
      norm_num at j4
      have hdec : height Rh (Q.cO (b3Z, -L / 4 - L / 200)) < hR cdM := by
        linarith only [hL, j4]
      exact hdec.trans_le hmin'
  have i54 : Q.region (-(13 * L / 50)) (-L / 4) ⊆ DR := by
    apply stay (i5Q Q heQ (c := -(13 * L / 50)) (d := -L / 4)
      (by linarith only [hL]) (by linarith only [hL])
      (by linarith only [hL])).2 ekK
    · intro x hx cW
      rw [diH] at cW
      have aq1 := cjK (Q.dD x).1 (height Q x)
        ⟨hx.2.1.le, by linarith only [hx.2.2, hL]⟩
      have heq : Q.cO ((Q.dD x).1, height Q x) = x :=
        Q.an7 hx.1
      rw [heq] at aq1
      rcases cW with hs | h2
      · have hs' := ((i5W x).mp hs).2
        linarith only [aq1.2.1.1, hs', (bf (Rh.dD x).1).2]
      · exact (ne_of_lt hx.2.2) ((s2Q x).mp h2).2
    · have hpt := point Q heQ b3Z (s := -L / 4 - L / 200)
        (by constructor <;> linarith only [hL])
      have ekN := hpt.2
      change (Q.dD
        (Q.cO (b3Z, -L / 4 - L / 200))).2 = -L / 4 - L / 200 at ekN
      exact ⟨_, ⟨hpt.1, by rw [ekN]; constructor <;> linarith only [hL]⟩, noY⟩
  let T : Set M := (K ∪ closure DR) ∪ closure DQ
  have hKT : K ⊆ T := fun _ hx => Or.inl (Or.inl hx)
  have hRT : closure DR ⊆ T := fun _ hx => Or.inl (Or.inr hx)
  have hQT : closure DQ ⊆ T := fun _ hx => Or.inr hx
  have cAK : IsClosed T := ((hKcompact.union gf8).union gga).isClosed
  have i55 (x : M) (hx : x ∈ Sp) : T ∈ 𝓝 x := by
    let A : Set M := Rh.cO '' {z : e8 | -L < z.2 ∧ z.2 < hR z.1}
    have hAopen : IsOpen A := (gf5 Rh (fun _ => -L) hR continuous_const hhR
      (fun q => (dKM q).1) (fun z hz => dom Rh amY ⟨hz.1, hz.2.trans (dKM z.1).2⟩)).1
    have hAx : x ∈ A := by
      have hxg : x ∈ range (fun q => Rh.cO (q, f q)) := gSp ▸ hx
      obtain ⟨q, rfl⟩ := hxg
      exact ⟨(q, f q), ⟨(cXq q).1, bfg q⟩, rfl⟩
    apply Filter.mem_of_superset (hAopen.mem_nhds hAx)
    rintro y ⟨⟨q, s⟩, hs, rfl⟩
    rcases lt_trichotomy s (f q) with hlt | heq | hgt
    · exact hKT (interior_subset (hEK ⟨(q, s), ⟨hs.1, hlt⟩, rfl⟩))
    · subst s
      exact hKT (dKN (by
        change Rh.cO (q, f q) ∈ range (fun q => B.cO (q, 3 * L / 4))
        rw [gSp]
        exact mem_range_self q))
    · exact hRT (subset_closure ⟨(q, s), ⟨hgt, hs.2⟩, rfl⟩)
  have i56 (x : M) (hx : x ∈ Sm) : T ∈ 𝓝 x := by
    have hxq := (smQ x).mp hx
    have hxq' : (Q.dD x).2 = 0 := hxq.2
    have aYU : x ∈ Q.region (-L / 40) (L / 40) :=
      ⟨hxq.1, by rw [hxq']; constructor <;> linarith only [hL]⟩
    apply Filter.mem_of_superset ((Q.a5F _ _).mem_nhds aYU)
    intro y hy
    rcases lt_trichotomy (height Q y) 0 with hlt | heq | hgt
    · exact hQT (subset_closure ⟨hy.1, by constructor <;> linarith only [hy.2.1, hlt, hL]⟩)
    · exact hKT (gf6 ((smQ y).mpr ⟨hy.1, heq⟩))
    · exact hKT (interior_subset (i50 ⟨hy.1, hgt, hy.2.2⟩))
  have i57 (x : M) (hx : x ∈ S2) : T ∈ 𝓝 x := by
    have hxq := (s2Q x).mp hx
    have hxq' : (Q.dD x).2 = -L / 4 := hxq.2
    have aYU : x ∈ Q.region (-(13 * L / 50)) (-(6 * L / 25)) :=
      ⟨hxq.1, by rw [hxq']; constructor <;> linarith only [hL]⟩
    apply Filter.mem_of_superset ((Q.a5F _ _).mem_nhds aYU)
    intro y hy
    rcases lt_trichotomy (height Q y) (-L / 4) with hlt | heq | hgt
    · exact hRT (subset_closure (i54 ⟨hy.1, hy.2.1, hlt⟩))
    · exact hQT (e6o ((s2Q y).mpr ⟨hy.1, heq⟩)).2
    · exact hQT (subset_closure ⟨hy.1, hgt, by linarith only [hy.2.2, hL]⟩)
  have b9L : IsOpen T := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    rcases hx with (hk | hr) | hq
    · by_cases hi : x ∈ interior K
      · exact Filter.mem_of_superset (isOpen_interior.mem_nhds hi)
          (fun _ hy => hKT (interior_subset hy))
      · have hfK := (mem_frontier_iff_notMem_interior hk).mpr hi
        rw [aUt] at hfK
        exact hfK.elim (i56 x) (i55 x)
    · rw [ekL] at hr
      rcases hr with hd | hs | h2
      · exact Filter.mem_of_superset (ekK.mem_nhds hd) (fun _ hy => hRT (subset_closure hy))
      · exact i55 x hs
      · exact i57 x h2
    · rw [ekM] at hq
      rcases hq with hd | h2 | hs
      · exact Filter.mem_of_superset (e6k.mem_nhds hd) (fun _ hy => hQT (subset_closure hy))
      · exact i57 x h2
      · exact i56 x hs
  have hTW : T ⊆ W := by
    rintro x ((hk | hr) | hq)
    · exact Or.inl (Or.inl (hKU hk))
    · rw [i5T] at hr
      obtain ⟨z, hz, rfl⟩ := hr
      apply Or.inl ∘ Or.inr
      rw [← eFb]
      exact Rh.acj (dom Rh amY
        ⟨(cXq z.1).1.trans_le hz.1, hz.2.trans_lt (dKM z.1).2⟩)
    · rw [ggb] at hq
      obtain ⟨z, hz, rfl⟩ := hq
      exact Or.inr (Q.acj (dom Q heQ
        ⟨by linarith only [hz.2.1, hL], by linarith only [hz.2.2, hL]⟩))
  have dhF : IsConnected U := by
    apply IsConnected.biUnion_of_chain C.aBj
    · rw [hshape]; exact ordConnected_Icc
    · intro i _; exact (C.b9 i).aNT
    · intro i hi hn
      change i + 1 ∈ C.shape.active at hn
      exact C.aX5 i hi hn
  have hUR : IsConnected (U ∪ R.carrier) := IsConnected.union
    ⟨_, hKU (dKN cXr), eFb ▸ (point Rh amY qc cUr).1⟩
    dhF R.aNT
  have exO : IsConnected W := IsConnected.union
    ⟨Q.cO (pmin, 0), Or.inl (hNU (cjJ pmin 0
      (by constructor <;> linarith only [hL])).1),
      (point Q heQ pmin (s := 0) (by constructor <;> linarith only [hL])).1⟩
    hUR Q.aNT
  have hcover : T = W := Subset.antisymm hTW
    (exO.2.subset_isClopen ⟨cAK, b9L⟩
      ⟨_, hTW (hKT (dKN cXr)), hKT (dKN cXr)⟩)
  exact ⟨hKcompact, aUt, ekK, gf7, e6k, i5U, i5T, ggb,
    gf8, gga, diH, dKO, hKR, hKQ, hRQ, hcover, hEK, i50, i54⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem nJ.ac8I :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (C0 C1 : nJ g),
      C0.epsilon ≤ oB → C1.epsilon = C0.epsilon →
      (¬ (C0.carrier \ C0.j9.region
        (C0.epsilon⁻¹ / 2) C0.epsilon⁻¹ ⊆ C1.core)) →
      ∀ (V : Set M), IsPreconnected V → C0.carrier ⊆ V →
      ∀ y : M, y ∈ C1.core → y ∉ V →
      let W := V ∪ C1.carrier
      (W = C0.carrier ∪ C1.carrier ∧ IsCompact W ∧ IsClopen W ∧
        IsConnected W ∧ ∃ z : M, W = connectedComponent z) ∨
      Disjoint C0.vQ C1.carrier := by
  obtain ⟨bg9, hCpos, ddO, biL⟩ :=
    nJ.ac89.{u}
  obtain ⟨baE, bbN, _, agh⟩ :=
    nJ.i5h.{u}
  obtain ⟨avU, aAO, _, sO⟩ :=
    d9.dRi.{u}
  refine ⟨min bg9 (min baE avU), lt_min hCpos (lt_min bbN aAO),
    (min_le_left _ _).trans ddO, ?_⟩
  intro M _ _ _ _ _ _ g C0 C1 cQ hepsilon hno V hV fzG y hy hyV
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  let : ConnectedSpace aZ := by
    apply isConnected_iff_connectedSpace.mp
    exact isConnected_sphere
      (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num)
  let L := C0.epsilon⁻¹
  let W := V ∪ C1.carrier
  let Good : Prop := W = C0.carrier ∪ C1.carrier ∧ IsCompact W ∧ IsClopen W ∧
    IsConnected W ∧ ∃ z : M, W = connectedComponent z
  change Good ∨ Disjoint C0.vQ C1.carrier
  have fhC : C0.epsilon ≤ bg9 := cQ.trans (min_le_left _ _)
  have in9 : C0.epsilon ≤ baE :=
    (cQ.trans (min_le_right _ _)).trans (min_le_left _ _)
  have bu8 : C0.epsilon ≤ avU :=
    (cQ.trans (min_le_right _ _)).trans (min_le_right _ _)
  rcases biL C0 C1 fhC hepsilon hno V hV fzG y hy hyV with adX | bgX
  · exact Or.inl adX
  by_cases hdisjoint : Disjoint C0.vQ C1.carrier
  · exact Or.inr hdisjoint
  apply Or.inl
  by_contra rPy
  have hL : 0 < L := inv_pos.mpr C0.epsilon_pos
  have hL1 : 0 < C1.epsilon⁻¹ := inv_pos.mpr C1.epsilon_pos
  have nnU : C0.core ⊆ C0.vQ := by
    rw [C0.ar6]
    exact interior_subset
  have rPz : C1.core ⊆ C1.vQ := by
    rw [C1.ar6]
    exact interior_subset
  have hK1C : C1.vQ ⊆ C1.carrier := by
    rw [C1.al8]
    exact sdiff_subset
  have kwz : y ∉ C0.carrier := fun hx => hyV (fzG hx)
  have rPA : y ∈ C1.vQ := rPz hy
  have ac9b : y ∉ C1.j9.carrier := by
    rw [C1.al8] at rPA
    exact rPA.2
  have azd (hc : IsCompact (C0.carrier ∪ C1.carrier))
      (ho : IsClopen (C0.carrier ∪ C1.carrier))
      (hn : IsConnected (C0.carrier ∪ C1.carrier))
      (he : ∃ z : M, C0.carrier ∪ C1.carrier = connectedComponent z) : Good := by
    obtain ⟨x, hx⟩ := C0.aA1
    have hxC := C0.cdJ hx
    have asj : V ⊆ C0.carrier ∪ C1.carrier :=
      hV.subset_isClopen ho ⟨x, fzG hxC, Or.inl hxC⟩
    have aTi : V ∪ C1.carrier = C0.carrier ∪ C1.carrier :=
      Subset.antisymm (union_subset asj subset_union_right)
        (union_subset_union_left _ fzG)
    change V ∪ C1.carrier = C0.carrier ∪ C1.carrier ∧
      IsCompact (V ∪ C1.carrier) ∧ IsClopen (V ∪ C1.carrier) ∧
      IsConnected (V ∪ C1.carrier) ∧
      ∃ z : M, V ∪ C1.carrier = connectedComponent z
    rw [aTi]
    exact ⟨rfl, hc, ho, hn, he⟩
  have ac9c : ¬ (C1.carrier \ C1.j9.region
      (C1.epsilon⁻¹ / 2) C1.epsilon⁻¹ ⊆ C0.core) := by
    intro hsub
    have mMO : y ∈ C1.carrier \ C1.j9.region
        (C1.epsilon⁻¹ / 2) C1.epsilon⁻¹ :=
      ⟨C1.cdJ hy, fun hx => ac9b hx.1⟩
    exact kwz (C0.cdJ (hsub mMO))
  have kS (p : M) (bX1 : p ∈ C0.core)
      (ah0 : p ∈ frontier C1.carrier) : Good := by
    have aKQ : p ∉ C1.carrier := by
      rw [C1.rO.frontier_eq] at ah0
      exact ah0.2
    have a4g : p ∈ closure C1.carrier := frontier_subset_closure ah0
    have lgo : p ∈ closure (C1.j9.region 0 C1.epsilon⁻¹) :=
      (C1.bNQ
        (show (0 : ℝ) ∈ Ioo (-C1.epsilon⁻¹) C1.epsilon⁻¹ from
          ⟨neg_lt_zero.mpr hL1, hL1⟩)).2.2.2.2.2.2 ah0
    have nZ : (C1.carrier ∩ C0.aa4).Nonempty := by
      by_contra hnone
      have kO : Disjoint C1.carrier C0.aa4 := by
        apply disjoint_left.mpr
        intro x hxC hxS
        exact hnone ⟨x, hxC, hxS⟩
      have hsub := C0.kwA
        C1.ekD.isPreconnected kO ⟨p, a4g, bX1⟩
      exact kwz (C0.cdJ
        (hsub (C1.cdJ hy)))
    have af9 {i : ℤ} (hi : i ∈ (ae6.finite 0 0).active)
        (hi1 : i + 1 ∈ (ae6.finite 0 0).active) : False := by
      change 0 ≤ i ∧ i ≤ 0 at hi
      change 0 ≤ i + 1 ∧ i + 1 ≤ 0 at hi1
      omega
    let D : aaz g C1.epsilon := {
      shape := .finite 0 0
      b9 := fun _ => C1.j9
      axq := {C1.j9}
      selected := by
        intro _ _
        refine ⟨C1.j9, mem_singleton _, rfl, rfl, rfl, rfl, rfl,
          1, Or.inl rfl, ?_⟩
        intro z _
        simp only [one_mul]
      aBj := ⟨0, le_rfl, le_rfl⟩
      aaX := fun _ _ => C1.afa
      boJ := by
        intro i hi j hj hij
        change 0 ≤ i ∧ i ≤ 0 at hi
        change 0 ≤ j ∧ j ≤ 0 at hj
        omega
      aX5 := fun _ hi hi1 => (af9 hi hi1).elim
      aBY := fun _ hi hi1 => (af9 hi hi1).elim
      aGi := fun _ hi hi1 => (af9 hi hi1).elim
      bcp := by
        intro i hi j hj hij
        change 0 ≤ i ∧ i ≤ 0 at hi
        change 0 ≤ j ∧ j ≤ 0 at hj
        omega
      bkI := fun _ hi hi1 => (af9 hi hi1).elim }
    let e6f : TopologicalSpace.Opens M :=
      ⟨C1.carrier ∪ (⋃ i ∈ D.shape.active, (D.b9 i).carrier),
        C1.rO.union
          (isOpen_iUnion fun i => isOpen_iUnion fun _ => (D.b9 i).rO)⟩
    have gfX : (e6f : Set M) = C1.carrier := by
      apply union_eq_left.mpr
      intro x hx
      obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp hx
      exact C1.aoh hi
    have rPB : p ∉ (e6f : Set M) := by simpa only [gfX] using aKQ
    have nnV : ((e6f : Set M) ∩ C0.aa4).Nonempty := by
      simpa only [gfX] using nZ
    obtain ⟨d, _, _, egq, R1, f1, N1, s1, hR1, _, _, _, nnW, _,
        hf1, ac9d, hs1, ac9e, mGG, _⟩ :=
      agh C1 C0 D (hepsilon.trans_le in9) hepsilon.symm rfl rfl
        (fun _ _ => C1.kwn)
        (by
          intro i hi hi0
          change 0 ≤ i ∧ i ≤ 0 at hi
          omega)
        (fun _ hi hi1 => (af9 hi hi1).elim)
        ac9c p bX1 lgo rPB nnV
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hc, ho, hn, he⟩ :=
      C1.g0O C0 e6f d.toHomeomorph
        R1 hR1 nnW f1 hf1.continuous ac9d N1 s1 hs1 ac9e mGG
        p bX1 egq rPB
    rw [gfX, union_comm C1.carrier C0.carrier] at hc ho hn he
    exact azd hc ho hn ⟨_, he⟩
  have ac9f : Disjoint C0.core (frontier C1.carrier) := by
    apply disjoint_left.mpr
    intro p hp hpf
    exact rPy (kS p hp hpf)
  obtain ⟨p, rms, czo⟩ := Set.not_disjoint_iff.mp hdisjoint
  have a4g : p ∈ closure C0.core := C0.g0T.symm ▸ rms
  obtain ⟨x0, ac9g, ac9h⟩ :=
    mem_closure_iff.mp a4g C1.carrier C1.rO czo
  obtain ⟨R, hR, heR, _, _, chT, _⟩ := C0.i5A
  obtain ⟨gfY, _⟩ := C0.fzF R hR chT
    (fun _ => 0) continuous_const (fun _ => ⟨le_rfl, hL⟩)
  have nnX : R.cO ''
      {z : e8 | -C0.epsilon⁻¹ < z.2 ∧ z.2 < 0} ⊆ C0.core := by
    rintro x ⟨z, hz, rfl⟩
    have hzs : z ∈ R.acG := by
      refine ⟨mem_univ _, ?_⟩
      simpa only [heR] using
        (show z.2 ∈ Ioo (-C0.epsilon⁻¹) C0.epsilon⁻¹ from
          ⟨hz.1, hz.2.trans hL⟩)
    have eVU : R.cO z ∈ R.region (-C0.epsilon⁻¹) 0 := by
      refine ⟨R.acj hzs, ?_⟩
      rw [R.aib hzs]
      exact hz
    exact (chT.symm ▸ eVU).2
  have mKQ : IsPreconnected C0.core := by
    rw [union_eq_left.mpr nnX] at gfY
    rw [gfY]
    exact isPreconnected_connectedComponentIn
  have ac9i : C0.core ⊆ C1.carrier := by
    apply mKQ.subset_of_closure_inter_subset C1.rO
      ⟨x0, ac9h, ac9g⟩
    intro x hx
    by_contra atQ
    apply disjoint_left.mp ac9f hx.2
    rw [C1.rO.frontier_eq]
    exact ⟨hx.1, atQ⟩
  let N := C1.j9
  have hN : N.epsilon = C0.epsilon := C1.afa.trans hepsilon
  have hK1N : Disjoint C1.vQ N.carrier := by
    apply disjoint_left.mpr
    intro x hx hxN
    rw [C1.al8] at hx
    exact hx.2 hxN
  have ac9k : C0.core ⊆ N.carrier := by
    intro x hx
    by_contra hxN
    apply disjoint_left.mp bgX (nnU hx)
    rw [C1.al8]
    exact ⟨ac9i hx, hxN⟩
  let t := -L / 2
  let q := (R.dD R.center).1
  let S := range (fun v : aZ => R.cO (v, t))
  let a := R.cO (q, (t - L) / 2)
  let b := R.cO (q, t / 2)
  let A := connectedComponentIn Sᶜ a
  let B := connectedComponentIn Sᶜ b
  let Omega := connectedComponent R.center
  have ht : t ∈ Ioo (-C0.epsilon⁻¹) 0 := by
    change -L < -L / 2 ∧ -L / 2 < 0
    constructor <;> linarith only [hL]
  obtain ⟨_, hAcompact, kwB, _, _, hne, bej, aCk, _, _, hcover⟩ :=
    C0.ac9l R hR chT ht
  change IsCompact (closure A) at hAcompact
  change closure A ⊆ C0.core at kwB
  change A ≠ B at hne
  change frontier A = S at bej
  change frontier B = S at aCk
  change A ∪ S ∪ B = Omega at hcover
  have kwC : S ⊆ closure A := by rw [← bej]; exact frontier_subset_closure
  have frB : S ⊆ C0.core := kwC.trans kwB
  have hSN : S ⊆ N.carrier := frB.trans ac9k
  have htR : t ∈ Ioo (-R.epsilon⁻¹) R.epsilon⁻¹ := by
    rw [heR]
    exact ⟨ht.1, ht.2.trans hL⟩
  obtain ⟨⟨f, hf, avs, oW⟩, _⟩ := sO N R
    (by simpa only [hN] using bu8) (by simpa only [heR] using bu8)
    t htR (fun v => hSN ⟨v, rfl⟩)
  change range (fun v => N.cO (v, f v)) = S at oW
  have aDS (v : aZ) : -L < f v ∧ f v < L := by
    change f v ∈ Ioo (-C0.epsilon⁻¹) C0.epsilon⁻¹
    simpa only [hN] using avs v
  have a4l : IsCompact (univ : Set aZ) := isCompact_univ
  obtain ⟨bCw, _, hmin⟩ :=
    a4l.exists_isMinOn ⟨q, mem_univ _⟩ hf.continuous.continuousOn
  obtain ⟨dml, _, hmax⟩ :=
    a4l.exists_isMaxOn ⟨q, mem_univ _⟩ hf.continuous.continuousOn
  let ell := (-L + f bCw) / 2
  let r := (f dml + L) / 2
  have ac9m : -L < ell := by
    dsimp only [ell]
    linarith only [(aDS bCw).1]
  have nnY (v : aZ) : ell < f v := by
    have hm : f bCw ≤ f v := hmin (mem_univ v)
    dsimp only [ell]
    linarith only [hm, (aDS bCw).1]
  have hfr (v : aZ) : f v < r := by
    have hm : f v ≤ f dml := hmax (mem_univ v)
    dsimp only [r]
    linarith only [hm, (aDS dml).2]
  have jTA : r < L := by
    dsimp only [r]
    linarith only [(aDS dml).2]
  have hell : ell ∈ Ioo (-L) L :=
    ⟨ac9m, (nnY q).trans (aDS q).2⟩
  have hr : r ∈ Ioo (-L) L := ⟨(aDS q).1.trans (hfr q), jTA⟩
  have bRJ (x : M) : x ∈ S ↔ x ∈ N.carrier ∧
      (N.dD x).2 = f (N.dD x).1 := by
    rw [← oW]
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨N.acj ⟨mem_univ _, avs v⟩, ?_⟩
      rw [N.aon (v, f v) (avs v)]
    · rintro ⟨hxN, ju⟩
      refine ⟨(N.dD x).1, ?_⟩
      have hz : ((N.dD x).1, f (N.dD x).1) =
          N.dD x := Prod.ext rfl ju.symm
      change N.cO ((N.dD x).1, f (N.dD x).1) = x
      rw [hz]
      exact N.an7 hxN
  let bzy := N.cO ''
    {z : e8 | -L < z.2 ∧ z.2 < f z.1}
  let dF9 := N.cO ''
    {z : e8 | f z.1 < z.2 ∧ z.2 < L}
  have rPC {z : e8} (hz : -L < z.2 ∧ z.2 < f z.1) :
      z ∈ N.acG := by
    refine ⟨mem_univ _, ?_⟩
    rw [hN]
    exact ⟨hz.1, hz.2.trans (aDS z.1).2⟩
  have rPD {z : e8} (hz : f z.1 < z.2 ∧ z.2 < L) :
      z ∈ N.acG := by
    refine ⟨mem_univ _, ?_⟩
    rw [hN]
    exact ⟨(aDS z.1).1.trans hz.1, hz.2⟩
  have nnZ : IsConnected bzy := by
    apply (bW2
      (f := fun _ : aZ => -L) (g := f)
      continuous_const hf.continuous (fun v => (aDS v).1)).image
    exact N.acz.continuousOn.mono (fun _ hz => rPC hz)
  have nn0 : IsConnected dF9 := by
    apply (bW2
      (f := f) (g := fun _ : aZ => L)
      hf.continuous continuous_const (fun v => (aDS v).2)).image
    exact N.acz.continuousOn.mono (fun _ hz => rPD hz)
  have kwD : bzy ⊆ Sᶜ := by
    rintro x ⟨z, hz, rfl⟩ hxS
    have hs := ((bRJ (N.cO z)).mp hxS).2
    rw [N.aib (rPC hz)] at hs
    exact hz.2.ne hs
  have eFe : dF9 ⊆ Sᶜ := by
    rintro x ⟨z, hz, rfl⟩ hxS
    have hs := ((bRJ (N.cO z)).mp hxS).2
    rw [N.aib (rPD hz)] at hs
    exact hz.1.ne' hs
  have dqw : N.carrier ⊆ bzy ∪ S ∪ dF9 := by
    intro x hx
    have a7N : (N.dD x).2 ∈ Ioo (-L) L := by
      simpa only [hN] using (N.aa3 x hx).2
    rcases lt_trichotomy (N.dD x).2
        (f (N.dD x).1) with hlo | heq | hhi
    · exact Or.inl (Or.inl ⟨N.dD x, ⟨a7N.1, hlo⟩,
        N.an7 hx⟩)
    · exact Or.inl (Or.inr ((bRJ x).mpr ⟨hx, heq⟩))
    · exact Or.inr ⟨N.dD x, ⟨hhi, a7N.2⟩,
        N.an7 hx⟩
  have bj6 : A ⊆ Sᶜ := connectedComponentIn_subset _ _
  have hAB : Disjoint A B := by
    apply disjoint_left.mpr
    intro x hxA hxB
    exact hne ((connectedComponentIn_eq hxA).trans (connectedComponentIn_eq hxB).symm)
  have kH {T : Set M} {c : M} (hT : IsPreconnected T) (hTS : T ⊆ Sᶜ)
      (nZ : (T ∩ connectedComponentIn Sᶜ c).Nonempty) :
      T ⊆ connectedComponentIn Sᶜ c := by
    obtain ⟨x, hxT, hxC⟩ := nZ
    rw [connectedComponentIn_eq hxC]
    exact hT.subset_connectedComponentIn hxT hTS
  let pS := R.cO (q, t)
  have hpS : pS ∈ S := ⟨q, rfl⟩
  have rPE : pS ∈ Omega := by
    rw [← hcover]
    exact Or.inl (Or.inr hpS)
  have rPF : C1.carrier ⊆ Omega := by
    change C1.carrier ⊆ connectedComponent R.center
    rw [connectedComponent_eq rPE]
    exact C1.ekD.subset_connectedComponent (C1.aoh (hSN hpS))
  have hK1B : C1.vQ ⊆ B := by
    intro x hx
    have bci := rPF (hK1C hx)
    rw [← hcover] at bci
    rcases bci with (hxA | hxS) | hxB
    · exact (disjoint_left.mp bgX
        (nnU (kwB (subset_closure hxA))) hx).elim
    · exact (disjoint_left.mp bgX (nnU (frB hxS)) hx).elim
    · exact hxB
  obtain ⟨x1, ac9o⟩ := C1.aA1
  have nn1 : x1 ∈ C1.vQ := rPz ac9o
  have rPG : x1 ∈ B := hK1B nn1
  let nn2 := C1.vQ ∪ N.region (-L) ell
  have dQh : ell ∈ Ioo (-C1.epsilon⁻¹) C1.epsilon⁻¹ := by
    simpa only [hepsilon] using hell
  have ac9p : IsPreconnected nn2 := by
    obtain ⟨heq, _, _, _⟩ := C1.nn3 dQh
    have hpre : IsPreconnected
        (C1.vQ ∪ C1.j9.region (-C1.epsilon⁻¹) ell) := by
      rw [heq]
      exact isPreconnected_connectedComponentIn
    simpa only [hepsilon] using hpre
  have ac9q : nn2 ⊆ Sᶜ := by
    rintro x (hxK | caF) hxS
    · exact disjoint_left.mp hK1N hxK (hSN hxS)
    · have hlt := caF.2.2.trans (nnY (N.dD x).1)
      exact hlt.ne ((bRJ x).mp hxS).2
  have ac9r : nn2 ⊆ B :=
    kH ac9p ac9q ⟨x1, Or.inl nn1, rPG⟩
  let s := (ell - L) / 2
  have hs : -L < s ∧ s < ell := by
    dsimp only [s]
    constructor <;> linarith only [hell.1]
  have hsN : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    rw [hN]
    exact ⟨hs.1, hs.2.trans hell.2⟩
  have ac9s : N.cO (q, s) ∈ N.region (-L) ell := by
    refine ⟨N.acj ⟨mem_univ _, hsN⟩, ?_⟩
    rw [N.aon (q, s) hsN]
    exact hs
  have lm0 : N.cO (q, s) ∈ bzy :=
    ⟨(q, s), ⟨hs.1, hs.2.trans (nnY q)⟩, rfl⟩
  have ac9t : bzy ⊆ B := kH nnZ.isPreconnected kwD
    ⟨N.cO (q, s), lm0, ac9r (Or.inr ac9s)⟩
  obtain ⟨x2, hx2N, nn4⟩ := mem_closure_iff.mp (kwC hpS)
    N.carrier N.rO (hSN hpS)
  have ac9u : x2 ∈ dF9 := by
    rcases dqw hx2N with (es8 | hxS) | dbe
    · exact (disjoint_left.mp hAB nn4 (ac9t es8)).elim
    · exact (bj6 nn4 hxS).elim
    · exact dbe
  have mHz : dF9 ⊆ A :=
    kH nn0.isPreconnected eFe ⟨x2, ac9u, nn4⟩
  let Ur := C1.vQ ∪ N.region (-L) r
  let Kr := C1.carrier \ N.region r L
  have hr1 : r ∈ Ioo (-C1.epsilon⁻¹) C1.epsilon⁻¹ := by
    simpa only [hepsilon] using hr
  obtain ⟨nn5, kwE, nn6, _, nn7, _, _⟩ :=
    C1.bNQ hr1
  simp only [hepsilon] at nn5 kwE nn6 nn7
  change Kr ⊆ C1.carrier at nn5
  change IsOpen Ur at kwE
  change closure Ur = Kr at nn6
  change frontier Ur = N.cO '' (univ ×ˢ ({r} : Set ℝ)) at nn7
  have ac9v : IsCompact Kr := by
    simpa only [hepsilon] using C1.cFu hr1
  have ac9w : frontier Ur ⊆ A := by
    intro x hx
    rw [nn7] at hx
    rcases hx with ⟨⟨v, z⟩, ⟨_, hz⟩, rfl⟩
    have hz' : z = r := hz
    subst z
    exact mHz ⟨(v, r), ⟨hfr v, jTA⟩, rfl⟩
  have hBUr : B ⊆ Ur := by
    have h5N : IsPreconnected B := isPreconnected_connectedComponentIn
    apply h5N.subset_of_closure_inter_subset kwE ⟨x1, rPG, Or.inl nn1⟩
    intro x hx
    by_contra atQ
    have hxf : x ∈ frontier Ur := by
      rw [kwE.frontier_eq]
      exact ⟨hx.1, atQ⟩
    exact disjoint_left.mp hAB (ac9w hxf) hx.2
  have rPH : closure B ⊆ Kr := by
    rw [← nn6]
    exact closure_mono hBUr
  have hBcompact : IsCompact (closure B) :=
    ac9v.of_isClosed_subset isClosed_closure rPH
  have ac9y : closure B ⊆ C1.carrier := rPH.trans nn5
  have ctP : closure A = A ∪ S := by rw [closure_eq_self_union_frontier, bej]
  have cAJ : closure B = B ∪ S := by rw [closure_eq_self_union_frontier, aCk]
  have rPI : Omega = closure A ∪ closure B := by
    rw [ctP, cAJ, ← hcover]
    apply Subset.antisymm
    · rintro x (nn8 | hxB)
      · exact Or.inl nn8
      · exact Or.inr (Or.inl hxB)
    · rintro x (nn8 | (hxB | hxS))
      · exact Or.inl nn8
      · exact Or.inr hxB
      · exact Or.inl (Or.inr hxS)
  have ac9z : IsCompact Omega := by
    rw [rPI]
    exact hAcompact.union hBcompact
  have ac9A : IsClopen Omega := isClopen_connectedComponent
  have ac9B : IsConnected Omega := isConnected_connectedComponent
  have ac9C : Omega ⊆ C0.carrier ∪ C1.carrier := by
    rw [rPI]
    exact union_subset
      (fun _ hx => Or.inl (C0.cdJ (kwB hx)))
      (fun _ hx => Or.inr (ac9y hx))
  have ac9D : C0.carrier ⊆ Omega := by
    change C0.carrier ⊆ connectedComponent R.center
    rw [connectedComponent_eq rPE]
    exact C0.ekD.subset_connectedComponent
      (C0.cdJ (frB hpS))
  have kwF : C0.carrier ∪ C1.carrier = Omega :=
    Subset.antisymm (union_subset ac9D rPF) ac9C
  apply rPy
  apply azd
  · simpa only [kwF] using ac9z
  · simpa only [kwF] using ac9A
  · simpa only [kwF] using ac9B
  · exact ⟨R.center, kwF⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem avV.ac7s :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (H : avV g), H.epsilon ≤ oB →
      ∀ (x : M), x ∈ H.X → (∃ C ∈ H.caps, x ∈ C.core) →
      Nonempty (cIv g H) ∨
      (∃ C0 ∈ H.caps, x ∈ C0.core ∧
        (∀ C1 ∈ H.caps,
          ¬ (C0.carrier \ C0.j9.region (H.epsilon⁻¹ / 2) H.epsilon⁻¹ ⊆
            C1.core)) ∧
        ∃ (b : ℤ) (D : aaz g C0.epsilon),
          0 ≤ b ∧ D.shape = ae6.finite 0 b ∧
          D.axq = insert C0.j9 H.vP ∧ D.b9 0 = C0.j9 ∧
          (∀ i ∈ D.shape.active, (D.b9 i).IsSeparating) ∧
          (∀ i ∈ D.shape.active, 0 < i →
            (D.b9 i).center ∈ H.X \ C0.carrier) ∧
          (∀ i ∈ D.shape.active, i + 1 ∈ D.shape.active →
            closure ((D.b9 i).region (C0.epsilon⁻¹ / 2) C0.epsilon⁻¹) ⊆
                (D.b9 (i + 1)).carrier ∧
              closure ((D.b9 (i + 1)).region
                  (-C0.epsilon⁻¹) (-C0.epsilon⁻¹ / 2)) ⊆ (D.b9 i).carrier) ∧
          (∀ i ∈ D.shape.active, i + 1 ∈ D.shape.active →
            (D.b9 (i + 1)).center ∈ closure ((D.b9 i).region 0 C0.epsilon⁻¹) ∧
              (D.b9 (i + 1)).center ∉ (D.b9 i).carrier) ∧
          ∃ K : aKh g,
            K.cap = C0 ∧ K.iG.epsilon = H.epsilon ∧ HEq K.iG.chain D ∧
            K.iG.carrier = (⋃ i ∈ D.shape.active, (D.b9 i).carrier) ∧
            K.carrier = C0.carrier ∪ (⋃ i ∈ D.shape.active, (D.b9 i).carrier) ∧
            ∃ C1 ∈ H.caps, ∃ y ∈ H.X,
              y ∈ C1.core ∧ y ∉ K.carrier ∧
              y ∈ closure ((D.b9 b).region 0 C0.epsilon⁻¹) ∧
              (K.carrier ∩ C1.aa4).Nonempty ∧
              let W := K.carrier ∪ C1.carrier
              H.X ⊆ W ∧ IsCompact W ∧ IsClopen W ∧ IsConnected W ∧
                ∃ z : M, W = connectedComponent z) := by
  classical
  obtain ⟨bL6, hA, aZD, afW⟩ :=
    avV.qm7.{u}
  obtain ⟨baE, hG, _, r7⟩ :=
    nJ.i5h.{u}
  refine ⟨min bL6 baE, lt_min hA hG,
    (min_le_left _ _).trans aZD, ?_⟩
  intro M _ _ _ _ _ _ g H hepsilon x hx aqD
  rcases afW H (hepsilon.trans (min_le_left _ _)) x hx aqD with
    z4 | hfinite
  · exact Or.inl z4
  obtain ⟨C0, hC0, hx0, hno, b, D, hb, hshape, hsource, hstart,
    hsep, akf, aG2, bcq, K, bVq, hKe, nnf,
    diF, bXU, C1, hC1, y, hyX, aMC, aoF, auv, fq⟩ := hfinite
  have hCe : C0.epsilon = H.epsilon := H.aPS C0 hC0
  have gfN : C1.epsilon = C0.epsilon := (H.aPS C1 hC1).trans hCe.symm
  have heG : C0.epsilon ≤ baE := by
    rw [hCe]
    exact hepsilon.trans (min_le_right _ _)
  have ac7t : ¬ (C0.carrier \
      C0.j9.region (C0.epsilon⁻¹ / 2) C0.epsilon⁻¹ ⊆ C1.core) := by
    simpa only [hCe] using hno C1 hC1
  let V : TopologicalSpace.Opens M :=
    ⟨C0.carrier ∪ (⋃ i ∈ D.shape.active, (D.b9 i).carrier),
      C0.rO.union
        (isOpen_iUnion fun i => isOpen_iUnion fun _ => (D.b9 i).rO)⟩
  have eE9 : y ∉ (V : Set M) := by
    simpa only [bXU, V, TopologicalSpace.Opens.coe_mk] using aoF
  have nZ : ((V : Set M) ∩ C1.aa4).Nonempty := by
    simpa only [bXU, V, TopologicalSpace.Opens.coe_mk] using fq
  obtain ⟨d, _, _, hyV, R, f, N, s, hR, _, _, _, lP, _, hf, avs,
    hs, oW, hSV, _⟩ :=
    r7 C0 C1 D heG gfN hshape hstart hsep
      (fun i hi hi0 => (akf i hi hi0).2) aG2 ac7t
      y aMC auv eE9 nZ
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hcompact, hclopen, hconnected,
    xO⟩ :=
    C0.g0O C1 V d.toHomeomorph
      R hR lP f hf.continuous avs N s hs oW hSV y aMC hyV eE9
  have ac7u : IsCompact (K.carrier ∪ C1.carrier) := by
    simpa only [bXU, V, TopologicalSpace.Opens.coe_mk] using hcompact
  have rO1 : IsClopen (K.carrier ∪ C1.carrier) := by
    simpa only [bXU, V, TopologicalSpace.Opens.coe_mk] using hclopen
  have ac7v : IsConnected (K.carrier ∪ C1.carrier) := by
    simpa only [bXU, V, TopologicalSpace.Opens.coe_mk] using hconnected
  have hxK : x ∈ K.carrier := by
    rw [bXU]
    exact Or.inl (C0.cdJ hx0)
  have hXW : H.X ⊆ K.carrier ∪ C1.carrier :=
    H.bho.isPreconnected.subset_isClopen rO1 ⟨x, hx, Or.inl hxK⟩
  refine Or.inr ⟨C0, hC0, hx0, hno, b, D, hb, hshape, hsource, hstart,
    hsep, akf, aG2, bcq, K, bVq, hKe, nnf,
    diF, bXU, C1, hC1, y, hyX, aMC, aoF, auv, fq,
    hXW, ac7u, rO1, ac7v,
    R.cO ((R.dD R.center).1, -C1.epsilon⁻¹ / 2), ?_⟩
  simpa only [bXU, V, TopologicalSpace.Opens.coe_mk] using xO
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M25
set_option linter.unusedVariables false in
theorem ac8M :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
      [Qd (Qb ℝ (Fin 3)) M]
      [Qe (𝓡 3) ∞ M] [Qc M] [Qf M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (H : avV g) (cQ : H.epsilon ≤ oB)
      (C0 C1 : nJ g) (D : aaz g C0.epsilon) {b : ℤ}
      (hC0 : C0 ∈ H.caps) (hC1 : C1 ∈ H.caps)
      (hshape : D.shape = ae6.finite 0 b) (hstart : D.b9 0 = C0.j9)
      (hsep : ∀ i ∈ D.shape.active, (D.b9 i).IsSeparating)
      (hout : ∀ i ∈ D.shape.active, 0 < i → (D.b9 i).center ∉ C0.carrier)
      (aG2 : ∀ i ∈ D.shape.active, i + 1 ∈ D.shape.active →
        closure ((D.b9 i).region (C0.epsilon⁻¹ / 2) C0.epsilon⁻¹) ⊆
            (D.b9 (i + 1)).carrier ∧
          closure ((D.b9 (i + 1)).region
              (-C0.epsilon⁻¹) (-C0.epsilon⁻¹ / 2)) ⊆ (D.b9 i).carrier)
      (hno : ¬ (C0.carrier \ C0.j9.region
        (C0.epsilon⁻¹ / 2) C0.epsilon⁻¹ ⊆ C1.core))
      (K : aKh g) (bVq : K.cap = C0)
      (i5z : K.iG.epsilon = H.epsilon)
      (diF : K.iG.carrier = (⋃ i ∈ D.shape.active, (D.b9 i).carrier))
      (bXU : K.carrier = C0.carrier ∪ (⋃ i ∈ D.shape.active, (D.b9 i).carrier))
      (hdisjoint : Disjoint C0.vQ C1.carrier)
      (y : M) (aMC : y ∈ C1.core)
      (a3k : y ∈ closure ((D.b9 b).region 0 C0.epsilon⁻¹))
      (aoF : y ∉ K.carrier)
      (nZ : (K.carrier ∩ C1.aa4).Nonempty)
      (hcompact : Qh (K.carrier ∪ C1.carrier))
      (hconnected : IsConnected (K.carrier ∪ C1.carrier))
      (aAA : Nonempty (ae2 (C1.carrier ∩ K.iG.carrier))),
      ∃ Dc : cgx g,
        Dc.as9 = C0 ∧ Dc.azi = C1 ∧ Dc.iG.epsilon = H.epsilon ∧
        Dc.carrier = K.carrier ∪ C1.carrier := by
  obtain ⟨oB, hpos, hcap, cuC⟩ :=
    nJ.ac9V.{u}
  refine ⟨oB, hpos, hcap, ?_⟩
  intro M _ _ _ _ _ _ g H cQ C0 C1 D b hC0 hC1 hshape hstart hsep
    hout aG2 hno K bVq i5z diF bXU hdisjoint y aMC
    a3k aoF nZ hcompact hconnected aAA
  classical
  have eFd : C0.epsilon = H.epsilon := H.aPS C0 hC0
  have gfN : C1.epsilon = H.epsilon := H.aPS C1 hC1
  have ceI : C0.epsilon ≤ oB := eFd.trans_le cQ
  have hepsilon : C1.epsilon = C0.epsilon := gfN.trans eFd.symm
  have adbV : C1.vQ ⊆ C1.carrier := by
    rw [C1.al8]
    exact sdiff_subset
  have bgX : Disjoint C0.vQ C1.vQ := hdisjoint.mono_right adbV
  obtain ⟨side, t, a0, a1, _, ha0, ha1, fwt, gf1, ⟨A0⟩⟩ :=
    cuC C0 C1 D ceI hepsilon hshape hstart hsep hout aG2 hno
      K bVq diF bgX y aMC a3k aoF nZ
  have hb : (0 : ℤ) ≤ b := by
    obtain ⟨i, hi⟩ := D.aBj
    rw [hshape] at hi
    exact hi.1.trans hi.2
  have hzero : (0 : ℤ) ∈ D.shape.active := by
    rw [hshape]
    exact ⟨le_rfl, hb⟩
  have fO : ∀ i ∈ D.shape.active, (0 : ℤ) ≤ i := by
    intro i hi
    rw [hshape] at hi
    exact hi.1
  have hinter : C0.carrier ∩ K.iG.carrier = C0.j9.carrier := by
    rw [diF]
    exact C0.i5i D hzero fO hstart hout
  have adbW : K.cap.carrier ∩ K.iG.carrier = K.cap.j9.carrier := by
    simpa only [bVq] using hinter
  have adbX : Disjoint K.cap.vQ C1.carrier := by
    simpa only [bVq] using hdisjoint
  obtain ⟨_, _, _, j6⟩ :=
    C1.ada4 K adbW adbX hcompact
  have hL1 : 0 < C1.epsilon⁻¹ := inv_pos.mpr C1.epsilon_pos
  obtain ⟨s, hs, _, hsTail⟩ := j6 0 ⟨neg_lt_zero.mpr hL1, hL1⟩
  have hs' : s ∈ Ioo 0 C1.epsilon⁻¹ := by simpa only [max_self] using hs
  obtain ⟨Z1⟩ := aAA
  let A1 : baL C1 K.iG (!side) :=
    { b1q := Z1
      iG_tail := ⟨a1, ha1, gf1⟩
      cl8 := ⟨s, hs', hsTail⟩ }
  have pack (T : auu g (∅ : Set M))
      (hT : T.carrier = K.iG.carrier) (heT : T.epsilon = H.epsilon)
      (first : baL C0 T false) (second : baL C1 T true) :
      ∃ Dc : cgx g,
        Dc.as9 = C0 ∧ Dc.azi = C1 ∧ Dc.iG.epsilon = H.epsilon ∧
        Dc.carrier = K.carrier ∪ C1.carrier := by
    let Dc : cgx g :=
      { carrier := K.carrier ∪ C1.carrier
        as9 := C0
        azi := C1
        iG := T
        fSl := by
          intro x hx
          apply Or.inl
          apply K.dbn
          simpa only [bVq] using hx
        fSm := fun _ hx => Or.inr hx
        iG_subset := by
          intro x hx
          exact Or.inl (K.iG_subset (hT ▸ hx))
        aCZ_union := by
          rw [hT, bXU, diF]
        fSn := bgX
        connected := hconnected
        compact := hcompact
        eu1 := first
        eR2 := second }
    exact ⟨Dc, rfl, rfl, heT, rfl⟩
  cases side with
  | false =>
    exact pack K.iG rfl i5z A0 A1
  | true =>
    let Z := K.iG.cylinder
    let rho : e8 → e8 := fun z => (z.1, 1 - z.2)
    have jD (z : e8) : rho (rho z) = z := by
      apply Prod.ext
      · rfl
      · change 1 - (1 - z.2) = z.2
        ring
    have i5N (z : e8) (hz : z ∈ univ ×ˢ Ioo (0 : ℝ) 1) :
        rho z ∈ univ ×ˢ Ioo (0 : ℝ) 1 := by
      refine ⟨mem_univ _, ?_⟩
      change 0 < 1 - z.2 ∧ 1 - z.2 < 1
      constructor <;> linarith only [hz.2.1, hz.2.2]
    have kwT : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ))
        ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ rho :=
      contMDiff_fst.prodMk (contMDiff_const.sub contMDiff_snd)
    let flip : Ioo (0 : ℝ) 1 → Ioo (0 : ℝ) 1 := fun r =>
      ⟨1 - r.1, by constructor <;> linarith only [r.property.1, r.property.2]⟩
    have aCw (r : Ioo (0 : ℝ) 1) : flip (flip r) = r := by
      apply Subtype.ext
      change 1 - (1 - (r : ℝ)) = (r : ℝ)
      ring
    have rQz : Ql flip := by
      exact (continuous_const.sub continuous_subtype_val).subtype_mk _
    let noG : (aZ × Ioo (0 : ℝ) 1) ≃ₜ
        (aZ × Ioo (0 : ℝ) 1) :=
      { toFun := fun z => (z.1, flip z.2)
        invFun := fun z => (z.1, flip z.2)
        left_inv := fun z => Prod.ext rfl (aCw z.2)
        right_inv := fun z => Prod.ext rfl (aCw z.2)
        continuous_toFun := continuous_fst.prodMk (rQz.comp continuous_snd)
        continuous_invFun := continuous_fst.prodMk (rQz.comp continuous_snd) }
    let Zr : ae2 K.iG.carrier :=
      { homeomorph := noG.trans Z.homeomorph
        coordinate := fun z => Z.coordinate (rho z)
        aLn := by
          intro z
          change (Z.homeomorph (noG z) : M) = Z.coordinate (rho (z.1, (z.2 : ℝ)))
          exact Z.aLn (noG z)
        av5 := Z.av5.comp kwT.contMDiffOn
          (fun z hz => i5N z hz)
        inverse := fun x => rho (Z.inverse x)
        auh := fun x hx => i5N (Z.inverse x) (Z.auh x hx)
        tA := by
          intro z hz
          change rho (Z.inverse (Z.coordinate (rho z))) = z
          rw [Z.tA (i5N z hz)]
          exact jD z
        z7 := by
          intro x hx
          change Z.coordinate (rho (rho (Z.inverse x))) = x
          rw [jD]
          exact Z.z7 hx
        yF := kwT.comp_contMDiffOn Z.yF }
    have adbY (a : ℝ) : Zr.tail false (1 - a) = Z.tail true a := by
      change (fun z => Z.coordinate (rho z)) '' (univ ×ˢ Ioo (0 : ℝ) (1 - a)) =
        Z.coordinate '' (univ ×ˢ Ioo a 1)
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨rho z, ⟨mem_univ _, ?_⟩, rfl⟩
        change a < 1 - z.2 ∧ 1 - z.2 < 1
        constructor <;> linarith only [hz.2.1, hz.2.2]
      · rintro ⟨z, hz, rfl⟩
        refine ⟨rho z, ⟨mem_univ _, ?_⟩, ?_⟩
        · change 0 < 1 - z.2 ∧ 1 - z.2 < 1 - a
          constructor <;> linarith only [hz.2.1, hz.2.2]
        · change Z.coordinate (rho (rho z)) = Z.coordinate z
          rw [jD]
    have adbZ (a : ℝ) : Zr.tail true (1 - a) = Z.tail false a := by
      change (fun z => Z.coordinate (rho z)) '' (univ ×ˢ Ioo (1 - a) (1 : ℝ)) =
        Z.coordinate '' (univ ×ˢ Ioo 0 a)
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨rho z, ⟨mem_univ _, ?_⟩, rfl⟩
        change 0 < 1 - z.2 ∧ 1 - z.2 < a
        constructor <;> linarith only [hz.2.1, hz.2.2]
      · rintro ⟨z, hz, rfl⟩
        refine ⟨rho z, ⟨mem_univ _, ?_⟩, ?_⟩
        · change 1 - a < 1 - z.2 ∧ 1 - z.2 < 1
          constructor <;> linarith only [hz.2.1, hz.2.2]
        · change Z.coordinate (rho (rho z)) = Z.coordinate z
          rw [jD]
    have agG : Zr.asu = Z.asu := by
      change (fun z => Z.coordinate (rho z)) '' (univ ×ˢ ({1 / 2} : Set ℝ)) =
        Z.coordinate '' (univ ×ˢ ({1 / 2} : Set ℝ))
      ext x
      constructor
      · rintro ⟨⟨q, r⟩, ⟨_, hr⟩, rfl⟩
        have hr' : r = 1 / 2 := hr
        subst r
        refine ⟨(q, 1 / 2), ⟨mem_univ _, rfl⟩, ?_⟩
        norm_num [rho]
      · rintro ⟨⟨q, r⟩, ⟨_, hr⟩, rfl⟩
        have hr' : r = 1 / 2 := hr
        subst r
        refine ⟨(q, 1 / 2), ⟨mem_univ _, rfl⟩, ?_⟩
        norm_num [rho]
    let Tr : auu g (∅ : Set M) :=
      { epsilon := K.iG.epsilon
        epsilon_pos := K.iG.epsilon_pos
        aBZ := K.iG.aBZ
        carrier := K.iG.carrier
        rO := K.iG.rO
        aCA := K.iG.aCA
        chain := K.iG.chain
        aCZ_chain_union := K.iG.aCZ_chain_union
        cylinder := Zr
        bTb := by
          intro i hi
          rw [agG]
          exact K.iG.bTb i hi }
    have ha0r : 1 - a0 ∈ Ioo (0 : ℝ) 1 := by
      constructor <;> linarith only [ha0.1, ha0.2]
    have ha1r : 1 - a1 ∈ Ioo (0 : ℝ) 1 := by
      constructor <;> linarith only [ha1.1, ha1.2]
    let A0r : baL C0 Tr false :=
      { b1q := A0.b1q
        iG_tail := by
          refine ⟨1 - a0, ha0r, ?_⟩
          change Zr.tail false (1 - a0) ⊆ C0.carrier
          rw [adbY]
          intro x hx
          exact C0.aoh (fwt hx).1
        cl8 := A0.cl8 }
    let A1r : baL C1 Tr true :=
      { b1q := A1.b1q
        iG_tail := by
          refine ⟨1 - a1, ha1r, ?_⟩
          change Zr.tail true (1 - a1) ⊆ C1.carrier
          rw [adbZ]
          exact gf1
        cl8 := A1.cl8 }
    exact pack Tr rfl i5z A0r A1r
end PoincareMT.M25
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M25
set_option linter.unusedVariables false in
theorem ac65 :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
      [Qd (Qb ℝ (Fin 3)) M]
      [Qe (𝓡 3) ∞ M] [Qc M] [Qf M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (C0 C1 : nJ g) (D : aaz g C0.epsilon) {b : ℤ}
      (cQ : C0.epsilon ≤ oB)
      (hε : C1.epsilon = C0.epsilon)
      (hshape : D.shape = ae6.finite 0 b) (hstart : D.b9 0 = C0.j9)
      (hsep : ∀ i ∈ D.shape.active, (D.b9 i).IsSeparating)
      (hout : ∀ i ∈ D.shape.active, 0 < i → (D.b9 i).center ∉ C0.carrier)
      (aG2 : ∀ i ∈ D.shape.active, i + 1 ∈ D.shape.active →
        closure ((D.b9 i).region (C0.epsilon⁻¹ / 2) C0.epsilon⁻¹) ⊆
            (D.b9 (i + 1)).carrier ∧
          closure ((D.b9 (i + 1)).region
              (-C0.epsilon⁻¹) (-C0.epsilon⁻¹ / 2)) ⊆ (D.b9 i).carrier)
      (hno : ¬ (C0.carrier \ C0.j9.region
        (C0.epsilon⁻¹ / 2) C0.epsilon⁻¹ ⊆ C1.core))
      (K : aKh g) (bVq : K.cap = C0)
      (diF : K.iG.carrier = (⋃ i ∈ D.shape.active, (D.b9 i).carrier))
      (hdisjoint : Disjoint C0.vQ C1.carrier)
      (y : M) (aMC : y ∈ C1.core)
      (a3k : y ∈ closure ((D.b9 b).region 0 C0.epsilon⁻¹))
      (aoF : y ∉ K.carrier)
      (nZ : (K.carrier ∩ C1.aa4).Nonempty)
      (hcompact : Qh (K.carrier ∪ C1.carrier)),
      Nonempty (ae2 (C1.carrier ∩ K.iG.carrier)) := by
  obtain ⟨eg, hgp, kwj, graph⟩ :=
    nJ.i5h.{u}
  obtain ⟨ef, hfp, _, full⟩ :=
    nJ.ac66.{u}
  obtain ⟨em, hmp, _, mixed⟩ :=
    nJ.ac67.{u}
  refine ⟨min eg (min ef em), lt_min hgp (lt_min hfp hmp),
    (min_le_left _ _).trans kwj, ?_⟩
  intro M _ _ _ _ _ _ g C0 C1 D b cQ he hshape hstart hsep hout aG2 hno
    K bVq diF hdisjoint y aMC a3k aoF nZ _hcompact
  classical
  let U : Set M := ⋃ i ∈ D.shape.active, (D.b9 i).carrier
  let V : TopologicalSpace.Opens M :=
    ⟨C0.carrier ∪ U, C0.rO.union
      (isOpen_iUnion fun i => isOpen_iUnion fun _ => (D.b9 i).rO)⟩
  have heg : C0.epsilon ≤ eg := cQ.trans (min_le_left _ _)
  have hef : C0.epsilon ≤ ef :=
    cQ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hem : C0.epsilon ≤ em :=
    cQ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hb0 : (0 : ℤ) ≤ b := by
    obtain ⟨i, hi⟩ := D.aBj
    rw [hshape] at hi
    exact hi.1.trans hi.2
  have hzero : (0 : ℤ) ∈ D.shape.active := by
    rw [hshape]
    exact ⟨le_rfl, hb0⟩
  have ac68 : ∀ i ∈ D.shape.active, (0 : ℤ) ≤ i := by
    intro i hi
    rw [hshape] at hi
    exact hi.1
  have fO : C0.carrier ∩ U = C0.j9.carrier :=
    C0.i5i D hzero ac68 hstart hout
  have hKV : K.carrier = (V : Set M) := by
    change K.carrier = C0.carrier ∪ U
    simpa only [U, bVq, diF] using K.aCZ_union
  have eE9 : y ∉ (V : Set M) := by
    rwa [← hKV]
  have ac69 : ((V : Set M) ∩ C1.aa4).Nonempty := by
    rwa [← hKV]
  obtain ⟨d, _, _, hyV, R, f, N, s, hR, _, _, _, lP, _, hf, _, _,
      oW, _, hcases⟩ :=
    graph C0 C1 D heg he hshape hstart hsep hout aG2 hno
      y aMC a3k eE9 ac69
  have aAA : Nonempty (ae2 (C1.carrier ∩ U)) := by
    rcases hcases with kL | ⟨z, _, _, _, _, _, _, hN, hs, hbounds, j6⟩
    · exact full C0 C1 D hef he hshape hsep fO hdisjoint kL.1
        d.toHomeomorph y aMC hyV eE9
    · have hL : 0 < C0.epsilon⁻¹ := inv_pos.mpr C0.epsilon_pos
      have avs : ∀ q, f q ∈ Ioo (0 : ℝ) C1.epsilon⁻¹ := by
        intro q
        rw [he]
        constructor <;> linarith only [(hbounds q).1, (hbounds q).2, hL]
      have d8I :
          range (fun q : aZ => R.cO (q, f q)) =
            range (fun q : aZ =>
              (D.b9 b).cO (q, 3 * C0.epsilon⁻¹ / 4)) := by
        simpa only [hN, hs] using oW
      have bvD : range (fun q : aZ =>
          (D.b9 b).cO (q, 3 * C0.epsilon⁻¹ / 4)) ⊆
            C1.j9.carrier := by
        rwa [← d8I]
      exact mixed C0 C1 D hem he hshape fO hdisjoint d.toHomeomorph
        R hR lP f hf.continuous avs d8I bvD
        y aMC a3k eE9
  simpa only [diF, U] using aAA
end PoincareMT.M25
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem avV.ztS :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
      [Qd (Qb ℝ (Fin 3)) M]
      [Qe (𝓡 3) ∞ M] [Qc M] [Qf M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (H : avV g), H.epsilon ≤ oB →
      (∀ x ∈ H.X, ∃ N ∈ H.vP, N.center = x) →
      (∀ N ∈ H.vP, N.center ∈ H.X → N.IsSeparating) →
      Nonempty (cIv g H) := by
  classical
  obtain ⟨oB, hpos, hcap, iGA⟩ :=
    axp.jDV.{u}
  refine ⟨oB, hpos, hcap, ?_⟩
  intro M _ _ _ _ _ _ g H he akf hsep
  let K : axp g :=
    { epsilon := H.epsilon
      epsilon_pos := H.epsilon_pos
      bIU := H.bIU
      cgC := H.cgC
      ca8 := H.ca8
      aBZ := H.aBZ
      X := H.X
      bho := H.bho
      vP := {N | N ∈ H.vP ∧ N.center ∈ H.X}
      bCK := by
        intro x hx
        obtain ⟨N, hN, hNx⟩ := akf x hx
        refine ⟨N, ⟨hN, ?_⟩, hNx⟩
        rw [hNx]
        exact hx
      aR8 := by
        intro N hN
        exact H.aR8 N hN.1 }
  have adbU : ∀ N ∈ K.vP, N.IsSeparating := by
    intro N hN
    change N ∈ H.vP ∧ N.center ∈ H.X at hN
    exact hsep N hN.1 hN.2
  obtain ⟨D⟩ := iGA K (show K.epsilon ≤ oB from he) adbU
  refine ⟨{ region := fhY.iG D.iG, compatible := ?_ }⟩
  change D.iG.epsilon = H.epsilon
  exact D.aaX
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem aaz.ac70 :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
      [T3Space M] {g : RiemannianMetric 3 M} {epsilon : ℝ},
      ∀ (C : aaz g epsilon), epsilon ≤ oB →
      ∀ a b : ℤ, C.shape = ae6.finite a b →
        let L := epsilon⁻¹
        let N := C.b9 a
        let B := C.b9 b
        let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
        ∀ (c : ℝ), c ∈ Set.Ioo (-L / 20) (3 * L / 20) →
        ∀ (R Rh Q : d9 g), R.epsilon = epsilon →
          (Rh = R ∨ Rh = R.reverse) → Q.epsilon = epsilon →
          R.center ∈ closure (B.region 0 L) → R.center ∉ U →
          ∀ (f hN hR : aZ → ℝ),
            Continuous f → Continuous hN → Continuous hR →
            (∀ q, -(3 * L / 10) < f q ∧ f q < -(L / 5)) →
            (∀ q, -(9 * L / 10) < hN q ∧ hN q < -(4 * L / 5)) →
            (∀ q, -(L / 5) < hR q ∧ hR q < 19 * L / 20) →
            Set.range (fun q : aZ =>
              B.cO (q, 3 * L / 4)) =
              Set.range (fun q : aZ =>
                Rh.cO (q, f q)) →
            Set.range (fun q : aZ =>
              N.cO (q, hN q)) =
              Set.range (fun q : aZ => Q.cO (q, c)) →
            Set.range (fun q : aZ =>
              Rh.cO (q, hR q)) =
              Set.range (fun q : aZ => Q.cO (q, c - L / 4)) →
            (∀ (q : aZ) (s : ℝ),
              s ∈ Set.Icc (c - L / 40) (c + L / 40) →
              Q.cO (q, s) ∈ N.carrier ∧
              (N.dD (Q.cO (q, s))).2 ∈
                Set.Ioo (-(9 * L / 10)) (-(4 * L / 5)) ∧
              0 < N.scale * mvfderiv (𝓡 3)
                (fun x => (N.dD x).2) (Q.cO (q, s))
                (Q.aMA (Q.cO (q, s)))) →
            (∀ (q : aZ) (s : ℝ),
              s ∈ Set.Icc (c - 13 * L / 50) (c - 6 * L / 25) →
              Q.cO (q, s) ∈ Rh.carrier ∧
              (Rh.dD (Q.cO (q, s))).2 ∈
                Set.Ioo (-(L / 5)) (19 * L / 20) ∧
              0 < Rh.scale * mvfderiv (𝓡 3)
                (fun x => (Rh.dD x).2) (Q.cO (q, s))
                (Q.aMA (Q.cO (q, s)))) →
            let Sm : Set M := Set.range (fun q => N.cO (q, hN q))
            let Sp : Set M := Set.range (fun q : aZ =>
              B.cO (q, 3 * L / 4))
            let S2 : Set M := Set.range (fun q : aZ =>
              Q.cO (q, c - L / 4))
            let bzy : Set M := N.cO ''
              {z : e8 | -L < z.2 ∧ z.2 < hN z.1}
            let a27 : Set M := connectedComponentIn (U \ Sp)
              (B.cO ((B.dD B.center).1, 7 * L / 8))
            let K : Set M := U \ (bzy ∪ a27)
            let DR : Set M := Rh.cO ''
              {z : e8 | f z.1 < z.2 ∧ z.2 < hR z.1}
            let DQ : Set M := Q.region (c - L / 4) c
            let W : Set M := (U ∪ R.carrier) ∪ Q.carrier
            IsCompact K ∧ frontier K = Sm ∪ Sp ∧
            IsOpen DR ∧ IsConnected DR ∧ IsOpen DQ ∧ IsConnected DQ ∧
            closure DR = Rh.cO ''
              {z : e8 | f z.1 ≤ z.2 ∧ z.2 ≤ hR z.1} ∧
            closure DQ = Q.cO '' (Set.univ ×ˢ Set.Icc (c - L / 4) c) ∧
            IsCompact (closure DR) ∧ IsCompact (closure DQ) ∧
            frontier DR = Sp ∪ S2 ∧ frontier DQ = S2 ∪ Sm ∧
            K ∩ closure DR = Sp ∧ K ∩ closure DQ = Sm ∧
            closure DR ∩ closure DQ = S2 ∧
            (K ∪ closure DR) ∪ closure DQ = W ∧
            (Rh.cO ''
              {z : e8 | -L < z.2 ∧ z.2 < f z.1}) ⊆ interior K ∧
            Q.region c (c + L / 40) ⊆ interior K ∧
            Q.region (c - 13 * L / 50) (c - L / 4) ⊆ DR := by
  obtain ⟨eA, hAp, aZD, avoid⟩ :=
    aaz.adb4.{u}
  obtain ⟨eK, hKp, _, cut⟩ :=
    aaz.noH.{u}
  obtain ⟨eJ, hJp, _, initial⟩ :=
    aaz.gfP.{u}
  obtain ⟨eW, hWp, _, cNg⟩ := d9.e55.{u}
  obtain ⟨eO, hOp, _, orient⟩ :=
    d9.e56.{u}
      (η := (1 / 1000 : ℝ)) (by constructor <;> norm_num)
  refine ⟨min eA (min eK (min eJ (min eW eO))), by positivity,
    (min_le_left _ _).trans aZD, ?_⟩
  intro M _ _ _ _ _ _ g epsilon C oQ a b hshape
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let : ConnectedSpace aZ := by
    apply isConnected_iff_connectedSpace.mp
    exact isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num)
  rcases le_min_iff.mp oQ with ⟨heA, oQ⟩
  rcases le_min_iff.mp oQ with ⟨heK, oQ⟩
  rcases le_min_iff.mp oQ with ⟨heJ, oQ⟩
  rcases le_min_iff.mp oQ with ⟨heW, heO⟩
  let L : ℝ := epsilon⁻¹
  let N := C.b9 a
  let B := C.b9 b
  let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
  dsimp only
  intro c hshift R Rh Q heR hRh heQ hy hout f hN hR hf hhN hhR bf bN bR gSp gSm gS2 cjJ cjK
  let Sm : Set M := range (fun q => N.cO (q, hN q))
  let Sp : Set M := range (fun q : aZ => B.cO (q, 3 * L / 4))
  let S2 : Set M := range (fun q : aZ => Q.cO (q, c - L / 4))
  let bzy : Set M := N.cO '' {z | -L < z.2 ∧ z.2 < hN z.1}
  let a27 : Set M := connectedComponentIn (U \ Sp)
    (B.cO ((B.dD B.center).1, 7 * L / 8))
  let K : Set M := U \ (bzy ∪ a27)
  let DR : Set M := Rh.cO '' {z | f z.1 < z.2 ∧ z.2 < hR z.1}
  let DQ : Set M := Q.region (c - L / 4) c
  let W : Set M := (U ∪ R.carrier) ∪ Q.carrier
  let height (A : d9 g) (x : M) := (A.dD x).2
  let cross (A D : d9 g) (x : M) := D.scale * mvfderiv (𝓡 3)
    (fun y => (D.dD y).2) x (A.aMA x)
  let F : M → ℝ := fun x => if x ∈ N.carrier then height N x else L
  change IsCompact K ∧ frontier K = Sm ∪ Sp ∧ _
  have aaD (i : ℤ) : i ∈ C.shape.active ↔ i ∈ Icc a b := by rw [hshape]; rfl
  have hab : a ≤ b := by
    obtain ⟨i, hi⟩ := C.aBj
    exact ((aaD i).mp hi).1.trans ((aaD i).mp hi).2
  have ha := (aaD a).mpr ⟨le_rfl, hab⟩
  have hb := (aaD b).mpr ⟨hab, le_rfl⟩
  have heN : N.epsilon = epsilon := C.aaX a ha
  have heB : B.epsilon = epsilon := C.aaX b hb
  have noJ : Rh.epsilon = epsilon ∧ Rh.center = R.center ∧ Rh.carrier = R.carrier := by
    rcases hRh with rfl | rfl <;> exact ⟨heR, rfl, rfl⟩
  rcases noJ with ⟨amY, ekI, eFb⟩
  have hL : 0 < L := inv_pos.mpr (heR ▸ R.epsilon_pos)
  have j8 : c ∈ Ioo (-L) L := by
    constructor <;> linarith only [hL, hshift.1, hshift.2]
  have aiw : c - L / 4 ∈ Ioo (-L) L := by
    constructor <;> linarith only [hL, hshift.1, hshift.2]
  have dom (A : d9 g) (he : A.epsilon = epsilon)
      {z : e8} (hz : z.2 ∈ Ioo (-L) L) : z ∈ A.acG :=
    ⟨mem_univ _, by simpa only [he] using hz⟩
  have coord (A : d9 g) (he : A.epsilon = epsilon) {x : M}
      (hx : x ∈ A.carrier) : height A x ∈ Ioo (-L) L := by
    simpa only [he] using (A.aa3 x hx).2
  have point (A : d9 g) (he : A.epsilon = epsilon)
      (q : aZ) {s : ℝ} (hs : s ∈ Ioo (-L) L) :
      A.cO (q, s) ∈ A.carrier ∧ height A (A.cO (q, s)) = s :=
    ⟨A.acj (dom A he hs),
      congrArg Prod.snd (A.aib (dom A he hs))⟩
  have hNU : N.carrier ⊆ U := fun _ hx => mem_iUnion₂.mpr ⟨a, ha, hx⟩
  have hBU : B.carrier ⊆ U := fun _ hx => mem_iUnion₂.mpr ⟨b, hb, hx⟩
  have bfg (q : aZ) : f q < hR q := (bf q).2.trans (bR q).1
  have cXq (q : aZ) : f q ∈ Ioo (-L) L := by
    constructor <;> linarith only [hL, (bf q).1, (bf q).2]
  have i5O (q : aZ) : hN q ∈ Ioo (-L) L := by
    constructor <;> linarith only [hL, (bN q).1, (bN q).2]
  have dKM (q : aZ) : hR q ∈ Ioo (-L) L := by
    constructor <;> linarith only [hL, (bR q).1, (bR q).2]
  have ekJ (A : d9 g) (he : A.epsilon = epsilon)
      (h : aZ → ℝ) (hd : ∀ q, h q ∈ Ioo (-L) L) (x : M) :
      x ∈ range (fun q => A.cO (q, h q)) ↔
        x ∈ A.carrier ∧ height A x = h (A.dD x).1 := by
    constructor
    · rintro ⟨q, rfl⟩
      refine ⟨(point A he q (hd q)).1, ?_⟩
      dsimp only [height]
      rw [A.aib (dom A he (hd q))]
    · rintro ⟨hx, hs⟩
      refine ⟨(A.dD x).1, ?_⟩
      change A.cO ((A.dD x).1,
        h (A.dD x).1) = x
      dsimp only [height] at hs
      rw [← hs]
      exact A.an7 hx
  have i5P (A : d9 g) (he : A.epsilon = epsilon)
      {c d : ℝ} (hc : -L ≤ c) (hd : d ≤ L) :
      A.region c d = A.cO '' {z : e8 | c < z.2 ∧ z.2 < d} := by
    ext x
    constructor
    · rintro ⟨hx, hs⟩
      exact ⟨A.dD x, hs, A.an7 hx⟩
    · rintro ⟨z, hz, rfl⟩
      have aa9 : z.2 ∈ Ioo (-L) L :=
        ⟨hc.trans_lt hz.1, hz.2.trans_le hd⟩
      have hp := point A he z.1 aa9
      refine ⟨hp.1, ?_⟩
      change c < z.2 ∧ z.2 < d at hz
      simpa only [A.aib (dom A he aa9)] using hz
  have gf5 (A : d9 g) (l r : aZ → ℝ)
      (hl : Continuous l) (hr : Continuous r) (hlt : ∀ q, l q < r q)
      (hdom : {z : e8 | l z.1 < z.2 ∧ z.2 < r z.1} ⊆ A.acG) :
      IsOpen (A.cO '' {z | l z.1 < z.2 ∧ z.2 < r z.1}) ∧
      IsConnected (A.cO '' {z | l z.1 < z.2 ∧ z.2 < r z.1}) :=
    ⟨A.aMz.isOpen_image_of_subset_source
      ((isOpen_lt (hl.comp continuous_fst) continuous_snd).inter
        (isOpen_lt continuous_snd (hr.comp continuous_fst))) hdom,
      (bW2 hl hr hlt).image A.cO
        (A.acz.continuousOn.mono hdom)⟩
  have i5Q (A : d9 g) (he : A.epsilon = epsilon)
      {c d : ℝ} (hc : -L ≤ c) (hd : d ≤ L) (hcd : c < d) : IsConnected (A.region c d) := by
    rw [i5P A he hc hd]
    exact (gf5 A (fun _ => c) (fun _ => d) continuous_const continuous_const
      (fun _ => hcd) (fun _ hz => dom A he ⟨hc.trans_lt hz.1, hz.2.trans_le hd⟩)).2
  obtain ⟨hUopen, _, _, _, _, _, hKcompact, hKU, bSL, cN5,
      aUt, adb5, hKN, noK, hKB, noL⟩ := cut C hshape heK hN hhN bN
  change IsCompact K at hKcompact
  change closure (interior K) = K at bSL
  change interior K = K \ (Sm ∪ Sp) at cN5
  change frontier K = Sm ∪ Sp at aUt
  have aB9 := hKcompact.isClosed
  have gf6 : Sm ⊆ K := fun _ hx =>
    aB9.closure_eq ▸ frontier_subset_closure (aUt.symm ▸ Or.inl hx)
  have dKN : Sp ⊆ K := fun _ hx =>
    aB9.closure_eq ▸ frontier_subset_closure (aUt.symm ▸ Or.inr hx)
  have hJ := initial C heJ a b hshape Rh amY
    (by rw [ekI]; exact hy) (by rw [ekI]; exact hout) f bf gSp
  change (∀ q, 7 * L / 10 < F (B.cO (q, 3 * L / 4))) ∧ _ at hJ
  have noM (x : M) (hx : x ∈ Sp) : 7 * L / 10 < F x := by
    obtain ⟨q, rfl⟩ := hx
    exact hJ.1 q
  have dSu (x : M) (hx : x ∈ Sm) : F x < -(4 * L / 5) := by
    obtain ⟨hxN, hs⟩ := (ekJ N heN hN i5O x).mp hx
    simpa only [F, if_pos hxN, hs] using (bN (N.dD x).1).2
  have i5R := avoid C heA a b hshape c hshift Rh Q amY heQ
    (by rw [ekI]; exact hy) (by rw [ekI]; exact hout) f hN hR bf bN bR gSp gSm gS2
    (fun q => (cjJ q c (by constructor <;> linarith only [hL])).2.2)
    (fun q => (cjK q (c - L / 4) (by constructor <;> linarith only [hL])).2.2)
  have i5S := Rh.aMz.kwU f hR hf hhR bfg
    (c := -(3 * L / 10)) (d := 19 * L / 20)
    (fun q => ⟨(bf q).1.le, (bR q).2.le⟩)
    (fun z hz => dom Rh amY ⟨(cXq z.1).1.trans_le hz.1, hz.2.trans_lt (dKM z.1).2⟩)
  change IsOpen DR ∧ IsConnected DR ∧ closure DR = _ ∧ IsCompact (closure DR) ∧ _ at i5S
  rcases i5S with ⟨ekK, gf7, i5T, gf8, diH⟩
  change frontier DR =
    range (fun q => Rh.cO (q, f q)) ∪
      range (fun q => Rh.cO (q, hR q)) at diH
  rw [← gSp, gS2] at diH
  have noN := i5P Q heQ (c := c - L / 4) (d := c)
    aiw.1.le j8.2.le
  have gf9 := Q.aMz.kwU
    (fun _ => c - L / 4) (fun _ => c) continuous_const continuous_const
    (fun _ => by linarith only [hL])
    (c := c - L / 4) (d := c) (fun _ => ⟨le_rfl, le_rfl⟩)
    (fun z hz => dom Q heQ ⟨aiw.1.trans_le hz.1, hz.2.trans_lt j8.2⟩)
  change
    IsOpen (Q.cO '' {z : e8 | c - L / 4 < z.2 ∧ z.2 < c}) ∧
      IsConnected (Q.cO '' {z : e8 | c - L / 4 < z.2 ∧ z.2 < c}) ∧
        closure (Q.cO '' {z : e8 |
          c - L / 4 < z.2 ∧ z.2 < c}) =
            Q.cO '' {z : e8 | c - L / 4 ≤ z.2 ∧ z.2 ≤ c} ∧
          IsCompact (closure (Q.cO '' {z : e8 |
            c - L / 4 < z.2 ∧ z.2 < c})) ∧
            frontier (Q.cO '' {z : e8 |
              c - L / 4 < z.2 ∧ z.2 < c}) =
              range (fun q => Q.cO (q, c - L / 4)) ∪
                range (fun q => Q.cO (q, c)) at gf9
  rw [← noN] at gf9
  rcases gf9 with ⟨e6k, i5U, i5V, gga, dKO⟩
  have noO : {z : e8 | c - L / 4 ≤ z.2 ∧ z.2 ≤ c} =
      (univ : Set aZ) ×ˢ Icc (c - L / 4) c := by
    ext z
    simp
  rw [noO] at i5V
  have ggb : closure DQ = Q.cO '' (univ ×ˢ Icc (c - L / 4) c) := by
    exact i5V
  change frontier DQ = S2 ∪ _ at dKO
  rw [← gSm] at dKO
  have i5W (x : M) : x ∈ Sp ↔
      x ∈ Rh.carrier ∧ height Rh x = f (Rh.dD x).1 := by
    change x ∈ range (fun q => B.cO (q, 3 * L / 4)) ↔ _
    rw [gSp]; exact ekJ Rh amY f cXq x
  have smQ (x : M) : x ∈ Sm ↔ x ∈ Q.carrier ∧ height Q x = c := by
    change x ∈ range (fun q => N.cO (q, hN q)) ↔ _
    rw [gSm]
    exact ekJ Q heQ (fun _ => c) (fun _ => j8) x
  have s2Q (x : M) : x ∈ S2 ↔ x ∈ Q.carrier ∧ height Q x = c - L / 4 :=
    ekJ Q heQ (fun _ => c - L / 4) (fun _ => aiw) x
  have small (A : d9 g) (he : A.epsilon = epsilon) {e : ℝ}
      (h : epsilon ≤ e) : A.epsilon ≤ e := by rw [he]; exact h
  let line (A D : d9 g) (heA : A.epsilon = epsilon)
      (heD : D.epsilon = epsilon) := cNg A D (small A heA heW) (heD.trans heA.symm)
  have cNh (A D : d9 g) (heA : A.epsilon = epsilon)
      (heD : D.epsilon = epsilon) (x : M) (hxA : x ∈ A.carrier) (hxD : x ∈ D.carrier) :
      ∃ sigma : ℝ, (sigma = 1 ∨ sigma = -1) ∧ 0 < sigma * cross A D x := by
    obtain ⟨sigma, oO, hc⟩ := orient A D (small A heA heO) (small D heD heO)
      {A.dD x} isPreconnected_singleton (by
        intro z hz; rw [mem_singleton_iff.mp hz]
        refine ⟨A.aa3 x hxA, ?_⟩
        change A.cO (A.dD x) ∈ D.carrier
        rw [A.an7 hxA]; exact hxD)
    have h := hc (A.dD x) (mem_singleton _)
    rw [A.an7 hxA] at h
    have hh : |1 - sigma * cross A D x| < (1 / 1000 : ℝ) := by
      simpa only [cross, mul_assoc] using h
    exact ⟨sigma, oO, by linarith only [(abs_lt.mp hh).2]⟩
  have step (A D : d9 g) (heA : A.epsilon = epsilon)
      (heD : D.epsilon = epsilon) (q : aZ) (s t : ℝ)
      (hs : s ∈ Ioo (-L) L) (ht : t ∈ Ioo (-L) L)
      (hx : A.cO (q, s) ∈ D.carrier)
      (hp : 0 < cross A D (A.cO (q, s)))
      (hv : height D (A.cO (q, s)) ∈ Ioo (-(9 * L / 10)) (19 * L / 20))
      (hlen : |t - s| ≤ L / 100) :
      A.cO (q, t) ∈ D.carrier ∧
        |height D (A.cO (q, t)) - height D (A.cO (q, s)) -
          (t - s)| ≤ (1 / 100 : ℝ) * |t - s| := by
    have h := line A D heA heD q s t 1 (-(23 * L / 25)) (97 * L / 100)
      (by simpa only [heA] using hs) (by simpa only [heA] using ht) (Or.inl rfl) hx
      (by simpa only [one_mul] using hp)
      (by rw [heD]; change -L < _; linarith only [hL])
      (by rw [heD]; change _ < L; linarith only [hL]) (by
        intro u hu
        have habs := (abs_sub_left_of_mem_uIcc hu).trans hlen
        change -(23 * L / 25) ≤ height D (A.cO (q, s)) +
            1 * (u - s) - (1 / 100 : ℝ) * |u - s| ∧
          height D (A.cO (q, s)) + 1 * (u - s) +
            (1 / 100 : ℝ) * |u - s| ≤ 97 * L / 100
        rw [one_mul]
        constructor <;> linarith only [hv.1, hv.2, habs,
          le_abs_self (u - s), neg_abs_le (u - s), hL])
    exact ⟨(h t right_mem_uIcc).1, by simpa only [one_mul] using
      (h                               t right_mem_uIcc).2.2.1⟩
  have stay {A D : Set M} (hA : IsPreconnected A) (hD : IsOpen D)
      (kO : ∀ x ∈ A, x ∉ frontier D) (nZ : (A ∩ D).Nonempty) : A ⊆ D := by
    apply hA.subset_of_closure_inter_subset hD nZ
    rintro x ⟨hx, hAx⟩
    by_contra hn
    exact kO x hAx (by rw [hD.frontier_eq]; exact ⟨hx, hn⟩)
  have ggc {D : Set M} (hD : IsOpen D) {x : M} (hx : x ∈ D) :
      x ∉ frontier D := fun hf => (hD.frontier_eq ▸ hf).2 hx
  have dKP (x : M) (hx : x ∈ DR) : x ∉ Sm ∧ x ∉ Sp ∧ x ∉ S2 :=
    ⟨fun hm => disjoint_left.mp i5R.1 hx hm,
      fun hp => ggc ekK hx (diH.symm ▸ Or.inl hp),
      fun h2 => ggc ekK hx (diH.symm ▸ Or.inr h2)⟩
  have e6n (x : M) (hx : x ∈ closure DQ) : x ∉ Sp := by
    rw [ggb] at hx
    exact fun hp => disjoint_left.mp i5R.2 hx hp
  have noP (x : M) (hx : x ∈ DR) : x ∉ frontier K := by
    rw [aUt]; exact fun h => h.elim (dKP x hx).1 (dKP x hx).2.1
  have noQ (x : M) (hx : x ∈ DQ) : x ∉ frontier K := by
    rw [aUt]
    exact fun h => h.elim
      (fun hm => ggc e6k hx (dKO.symm ▸ Or.inr hm))
      (e6n x (subset_closure hx))
  let qc := (Rh.dD Rh.center).1
  let v := f qc
  have cUr : v ∈ Ioo (-L) L := cXq qc
  have cXr : Rh.cO (qc, v) ∈ Sp := by
    change Rh.cO (qc, f qc) ∈ range (fun q => B.cO (q, 3 * L / 4))
    rw [gSp]; exact mem_range_self qc
  have hxB : Rh.cO (qc, v) ∈ B.carrier ∧
      height B (Rh.cO (qc, v)) = 3 * L / 4 :=
    (ekJ B heB (fun _ => 3 * L / 4)
      (fun _ => by constructor <;> linarith only [hL]) _).mp cXr
  have mo : 0 < cross Rh B (Rh.cO (qc, v)) := by
    obtain ⟨sigma, oO, hp⟩ := cNh Rh B amY heB _
      (point Rh amY qc cUr).1 hxB.1
    rcases oO with rfl | rfl
    · simpa only [one_mul] using hp
    · have h := line Rh B amY heB qc v 0 (-1) (2 * L / 5) (4 * L / 5)
        (by simpa only [amY] using cUr)
        (by rw [amY]; constructor <;> linarith only [hL])
        (Or.inr rfl) hxB.1 hp
        (by rw [heB]; change -L < _; linarith only [hL])
        (by rw [heB]; change _ < L; linarith only [hL]) (by
          intro t ht
          rw [uIcc_of_le (show v ≤ 0 by linarith only [(bf qc).2, hL])] at ht
          change 2 * L / 5 ≤ height B (Rh.cO (qc, v)) +
              (-1) * (t - v) - (1 / 100 : ℝ) * |t - v| ∧
            height B (Rh.cO (qc, v)) + (-1) * (t - v) +
              (1 / 100 : ℝ) * |t - v| ≤ 4 * L / 5
          rw [hxB.2, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          dsimp only [v] at ht ⊢
          constructor <;> linarith only [hL, (bf qc).1, ht.1, ht.2])
      have hc := (Rh.aDr Rh.center).mp Rh.aay
      have hz : Rh.cO (qc, 0) = Rh.center := by
        change Rh.cO ((Rh.dD Rh.center).1, 0) = Rh.center
        rw [← hc.2]; exact Rh.an7 hc.1
      have hcU := hBU (h 0 right_mem_uIcc).1
      rw [hz, ekI] at hcU
      exact (hout hcU).elim
  have anchor (t : ℝ) (ht : t ∈ Ioo (-L) L) (hlen : |t - v| ≤ L / 100) :=
    step Rh B amY heB qc v t cUr ht hxB.1 mo
      (by rw [hxB.2]; constructor <;> linarith only [hL]) hlen
  have nW := anchor (v - L / 100)
    (by dsimp only [v]; constructor <;> linarith only [hL, (bf qc).1, (bf qc).2])
    (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity : 0 < L / 100)])
  have ggd := nW.2
  rw [hxB.2, sub_sub_cancel_left, abs_neg,
    abs_of_pos (by positivity : 0 < L / 100)] at ggd
  have noR : height B (Rh.cO (qc, v - L / 100)) ∈
      Ioo (5 * L / 8) (3 * L / 4) := by
    constructor <;> linarith only [hL, (abs_le.mp ggd).1, (abs_le.mp ggd).2]
  have gPE : Rh.cO (qc, v - L / 100) ∈ interior K := by
    have hm : Rh.cO (qc, v - L / 100) ∈ B.region (5 * L / 8) (3 * L / 4) :=
      ⟨nW.1, noR⟩
    exact (noL.symm ▸ hm).1
  let delta := min (L / 100) ((hR qc - v) / 2)
  have akF : 0 < delta := lt_min (by positivity)
    (by dsimp only [v]; linarith only [bfg qc])
  have bOo : delta ≤ L / 100 := min_le_left _ _
  have hdh : delta ≤ (hR qc - v) / 2 := min_le_right _ _
  have tW := anchor (v + delta)
    (by constructor <;> linarith only [cUr.1, akF, hdh, (dKM qc).2])
    (by rw [add_sub_cancel_left, abs_of_pos akF]; exact bOo)
  have gge := tW.2
  rw [hxB.2, add_sub_cancel_left, abs_of_pos akF] at gge
  have ggf : height B (Rh.cO (qc, v + delta)) ∈ Ioo (3 * L / 4) L := by
    constructor <;> linarith only [hL, akF, bOo,
      (abs_le.mp gge).1, (abs_le.mp gge).2]
  have noS : Rh.cO (qc, v + delta) ∈ DR := by
    refine ⟨(qc, v + delta), ?_, rfl⟩
    change f qc < v + delta ∧ v + delta < hR qc
    dsimp only [v] at akF hdh ⊢; constructor <;> linarith only [akF, hdh, bfg qc]
  have noT : Rh.cO (qc, v + delta) ∉ K := by
    intro hk
    have hm : Rh.cO (qc, v + delta) ∈ K ∩ B.region (5 * L / 8) L :=
      ⟨hk, tW.1, by constructor <;> linarith only [hL, ggf.1, ggf.2]⟩
    rw [hKB] at hm
    obtain ⟨⟨q, s⟩, ⟨_, bkN, btx⟩, heq⟩ := hm
    have hv := (point B heB q
      ⟨by nlinarith [hL, bkN], by nlinarith [hL, btx]⟩).2
    have hv' : height B (Rh.cO (qc, v + delta)) = s := by
      calc
        height B (Rh.cO (qc, v + delta)) = height B (B.cO (q, s)) :=
          congrArg (fun x : M => height B x) heq.symm
        _ = s := hv
    linarith only [hv', btx, ggf.1]
  have i5X : DR ⊆ Kᶜ := stay gf7.2 aB9.isOpen_compl
    (fun x hx => by rw [frontier_compl]; exact noP x hx)
    ⟨_, noS, noT⟩
  obtain ⟨cDw, _, hmin⟩ := isCompact_univ.exists_isMinOn
    (Set.univ_nonempty : (univ : Set aZ).Nonempty) hhN.continuousOn
  obtain ⟨dWM, _, hmax⟩ := isCompact_univ.exists_isMaxOn
    (Set.univ_nonempty : (univ : Set aZ).Nonempty) hhN.continuousOn
  have rQA (q : aZ) : ∃ p : aZ,
      height N (Q.cO (p, c)) = hN q := by
    have hm : N.cO (q, hN q) ∈ range (fun p => Q.cO (p, c)) := by
      rw [← gSm]; exact mem_range_self q
    obtain ⟨p, hp⟩ := hm
    refine ⟨p, ?_⟩
    calc
      height N (Q.cO (p, c)) = height N (N.cO (q, hN q)) :=
        congrArg (fun x : M => height N x) hp
      _ = hN q := (point N heN q (i5O q)).2
  obtain ⟨pmin, hpmin⟩ := rQA cDw
  obtain ⟨cqi, diI⟩ := rQA dWM
  have rQB (p q : aZ) (heq : height N (Q.cO (p, c)) = hN q)
      (t : ℝ) (ht : t ∈ Ioo (-L) L) (hlen : |t - c| ≤ L / 100) :=
    step Q N heQ heN p c t j8 ht
      (cjJ p c (by constructor <;> linarith only [hL])).1
      (cjJ p c (by constructor <;> linarith only [hL])).2.2
      (by rw [heq]; exact ⟨(bN q).1, by linarith only [(bN q).2, hL]⟩) hlen
  have hn := rQB pmin cDw hpmin (c - L / 100)
    (by constructor <;> linarith only [hL, hshift.1, hshift.2])
    (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity : 0 < L / 100)])
  have i5Y := hn.2
  rw [hpmin, sub_sub_cancel_left, abs_neg,
    abs_of_pos (by positivity : 0 < L / 100)] at i5Y
  have hnlt : height N (Q.cO (pmin, c - L / 100)) <
      hN (N.dD (Q.cO (pmin, c - L / 100))).1 := by
    have hm := hmin
      (mem_univ (N.dD (Q.cO (pmin, c - L / 100))).1)
    have j4 := (abs_le.mp i5Y).2
    norm_num at j4
    have hdec : height N (Q.cO (pmin, c - L / 100)) < hN cDw := by
      linarith only [hL, j4]
    exact hdec.trans_le hm
  have noU : Q.cO (pmin, c - L / 100) ∈ DQ := by
    have hp := point Q heQ pmin (s := c - L / 100)
      (by constructor <;> linarith only [hL, hshift.1, hshift.2])
    have hp2 := hp.2
    change (Q.dD (Q.cO (pmin, c - L / 100))).2 =
      c - L / 100 at hp2
    exact ⟨hp.1, by rw [hp2]; constructor <;> linarith only [hL]⟩
  have noV : DQ ⊆ Kᶜ := by
    apply stay i5U.2 aB9.isOpen_compl
      (fun x hx => by rw [frontier_compl]; exact noQ x hx)
    refine ⟨_, noU, fun hk => hk.2 (Or.inl ?_)⟩
    exact ⟨N.dD _, ⟨(coord N heN hn.1).1, hnlt⟩,
      N.an7 hn.1⟩
  have ekL : closure DR = DR ∪ (Sp ∪ S2) := by
    rw [closure_eq_self_union_frontier, diH]
  have ekM : closure DQ = DQ ∪ (S2 ∪ Sm) := by
    rw [closure_eq_self_union_frontier, dKO]
  have eFg : Sp ⊆ closure DR := fun _ hx => ekL.symm ▸ Or.inr (Or.inl hx)
  have e6o : S2 ⊆ closure DR ∩ closure DQ := fun _ hx =>
    ⟨ekL.symm ▸ Or.inr (Or.inr hx), ekM.symm ▸ Or.inr (Or.inl hx)⟩
  have ggh : Sm ⊆ closure DQ := fun _ hx => ekM.symm ▸ Or.inr (Or.inr hx)
  have noW (x : M) (hx : x ∈ S2) : x ∉ Sm := by
    intro hm; have h1 := (smQ x).mp hm; have h2 := (s2Q x).mp hx
    linarith only [hL, h1.2, h2.2]
  have i5Z (x : M) (hx : x ∈ S2) : x ∉ K := by
    intro hk
    have hi : x ∈ interior K := by
      rw [cN5]; exact ⟨hk, fun h => h.elim (noW x hx) (e6n x (e6o hx).2)⟩
    obtain ⟨y, hyi, hyd⟩ := mem_closure_iff.mp (e6o hx).1 (interior K) isOpen_interior hi
    exact i5X hyd (interior_subset hyi)
  have hKR : K ∩ closure DR = Sp := by
    rw [ekL]; ext x
    constructor
    · rintro ⟨hk, hd | hp | h2⟩
      · exact (i5X hd hk).elim
      · exact hp
      · exact (i5Z x h2 hk).elim
    · exact fun hp => ⟨dKN hp, Or.inr (Or.inl hp)⟩
  have hKQ : K ∩ closure DQ = Sm := by
    rw [ekM]; ext x
    constructor
    · rintro ⟨hk, hd | h2 | hm⟩
      · exact (noV hd hk).elim
      · exact (i5Z x h2 hk).elim
      · exact hm
    · exact fun hm => ⟨gf6 hm, Or.inr (Or.inr hm)⟩
  have noX : Disjoint DR DQ := by
    apply disjoint_left.mpr
    intro x hxr hxq
    have hs : DR ⊆ DQ := stay gf7.2 e6k (fun y hy => by
      rw [dKO]; exact fun h => h.elim (dKP y hy).2.2 (dKP y hy).1) ⟨x, hxr, hxq⟩
    exact e6n _ (closure_mono hs (eFg cXr)) cXr
  have hRQ : closure DR ∩ closure DQ = S2 := by
    rw [ekL]; ext x
    constructor
    · rintro ⟨hd | hp | h2, hq⟩
      · rw [ekM] at hq
        exact (hq.elim (fun h => disjoint_left.mp noX hd h)
          (fun h => h.elim (dKP x hd).2.2 (dKP x hd).1)).elim
      · exact (e6n x hq hp).elim
      · exact h2
    · exact fun hx => ⟨Or.inr (Or.inr hx), (e6o hx).2⟩
  let E : Set M := Rh.cO '' {z : e8 | -L < z.2 ∧ z.2 < f z.1}
  have diJ : IsConnected E := (gf5 Rh (fun _ => -L) f continuous_const hf
    (fun q => (cXq q).1) (fun z hz => dom Rh amY ⟨hz.1, hz.2.trans (cXq z.1).2⟩)).2
  have g03 (x : M) (hx : x ∈ E) : x ∉ frontier K := by
    obtain ⟨⟨q, s⟩, hs, rfl⟩ := hx
    have hj := hJ.2 q s hs.1 (by linarith only [hs.2, (bf q).2, hL])
    rw [aUt]
    rintro (hm | hp)
    · have hlo := dSu _ hm; linarith only [hlo, hj.2, hL]
    · have heq := ((i5W _).mp hp).2
      dsimp only [height] at heq
      rw [Rh.aib
        (dom Rh amY ⟨hs.1, hs.2.trans (cXq q).2⟩)] at heq
      exact (ne_of_lt hs.2) heq
  have hEK : E ⊆ interior K := stay diJ.2 isOpen_interior
    (fun x hx hf => g03 x hx (frontier_interior_subset hf))
    ⟨_, ⟨(qc, v - L / 100), by dsimp only [v]; constructor <;>
      linarith only [hL, (bf qc).1], rfl⟩, gPE⟩
  have hp := rQB cqi dWM diI (c + L / 100)
    (by constructor <;> linarith only [hL, hshift.1, hshift.2])
    (by rw [add_sub_cancel_left, abs_of_pos (by positivity : 0 < L / 100)])
  have eW8 := hp.2
  rw [diI, add_sub_cancel_left, abs_of_pos (by positivity : 0 < L / 100)] at eW8
  have dao : hN (N.dD (Q.cO (cqi, c + L / 100))).1 <
      height N (Q.cO (cqi, c + L / 100)) := by
    have hm := hmax (mem_univ (N.dD (Q.cO (cqi, c + L / 100))).1)
    have jG := (abs_le.mp eW8).1
    norm_num at jG
    have hinc : hN dWM < height N (Q.cO (cqi, c + L / 100)) := by
      linarith only [hL, jG]
    exact hm.trans_lt hinc
  have eBZ : height N (Q.cO (cqi, c + L / 100)) < -L / 2 := by
    linarith only [hL, (bN dWM).2, (abs_le.mp eW8).2]
  have hpK : Q.cO (cqi, c + L / 100) ∈ interior K := by
    have hm : Q.cO (cqi, c + L / 100) ∈ N.cO ''
        {z : e8 | -L < z.2 ∧ hN z.1 < z.2 ∧ z.2 < -L / 2} :=
      ⟨N.dD _, ⟨(coord N heN hp.1).1, dao, eBZ⟩,
        N.an7 hp.1⟩
    exact (noK.symm ▸ hm).1
  have i50 : Q.region c (c + L / 40) ⊆ interior K := by
    apply stay (i5Q Q heQ (c := c) (d := c + L / 40)
      j8.1.le (by linarith only [hL, hshift.2])
      (by linarith only [hL])).2 isOpen_interior
    · intro x hx cW
      have hfK := frontier_interior_subset cW
      rw [aUt] at hfK
      have sW := cjJ (Q.dD x).1 (height Q x)
        ⟨by linarith only [hx.2.1, hL], hx.2.2.le⟩
      have heq : Q.cO ((Q.dD x).1, height Q x) = x :=
        Q.an7 hx.1
      rw [heq] at sW
      rcases hfK with hm | hs
      · exact (ne_of_gt hx.2.1) ((smQ x).mp hm).2
      · have hv := noM x hs
        change 7 * L / 10 < (if x ∈ N.carrier then height N x else L) at hv
        rw [if_pos sW.1] at hv
        linarith only [hv, sW.2.1.2, hL]
    · have hpt := point Q heQ cqi (s := c + L / 100)
        (by constructor <;> linarith only [hL, hshift.1, hshift.2])
      have ekN := hpt.2
      change (Q.dD (Q.cO (cqi, c + L / 100))).2 =
        c + L / 100 at ekN
      exact ⟨_, ⟨hpt.1, by rw [ekN]; constructor <;> linarith only [hL]⟩, hpK⟩
  obtain ⟨cdM, _, bhb⟩ := isCompact_univ.exists_isMinOn
    (Set.univ_nonempty : (univ : Set aZ).Nonempty) hhR.continuousOn
  have hm2 : Rh.cO (cdM, hR cdM) ∈
      range (fun p : aZ => Q.cO (p, c - L / 4)) := by
    rw [← gS2]; exact mem_range_self cdM
  obtain ⟨b3Z, i51⟩ := hm2
  change Q.cO (b3Z, c - L / 4) = Rh.cO (cdM, hR cdM) at i51
  have b0I : height Rh (Q.cO (b3Z, c - L / 4)) = hR cdM := by
    rw [i51]; exact (point Rh amY cdM (dKM cdM)).2
  have i52 : 0 < L / 200 := by positivity
  have hm := step Q Rh heQ amY b3Z (c - L / 4) (c - L / 4 - L / 200)
    aiw (by constructor <;> linarith only [hL, hshift.1, hshift.2])
    (cjK b3Z (c - L / 4) (by constructor <;> linarith only [hL])).1
    (cjK b3Z (c - L / 4) (by constructor <;> linarith only [hL])).2.2
    (by rw [b0I]; exact ⟨by linarith only [(bR cdM).1, hL], (bR cdM).2⟩)
    (by
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos i52]
      linarith only [hL])
  have i53 := hm.2
  rw [b0I, sub_sub_cancel_left, abs_neg, abs_of_pos i52] at i53
  have noY : Q.cO (b3Z, c - L / 4 - L / 200) ∈ DR := by
    have aq1 := cjK b3Z (c - L / 4 - L / 200) (by constructor <;> linarith only [hL])
    refine ⟨Rh.dD _, ⟨?_, ?_⟩, Rh.an7 hm.1⟩
    · linarith only [(bf (Rh.dD
        (Q.cO (b3Z, c - L / 4 - L / 200))).1).2, aq1.2.1.1]
    · have hmin' := bhb (mem_univ (Rh.dD
        (Q.cO (b3Z, c - L / 4 - L / 200))).1)
      have j4 := (abs_le.mp i53).2
      norm_num at j4
      have hdec : height Rh (Q.cO (b3Z, c - L / 4 - L / 200)) < hR cdM := by
        linarith only [hL, j4]
      exact hdec.trans_le hmin'
  have i54 : Q.region (c - 13 * L / 50) (c - L / 4) ⊆ DR := by
    apply stay (i5Q Q heQ (c := c - 13 * L / 50) (d := c - L / 4)
      (by linarith only [hL, hshift.1]) aiw.2.le
      (by linarith only [hL])).2 ekK
    · intro x hx cW
      rw [diH] at cW
      have aq1 := cjK (Q.dD x).1 (height Q x)
        ⟨hx.2.1.le, by linarith only [hx.2.2, hL]⟩
      have heq : Q.cO ((Q.dD x).1, height Q x) = x :=
        Q.an7 hx.1
      rw [heq] at aq1
      rcases cW with hs | h2
      · have hs' := ((i5W x).mp hs).2
        linarith only [aq1.2.1.1, hs', (bf (Rh.dD x).1).2]
      · exact (ne_of_lt hx.2.2) ((s2Q x).mp h2).2
    · have hpt := point Q heQ b3Z (s := c - L / 4 - L / 200)
        (by constructor <;> linarith only [hL, hshift.1, hshift.2])
      have ekN := hpt.2
      change (Q.dD
        (Q.cO (b3Z, c - L / 4 - L / 200))).2 = c - L / 4 - L / 200 at ekN
      exact ⟨_, ⟨hpt.1, by rw [ekN]; constructor <;> linarith only [hL]⟩, noY⟩
  let T : Set M := (K ∪ closure DR) ∪ closure DQ
  have hKT : K ⊆ T := fun _ hx => Or.inl (Or.inl hx)
  have hRT : closure DR ⊆ T := fun _ hx => Or.inl (Or.inr hx)
  have hQT : closure DQ ⊆ T := fun _ hx => Or.inr hx
  have cAK : IsClosed T := ((hKcompact.union gf8).union gga).isClosed
  have i55 (x : M) (hx : x ∈ Sp) : T ∈ 𝓝 x := by
    let A : Set M := Rh.cO '' {z : e8 | -L < z.2 ∧ z.2 < hR z.1}
    have hAopen : IsOpen A := (gf5 Rh (fun _ => -L) hR continuous_const hhR
      (fun q => (dKM q).1) (fun z hz => dom Rh amY ⟨hz.1, hz.2.trans (dKM z.1).2⟩)).1
    have hAx : x ∈ A := by
      have hxg : x ∈ range (fun q => Rh.cO (q, f q)) := gSp ▸ hx
      obtain ⟨q, rfl⟩ := hxg
      exact ⟨(q, f q), ⟨(cXq q).1, bfg q⟩, rfl⟩
    apply Filter.mem_of_superset (hAopen.mem_nhds hAx)
    rintro y ⟨⟨q, s⟩, hs, rfl⟩
    rcases lt_trichotomy s (f q) with hlt | heq | hgt
    · exact hKT (interior_subset (hEK ⟨(q, s), ⟨hs.1, hlt⟩, rfl⟩))
    · subst s
      exact hKT (dKN (by
        change Rh.cO (q, f q) ∈ range (fun q => B.cO (q, 3 * L / 4))
        rw [gSp]
        exact mem_range_self q))
    · exact hRT (subset_closure ⟨(q, s), ⟨hgt, hs.2⟩, rfl⟩)
  have i56 (x : M) (hx : x ∈ Sm) : T ∈ 𝓝 x := by
    have hxq := (smQ x).mp hx
    have hxq' : (Q.dD x).2 = c := hxq.2
    have aYU : x ∈ Q.region (c - L / 40) (c + L / 40) :=
      ⟨hxq.1, by rw [hxq']; constructor <;> linarith only [hL]⟩
    apply Filter.mem_of_superset ((Q.a5F _ _).mem_nhds aYU)
    intro y hy
    rcases lt_trichotomy (height Q y) c with hlt | heq | hgt
    · exact hQT (subset_closure ⟨hy.1, by constructor <;> linarith only [hy.2.1, hlt, hL]⟩)
    · exact hKT (gf6 ((smQ y).mpr ⟨hy.1, heq⟩))
    · exact hKT (interior_subset (i50 ⟨hy.1, hgt, hy.2.2⟩))
  have i57 (x : M) (hx : x ∈ S2) : T ∈ 𝓝 x := by
    have hxq := (s2Q x).mp hx
    have hxq' : (Q.dD x).2 = c - L / 4 := hxq.2
    have aYU : x ∈ Q.region (c - 13 * L / 50) (c - 6 * L / 25) :=
      ⟨hxq.1, by rw [hxq']; constructor <;> linarith only [hL]⟩
    apply Filter.mem_of_superset ((Q.a5F _ _).mem_nhds aYU)
    intro y hy
    rcases lt_trichotomy (height Q y) (c - L / 4) with hlt | heq | hgt
    · exact hRT (subset_closure (i54 ⟨hy.1, hy.2.1, hlt⟩))
    · exact hQT (e6o ((s2Q y).mpr ⟨hy.1, heq⟩)).2
    · exact hQT (subset_closure ⟨hy.1, hgt, by linarith only [hy.2.2, hL]⟩)
  have b9L : IsOpen T := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    rcases hx with (hk | hr) | hq
    · by_cases hi : x ∈ interior K
      · exact Filter.mem_of_superset (isOpen_interior.mem_nhds hi)
          (fun _ hy => hKT (interior_subset hy))
      · have hfK := (mem_frontier_iff_notMem_interior hk).mpr hi
        rw [aUt] at hfK
        exact hfK.elim (i56 x) (i55 x)
    · rw [ekL] at hr
      rcases hr with hd | hs | h2
      · exact Filter.mem_of_superset (ekK.mem_nhds hd) (fun _ hy => hRT (subset_closure hy))
      · exact i55 x hs
      · exact i57 x h2
    · rw [ekM] at hq
      rcases hq with hd | h2 | hs
      · exact Filter.mem_of_superset (e6k.mem_nhds hd) (fun _ hy => hQT (subset_closure hy))
      · exact i57 x h2
      · exact i56 x hs
  have hTW : T ⊆ W := by
    rintro x ((hk | hr) | hq)
    · exact Or.inl (Or.inl (hKU hk))
    · rw [i5T] at hr
      obtain ⟨z, hz, rfl⟩ := hr
      apply Or.inl ∘ Or.inr
      rw [← eFb]
      exact Rh.acj (dom Rh amY
        ⟨(cXq z.1).1.trans_le hz.1, hz.2.trans_lt (dKM z.1).2⟩)
    · rw [ggb] at hq
      obtain ⟨z, hz, rfl⟩ := hq
      exact Or.inr (Q.acj (dom Q heQ
        ⟨aiw.1.trans_le hz.2.1, hz.2.2.trans_lt j8.2⟩))
  have dhF : IsConnected U := by
    apply IsConnected.biUnion_of_chain C.aBj
    · rw [hshape]; exact ordConnected_Icc
    · intro i _; exact (C.b9 i).aNT
    · intro i hi hn
      change i + 1 ∈ C.shape.active at hn
      exact C.aX5 i hi hn
  have hUR : IsConnected (U ∪ R.carrier) := IsConnected.union
    ⟨_, hKU (dKN cXr), eFb ▸ (point Rh amY qc cUr).1⟩
    dhF R.aNT
  have exO : IsConnected W := IsConnected.union
    ⟨Q.cO (pmin, c), Or.inl (hNU (cjJ pmin c
      (by constructor <;> linarith only [hL])).1),
      (point Q heQ pmin j8).1⟩
    hUR Q.aNT
  have hcover : T = W := Subset.antisymm hTW
    (exO.2.subset_isClopen ⟨cAK, b9L⟩
      ⟨_, hTW (hKT (dKN cXr)), hKT (dKN cXr)⟩)
  exact ⟨hKcompact, aUt, ekK, gf7, e6k, i5U, i5T, ggb,
    gf8, gga, diH, dKO, hKR, hKQ, hRQ, hcover, hEK, i50, i54⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.avV
theorem aduR :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qa M]
        [Qd (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qc M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ H : avV g, H.epsilon ≤ ε₀ →
        ∀ C ∈ H.caps, ∃ T : aaz g C.epsilon,
          C.boW H T ∧
          ∀ x ∈ H.X ∩ frontier (C.carrier ∪ (T.aeA : Set M)),
            ∃ D ∈ H.caps, x ∈ D.core := by
  obtain ⟨ε₁, hε₁, cQ, dwZ⟩ :=
    nJ.pei.{u}
  obtain ⟨ε₂, hε₂, -, afW⟩ :=
    nJ.gC9.{u}
  obtain ⟨ε₃, hε₃, -, bLA⟩ :=
    nJ.pej.{u}
  refine ⟨min ε₁ (min ε₂ ε₃), lt_min hε₁ (lt_min hε₂ hε₃),
    (min_le_left _ _).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g H hε C hC
  obtain ⟨T, hT, hmax⟩ := dwZ H (hε.trans (min_le_left _ _)) C hC
  refine ⟨T, hT, ?_⟩
  intro x hx
  rcases H.cAT x hx.1 with ⟨P, hP, hcenter⟩ | hcap
  · obtain ⟨b, hb, hnext, mo⟩ := afW C
      ((H.aPS C hC).trans_le
        (hε.trans ((min_le_right _ _).trans (min_le_left _ _))))
      T hT.bJc hT.nonnegative hT.bPP hT.dpc x hx.2
    have hout : x ∉ C.carrier ∪ (T.aeA : Set M) :=
      ((C.rO.union T.aeA.isOpen).frontier_eq ▸ hx.2).2
    have hPX : P.center ∈ H.X \ C.carrier := by
      rw [hcenter]
      exact ⟨hx.1, fun h => hout (Or.inl h)⟩
    obtain ⟨S, hext, hS, hnew⟩ := bLA H
      (hε.trans ((min_le_right _ _).trans (min_le_right _ _))) C hC T hT
      P hP hPX b hb hnext (hcenter.symm ▸ mo)
      (by rw [hcenter]; exact fun h => hout (Or.inr h))
    exact False.elim (hnext ((hmax S hS hext).1 hnew))
  · exact hcap
theorem v79 :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qa M]
        [Qd (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qc M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ H : avV g, H.epsilon ≤ ε₀ →
        ∀ C ∈ H.caps, (H.X ∩ C.carrier).Nonempty →
          ∃ T : aaz g C.epsilon, C.boW H T ∧
            (H.X ⊆ C.carrier ∪ (T.aeA : Set M) ∨
              ∃ x ∈ H.X ∩ frontier (C.carrier ∪ (T.aeA : Set M)),
                ∃ D ∈ H.caps, x ∈ D.core) := by
  obtain ⟨ε₀, hε₀, cQ, hchain⟩ := aduR.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g H hε C hC nZ
  obtain ⟨T, hT, cW⟩ := hchain H hε C hC
  refine ⟨T, hT, ?_⟩
  by_cases hX : H.X ⊆ C.carrier ∪ (T.aeA : Set M)
  · exact Or.inl hX
  · right
    have kS : (H.X ∩ frontier (C.carrier ∪ (T.aeA : Set M))).Nonempty := by
      by_contra hnot
      have hdisj := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hnot)
      have hopen := C.rO.union T.aeA.isOpen
      have ddL : (H.X ∩ interior (C.carrier ∪ (T.aeA : Set M))).Nonempty := by
        rw [hopen.interior_eq]
        obtain ⟨x, hx, hxC⟩ := nZ
        exact ⟨x, hx, Or.inl hxC⟩
      exact hX ((Poincare.Topology.beV
        H.bho.isPreconnected hdisj ddL).trans interior_subset)
    obtain ⟨x, hx⟩ := kS
    exact ⟨x, hx, cW x hx⟩
end PoincareMT.avV
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aaz
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem rWZ :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qd (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qc M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {ε : ℝ} (C : aaz g ε),
        ε ≤ ε₀ → ∀ b : ℤ, C.shape = .backward b →
        ∃ (D : Qi CylModel (𝓡 3) e8 C.aeA ∞) (r : ℝ),
          0 < r ∧
          (∀ p : e8, |p.2| < r →
            (D p : M) = (C.b9 b).cO (p.1, -p.2)) ∧
          (fun p : e8 => (D p : M)) '' {p | p.2 ≤ 0} =
            {x | x ∈ (C.b9 b).carrier ∧ 0 ≤ ((C.b9 b).dD x).2} := by
  obtain ⟨ε₀, hε₀, cQ, aEm⟩ := adva.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g ε C hε b hshape
  obtain ⟨D, T, alI, _, _, hfst, r₀, hr₀, axC⟩ := aEm C hε b hshape
  have hb : b ∈ C.shape.active := by
    rw [hshape]
    change b ≤ b
    exact le_rfl
  have hepsilon := C.aaX b hb
  have hi : 0 < ε⁻¹ := inv_pos.mpr (hepsilon ▸ (C.b9 b).epsilon_pos)
  have j8 : -(3 / 4 : ℝ) * ε⁻¹ ∈ Ioo (-(C.b9 b).reversed.epsilon⁻¹) 0 := by
    rw [d9.a26, hepsilon]
    constructor <;> linarith
  have hNU : (C.b9 b).reversed.carrier ⊆ C.aeA := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨b, hb⟩, hx⟩
  have hfst' (p : e8) :
      ((C.b9 b).reversed.dD (T p)).1 = p.1 := hfst p
  have l7E (p : e8) (hp : |p.2| < r₀) :
      (C.b9 b).reversed.dD (T p) =
        (p.1, -(3 / 4 : ℝ) * ε⁻¹ + p.2) := by
    rw [d9.bL8, axC p hp]
    apply Prod.ext
    · rfl
    · dsimp only
      ring
  obtain ⟨D', r, hr, hlocal, kF⟩ := (C.b9 b).reversed.jXC
    C.aeA hNU D T (-(3 / 4 : ℝ) * ε⁻¹) j8 alI hfst' r₀ hr₀ l7E
  refine ⟨D', r, hr, ?_, ?_⟩
  · intro p hp
    simpa only [d9.eQj] using hlocal p hp
  · simpa only [d9.bkQ, d9.bL8,
      neg_nonpos] using kF
end PoincareMT.aaz
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory Limits HomologicalComplex
open scoped Topology
universe u v
namespace PoincareMT.aY
theorem qQU
    {E F : Type u} [Qa E] [Qa F]
    {U : Set E} {V : Set F} (h : U ≃ₜ V) (x : U)
    {R : ModuleCat.{u} (ZMod 2)}
    (i : R ⟶ (TopCat.toSSet.obj (TopCat.of
      (connectedComponentIn U (x : E)))).homology R 1)
    (r : (TopCat.toSSet.obj (TopCat.of
      (connectedComponentIn U (x : E)))).homology R 1 ⟶ R)
    (hir : i ≫ r = 𝟙 R) :
    ∃ (j : R ⟶ (TopCat.toSSet.obj (TopCat.of
        (connectedComponentIn V (h x : F)))).homology R 1)
      (s : (TopCat.toSSet.obj (TopCat.of
        (connectedComponentIn V (h x : F)))).homology R 1 ⟶ R),
      j ≫ s = 𝟙 R := by
  let c₀ := aeQ.e09 x
  let c₁ := aeQ.e09 (h x)
  let c₂ := bUN.kdV h x
  let c : connectedComponentIn U (x : E) ≃ₜ
      connectedComponentIn V (h x : F) := c₀.symm.trans (c₂.trans c₁)
  let iso := TopCat.toSSet.mapIso
    (TopCat.isoOfHomeo (X := TopCat.of (connectedComponentIn U (x : E)))
      (Y := TopCat.of (connectedComponentIn V (h x : F))) c)
  let e := (homologyFunctor (ModuleCat.{u} (ZMod 2)) (.down ℕ) 1).mapIso
    (((SSet.chainComplexFunctor (ModuleCat.{u} (ZMod 2))).obj R).mapIso iso)
  refine ⟨i ≫ e.hom, e.inv ≫ r, ?_⟩
  simp only [Category.assoc, Iso.hom_inv_id_assoc, hir]
end PoincareMT.aY
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
theorem mM8
    {E ι : Type*} [Qa E] [T2Space E] [Finite ι]
    {A B : ι → Set E} (H : ∀ i, (A i ×ˢ I : Set (E × ℝ)) ≃ₜ B i)
    (hA : ∀ i, Qh (A i))
    (hagree : ∀ i j (x : E) (hi : x ∈ B i) (hj : x ∈ B j) (t : I),
      (aU0 (H i) ⟨x,hi⟩ t : E) = aU0 (H j) ⟨x,hj⟩ t) :
    ∃ L : C((⋃ i, B i) × I, (⋃ i, B i)),
      ∀ i (x : B i) (t : I), (L (⟨x,mem_iUnion.mpr ⟨i,x.property⟩⟩,t) : E) =
        aU0 (H i) x t := by
  classical
  let U := (⋃ i, B i : Set E)
  have hclosed (i : ι) : IsClosed (B i) := by
    let : CompactSpace (A i ×ˢ I : Set (E × ℝ)) :=
      isCompact_iff_compactSpace.mp ((hA i).prod isCompact_Icc)
    let : CompactSpace (B i) := (H i).compactSpace
    exact (isCompact_iff_compactSpace.mpr inferInstance).isClosed
  let pieces (i : ι) : Set (U × I) := {z | (z.1 : E) ∈ B i}
  let maps (i : ι) : C(pieces i,U) :=
    ⟨fun z => ⟨aU0 (H i) ⟨z.1.1,z.2⟩ z.1.2,
      mem_iUnion.mpr ⟨i,(aU0 (H i) ⟨z.1.1,z.2⟩ z.1.2).property⟩⟩,by
      apply Continuous.subtype_mk
      apply continuous_subtype_val.comp
      exact (aaWu (H i)).comp
        ((((continuous_subtype_val.comp continuous_fst).comp continuous_subtype_val).subtype_mk _).prodMk
          (continuous_snd.comp continuous_subtype_val))⟩
  have hmaps (i j : ι) (z : U × I) (hi : z ∈ pieces i) (hj : z ∈ pieces j) :
      maps i ⟨z,hi⟩ = maps j ⟨z,hj⟩ := Subtype.ext (hagree i j z.1 hi hj z.2)
  have hcover : ⋃ i, pieces i = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro z
    change ∃ i, (z.1 : E) ∈ B i
    exact mem_iUnion.mp z.1.property
  let L := Set.liftCover pieces (fun i => maps i) hmaps hcover
  have hval (i : ι) (z : pieces i) : L z = maps i z := Set.liftCover_coe z
  have hL : Ql L := by
    apply (locallyFinite_of_finite pieces).continuous hcover
    · intro i
      exact (hclosed i).preimage (continuous_subtype_val.comp continuous_fst)
    · intro i
      rw [continuousOn_iff_continuous_domRestrict]
      have he : (pieces i).domRestrict L = maps i := funext (hval i)
      rw [he]
      exact (maps i).continuous
  refine ⟨⟨L,hL⟩,?_⟩
  intro i x t
  exact congrArg Subtype.val (hval i ⟨(⟨x,mem_iUnion.mpr ⟨i,x.property⟩⟩,t),x.property⟩)
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
theorem aaWm
    {E X : Type*} [Qj E] [Qp ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E]
    (K : SimplicialComplex ℝ E) (g : E → X) (hgi : InjOn g K.space) {S : Set X}
    (D : ∀ s : K.acf 3, axw K g S s.1)
    (G : ∀ s k, Square ≃ₜ (D s).carrier k)
    (hW : ∀ s k y, (G s k y : E) ∈ (D s).arc ((D s).cap k false) ↔ (y : ℝ × ℝ).2 = 0)
    (hZ : ∀ s k y, (G s k y : E) ∈ (D s).arc ((D s).cap k true) ↔ (y : ℝ × ℝ).2 = 1)
    (hL : ∀ s k b y, (G s k y : E) ∈ (D s).side k b ↔ (y : ℝ × ℝ).1 = if b then 1 else 0)
    (axC : ∀ s k b t, (G s k (ag3 b t) : E) =
      AffineMap.lineMap (G s k (ag3 b 0) : E) (G s k (ag3 b 1) : E) (t : ℝ))
    (t : Bool → Finset E) (ht : ∀ i, t i ∈ K.faces) (ht4 : ∀ i, (t i).card = 4)
    (hne : t false ≠ t true) (A B : Bool → Set E) (hB : ∀ i, IsClosed (B i))
    (hsub : ∀ i, B i ⊆ convexHull ℝ (t i : Set E))
    (hcomp : ∀ i x, x ∈ B i \ g ⁻¹' S →
      connectedComponentIn (convexHull ℝ (t i : Set E) \ g ⁻¹' S) x = B i \ g ⁻¹' S)
    (l7 : ∀ i (f : ax2 K (t i))
      (x : (convexHull ℝ (f.1.1 : Set E) \ ⋃ j, (D f.1).arc j : Set E)),
      (x : E) ∈ B i → ConnectedComponents.mk x ∉ (D f.1).exceptional)
    (H : ∀ i, (A i ×ˢ I : Set (E × ℝ)) ≃ₜ B i)
    (flip : ∀ i, avy (fun f : ax2 K (t i) => D f.1) (B i) → Bool)
    (oA : ∀ i (z : avy (fun f : ax2 K (t i) => D f.1) (B i))
      (u t : I),
      ((H i).symm ⟨G z.1.1.1 z.1.2
        ⟨(u,afQ (flip i z) t),u.property,(afQ (flip i z) t).property⟩,
        z.2 (G _ _ _).property⟩ : E × ℝ) =
        ((G z.1.1.1 z.1.2
          ⟨(u,afQ (flip i z) 0),u.property,(afQ (flip i z) 0).property⟩ : E),(t : ℝ)))
    {x : E} (hx : x ∈ B false ∩ B true) (hxS : g x ∉ S) :
    eg6 (H false) ⟨x,hx.1⟩ =
      eg6 (H true) ⟨x,hx.2⟩ := by
  obtain ⟨z,w,hz,hw,_⟩ := gTd
    K g hgi D t ht ht4 hne B hB hsub hcomp l7 hx hxS
  let zw : ∀ i, avy (fun f : ax2 K (t i) => D f.1) (B i) :=
    fun i => Bool.rec z w i
  have hmem (i : Bool) : x ∈ (D (zw i).1.1.1).carrier (zw i).1.2 := by
    cases i
    · exact hz
    · exact hw
  exact aaWM K g hgi D G hW hZ hL axC
    (fun i => ⟨(zw i).1.1.1,(zw i).1.2⟩) A B H (fun i => (zw i).2)
    (fun i => flip i (zw i)) (fun i => oA i (zw i)) hmem hxS
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
theorem aaVm
    {E X : Type*} [Qj E] [Qp ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E]
    (K : SimplicialComplex ℝ E) (g : E → X) (hgi : InjOn g K.space) {S : Set X}
    (D : ∀ s : K.acf 3, axw K g S s.1)
    (G : ∀ s k, Square ≃ₜ (D s).carrier k)
    (hW : ∀ s k y, (G s k y : E) ∈ (D s).arc ((D s).cap k false) ↔ (y : ℝ × ℝ).2 = 0)
    (hZ : ∀ s k y, (G s k y : E) ∈ (D s).arc ((D s).cap k true) ↔ (y : ℝ × ℝ).2 = 1)
    (hL : ∀ s k b y, (G s k y : E) ∈ (D s).side k b ↔ (y : ℝ × ℝ).1 = if b then 1 else 0)
    (axC : ∀ s k b t, (G s k (ag3 b t) : E) =
      AffineMap.lineMap (G s k (ag3 b 0) : E) (G s k (ag3 b 1) : E) (t : ℝ))
    (t : Bool → Finset E) (ht : ∀ i, t i ∈ K.faces) (ht4 : ∀ i, (t i).card = 4)
    (hne : t false ≠ t true) (A B : Bool → Set E) (hB : ∀ i, IsClosed (B i))
    (hsub : ∀ i, B i ⊆ convexHull ℝ (t i : Set E))
    (hcomp : ∀ i x, x ∈ B i \ g ⁻¹' S →
      connectedComponentIn (convexHull ℝ (t i : Set E) \ g ⁻¹' S) x = B i \ g ⁻¹' S)
    (l7 : ∀ i (f : ax2 K (t i))
      (x : (convexHull ℝ (f.1.1 : Set E) \ ⋃ j, (D f.1).arc j : Set E)),
      (x : E) ∈ B i → ConnectedComponents.mk x ∉ (D f.1).exceptional)
    (H : ∀ i, (A i ×ˢ I : Set (E × ℝ)) ≃ₜ B i)
    (flip : ∀ i, avy (fun f : ax2 K (t i) => D f.1) (B i) → Bool)
    (oA : ∀ i (z : avy (fun f : ax2 K (t i) => D f.1) (B i))
      (u t : I),
      ((H i).symm ⟨G z.1.1.1 z.1.2
        ⟨(u,afQ (flip i z) t),u.property,(afQ (flip i z) t).property⟩,
        z.2 (G _ _ _).property⟩ : E × ℝ) =
        ((G z.1.1.1 z.1.2
          ⟨(u,afQ (flip i z) 0),u.property,(afQ (flip i z) 0).property⟩ : E),(t : ℝ)))
    {x : E} (hx : x ∈ B false ∩ B true) (hxS : g x ∉ S) :
    (bYO (H false) ⟨x,hx.1⟩ : E) =
      bYO (H true) ⟨x,hx.2⟩ := by
  obtain ⟨z,w,hz,hw,_⟩ := gTd
    K g hgi D t ht ht4 hne B hB hsub hcomp l7 hx hxS
  let zw : ∀ i, avy (fun f : ax2 K (t i) => D f.1) (B i) :=
    fun i => Bool.rec z w i
  have hmem (i : Bool) : x ∈ (D (zw i).1.1.1).carrier (zw i).1.2 := by
    cases i
    · exact hz
    · exact hw
  exact aaVn K g hgi D G hW hZ hL axC
    (fun i => ⟨(zw i).1.1.1,(zw i).1.2⟩) A B H (fun i => (zw i).2)
    (fun i => flip i (zw i)) (fun i => oA i (zw i)) hmem hxS
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
theorem aaWo
    {E X : Type*} [Qj E] [Qp ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E]
    (K : SimplicialComplex ℝ E) (g : E → X) (hgi : InjOn g K.space) {S : Set X}
    (D : ∀ s : K.acf 3, axw K g S s.1)
    (G : ∀ s k, Square ≃ₜ (D s).carrier k)
    (hW : ∀ s k y, (G s k y : E) ∈ (D s).arc ((D s).cap k false) ↔ (y : ℝ × ℝ).2 = 0)
    (hZ : ∀ s k y, (G s k y : E) ∈ (D s).arc ((D s).cap k true) ↔ (y : ℝ × ℝ).2 = 1)
    (hL : ∀ s k b y, (G s k y : E) ∈ (D s).side k b ↔ (y : ℝ × ℝ).1 = if b then 1 else 0)
    (axC : ∀ s k b t, (G s k (ag3 b t) : E) =
      AffineMap.lineMap (G s k (ag3 b 0) : E) (G s k (ag3 b 1) : E) (t : ℝ))
    (z : Bool → Σ s : K.acf 3, (D s).aP7) (A B : Bool → Set E)
    (H : ∀ i, (A i ×ˢ I : Set (E × ℝ)) ≃ₜ B i)
    (hMB : ∀ i, (D (z i).1).carrier (z i).2 ⊆ B i) (flip : Bool → Bool)
    (oA : ∀ i (u t : I),
      ((H i).symm ⟨G (z i).1 (z i).2
        ⟨(u,afQ (flip i) t),u.property,(afQ (flip i) t).property⟩,
        hMB i (G _ _ _).property⟩ : E × ℝ) =
        ((G (z i).1 (z i).2
          ⟨(u,afQ (flip i) 0),u.property,(afQ (flip i) 0).property⟩ : E),(t : ℝ)))
    {x : E} (hx : ∀ i, x ∈ (D (z i).1).carrier (z i).2) (hxS : g x ∉ S) (r : I) :
    (aU0 (H false) ⟨x,hMB false (hx false)⟩ r : E) =
      aU0 (H true) ⟨x,hMB true (hx true)⟩ r := by
  have href := (kgz K g hgi D G hW hZ hL axC
    z A B H hMB flip oA hx hxS).1
  rcases gTf K g hgi D (z false) (z true)
    (hx false) (hx true) hxS with heq | ⟨b,c,hb,hc,_⟩
  · have cps : (D (z false).1).carrier (z false).2 ⊆ B true :=
      (congrArg (fun w : Σ s : K.acf 3, (D s).aP7 =>
        (D w.1).carrier w.2) heq).subset.trans (hMB true)
    have aQ4 (y : Square) : (G (z false).1 (z false).2 y : E) = G (z true).1 (z true).2 y :=
      congrArg (fun w : Σ s : K.acf 3, (D s).aP7 => (G w.1 w.2 y : E)) heq
    have dYy (u t : I) :
        ((H true).symm ⟨G (z false).1 (z false).2
          ⟨(u,afQ (flip true) t),u.property,(afQ (flip true) t).property⟩,
          cps (G _ _ _).property⟩ : E × ℝ) =
          ((G (z false).1 (z false).2
            ⟨(u,afQ (flip true) 0),u.property,(afQ (flip true) 0).property⟩ : E),(t : ℝ)) := by
      have hpoint : (⟨G (z false).1 (z false).2
          ⟨(u,afQ (flip true) t),u.property,(afQ (flip true) t).property⟩,
          cps (G _ _ _).property⟩ : B true) =
        ⟨G (z true).1 (z true).2
          ⟨(u,afQ (flip true) t),u.property,(afQ (flip true) t).property⟩,
          hMB true (G _ _ _).property⟩ := Subtype.ext (aQ4 _)
      rw [hpoint,oA true,aQ4]
    let y := (G (z false).1 (z false).2).symm ⟨x,hx false⟩
    let u : I := ⟨(y : ℝ × ℝ).1,y.property.1⟩
    let t : I := ⟨(y : ℝ × ℝ).2,y.property.2⟩
    have hy : (G (z false).1 (z false).2 ⟨(u,t),u.property,t.property⟩ : E) = x :=
      congrArg Subtype.val ((G _ _).apply_symm_apply ⟨x,hx false⟩)
    have h₀ := kgA (H false) (G (z false).1 (z false).2)
      (hMB false) (flip false) (oA false) u t r
    have h₁ := kgA (H true) (G (z false).1 (z false).2)
      cps (flip true) dYy u t r
    simpa only [hy] using h₀.trans h₁.symm
  · let side : Bool → Bool := Bool.rec b c
    have ao6 (i : Bool) : x ∈ (D (z i).1).side (z i).2 (side i) := by
      cases i
      · exact (D (z false).1).cMb _ _ hb
      · exact (D (z true).1).cMb _ _ hc
    choose t ht using fun i => iQf (G (z i).1 (z i).2)
      (side i) (hL _ _ _) (hx i) (ao6 i)
    have he (i : Bool) :
        (aU0 (H i) ⟨x,hMB i (hx i)⟩ r : E) =
          AffineMap.lineMap x (beA (H i) ⟨x,hMB i (hx i)⟩ : E) (r : ℝ) := by
      simpa only [ht] using aaWp (H i)
        (G (z i).1 (z i).2) (hMB i) (flip i) (side i) (oA i) (axC _ _ _) (t i) r
    rw [he false,he true,href]
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
local notation "V3" => (Fin 3 → ℝ)
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
def auL
    {E X : Type*} [Qj E] [Qp ℝ E] [DecidableEq E]
    (K : SimplicialComplex ℝ E) (g : E → X) (S : Set X)
    (D : ∀ s : K.acf 3, axw K g S s.1)
    (κ : K.acf 4 → Type*) (B : ∀ t, κ t → Set E) :=
  {j : Σ t, κ t // ∀ (f : ax2 K j.1.1)
    (x : (convexHull ℝ (f.1.1 : Set E) \ ⋃ i, (D f.1).arc i : Set E)),
    (x : E) ∈ B j.1 j.2 → ConnectedComponents.mk x ∉ (D f.1).exceptional}
set_option maxHeartbeats 600000 in
theorem aaWx
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (g : E → X) (hgi : InjOn g K.space)
    {S : Set X} (D : ∀ s : K.acf 3, axw K g S s.1)
    (G : ∀ s k, Square ≃ₜ (D s).carrier k)
    (hG : ∀ s k, (G s k).f8)
    (hW : ∀ s k y, (G s k y : E) ∈ (D s).arc ((D s).cap k false) ↔ (y : ℝ × ℝ).2 = 0)
    (hZ : ∀ s k y, (G s k y : E) ∈ (D s).arc ((D s).cap k true) ↔ (y : ℝ × ℝ).2 = 1)
    (hL : ∀ s k b y, (G s k y : E) ∈ (D s).side k b ↔ (y : ℝ × ℝ).1 = if b then 1 else 0)
    (axC : ∀ s k b t, (G s k (ag3 b t) : E) =
      AffineMap.lineMap (G s k (ag3 b 0) : E) (G s k (ag3 b 1) : E) (t : ℝ))
    (ι κ : K.acf 4 → Type*) [∀ t, Finite (ι t)] [∀ t, Finite (κ t)]
    (cut rim : ∀ t, ι t → Set E)
    (j8 : ∀ t i, c8 (ℝ × ℝ) (cut t i) (rim t i))
    (hsub : ∀ t i, cut t i ⊆ convexHull ℝ (t.1 : Set E))
    (lW : ∀ t i, cut t i ∩ intrinsicFrontier ℝ (convexHull ℝ (t.1 : Set E)) = rim t i)
    (hdis : ∀ t, Pairwise fun i j => Disjoint (cut t i) (cut t j))
    (aar : ∀ t, g '' (⋃ i, cut t i) = S ∩ (g '' convexHull ℝ (t.1 : Set E)))
    (B R : ∀ t, κ t → Set E)
    (hB : ∀ t k, c8 V3 (B t k) (R t k))
    (hR : ∀ t k, R t k = B t k ∩ (intrinsicFrontier ℝ (convexHull ℝ (t.1 : Set E)) ∪ ⋃ i, cut t i))
    (hcover : ∀ t, (⋃ k, B t k) = convexHull ℝ (t.1 : Set E))
    (hinter : ∀ t, Pairwise (fun k l => B t k ∩ B t l ⊆ ⋃ i, cut t i))
    (oL : ∀ t k i, (B t k ∩ cut t i).Nonempty → cut t i ⊆ R t k)
    (hcomp : ∀ t k x, x ∈ B t k \ ⋃ i, cut t i →
      connectedComponentIn (convexHull ℝ (t.1 : Set E) \ ⋃ i, cut t i) x = B t k \ ⋃ i, cut t i) :
    let Cell := auL K g S D κ B
    ∃ (i₀ i₁ : ∀ j : Cell, ι j.1.1),
      (∀ j, i₀ j ≠ i₁ j) ∧
      (∀ j, cut j.1.1 (i₀ j) ⊆ R j.1.1 j.1.2 ∧ cut j.1.1 (i₁ j) ⊆ R j.1.1 j.1.2) ∧
    ∃ flip : ∀ j : Cell,
      avy (fun f : ax2 K j.1.1.1 => D f.1) (B j.1.1 j.1.2) → Bool,
    ∃ H : ∀ j : Cell, (cut j.1.1 (i₀ j) ×ˢ I : Set (E × ℝ)) ≃ₜ B j.1.1 j.1.2,
      (∀ j, (H j).f8) ∧
      (∀ j x, (H j x : E) ∈ cut j.1.1 (i₀ j) ↔ (x : E × ℝ).2 = 0) ∧
      (∀ j x, (H j x : E) ∈ cut j.1.1 (i₁ j) ↔ (x : E × ℝ).2 = 1) ∧
      (∀ j (z : avy (fun f : ax2 K j.1.1.1 => D f.1)
        (B j.1.1 j.1.2)) (u t : I),
        ((H j).symm ⟨G z.1.1.1 z.1.2
          ⟨(u,afQ (flip j z) t),u.property,(afQ (flip j z) t).property⟩,
          z.2 (G _ _ _).property⟩ : E × ℝ) =
          ((G z.1.1.1 z.1.2
            ⟨(u,afQ (flip j z) 0),u.property,(afQ (flip j z) 0).property⟩ : E),(t : ℝ))) ∧
    ∃ C : ∀ j : Cell, (cut j.1.1 (i₀ j) ×ˢ I : Set (E × ℝ)) ≃ₜ akL (H j),
      (∀ j, (C j).f8) ∧
      (∀ j x, (C j x : E) = H j (a56 (cut j.1.1 (i₀ j)) x)) ∧
      Disjoint (⋃ j, akL (H j)) (g ⁻¹' S) ∧
    ∃ J : (⋃ j, akL (H j)) ≃ₜ (⋃ j, akL (H j)),
      J.f8 ∧ Function.Involutive J ∧
      (∀ j (x : akL (H j)),
        (J ⟨x,mem_iUnion.mpr ⟨j,x.property⟩⟩ : E) = beA (C j) x) ∧
      ∀ j (x : akL (H j)),
        (((C j).symm x : E × ℝ).2 = 0 ∨ ((C j).symm x : E × ℝ).2 = 1) →
        (J ⟨x,mem_iUnion.mpr ⟨j,x.property⟩⟩ : E) ≠ x := by
  classical
  dsimp only
  let Cell := auL K g S D κ B
  letI : Finite (K.acf 4) := K.bwK hK 4
  letI : Finite Cell := by
    dsimp [Cell,auL]
    infer_instance
  have hBsub (t : K.acf 4) (k : κ t) : B t k ⊆ convexHull ℝ (t.1 : Set E) :=
    fun _ hx => (hcover t).subset (mem_iUnion.mpr ⟨k,hx⟩)
  have dHY (t : K.acf 4) (x : E) (hx : x ∈ convexHull ℝ (t.1 : Set E)) :
      x ∈ (⋃ i, cut t i) ↔ g x ∈ S :=
    c40 K g hgi t.2.1 (iUnion_subset (hsub t)) (aar t) hx
  have ahv (t : K.acf 4) : (convexHull ℝ (t.1 : Set E) \ g ⁻¹' S : Set E) =
      convexHull ℝ (t.1 : Set E) \ ⋃ i, cut t i := by
    ext x
    exact and_congr_right (fun hx => not_congr (dHY t x hx).symm)
  have hlocal (t : K.acf 4) (k : κ t) : (B t k \ g ⁻¹' S : Set E) = B t k \ ⋃ i, cut t i := by
    ext x
    exact and_congr_right (fun hx => not_congr (dHY t x (hBsub t k hx)).symm)
  have hcomp' (t : K.acf 4) (k : κ t) (x : E) (hx : x ∈ B t k \ g ⁻¹' S) :
      connectedComponentIn (convexHull ℝ (t.1 : Set E) \ g ⁻¹' S) x = B t k \ g ⁻¹' S := by
    rw [ahv,hlocal]
    exact hcomp t k x ((hlocal t k).subset hx)
  have hex (j : Cell) := qX6 K hK g hgi j.1.1.2.1 j.1.1.2.2
    (fun f => D f.1)
    (cut j.1.1) (rim j.1.1) (j8 j.1.1) (hsub j.1.1) (lW j.1.1)
    (hdis j.1.1) (aar j.1.1) (hB j.1.1 j.1.2) (hR j.1.1 j.1.2)
    (oL j.1.1 j.1.2) (hcomp' j.1.1 j.1.2) j.2
    (fun z => G z.1.1.1 z.1.2) (fun z => hG _ _) (fun z => hW _ _)
    (fun z => hZ _ _) (fun z => hL _ _) (fun z => axC _ _)
  choose i₀ i₁ hne hi₀ hi₁ flip H hH lU4 hH0 hH1 hHM oA using hex
  choose C hC hCv using fun j => qYA (H j) (hH j)
  have qY5 (j : Cell) : Disjoint (akL (H j)) (⋃ i, cut j.1.1 i) := by
    have kS := qY6 K hK g hgi j.1.1.2.1 j.1.1.2.2
      (fun f => D f.1) (cut j.1.1) (rim j.1.1) (j8 j.1.1) (hsub j.1.1)
      (lW j.1.1) (hdis j.1.1) (aar j.1.1) (hB j.1.1 j.1.2) (hR j.1.1 j.1.2)
      (oL j.1.1 j.1.2) (hcomp' j.1.1 j.1.2) j.2 (i₀ j) (i₁ j) (hne j) (hi₀ j) (hi₁ j)
    exact aaWy (H j) (cut j.1.1) (i₀ j) (i₁ j) kS (hH0 j) (hH1 j)
  have kO (j : Cell) : Disjoint (akL (H j)) (g ⁻¹' S) :=
    aaWz K g hgi j.1.1.2.1 (H j) (hBsub j.1.1 j.1.2)
      (cut j.1.1) (iUnion_subset (hsub j.1.1)) (aar j.1.1) (qY5 j)
  let e (j : Cell) := beA (C j)
  have he (j : Cell) : (e j).f8 :=
    qYD (j8 j.1.1 (i₀ j)) (C j) (hC j)
  have hinv (j : Cell) : Function.Involutive (e j) := mNe (C j)
  have hagree (j l : Cell) (x : E) (hj : x ∈ akL (H j)) (hl : x ∈ akL (H l)) :
      (e j ⟨x,hj⟩ : E) = e l ⟨x,hl⟩ := by
    by_cases aap : j = l
    · subst l
      rfl
    have hxj := bul (H j) hj
    have hxl := bul (H l) hl
    by_cases ht : j.1.1 = l.1.1
    · exfalso
      rcases j with ⟨⟨t,k⟩,f7S⟩
      rcases l with ⟨⟨u,m⟩,gTc⟩
      dsimp only at ht
      subst u
      have hkm : k ≠ m := fun h => aap (Subtype.ext (by subst m; rfl))
      exact disjoint_left.mp (qY5 ⟨⟨t,k⟩,f7S⟩) hj ((hinter t hkm) ⟨hxj,hxl⟩)
    · let p : Bool → Cell := Bool.rec j l
      have cVG : (p false).1.1.1 ≠ (p true).1.1.1 := fun h => ht (Subtype.ext h)
      have href := qY7 K g hgi D G hW hZ hL axC
        (fun b => (p b).1.1.1) (fun b => (p b).1.1.2.1) (fun b => (p b).1.1.2.2) cVG
        (fun b => cut (p b).1.1 (i₀ (p b))) (fun b => B (p b).1.1 (p b).1.2)
        (fun b => (hB (p b).1.1 (p b).1.2).isCompact.isClosed)
        (fun b => hBsub (p b).1.1 (p b).1.2) (fun b => hcomp' (p b).1.1 (p b).1.2)
        (fun b => (p b).2) (fun b => H (p b)) (fun b => flip (p b))
        (fun b => oA (p b)) ⟨hxj,hxl⟩ (fun hx => disjoint_left.mp (kO j) hj hx)
      exact (qY8 (H j) (C j) (hCv j) ⟨x,hj⟩).trans
        (href.1.trans (qY8 (H l) (C l) (hCv l) ⟨x,hl⟩).symm)
  have hmaps (j l : Cell) (x : akL (H j)) (hx : (x : E) ∈ akL (H l)) :
      (e j x : E) ∈ akL (H l) :=
    (hagree j l x x.property hx).symm ▸ (e l ⟨x,hx⟩).property
  have hover (j l : Cell) (x : akL (H j)) :
      (x : E) ∈ akL (H l) ↔ (e j x : E) ∈ akL (H l) := by
    refine ⟨hmaps j l x,?_⟩
    intro hx
    simpa only [hinv j x] using hmaps j l (e j x) hx
  obtain ⟨J,hJ,hvalue⟩ := Homeomorph.cwF
    (fun j => akL (H j)) (fun j => akL (H j)) e he hover hagree
  refine ⟨i₀,i₁,hne,fun j => ⟨hi₀ j,hi₁ j⟩,flip,H,hH,hH0,hH1,oA,C,hC,hCv,?_,J,hJ,?_,hvalue,?_⟩
  · exact disjoint_iUnion_left.mpr kO
  · intro x
    obtain ⟨j,hxj⟩ := mem_iUnion.mp x.property
    have hx : (J x : E) = e j ⟨x,hxj⟩ := hvalue j ⟨x,hxj⟩
    apply Subtype.ext
    calc
      (J (J x) : E) = J ⟨e j ⟨x,hxj⟩,mem_iUnion.mpr ⟨j,(e j ⟨x,hxj⟩).property⟩⟩ :=
        congrArg (fun y => (J y : E)) (Subtype.ext hx)
      _ = e j (e j ⟨x,hxj⟩) := hvalue j _
      _ = x := congrArg Subtype.val (hinv j ⟨x,hxj⟩)
  · intro j x j6 heq
    have hfix : beA (C j) x = x := Subtype.ext ((hvalue j x).symm.trans heq)
    have kF := (kgq (C j) x).mp hfix
    rcases j6 with j6 | j6 <;> linarith
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
noncomputable section
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
def bD6 (r s : ℝ) : ℝ := (1-r)*s+r*(1-s)
theorem qYS (r : ℝ) (b : Bool) (s : I) :
    bD6 r (afQ b s : ℝ) =
      if b then 1-bD6 r s else bD6 r s := by
  cases b
  · rfl
  · change (1-r)*(1-(s : ℝ))+r*(1-(1-(s : ℝ))) = 1-((1-r)*(s : ℝ)+r*(1-(s : ℝ)))
    ring
def dYw {E : Type*} [Qa E] {A B : Set E}
    (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) (x : B) (r : ℝ)
    (hr : bD6 r (H.symm x : E × ℝ).2 ∈ I) : B :=
  H ⟨((H.symm x : E × ℝ).1,bD6 r (H.symm x : E × ℝ).2),
    (H.symm x).property.1,hr⟩
theorem kgx
    {E : Type*} [Qa E] {A B M : Set E}
    (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) (G : Square ≃ₜ M)
    (hMB : M ⊆ B) (flip : Bool)
    (oA : ∀ (u t : I),
      (H.symm ⟨G ⟨(u,afQ flip t),u.property,(afQ flip t).property⟩,
        hMB (G _).property⟩ : E × ℝ) =
        ((G ⟨(u,afQ flip 0),u.property,(afQ flip 0).property⟩ : E),(t : ℝ)))
    (u s : I) (r : ℝ)
    (hr : bD6 r (H.symm ⟨G ⟨(u,s),u.property,s.property⟩,
      hMB (G _).property⟩ : E × ℝ).2 ∈ I)
    (hs : bD6 r s ∈ I) :
    (dYw H ⟨G ⟨(u,s),u.property,s.property⟩,
      hMB (G _).property⟩ r hr : E) = G ⟨(u,bD6 r s),u.property,hs⟩ := by
  have h0 := dYv H G hMB flip oA u s
  have h1 := dYv H G hMB flip oA u ⟨_,hs⟩
  apply congrArg (fun x : B => (x : E)) (a₂ :=
    ⟨G ⟨(u,bD6 r s),u.property,hs⟩,hMB (G _).property⟩)
  apply H.symm.injective
  apply Subtype.ext
  simp only [dYw,H.symm_apply_apply,h0,h1]
  apply Prod.ext
  · rfl
  · rw [qYS]
    cases flip <;> rfl
theorem mNi
    {E : Type*} [Qa E] {A B M : Set E}
    (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) (G : Square ≃ₜ M)
    (hMB : M ⊆ B) (flip : Bool)
    (oA : ∀ (u t : I),
      (H.symm ⟨G ⟨(u,afQ flip t),u.property,(afQ flip t).property⟩,
        hMB (G _).property⟩ : E × ℝ) =
        ((G ⟨(u,afQ flip 0),u.property,(afQ flip 0).property⟩ : E),(t : ℝ)))
    (u s : I) (r : ℝ)
    (hr : bD6 r (H.symm ⟨G ⟨(u,s),u.property,s.property⟩,
      hMB (G _).property⟩ : E × ℝ).2 ∈ I) : bD6 r s ∈ I := by
  have h0 := dYv H G hMB flip oA u s
  rw [h0,qYS] at hr
  cases flip
  · exact hr
  · simp only [Bool.true_eq,ite_true] at hr
    constructor <;> linarith [hr.1,hr.2]
theorem aaVU
    {E : Type*} [Qj E] [Qp ℝ E]
    {A B M : Set E} (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) (G : Square ≃ₜ M)
    (hMB : M ⊆ B) (flip b : Bool)
    (oA : ∀ (u t : I),
      (H.symm ⟨G ⟨(u,afQ flip t),u.property,(afQ flip t).property⟩,
        hMB (G _).property⟩ : E × ℝ) =
        ((G ⟨(u,afQ flip 0),u.property,(afQ flip 0).property⟩ : E),(t : ℝ)))
    (kH : ∀ t, (G (ag3 b t) : E) =
      AffineMap.lineMap (G (ag3 b 0) : E) (G (ag3 b 1) : E) (t : ℝ))
    (s : I) (r : ℝ)
    (hr : bD6 r (H.symm ⟨G (ag3 b s),hMB (G _).property⟩ : E × ℝ).2 ∈ I) :
    (dYw H ⟨G (ag3 b s),hMB (G _).property⟩ r hr : E) =
      AffineMap.lineMap (G (ag3 b s) : E)
        (beA H ⟨G (ag3 b s),hMB (G _).property⟩ : E) r := by
  have hs : bD6 r s ∈ I := by
    cases b
    · exact mNi H G hMB flip oA 0 s r hr
    · exact mNi H G hMB flip oA 1 s r hr
  have hi : (dYw H ⟨G (ag3 b s),hMB (G _).property⟩ r hr : E) =
      G (ag3 b ⟨_,hs⟩) := by
    cases b
    · exact kgx H G hMB flip oA 0 s r hr hs
    · exact kgx H G hMB flip oA 1 s r hr hs
  rw [hi,iQe H G hMB flip b oA kH s,
    kH ⟨_,hs⟩,kH s]
  simp only [AffineMap.lineMap_apply_module,bD6]
  module
end PoincareMT.aY.aeQ
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
theorem aaA0
    {E ι : Type*} [Qa E] {A B : ι → Set E}
    (H : ∀ i, (A i ×ˢ I : Set (E × ℝ)) ≃ₜ B i)
    (L : C((⋃ i,B i) × I,(⋃ i,B i)))
    (hL : ∀ i (y : B i) t, (L (⟨y,mem_iUnion.mpr ⟨i,y.property⟩⟩,t) : E) =
      aU0 (H i) y t) :
    ∃ J : (⋃ i,B i) ≃ₜ (⋃ i,B i), Function.Involutive J ∧
      (∀ i (y : B i), (J ⟨y,mem_iUnion.mpr ⟨i,y.property⟩⟩ : E) =
        beA (H i) y) ∧
      (∀ i (y : B i),
        (((H i).symm y : E × ℝ).2 = 0 ∨ ((H i).symm y : E × ℝ).2 = 1) →
        (J ⟨y,mem_iUnion.mpr ⟨i,y.property⟩⟩ : E) ≠ y) := by
  let f : (⋃ i,B i) → (⋃ i,B i) := fun x => L (x,1)
  have hf (i) (y : B i) : (f ⟨y,mem_iUnion.mpr ⟨i,y.property⟩⟩ : E) =
      beA (H i) y := by
    dsimp only [f]
    rw [hL]
    apply congrArg (fun z : B i => (z : E))
    unfold aU0
    rw [aaWr]
    rfl
  have hinv : Function.Involutive f := by
    intro x
    obtain ⟨i,hi⟩ := mem_iUnion.mp x.property
    have he : f x = ⟨beA (H i) ⟨x,hi⟩,
        mem_iUnion.mpr ⟨i,(beA (H i) ⟨x,hi⟩).property⟩⟩ :=
      Subtype.ext (hf i ⟨x,hi⟩)
    apply Subtype.ext
    rw [he,hf,mNe]
  have hfc : Continuous f := by unfold f; fun_prop
  let J : (⋃ i,B i) ≃ₜ (⋃ i,B i) :=
    { toEquiv := ⟨f,f,hinv,hinv⟩, continuous_toFun := hfc, continuous_invFun := hfc }
  refine ⟨J,hinv,hf,?_⟩
  intro i y hy he
  have heq : beA (H i) y = y := Subtype.ext ((hf i y).symm.trans he)
  have hh := (kgq (H i) y).mp heq
  rcases hy with hy | hy <;> linarith
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "V2" => (Fin 2 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Q0" => afz.trans ahg
theorem ab4I
    {ι κ η : Type*} [Fintype η]
    {e : ι → Qg X0 V3}
    {d : κ → Qg X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    {R : Set X0} (heR : j3 e R)
    (j : η → V2 → X0) (hj : ∀ i, e5 e (j i) Disk)
    (hji : ∀ i, Topology.IsEmbedding (fun z : Disk => j i z))
    (hjR : ∀ i, MapsTo (j i) Disk R)
    (lW : ∀ i, ∀ z : Disk, (z : V2) ∈ sphere (0 : V2) 1 ↔ j i z ∈ frontier R)
    (hdis : Pairwise (fun i k => Disjoint (j i '' Disk) (j k '' Disk)))
    {cut alpha beta aZj a b : ℝ}
    (aal : cut < alpha) (hab : alpha < beta) (aam : beta < cut + p)
    (ha : aZj < a) (horder : a < b) (hb : b < aZj + p)
    (fO : R ⊆ rG phi ⁻¹' AddCircle.nV p alpha beta)
    (kJ : R ⊆ wM phi ⁻¹' AddCircle.nV p a b)
    (theta : η → C0) (apq : ∀ i, ∀ z : Disk, aau phi (j i z) = theta i)
    (i0G : ∀ i, ∀ z ∈ sphere (0 : V2) 1,
      rG phi (j i z) ∈ ({(alpha : C0), (beta : C0)} : Set C0) ∨
      wM phi (j i z) ∈ ({(a : C0), (b : C0)} : Set C0))
    :
    (∃ (v w : η → V2 → ℝ) (q : η → V2 → X0)
      (E : η → Disk ≃ₜ (Icc alpha beta ×ˢ Icc a b)) (psi : C(H0, H0)),
      (∀ i, fF (v i) Disk) ∧
      (∀ i, fF (w i) Disk) ∧
      (∀ i, (E i).f8) ∧
      (∀ i, ∀ z : Disk, (E i z : ℝ × ℝ) = (v i z, w i z)) ∧
      (∀ i, ∀ z ∈ Disk, v i z ∈ Icc alpha beta ∧ w i z ∈ Icc a b) ∧
      (∀ i, e5 d (q i) Disk) ∧
      (∀ i, ∀ z ∈ Disk, Q0 (q i z) = ((theta i, (w i z : C0)), (v i z : C0))) ∧
      (∀ i, InjOn (q i) Disk) ∧
      (∀ i, EqOn (q i) (fun z => q5 phi (j i z)) (sphere (0 : V2) 1)) ∧
      aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
      Nonempty (phi.HomotopyRel psi B0) ∧
      Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
      aau psi = aau phi ∧
      (∀ i, ∀ z : Disk, q5 psi (j i z) = q i z) ∧
      (R ⊆ rG psi ⁻¹' AddCircle.nV p alpha beta) ∧
      (R ⊆ wM psi ⁻¹' AddCircle.nV p a b) ∧
      ∃ G : (q5 phi).HomotopyRel
          (q5 psi) (interior R)ᶜ,
        (∀ t x, (Q0 (G (t, x))).1.1 = aau phi x) ∧
        ∀ t x, x ∈ R → (Q0 (G (t, x))).2 ∈ AddCircle.nV p alpha beta ∧
          (Q0 (G (t, x))).1.2 ∈ AddCircle.nV p a b) ∨
      ∃ i, kp6 e R phi (j i) (theta i) alpha beta a b := by
  classical
  by_cases hinj : ∀ i, InjOn (fun z => q5 phi (j i z)) (sphere (0 : V2) 1)
  · exact Or.inl (ab39
      hd jw F heR j hj hji hjR lW hdis aal hab aam ha horder hb
      fO kJ theta apq i0G hinj)
  · right
    push Not at hinj
    obtain ⟨i, hi⟩ := hinj
    exact ⟨i, ab4J
      phi heR.closed (j i) (hj i) (hji i) (hjR i) (lW i)
      aal aam ha hb fO kJ (theta i) (apq i) hi⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Ann" => m9 8 1
local notation "Q0" => afz.trans ahg
private instance : Fact (0 < p) := ⟨by norm_num⟩
private theorem kp5
    {cut alpha beta aeY awi : ℝ}
    (aal : cut < alpha) (hab : alpha < beta) (aam : beta < cut + p)
    (hd0 : aeY ∈ ({alpha, beta} : Set ℝ))
    (hd1 : awi ∈ ({alpha, beta} : Set ℝ)) (hne : aeY ≠ awi) :
    (∀ t : unitInterval, (awi - aeY) * (t : ℝ) + aeY ∈ Icc alpha beta) ∧
    Function.Injective (fun t : unitInterval =>
      (((awi - aeY) * (t : ℝ) + aeY : ℝ) : C0)) ∧
    (∀ t : unitInterval,
      (((awi - aeY) * (t : ℝ) + aeY : ℝ) : C0) ∈
        ({(alpha : C0), (beta : C0)} : Set C0) ↔ t = 0 ∨ t = 1) ∧
    ∃ side : Bool, (if side then awi else aeY) = alpha := by
  have hrange (t : unitInterval) :
      (awi - aeY) * (t : ℝ) + aeY ∈ Icc alpha beta := by
    rcases hd0 with rfl | hd0 <;> rcases hd1 with rfl | hd1
    all_goals try simp only [mem_singleton_iff] at *
    all_goals subst_vars
    all_goals constructor <;> nlinarith [t.property.1, t.property.2]
  let A := AddCircle.openPartialHomeomorphCoe p cut
  have hsource {x : ℝ} (hx : x ∈ Icc alpha beta) : x ∈ A.source :=
    ⟨aal.trans_le hx.1, hx.2.trans_lt aam⟩
  have hi : Function.Injective (fun t : unitInterval =>
      (((awi - aeY) * (t : ℝ) + aeY : ℝ) : C0)) := by
    intro s t hst
    have h := A.injOn (hsource (hrange s)) (hsource (hrange t)) hst
    apply Subtype.ext
    exact mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm hne)) (by linarith)
  refine ⟨hrange, hi, ?_, ?_⟩
  · intro t
    have heq0 : (((awi - aeY) * ((0 : unitInterval) : ℝ) + aeY : ℝ) : C0) =
        (aeY : C0) := by simp
    have heq1 : (((awi - aeY) * ((1 : unitInterval) : ℝ) + aeY : ℝ) : C0) =
        (awi : C0) := by simp
    have hset : ({(alpha : C0), (beta : C0)} : Set C0) =
        {(aeY : C0), (awi : C0)} := by
      rcases hd0 with rfl | hd0 <;> rcases hd1 with rfl | hd1
      all_goals try simp only [mem_singleton_iff] at *
      all_goals subst_vars
      all_goals first | contradiction | rfl | exact pair_comm _ _
    rw [hset, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro (h | h)
      · exact Or.inl (hi (h.trans heq0.symm))
      · exact Or.inr (hi (h.trans heq1.symm))
    · rintro (rfl | rfl)
      · exact Or.inl heq0
      · exact Or.inr heq1
  · rcases hd0 with hd0 | hd0
    · exact ⟨false, hd0⟩
    · have cGw : aeY = beta := hd0
      rcases hd1 with hd1 | hd1
      · exact ⟨true, hd1⟩
      · exact False.elim (hne (cGw.trans hd1.symm))
private theorem ab4q (H : unitInterval ≃ₜ unitInterval)
    (t : unitInterval) : H t = 0 ∨ H t = 1 ↔ t = 0 ∨ t = 1 := by
  constructor
  · rintro (h | h)
    · have ht : t = H.symm 0 := H.injective (by simp [h])
      rw [ht]
      exact i0J H false
    · have ht : t = H.symm 1 := H.injective (by simp [h])
      rw [ht]
      exact i0J H true
  · rintro (rfl | rfl)
    · exact i0J H.symm false
    · exact i0J H.symm true
theorem ab4r
    {ι : Type*} {e : ι → Qg X0 V3} {R : Set X0}
    {j : ℝ × ℝ → X0} {phi : C(H0, H0)} {c : C(Ann, unitInterval × C0)}
    (awT : dKk e R j phi c)
    (hc : IsCoveringMap c)
    {cut alpha beta aeY awi : ℝ}
    (aal : cut < alpha) (hab : alpha < beta) (aam : beta < cut + p)
    (hd0 : aeY ∈ ({alpha, beta} : Set ℝ))
    (hd1 : awi ∈ ({alpha, beta} : Set ℝ)) (hne : aeY ≠ awi)
    (theta : C0)
    (oA : ∀ z : Ann, q5 phi (j z) =
      bw4 aeY awi theta (c z)) (z : Ann) :
    j z ∈ frontier R ↔
      rG phi (j z) ∈ ({(alpha : C0), (beta : C0)} : Set C0) := by
  obtain ⟨n, arc, _, H, _, _, _, _, _, oL, hmark, hH, _, _⟩ :=
    awT.rrC hc (c z).2
  obtain ⟨i, s, hs⟩ := mem_iUnion.mp (oL.symm.subset (show (c z).2 = (c z).2 from rfl))
  have jU : rG phi (j z) =
      (((awi - aeY) * ((c z).1 : ℝ) + aeY : ℝ) : C0) := by
    exact congrArg Prod.snd ((congrArg Q0 (oA z)).trans
      (c52 aeY awi theta (c z)))
  rw [jU, (kp5 aal hab aam hd0 hd1 hne).2.2.1]
  rw [← hs, ← hH, ab4q]
  exact hmark i s
private theorem ab4s
    {ι : Type*} {e : ι → Qg X0 V3} {f : ℝ → X0}
    (hf : e5 e f (Icc (0 : ℝ) 1)) :
    e5 e (fun t => f (1 - t)) (Icc (0 : ℝ) 1) := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKI, _⟩, _⟩, _⟩ :=
    aa2 (show (0 : ℝ) < 1 by norm_num)
  let A : ℝ →ᴬ[ℝ] ℝ := ContinuousAffineMap.const ℝ ℝ 1 - ContinuousAffineMap.id ℝ ℝ
  have hA : MapsTo A K.space (Icc (0 : ℝ) 1) := by
    intro t ht
    have ht' := hKI.subset ht
    change 0 ≤ 1 - t ∧ 1 - t ≤ 1
    constructor <;> linarith [ht'.1, ht'.2]
  have h := hf.afH K hK
    (show fF A K.space from ⟨K, hK, rfl, K.wY A⟩) hA
  rw [hKI] at h
  apply h.congr
  intro t _
  change f ((ContinuousAffineMap.const ℝ ℝ 1 - ContinuousAffineMap.id ℝ ℝ : ℝ →ᴬ[ℝ] ℝ) t) = f (1 - t)
  rw [ContinuousAffineMap.sub_apply]
  rfl
private theorem ab4t
    {ι : Type*} {e : ι → Qg X0 V3} {R N : Set X0}
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (k left right : C(unitInterval, X0))
    (hk : Topology.IsEmbedding k) (hleft : Topology.IsEmbedding left)
    (hright : Topology.IsEmbedding right)
    (dm5 : left 0 = k 0) (c9P : right 0 = k 1)
    (bbt : ∀ t, k t ∈ frontier N ↔ t = 0 ∨ t = 1)
    (bFi : range k ⊆ interior R)
    (gb2 : range left ⊆ frontier N) (gb3 : range right ⊆ frontier N)
    (rrD : ∀ t, left t ∈ frontier R ↔ t = 1)
    (rrE : ∀ t, right t ∈ frontier R ↔ t = 1)
    (hdis : Disjoint (range left) (range right))
    (f g h : ℝ → X0)
    (hf : e5 e f (Icc (0 : ℝ) 1))
    (hg : e5 e g (Icc (0 : ℝ) 1))
    (hh : e5 e h (Icc (0 : ℝ) 1))
    (hfk : ∀ t : unitInterval, f t = k t)
    (hgl : ∀ t : unitInterval, g t = left t)
    (hhr : ∀ t : unitInterval, h t = right t) :
    ∃ (P : ℝ → X0) (K : Path (left 1) (right 1)),
      e5 e P (Icc (0 : ℝ) 1) ∧
      (∀ t : unitInterval, P t = K t) ∧ Topology.IsEmbedding K ∧
      range K = (range left ∪ range k) ∪ range right ∧
      (∀ t, K t ∈ frontier R ↔ t = 0 ∨ t = 1) := by
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  let a : Path (left 1) (k 0) :=
    { toFun := fun t => left (unitInterval.symm t)
      continuous_toFun := left.continuous.comp unitInterval.continuous_symm
      source' := by simp
      target' := by simpa using dm5 }
  let b : Path (k 0) (k 1) := { toContinuousMap := k, source' := rfl, target' := rfl }
  let c : Path (k 1) (right 1) := { toContinuousMap := right, source' := c9P, target' := rfl }
  have ha : Topology.IsEmbedding a := hleft.comp unitInterval.symmHomeomorph.isEmbedding
  have bzQ : range a = range left := unitInterval.symm_involutive.surjective.range_comp left
  have ab4u : k 1 ∉ range a := by
    rw [bzQ]
    intro hx
    exact disjoint_left.mp hdis hx ⟨0, c9P⟩
  have ab4v : range a ∩ range b ⊆ {k 0} :=
    a.ab4w b (bzQ ▸ gb2)
      (fun t ht => (bbt t).mp ht) ab4u
  have ab4x : range b ∩ range c ⊆ {k 1} := by
    rintro x ⟨⟨t, rfl⟩, hx⟩
    rcases (bbt t).mp (gb3 hx) with ht | ht
    · exact False.elim (disjoint_left.mp hdis ⟨0, dm5⟩ (ht ▸ hx))
    · simp [b, ht]
  have hac : Disjoint (range a) (range c) := by
    rw [bzQ]
    exact hdis
  let K := (a.trans b).trans c
  have hK : Topology.IsEmbedding K :=
    a.ab4y b c ha hk hright ab4v ab4x hac
  have hrange : range K = (range left ∪ range k) ∪ range right := by
    simp only [K, Path.trans_range, bzQ]
    rfl
  let P := fyq (fyq (fun t => g (1 - t)) f) h
  have hga (t : unitInterval) : g (1 - (t : ℝ)) = a t := hgl (unitInterval.symm t)
  have hgab : ∀ t : unitInterval,
      fyq (fun t => g (1 - t)) f t = a.trans b t :=
    rrF a b hga hfk
  have ab4z := (ab4s hg).rrG lV hf (by
    simpa using (hgl 0).trans (dm5.trans (hfk 0).symm))
  have hPL : e5 e P (Icc (0 : ℝ) 1) :=
    ab4z.rrG lV hh (by
      exact (hgab 1).trans ((a.trans b).target.trans (c9P.symm.trans (hhr 0).symm)))
  refine ⟨P, K, hPL, rrF (a.trans b) c hgab hhr,
    hK, hrange, ?_⟩
  intro t
  constructor
  · intro ht
    have hx : K t ∈ (range left ∪ range k) ∪ range right := hrange.subset ⟨t, rfl⟩
    rcases hx with (⟨s, hs⟩ | ⟨s, hs⟩) | ⟨s, hs⟩
    · have hs1 : s = 1 := (rrD s).mp (hs ▸ ht)
      exact Or.inl (hK.injective (hs.symm.trans (hs1 ▸ K.source.symm)))
    · exact False.elim (ht.2 (hs ▸ bFi ⟨s, rfl⟩))
    · have hs1 : s = 1 := (rrE s).mp (hs ▸ ht)
      exact Or.inr (hK.injective (hs.symm.trans (hs1 ▸ K.target.symm)))
  · rintro (rfl | rfl)
    · rw [K.source]
      exact (rrD 1).mpr rfl
    · rw [K.target]
      exact (rrE 1).mpr rfl
theorem ab4A
    {ι η : Type*} {e : ι → Qg X0 V3}
    (oF psi : C(H0, H0)) {R N : Set X0}
    (heR : j3 e R) (hN : IsClosed N) (hNR : N ⊆ R)
    (j : η → ℝ × ℝ → X0)
    (cW : frontier N = (N ∩ frontier R) ∪ ⋃ i, j i '' Ann)
    (hdis : Pairwise (fun i k => Disjoint (j i '' Ann) (j k '' Ann)))
    (hj : ∀ i, Topology.IsEmbedding (fun z : Ann => j i z))
    (aeY awi : η → ℝ) (phase : η → C0)
    (c : η → C(Ann, unitInterval × C0)) (hc : ∀ i, IsCoveringMap (c i))
    (oA : ∀ i (z : Ann), q5 oF (j i z) =
      bw4 (aeY i) (awi i) (phase i) (c i z))
    (awT : ∀ i, dKk e R (j i) oF (c i))
    (nT : EqOn (q5 psi) (q5 oF) (frontier N))
    {cut alpha beta aZj a b : ℝ}
    (aal : cut < alpha) (hab : alpha < beta) (aam : beta < cut + p)
    (ha : aZj < a) (hb : b < aZj + p)
    (hd0 : ∀ i, aeY i ∈ ({alpha, beta} : Set ℝ))
    (hd1 : ∀ i, awi i ∈ ({alpha, beta} : Set ℝ))
    (gdm : ∀ i, aeY i ≠ awi i)
    (bex : frontier R ⊆ rG oF ⁻¹' {(alpha : C0), (beta : C0)})
    (disk : V2 → X0) (theta : C0)
    (failure : kp6 e N psi disk theta alpha beta a b) :
    ∃ (P : ℝ → X0) (K : C(unitInterval, X0)),
      e5 e P (Icc (0 : ℝ) 1) ∧
      (∀ t : unitInterval, P t = K t) ∧ Topology.IsEmbedding K ∧
      range K ⊆ R ∧ (∀ t, K t ∈ frontier R ↔ t = 0 ∨ t = 1) ∧
      (∀ t, K t ∈ interior R ↔ t ≠ 0 ∧ t ≠ 1) ∧
      ∃ F : ((q5 psi).comp K).HomotopyRel
          (ContinuousMap.const unitInterval (q5 psi (K 0)))
          ({0, 1} : Set unitInterval),
        ∀ s t, (Q0 (F (s, t))).1.1 = theta ∧
          (Q0 (F (s, t))).2 ∈ AddCircle.nV p alpha beta ∧
          (Q0 (F (s, t))).1.2 ∈ AddCircle.nV p a b := by
  classical
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  obtain ⟨param, k, _, e4F, u7, hk, cIE, _, bbt, bFi, F, hF⟩ := failure
  have hkN (t : unitInterval) : k t ∈ N := by
    by_cases ht : t = 0 ∨ t = 1
    · exact hN.frontier_subset ((bbt t).mpr ht)
    · exact interior_subset ((bFi t).mpr (by tauto))
  have hkR : range k ⊆ R := by rintro _ ⟨t, rfl⟩; exact hNR (hkN t)
  have aae (t : unitInterval) :
      aau psi (k t) = theta ∧
      rG psi (k t) ∈ AddCircle.nV p alpha beta ∧
      wM psi (k t) ∈ AddCircle.nV p a b := by
    change (Q0 (q5 psi (k t))).1.1 = theta ∧
      (Q0 (q5 psi (k t))).2 ∈ _ ∧
      (Q0 (q5 psi (k t))).1.2 ∈ _
    simpa only [F.apply_zero, ContinuousMap.comp_apply] using hF 0 t
  have aap : q5 psi (k 0) = q5 psi (k 1) :=
    (F.fst_eq_snd (by simp : (1 : unitInterval) ∈ ({0, 1} : Set unitInterval))).symm
  have nag (i : η) : j i '' Ann ⊆ frontier N := by
    rw [cW]
    exact fun x hx => Or.inr (mem_iUnion.mpr ⟨i, hx⟩)
  have gdn (i : η) (z : Ann) : q5 psi (j i z) =
      bw4 (aeY i) (awi i) (phase i) (c i z) :=
    (nT (nag i ⟨z, z.property, rfl⟩)).trans (oA i z)
  have fq (x : X0) (hx : x ∈ frontier N) : x ∈ frontier R ↔
      rG psi x ∈ ({(alpha : C0), (beta : C0)} : Set C0) := by
    have heq : rG psi x = rG oF x :=
      congrArg (fun y => (Q0 y).2) (nT hx)
    rw [heq]
    constructor
    · exact fun ht => bex ht
    · intro ht
      rw [cW] at hx
      rcases hx with hx | hx
      · exact hx.2
      · obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.mp hx
        exact (ab4r (awT i) (hc i)
          aal hab aam (hd0 i) (hd1 i) (gdm i) (phase i) (oA i) ⟨z, hz⟩).mpr ht
  have hboth : k 0 ∈ frontier R ↔ k 1 ∈ frontier R := by
    rw [fq _ ((bbt 0).mpr (Or.inl rfl)),
      fq _ ((bbt 1).mpr (Or.inr rfl))]
    exact Iff.of_eq (congrArg (fun y => (Q0 y).2 ∈
      ({(alpha : C0), (beta : C0)} : Set C0)) aap)
  have hinterior (K : C(unitInterval, X0)) (hKR : range K ⊆ R)
      (kZ : ∀ t, K t ∈ frontier R ↔ t = 0 ∨ t = 1) :
      ∀ t, K t ∈ interior R ↔ t ≠ 0 ∧ t ≠ 1 := by
    intro t
    have hm := hKR ⟨t, rfl⟩
    have hf : K t ∈ frontier R ↔ K t ∉ interior R := by
      rw [heR.closed.frontier_eq]
      exact and_iff_right hm
    rw [← not_or, ← kZ, hf, not_not]
  by_cases hstart : k 0 ∈ frontier R
  · have j6 := hboth.mp hstart
    have kZ (t : unitInterval) : k t ∈ frontier R ↔ t = 0 ∨ t = 1 := by
      constructor
      · intro ht
        by_contra rP
        exact ht.2 (interior_mono hNR ((bFi t).mpr (by tauto)))
      · rintro (rfl | rfl)
        · exact hstart
        · exact j6
    exact ⟨disk ∘ param, k, e4F, fun t => (u7 t).2, hk, hkR, kZ,
      hinterior k hkR kZ, F, hF⟩
  have j6 : k 1 ∉ frontier R := fun h => hstart (hboth.mpr h)
  have ab4B : range k ⊆ interior R := by
    rintro _ ⟨t, rfl⟩
    by_cases ht : t = 0 ∨ t = 1
    · have hnot : k t ∉ frontier R := by rcases ht with rfl | rfl; exact hstart; exact j6
      have hm := hkR ⟨t, rfl⟩
      rw [heR.closed.frontier_eq] at hnot
      exact not_not.mp (fun hi => hnot ⟨hm, hi⟩)
    · exact interior_mono hNR ((bFi t).mpr (by tauto))
  have ao3 (t : unitInterval) (ht : t = 0 ∨ t = 1) (hnt : k t ∉ frontier R) :
      ∃ (i : η) (z : Ann), j i z = k t := by
    have hx := (bbt t).mpr ht
    rw [cW] at hx
    rcases hx with hx | hx
    · exact False.elim (hnt hx.2)
    · obtain ⟨i, z, hz, hzk⟩ := mem_iUnion.mp hx
      exact ⟨i, ⟨z, hz⟩, hzk⟩
  obtain ⟨i0, z0, hz0⟩ := ao3 0 (Or.inl rfl) hstart
  obtain ⟨i1, z1, hz1⟩ := ao3 1 (Or.inr rfl) j6
  have hn0 : j i0 z0 ∉ frontier R := hz0 ▸ hstart
  have hn1 : j i1 z1 ∉ frontier R := hz1 ▸ j6
  choose side kH using fun i =>
    (kp5 aal hab aam (hd0 i) (hd1 i) (gdm i)).2.2.2
  have ab4C :
      ∃ (l r : C(unitInterval, Ann)) (ql qr : ℝ → ℝ × ℝ),
        gdo e R (j i0) (c i0) z0 (side i0) l ql ∧
        gdo e R (j i1) (c i1) z1 (side i1) r qr ∧
        Disjoint (range (fun t => j i0 (l t))) (range (fun t => j i1 (r t))) := by
    by_cases hi : i0 = i1
    · subst i1
      have heq : c i0 z0 = c i0 z1 := by
        have hh := congrArg Q0 (hz0 ▸ hz1 ▸ aap)
        rw [gdn, gdn, c52,
          c52] at hh
        exact Prod.ext
          ((kp5 aal hab aam (hd0 i0) (hd1 i0) (gdm i0)).2.1
            (congrArg Prod.snd hh))
          (congrArg (fun y : (C0 × C0) × C0 => y.1.1) hh)
      let z : Bool → Ann := fun s => if s then z1 else z0
      obtain ⟨tail, q, ht, hd⟩ := (awT i0).rrH (hc i0) z
        (by intro s; cases s; exact hn0; exact hn1)
        heq (fun _ => side i0)
      have hzne : z false ≠ z true := by
        intro h
        exact cIE (hz0.symm.trans ((congrArg (fun w : Ann => j i0 w) h).trans hz1))
      refine ⟨tail false, tail true, q false, q true, ht false, ht true, ?_⟩
      apply disjoint_left.mpr
      rintro _ ⟨s, hs⟩ ⟨t, ht'⟩
      have hst := (hj i0).injective (hs.trans ht'.symm)
      exact disjoint_left.mp (hd hzne) ⟨s, rfl⟩ ⟨t, hst.symm⟩
    · obtain ⟨l, ql, hl⟩ := (awT i0).rrI (hc i0) z0 hn0 (side i0)
      obtain ⟨r, qr, hr⟩ := (awT i1).rrI (hc i1) z1 hn1 (side i1)
      refine ⟨l, r, ql, qr, hl, hr, (hdis hi).mono ?_ ?_⟩
      · rintro _ ⟨t, rfl⟩
        exact ⟨l t, (l t).property, rfl⟩
      · rintro _ ⟨t, rfl⟩
        exact ⟨r t, (r t).property, rfl⟩
  obtain ⟨l, r, ql, qr, hl, hr, ab4D⟩ := ab4C
  let left : C(unitInterval, X0) := ⟨fun t => j i0 (l t), (hj i0).continuous.comp l.continuous⟩
  let right : C(unitInterval, X0) := ⟨fun t => j i1 (r t), (hj i1).continuous.comp r.continuous⟩
  have dm5 : left 0 = k 0 := (congrArg (fun z : Ann => j i0 z) hl.start).trans hz0
  have c9P : right 0 = k 1 := (congrArg (fun z : Ann => j i1 z) hr.start).trans hz1
  have gb2 : range left ⊆ frontier N := by
    rintro _ ⟨t, rfl⟩
    exact nag i0 ⟨l t, (l t).property, rfl⟩
  have gb3 : range right ⊆ frontier N := by
    rintro _ ⟨t, rfl⟩
    exact nag i1 ⟨r t, (r t).property, rfl⟩
  obtain ⟨P, K, hP, hPK, hK, hKrange, j5y⟩ :=
    ab4t heR.compatible k left right hk
      ((hj i0).comp hl.embedding) ((hj i1).comp hr.embedding)
      dm5 c9P bbt ab4B gb2 gb3 hl.proper hr.proper ab4D
      (disk ∘ param) (j i0 ∘ ql) (j i1 ∘ qr) e4F hl.rrJ hr.rrJ
      (fun t => (u7 t).2) (fun t => congrArg (j i0) (hl.parameter t))
      (fun t => congrArg (j i1) (hr.parameter t))
  have hKR : range K ⊆ R := by
    rw [hKrange]
    exact union_subset (union_subset (gb2.trans (hN.frontier_subset.trans hNR)) hkR)
      (gb3.trans (hN.frontier_subset.trans hNR))
  have rrK {i : η} {z : Ann} {tail : C(unitInterval, Ann)} {q : ℝ → ℝ × ℝ}
      (ht : gdo e R (j i) (c i) z (side i) tail q)
      {s : unitInterval} (hz : j i z = k s) (t : unitInterval) :
      aau psi (j i (tail t)) = theta ∧
      rG psi (j i (tail t)) ∈ AddCircle.nV p alpha beta ∧
      wM psi (j i (tail t)) ∈ AddCircle.nV p a b := by
    have evm := (congrArg Q0 (gdn i (tail t))).trans
      (c52 (aeY i) (awi i) (phase i) (c i (tail t)))
    have bwr := (congrArg Q0 (gdn i z)).trans
      (c52 (aeY i) (awi i) (phase i) (c i z))
    have ab4E : (c i z).2 = theta :=
      (congrArg (fun y : (C0 × C0) × C0 => y.1.1) bwr).symm.trans (hz ▸ (aae s).1)
    have ab4F : phase i ∈ AddCircle.nV p a b := by
      have h : wM psi (j i z) = phase i :=
        congrArg (fun y : (C0 × C0) × C0 => y.1.2) bwr
      rw [← h, hz]
      exact (aae s).2.2
    change (Q0 (q5 psi (j i (tail t)))).1.1 = theta ∧
      (Q0 (q5 psi (j i (tail t)))).2 ∈ _ ∧
      (Q0 (q5 psi (j i (tail t)))).1.2 ∈ _
    rw [evm, ht.phase]
    exact ⟨ab4E, ⟨_, (kp5 aal hab aam
      (hd0 i) (hd1 i) (gdm i)).1 _, rfl⟩, ab4F⟩
  have nah (t : unitInterval) :
      aau psi (K t) = theta ∧
      rG psi (K t) ∈ AddCircle.nV p alpha beta ∧
      wM psi (K t) ∈ AddCircle.nV p a b := by
    have hm := hKrange.subset (mem_range_self t)
    rcases hm with (⟨s, hs⟩ | ⟨s, hs⟩) | ⟨s, hs⟩
    · exact hs ▸ rrK hl hz0 s
    · exact hs ▸ aae s
    · exact hs ▸ rrK hr hz1 s
  have ao4 {i : η} {z : Ann} {tail : C(unitInterval, Ann)} {q : ℝ → ℝ × ℝ}
      (ht : gdo e R (j i) (c i) z (side i) tail q) :
      Q0 (q5 psi (j i (tail 1))) =
        (((c i z).2, phase i), (alpha : C0)) := by
    rw [gdn, c52, ht.endpoint]
    have hh := kH i
    cases hs : side i <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at hh ⊢
    all_goals simp [hh]
  have rP : q5 psi (K 0) = q5 psi (K 1) := by
    apply (Q0).injective
    rw [K.source, K.target]
    change Q0 (q5 psi (j i0 (l 1))) =
      Q0 (q5 psi (j i1 (r 1)))
    rw [ao4 hl, ao4 hr]
    refine Prod.ext ?_ rfl
    have heq := congrArg (fun x => (Q0 x).1) aap
    rw [← hz0, ← hz1, gdn, gdn,
      c52, c52] at heq
    exact heq
  obtain ⟨G, hG⟩ := rrB
    ((q5 psi).comp K.toContinuousMap) rP aal aam ha hb
    (fun t => (nah t).2.1) (fun t => (nah t).2.2) theta (fun t => (nah t).1)
  exact ⟨P, K.toContinuousMap, hP, hPK, hK, hKR, j5y,
    hinterior K.toContinuousMap hKR j5y, G, hG⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Ann" => m9 8 1
theorem rrk
    {ι κ : Type*} (e : ι → OpenPartialHomeomorph X0 V3)
    (d : κ → OpenPartialHomeomorph X0 V3)
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F0 : (ContinuousMap.id H0).HomotopyRel phi B0)
    {R : Set X0} (hI : alo e R)
    (a2j : ∀ x : R, Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(R, X0)) x))
    {cut alpha beta aZj u v : ℝ}
    (aal : cut < alpha) (aam : beta < cut + p)
    (hu : aZj < u) (hv : v < aZj + p)
    (fO : R ⊆ rG phi ⁻¹' AddCircle.nV p alpha beta)
    (kJ : R ⊆ wM phi ⁻¹' AddCircle.nV p u v)
    (j : ℝ × ℝ → X0) (hj : j '' Ann ⊆ frontier R)
    (c : C(Ann, unitInterval × C0)) (hc : IsCoveringMap c)
    (aeY awi : ℝ) (theta : C0)
    (hvalue : ∀ z : Ann, q5 phi (j z) =
      bw4 aeY awi theta (c z)) :
    ∃ a ∈ Ioo (p / 4) (p / 3), ∃ b ∈ Ioo (2 * p / 3) (3 * p / 4),
      (∀ t ∈ ({a, b} : Set ℝ), bVg e R phi (t : C0)) ∧
      ∃ (psi : C(H0, H0)) (A : Set X0), IsCompact A ∧ A ⊆ interior R ∧
        (∀ x ∉ A, q5 psi x = q5 phi x) ∧
        rG psi = rG phi ∧
        wM psi = wM phi ∧
        aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
        Nonempty (phi.HomotopyRel psi B0) ∧ Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
        Nonempty ((q5 phi).HomotopyRel (q5 psi) (interior R)ᶜ) ∧
        cFe e R psi a b ∧
        (∀ xi : C0, (frontier R ∩ aau psi ⁻¹' {xi}).Nonempty) ∧
        (∀ side : Bool, alo e (R ∩ aau psi ⁻¹'
          AddCircle.nV p (if side then b else a) (if side then a + p else b))) ∧
        ∀ t ∈ ({a, b} : Set ℝ),
          let S := R ∩ aau psi ⁻¹' {(t : C0)}
          ∃ (n : ℕ) (T : Fin n → Set X0),
            (⋃ i, T i) = S ∧ Pairwise (fun i k => Disjoint (T i) (T k)) ∧
            ∀ i, IsCompact (T i) ∧ IsPathConnected (T i) ∧
              (∀ x ∈ T i, connectedComponentIn S x = T i) ∧
              ∃ (H : D ≃ₜ T i) (k : V2 → X0), e5 e k D ∧
                Topology.IsEmbedding (fun z : D => k z) ∧ MapsTo k D R ∧
                (∀ z : D, k z = (H z : X0)) ∧ k '' D = T i ∧
                ∀ z : D, k z ∈ frontier R ↔ (z : V2) ∈ Q := by
  obtain ⟨a, ha, b, hb, hreg, psi, A, hA, hAR, nT, daj, d6X,
      aad, aXE, ⟨auY⟩, b3G, bt1, fq, yP, ahw⟩ :=
    ab31 e d hd phi jw F0 hI a2j
      aal aam hu hv fO kJ j hj c hc aeY awi theta hvalue
  have gYi : R ⊆ rG psi ⁻¹' AddCircle.nV p alpha beta := by
    rw [daj]
    exact fO
  have gYj : R ⊆ wM psi ⁻¹' AddCircle.nV p u v := by
    rw [d6X]
    exact kJ
  have hab : a < b := by linarith [ha.2, hb.1]
  have bnf : (a : C0) ≠ (b : C0) := by
    intro h
    exact hab.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico
      (show a ∈ Ico (0 : ℝ) (0 + p) by constructor <;> linarith [ha.1, ha.2])
      (show b ∈ Ico (0 : ℝ) (0 + p) by constructor <;> linarith [hb.1, hb.2])).mp h)
  refine ⟨a, ha, b, hb, hreg, psi, A, hA, hAR, nT, daj, d6X,
    aad, aXE, ⟨auY⟩, b3G, bt1, fq, ahw, ?_⟩
  intro t ht
  have halts :
      let S := R ∩ aau psi ⁻¹' {(t : C0)}
      ∃ (n : ℕ) (T : Fin n → Set X0),
        (⋃ i, T i) = S ∧ Pairwise (fun i k => Disjoint (T i) (T k)) ∧
        ∀ i, IsCompact (T i) ∧ IsPathConnected (T i) ∧
          (∀ x ∈ T i, connectedComponentIn S x = T i) ∧
          ((∃ (H : D ≃ₜ T i) (k : V2 → X0), e5 e k D ∧
            Topology.IsEmbedding (fun z : D => k z) ∧ MapsTo k D R ∧
            (∀ z : D, k z = (H z : X0)) ∧ k '' D = T i ∧
            ∀ z : D, k z ∈ frontier R ↔ (z : V2) ∈ Q) ∨
          (Disjoint (T i) (frontier R) ∧ Nonempty (oG e (T i)) ∧
            ∃ B : Set X0, IsCompact B ∧ B ⊆ interior R ∧
              Nonempty (adW e B (T i)))) := by
    rcases ht with rfl | rfl
    · exact naa e phi psi auY hI hA hAR
        nT bnf (hreg _ (Or.inl rfl)) (bt1.aHW false).1 (bt1.aHW false).2.1
        aal aam hu hv gYi gYj (bt1.groups _ (Or.inl rfl))
    · exact naa e phi psi auY hI hA hAR
        nT bnf.symm (hreg _ (Or.inr rfl)) (bt1.aHW false).1
        (by simpa only [union_comm] using (bt1.aHW false).2.1)
        aal aam hu hv gYi gYj (bt1.groups _ (Or.inr rfl))
  obtain ⟨n, T, hcover, hdis, aDX⟩ := halts
  refine ⟨n, T, hcover, hdis, ?_⟩
  intro i
  obtain ⟨hTi, hconn, hcomp, aj9 | aaW⟩ := aDX i
  · exact ⟨hTi, hconn, hcomp, aj9⟩
  · have hsub : T i ⊆ R ∩ aau psi ⁻¹' {(t : C0)} := by
      rw [← hcover]
      exact subset_iUnion T i
    obtain ⟨x, hx, ag8⟩ := yP t ht (T i) hconn.nonempty hsub hcomp
    exact (disjoint_left.mp aaW.1 hx ag8).elim
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
theorem ab5Y
    {E : Type*} [Qa E] {K : Set E} (hK : Qh K)
    {R : Set X0} {r : ℝ} (hr : 0 ≤ r) (c : E × ℝ → X0)
    (hc : Qk c (K ×ˢ Icc (-r) r))
    (hi : Topology.IsEmbedding (fun z : (K ×ˢ Icc (-r) r : Set (E × ℝ)) => c z))
    (hzero : c '' (K ×ˢ ({0} : Set ℝ)) = frontier R)
    (phi psi : C(H0, H0))
    (F : (q5 phi).HomotopyRel
      (q5 psi) (interior R)ᶜ)
    (g : C(K, C0 × C0)) (hg : IsCoveringMap g)
    (ad7 : ∀ x : K, (Q0 (q5 phi (c (x, 0)))).1 = g x) :
    ∃ G : C(frontier R, C0 × C0), IsCoveringMap G ∧
      ∀ x : frontier R, G x = (Q0 (q5 psi x)).1 := by
  let : Fact (0 < p) := ⟨by norm_num⟩
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have h0 : (0 : ℝ) ∈ Icc (-r) r := ⟨neg_nonpos.mpr hr, hr⟩
  have hmem (x : K) : c (x, 0) ∈ frontier R :=
    hzero.subset ⟨(x, 0), ⟨x.property, rfl⟩, rfl⟩
  have hcont : Ql (fun x : K => c ((x : E), 0)) :=
    hc.comp_continuous (continuous_subtype_val.prodMk continuous_const)
      (fun x => ⟨x.property, h0⟩)
  let zero : C(K, frontier R) := ⟨fun x => ⟨c (x, 0), hmem x⟩, hcont.subtype_mk _⟩
  have hbij : Function.Bijective zero := by
    constructor
    · intro x y hxy
      have h := hi.injective (a₁ := ⟨(x, 0), x.property, h0⟩)
        (a₂ := ⟨(y, 0), y.property, h0⟩) (congrArg Subtype.val hxy)
      exact Subtype.ext (congrArg
        (fun z : (K ×ˢ Icc (-r) r : Set (E × ℝ)) => (z : E × ℝ).1) h)
    · intro x
      obtain ⟨⟨z, t⟩, ⟨hz, ht⟩, hzx⟩ := hzero.symm.subset x.property
      have ht0 : t = 0 := ht
      subst t
      exact ⟨⟨z, hz⟩, Subtype.ext hzx⟩
  let H : K ≃ₜ frontier R :=
    (Equiv.ofBijective zero hbij).toHomeomorphOfContinuousClosed
      zero.continuous zero.continuous.isClosedMap
  let G : C(frontier R, C0 × C0) := g.comp ⟨H.symm, H.symm.continuous⟩
  refine ⟨G, hg.comp_homeomorph H.symm, ?_⟩
  intro x
  have hval : c (H.symm x, 0) = x := congrArg Subtype.val (H.apply_symm_apply x)
  have nT := F.fst_eq_snd (show (x : X0) ∈ (interior R)ᶜ from x.property.2)
  change g (H.symm x) = _
  rw [← ad7, hval, nT]
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "E3" => ((ℝ × ℝ) × ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
theorem rsA
    {ι κ : Type*} {e : ι → Qg X0 V3}
    {d : κ → Qg X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    {N : Set X0} (he : j3 e N) (hN : Qh N) (hne : N.Nonempty)
    {u v a b alpha beta : ℝ} (huv : u < v) (hab : a < b) (aal : alpha < beta)
    (apq : v < u + p) (kJ : b < a + p) (fO : beta < alpha + p)
    (aCm : C(frontier N, frontier ((Icc u v ×ˢ Icc a b) ×ˢ Icc alpha beta)))
    (hvalue : ∀ x : frontier N, Q0 (q5 phi x) =
      (((((aCm x : E3).1.1) : C0), (((aCm x : E3).1.2) : C0)),
        (((aCm x : E3).2) : C0)))
    (hc : IsCoveringMap aCm) :
    ∃ (n : ℕ) (S : Fin n → Set X0),
      Pairwise (fun i j => Disjoint (S i) (S j)) ∧ (⋃ i, S i) = frontier N ∧
      ∀ i, Qh (S i) ∧ (S i).Nonempty ∧
        Nonempty (oG e (S i)) ∧
        ∀ x ∈ S i, connectedComponentIn (frontier N) x = S i := by
  classical
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  let : CompactSpace (frontier N) := isCompact_iff_compactSpace.mp
    (hN.of_isClosed_subset isClosed_frontier he.closed.frontier_subset)
  let Sphere := sphere (0 : V3) 1
  let : CompactSpace Sphere := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let : SimplyConnectedSpace Sphere := ftt.1
  let : LocallyPathConnectedSpace Sphere := ftt.2
  obtain ⟨B, hB⟩ := rsC huv hab aal
  let base : C(Sphere, frontier ((Icc u v ×ˢ Icc a b) ×ˢ Icc alpha beta)) := B
  let z0 : Sphere := ⟨fun _ => 1, by simp [Sphere]⟩
  obtain ⟨n, face, n8, hdis, oL, jU⟩ :=
    hc.ab56 base B.injective z0
  have evh : (⋃ i, range (face i)) = univ := by
    rw [oL]
    have hb : range base = univ := B.surjective.range_eq
    rw [hb, preimage_univ]
  let f (i : Fin n) : Sphere → X0 := fun z => face i z
  let S (i : Fin n) : Set X0 := range (f i)
  have hfc (i : Fin n) : Ql (f i) := continuous_subtype_val.comp (face i).continuous
  have hfi (i : Fin n) : IsEmbedding (f i) := IsEmbedding.subtypeVal.comp (n8 i)
  have hSS (i : Fin n) : S i ⊆ frontier N := by
    rintro _ ⟨z, rfl⟩
    exact (face i z).property
  have hScompact (i : Fin n) : Qh (S i) := isCompact_range (hfc i)
  have aP4 : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    exact disjoint_left.mp (hdis hij) ⟨z, rfl⟩ ⟨w, Subtype.ext hw⟩
  have rsD : (⋃ i, S i) = frontier N := by
    apply le_antisymm (iUnion_subset hSS)
    intro x hx
    have hmem : (⟨x, hx⟩ : frontier N) ∈ ⋃ i, range (face i) := evh.symm ▸ mem_univ _
    obtain ⟨i, z, hz⟩ := mem_iUnion.mp hmem
    exact mem_iUnion.mpr ⟨i, z, congrArg Subtype.val hz⟩
  obtain ⟨s, A, HB, j, lift, hA, hj, aOM, hlift, i05⟩ :=
    rsv hd jw he hN hne
      huv hab aal apq kJ fO aCm hvalue
  have ab57 := naW hlift
  have ejQ : IsLocallyInjective (fun z : A.space => lift z) := by
    intro z
    obtain ⟨U, hU, hzU, iRI⟩ :=
      (hc.isLocalHomeomorph.comp HB.isLocalHomeomorph).isLocallyInjective z
    refine ⟨U, hU, hzU, ?_⟩
    intro y hy w hw heq
    apply iRI hy hw
    apply Subtype.ext
    exact (i05 y).symm.trans (heq.trans (i05 w))
  obtain ⟨J, hJ, hJS⟩ := a2d (ι := Fin 3)
  obtain ⟨cxr, cie, atC⟩ := hB
  have aaW (i : Fin n) : Nonempty (oG e (S i)) := by
    let q (z : V3) : (s → ℝ × V3) :=
      if hz : z ∈ Sphere then HB.symm (face i ⟨z, hz⟩) else 0
    have hq (z : Sphere) : q z = (HB.symm (face i z) : s → ℝ × V3) := by
      simp only [q, dif_pos z.property]
    have aVd : Qk q Sphere := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtype_val.comp (HB.symm.continuous.comp (face i).continuous)).congr
        (fun z => (hq z).symm)
    have hqA : MapsTo q Sphere A.space := by
      intro z hz
      rw [hq ⟨z, hz⟩]
      exact (HB.symm (face i ⟨z, hz⟩)).property
    have bzH : e5 na3 (lift ∘ q) Sphere := by
      apply (naW cie).congr
      intro z hz
      change cxr z = lift (q z)
      rw [hq ⟨z, hz⟩, i05, HB.apply_symm_apply]
      exact (atC ⟨z, hz⟩).symm.trans (congrArg Subtype.val (jU i ⟨z, hz⟩)).symm
    have akv : fF q Sphere := by
      have h := ab57.na4
        (rsw huv hab aal).compatible A hA ejQ J hJ
        (by simpa only [hJS] using aVd) (by simpa only [hJS] using hqA)
        (by simpa only [hJS] using bzH)
      simpa only [hJS] using h
    have hjq := hj.afH J hJ
      (by simpa only [hJS] using akv) (by simpa only [hJS] using hqA)
    refine ⟨⟨(hfi i).toHomeomorph, j ∘ q, ?_, ?_⟩⟩
    · intro z
      change j (q z) = f i z
      rw [hq z, aOM, HB.apply_symm_apply]
    · simpa only [hJS] using hjq
  refine ⟨n, S, aP4, rsD, fun i =>
    ⟨hScompact i, ⟨f i z0, z0, rfl⟩, aaW i, ?_⟩⟩
  intro x hx
  have hclopen : IsClopen ((Subtype.val : frontier N → X0) ⁻¹' S i) := by
    have h := Poincare.Topology.i09
      S (fun i => (hScompact i).isClosed) aP4 i
    exact h.preimage (Homeomorph.setCongr rsD.symm).continuous
  apply le_antisymm
  · rw [connectedComponentIn_eq_image (hSS i hx)]
    rintro _ ⟨y, hy, rfl⟩
    exact hclopen.connectedComponent_subset hx hy
  · exact (isPreconnected_range (hfc i)).subset_connectedComponentIn hx (hSS i)
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.acr.cp2
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
private instance : Fact (0 < p) := ⟨by norm_num⟩
variable {α β : Type*} {e : α → Qg X V3}
  {d : β → Qg X V3} {phi : C(H, H)}
  {M : eEn e d phi} {uv : ℝ × ℝ} (m : cp2 M uv)
private theorem abWN
    (u : V2 × ℝ → X)
    (jG : ∀ z ∈ D, u (z, m.width / 2) = m.product.map (z, (1 / 2 : ℝ)))
    (j4 : ∀ z ∈ D, u (z, p - m.width / 2) = m.product.map (z, -(1 / 2 : ℝ)))
    (ahi : ∀ z ∈ Q, ∀ t ∈ Icc (m.width / 2) (p - m.width / 2),
      u (z, t) = m.cWR (z, t))
    (z : Q) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) p) :
    m.product.b78 m.width p u (z, t) = m.cWR (z, t) := by
  have hg : m.width / 2 < p - m.width / 2 := by linarith [m.a7g]
  have hzD : (z : V2) ∈ D := sphere_subset_closedBall z.property
  by_cases hlo : t ≤ m.width / 2
  · have hb := @fx7 m.width m.anr (z, t) ⟨hzD, ht.1, hlo⟩
    rw [dJ3] at hb
    have hi : t / m.width ∈ I := ⟨by linarith [hb.2.1], by linarith [hb.2.2]⟩
    rw [m.product.d0g m.width p u hlo, dJ3,
      m.gXH z z.property _ hi, mul_div_cancel₀ _ m.anr.ne']
  · by_cases hup : p - m.width / 2 ≤ t
    · have hb := @fx8 m.width p m.anr (z, t) ⟨hzD, hup, ht.2⟩
      rw [dJ4] at hb
      have hi : (t - p) / m.width ∈ I := ⟨by linarith [hb.2.1], by linarith [hb.2.2]⟩
      rw [m.product.d0h hg u hup, dJ4,
        m.gXH z z.property _ hi, mul_div_cancel₀ _ m.anr.ne',
        m.d0d z z.property (t - p),
        m.d0d z z.property t, AddCircle.coe_sub,
        AddCircle.coe_period, sub_zero]
    · have hmid : t ∈ Icc (m.width / 2) (p - m.width / 2) :=
        ⟨(not_le.mp hlo).le, (not_le.mp hup).le⟩
      rw [m.product.dJ5 m.anr hg u jG j4 ⟨hzD, hmid⟩]
      exact ahi z z.property t hmid
theorem abWO
    (hd : aex (Fin 1) (Fin 2) L d)
    (huv : uv ∈ ({(M.a, M.b), (M.b, M.a + p)} : Set (ℝ × ℝ))) :
    ∃ (G : (D × C) ≃ₜ wQ M.eta uv.1 uv.2) (f : V2 × ℝ → X),
      e5 e f (D ×ˢ Icc (0 : ℝ) p) ∧
      (∀ z : D, ∀ t ∈ Icc (0 : ℝ) p, (G (z, (t : C)) : X) = f (z, t)) ∧
      ∀ z : Q, ∀ t : C,
        (G (⟨z, sphere_subset_closedBall z.property⟩, t) : X) =
          m.ejn (z, t) := by
  let : T2Space X := ((Homeomorph.refl (Fin 1 → ℝ)).prodCongr
    (aHc (Fin 2))).isEmbedding.t2Space
  let : Qm X := ((Homeomorph.refl (Fin 1 → ℝ)).prodCongr
    (aHc (Fin 2))).connectedSpace_iff.mpr inferInstance
  have hopen : IsOpen ((Subtype.val : wQ M.eta uv.1 uv.2 → X) ⁻¹'
      m.product.acw) := (m.roi (1 / 2) (by norm_num) (by norm_num)).1
  have hg : m.width / 2 < p - m.width / 2 := by linarith [m.a7g]
  obtain ⟨HC, u, hu, aw6, _, _, jG, j4, ahi⟩ :=
    m.product.abVI (M.rok uv huv)
      (bRh M.eta uv.1 uv.2) hopen m.cWR hg
      m.abVQ m.abVR
      (m.abVW hd huv) m.abVO
      m.abVP
  obtain ⟨G, hPL, oL, _, _, _⟩ := m.product.abWP
    (M.geometry.domains uv huv) (bRh M.eta uv.1 uv.2)
    hopen m.anr hg HC u hu aw6 jG j4
  refine ⟨G, m.product.b78 m.width p u, hPL, oL, ?_⟩
  intro z t
  let s := AddCircle.equivIco p 0 t
  have hs : (s : ℝ) ∈ Icc (0 : ℝ) p :=
    ⟨s.property.1, by simpa only [zero_add] using s.property.2.le⟩
  have hst : ((s : ℝ) : C) = t := AddCircle.coe_equivIco
  rw [← hst, oL _ _ hs, m.abWN u jG j4 ahi z s hs,
    m.d0d z z.property s]
end PoincareMT.aY.acr.cp2
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Ann" => m9 8 1
local notation "First" => Set.ofPred (fun x : P2 => depth 8 x = -1)
local notation "Last" => Set.ofPred (fun x : P2 => depth 8 x = 1)
theorem acva
    {X ι : Type*} [MetricSpace X]
    {e : ι → Qg X V3} {R : Set X} (F : Bool → Set X)
    (hR : Qh R) (he : j3 e R) (hF : ∀ b, F b ⊆ frontier R)
    (aRc : IsOpen ((Subtype.val : frontier R → X) ⁻¹' F true))
    (bt9 : Disjoint (F false) (F true)) {f g : P2 → X}
    (hf : e5 e f Ann) (hg : e5 e g Ann)
    (hfi : InjOn f Ann) (hgi : InjOn g Ann) (hfR : MapsTo f Ann R) (hgR : MapsTo g Ann R)
    (hfp : ∀ x ∈ Ann, f x ∈ frontier R ↔ x ∈ frontier Ann)
    (hgp : ∀ x ∈ Ann, g x ∈ frontier R ↔ x ∈ frontier Ann)
    (aZ8 : ∀ x ∈ Ann, f x ∈ F false ↔ depth 8 x = -1)
    (a5U : ∀ x ∈ Ann, g x ∈ F false ↔ depth 8 x = -1)
    (bRR : MapsTo f (Ann ∩ Last) (F true)) (cFj : MapsTo g (Ann ∩ Last) (F true))
    (p : X) (hpoint : ((f '' Ann) ∩ (g '' Ann)) ∩ F false = {p})
    (fq : ∀ x ∈ Ann ∩ frontier Ann, f x ∈ g '' Ann →
      ∃ B : aes e (g '' Ann) (f '' Ann) (f x) true,
        (∀ z ∈ B.coordinates.source, B.chart.symm z ∈ R ↔ 0 ≤ (B.coordinates z).1.2) ∧
        ∀ z ∈ B.coordinates.source, B.chart.symm z ∈ frontier R ↔ (B.coordinates z).1.2 = 0)
    (hinterior : ∀ x ∈ Ann \ frontier Ann, f x ∈ g '' Ann →
      Nonempty (aes e (g '' Ann) (f '' Ann) (f x) false)) :
    ∃ k : P2 → X, e5 e k Ann ∧ IsEmbedding (fun x : Ann ↦ k x) ∧
      MapsTo k Ann R ∧ EqOn k f (Ann ∩ First) ∧ MapsTo k (Ann ∩ Last) (F true) ∧
      (∀ x ∈ Ann, k x ∈ frontier R ↔ x ∈ frontier Ann) ∧
      (∀ x ∈ Ann, k x ∈ F false ↔ depth 8 x = -1) ∧
      ((k '' Ann) ∩ (g '' Ann)) ∩ F false = {p} ∧
      Ann ∩ k ⁻¹' (g '' Ann) ⊆ Ann ∩ f ⁻¹' (g '' Ann) ∧
      EqOn k f (Ann ∩ k ⁻¹' (g '' Ann)) ∧
      Nat.card (ConnectedComponents (Ann ∩ k ⁻¹' (g '' Ann) : Set P2)) ≤
        Nat.card (ConnectedComponents (Ann ∩ f ⁻¹' (g '' Ann) : Set P2)) ∧
      (∀ x : (Ann ∩ g ⁻¹' (k '' Ann) : Set P2),
        ∃ y : (Ann ∩ g ⁻¹' (k '' Ann) : Set P2),
          ConnectedComponents.mk x = ConnectedComponents.mk y ∧ depth 8 (y : P2) = -1) ∧
      (∀ x ∈ Ann ∩ frontier Ann, k x ∈ g '' Ann →
        ∃ B : aes e (g '' Ann) (k '' Ann) (k x) true,
          (∀ z ∈ B.coordinates.source, B.chart.symm z ∈ R ↔ 0 ≤ (B.coordinates z).1.2) ∧
          ∀ z ∈ B.coordinates.source, B.chart.symm z ∈ frontier R ↔ (B.coordinates z).1.2 = 0) ∧
      ∀ x ∈ Ann \ frontier Ann, k x ∈ g '' Ann →
        Nonempty (aes e (g '' Ann) (k '' Ann) (k x) false) := by
  classical
  generalize hn : Nat.card (ConnectedComponents (Ann ∩ f ⁻¹' (g '' Ann) : Set P2)) = n
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    obtain ⟨m, hm, hmi, hmR, ksu, hmp, rAW, kp4, rAX, acvo, hmb, rAY⟩ :=
      aH2.acqR hR he (hF false)
        hf hg hfi hgi hfR hgR hfp hgp aZ8 a5U p hpoint fq hinterior
    have m0c : InjOn m Ann := by
      intro x hx y hy hxy
      exact congrArg Subtype.val (hmi.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
    have rAZ : ∀ x ∈ Ann, m x ∈ F false ↔ depth 8 x = -1 := by
      intro x hx
      exact (aH2.rzW (hF false) hfp hmp ksu x hx).trans
        (aZ8 x hx)
    have rA0 : ((m '' Ann) ∩ (g '' Ann)) ∩ F false = {p} :=
      (aH2.rzX (hF false) hfp hmp ksu).trans hpoint
    have rA1 : EqOn m f (Ann ∩ First) := by
      intro x hx
      exact ksu ((bzm x).mpr (Or.inl hx.2))
    have ksv : MapsTo m (Ann ∩ Last) (F true) := by
      intro x hx
      rw [ksu ((bzm x).mpr (Or.inr hx.2))]
      exact bRR hx
    rcases acvp F hR he hF aRc bt9
      hm hg m0c hgi hmR hgR hmp hgp rAZ a5U ksv cFj p rA0 acvo hmb rAY with
      yP | hstep
    · exact ⟨m, hm, hmi, hmR, rA1, ksv, hmp, rAZ, rA0, rAW, kp4,
        rAX.trans hn.le, yP, hmb, rAY⟩
    · obtain ⟨k, hk, hki, hkR, eAn, ger, hkp, dij, dKs, cwq, cpk,
        dgC, hkb, bFi⟩ := hstep
      have bB0 : InjOn k Ann := by
        intro x hx y hy hxy
        exact congrArg Subtype.val (hki.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
      have hlt : Nat.card (ConnectedComponents (Ann ∩ k ⁻¹' (g '' Ann) : Set P2)) < n :=
        dgC.trans_le (rAX.trans hn.le)
      obtain ⟨k', hk', hki', fyI, acvq, acvr, i2J, acvs, nfE, nfF, acvt,
        acvu, acvv, dgm, acvw⟩ :=
        ih _ hlt hk bB0 hkR hkp dij ger dKs hkb bFi rfl
      refine ⟨k', hk', hki', fyI, ?_, acvr, i2J, acvs, nfE,
        nfF.trans (cwq.trans rAW), ?_, acvu.trans hlt.le, acvv, dgm, acvw⟩
      · intro x hx
        exact (acvq hx).trans ((eAn hx).trans (rA1 hx))
      · intro x hx
        exact (acvt hx).trans ((cpk (nfF hx)).trans (kp4 x (cwq (nfF hx))))
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli
open aht aht.aAr aqN aef
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-1 : ℝ) 1
local notation "Rect" => (I ×ˢ I : Set P2)
noncomputable def aCo (b : Bool) (t : ℝ) : V2 := ![sign b,2*t-1]
theorem ndE (b : Bool) (t : ℝ) :
    aBM.bBz (if b then 0 else 1,t) = aCo b t := by
  cases b <;> norm_num [aBM.bBz,aCo,sign]
theorem e5l (b : Bool) {t : ℝ} (ht : t ∈ I) : aCo b t ∈ Rim := by
  apply (aBM.toRectangle_rim_iff _).mp
  rw [← ndE,aBM.toRectangle_fromRectangle]
  have cW : frontier Rect =
      (I ×ˢ ({0,1} : Set ℝ)) ∪ (({0,1} : Set ℝ) ×ˢ I) := by
    rw [frontier_prod_eq,isClosed_Icc.closure_eq,frontier_Icc zero_le_one]
  rw [cW]
  apply Or.inr
  exact ⟨by cases b <;> simp,ht⟩
variable {X ι : Type*} [Qa X] [T2Space X]
  {e : ι → Qg X V3} {R Q W : Set X}
  {S T C D : Set P2} {f₀ f₁ : P2 → X} {j : V2 → X}
omit [T2Space X] in
theorem ndF (P : uY e Q j)
    (s : ℝ) (b : Bool) (t : ℝ) :
    a8t P s (if b then 0 else 1,t) = P.map (aCo b t,s) := by
  simp only [a8t,ndE]
omit [T2Space X] in
theorem rxj
    (P : uY e Q j) (F : V2 × ℝ → X)
    (U : af0 e R W S T C D f₀ f₁)
    (r δ t₀ t₁ : ℝ) (side : Bool) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hmark : ∀ z ∈ Rim, ∀ s ∈ J, P.map (z,s) = F (z,a*s))
    (amI : ∀ b : Bool, ∀ t ∈ I, ∀ s ∈ J,
      F (aCo b t,s) = aIW U r δ t₀ t₁ side b (s,t)) :
    ∀ b : Bool, ∀ t ∈ I, ∀ s ∈ J,
      a8t P s (if b then 0 else 1,t) =
        a2n U r (b,if side then !b else b)
          ((δ*a)*(sign b*s),(1-t)*t₀+t*t₁) := by
  intro b t ht s hs
  have has : a*s ∈ J := by constructor <;> nlinarith [hs.1,hs.2]
  rw [ndF,hmark _ (e5l b ht) s hs,
    amI b t ht _ has]
  change a2n U r (b,if side then !b else b)
    (dvw δ t₀ t₁ b (a*s,t)) = _
  rw [cM5]
  congr 2
  ring
omit [T2Space X] in
theorem krh
    (P : uY e Q j) (F : V2 × ℝ → X)
    (U : af0 e R W S T C D f₀ f₁)
    (r : ℝ) (side : Bool) {ρ w : ℝ} (hρ : 0 < ρ) (hw : 0 < w)
    (hwρ : w/ρ ≤ 1)
    (hmark : ∀ z ∈ Rim, ∀ s ∈ J, P.map (z,s) = F (z,(w/ρ)*s))
    (amI : ∀ b : Bool, ∀ t ∈ I, ∀ s ∈ J,
      F (aCo b t,s) = aIW U r ρ 0 1 side b (s,t)) :
    ∀ b : Bool, ∀ t ∈ I, ∀ s ∈ J,
      a8t P s (if b then 0 else 1,t) =
        a2n U r (b,if side then !b else b) (w*(sign b*s),t) := by
  have h := rxj P F U r ρ 0 1 side
    (div_pos hw hρ) hwρ hmark amI
  simpa only [mul_div_cancel₀ _ hρ.ne',mul_zero,mul_one,zero_add] using h
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aqN
open aht.aAr
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Icc (0 : ℝ) 1
theorem ackb
    {X ι : Type*} [Qa X]
    {e : ι → Qg X V3} {R : Set X} {j : V2 → X}
    (P : uY e R j) (hR : IsClosed R)
    (hopen : IsOpen ((Subtype.val : R → X) ⁻¹'
      (P.map '' (Disk ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2)))))
    {F : P2 → X} (hF : Qk F (parameter 1))
    (cW : MapsTo F (parameter 1) (frontier R))
    (a : ℝ → V2) (ha : MapsTo a J Rim)
    (hcenter : ∀ t ∈ J, F (0,t) = j (a t)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ MapsTo F (parameter ε)
      (P.map '' (Disk ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2))) := by
  let f : J × I → R := fun z =>
    ⟨F ((z.2 : ℝ),(z.1 : ℝ)),hR.frontier_subset (cW ⟨z.2.property,z.1.property⟩)⟩
  have hf : Ql f := by
    apply Continuous.subtype_mk
    exact hF.comp_continuous
      ((continuous_subtype_val.comp continuous_snd).prodMk
        (continuous_subtype_val.comp continuous_fst))
      (fun z => ⟨z.2.property,z.1.property⟩)
  have hzero (t : J) : f (t,⟨0,by norm_num⟩) ∈
      (Subtype.val : R → X) ⁻¹' (P.map '' (Disk ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2))) := by
    refine ⟨(a t,0),⟨sphere_subset_closedBall (ha t.property),by norm_num⟩,?_⟩
    exact (P.central _ (sphere_subset_closedBall (ha t.property))).trans
      (hcenter t t.property).symm
  let : CompactSpace J := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨ε,hε,au7,aG1⟩ := hf.ciJ hopen hzero
  refine ⟨ε,hε,au7,?_⟩
  intro p hp
  have hpI : p.1 ∈ I := ⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩
  exact aG1 ⟨p.2,hp.2⟩ ⟨p.1,hpI⟩ (abs_le.mpr hp.1)
theorem ackc
    {X ι : Type*} [Qa X]
    {e : ι → Qg X V3} {R : Set X} {j : V2 → X}
    (P : uY e R j) (he : j3 e R)
    (hopen : IsOpen ((Subtype.val : R → X) ⁻¹'
      (P.map '' (Disk ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2)))))
    {F : P2 → X} (hF : e5 e F (parameter 1))
    (hFi : InjOn F (parameter 1)) (cW : MapsTo F (parameter 1) (frontier R))
    (a : ℝ → V2) (ha : MapsTo a J Rim)
    (hcenter : ∀ t ∈ J, F (0,t) = j (a t))
    (hzero : ∀ p ∈ parameter 1, F p ∈ j '' Disk ↔ p.1 = 0) :
    ∃ (ε : ℝ) (k : X → E), 0 < ε ∧ ε ≤ 1 / 2 ∧
      Qk k (P.map '' (Disk ×ˢ I)) ∧
      (∀ z ∈ Disk ×ˢ I, k (P.map z) = z) ∧
      (∀ y ∈ P.map '' (Disk ×ˢ I), P.map (k y) = y) ∧
      fF (k ∘ F) (parameter ε) ∧
      InjOn (k ∘ F) (parameter ε) ∧
      MapsTo (k ∘ F) (parameter ε) (Rim ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2)) ∧
      (∀ t ∈ J, k (F (0,t)) = (a t,0)) ∧
      (∀ p ∈ parameter ε, P.map (k (F p)) = F p) ∧
      (∀ p ∈ parameter ε, (k (F p)).2 = 0 ↔ p.1 = 0) := by
  obtain ⟨ε,hε,au7,sW⟩ := ackb P he.closed hopen
    hF.continuousOn cW a ha hcenter
  obtain ⟨k,hkc,hleft,wL,a29⟩ := P.embedding.isEmbedding.dth
  have kL : parameter ε ⊆ parameter 1 := fun p hp =>
    ⟨⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩,hp.2⟩
  have kF : Disk ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2) ⊆ Disk ×ˢ I := fun p hp =>
    ⟨hp.1,⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩⟩
  have hFP : MapsTo F (parameter ε) (P.map '' (Disk ×ˢ I)) :=
    fun p hp => image_mono kF (sW hp)
  have hq : Qk (k ∘ F) (parameter ε) :=
    hkc.comp (hF.continuousOn.mono kL) hFP
  have hball := (aa2 (by linarith : -ε < ε)).prod
    (aa2 (show (0 : ℝ) < 1 from zero_lt_one))
  obtain ⟨_,_,_,_,_,_,⟨_,⟨K,hK,hKs,_⟩,_⟩,_⟩ := hball
  have hPq : e5 e (P.map ∘ (k ∘ F)) K.space :=
    (hF.restrict_finite K hK (hKs.subset.trans kL)).congr
      (fun p hp => (wL _ (hFP (hKs.subset hp))).symm)
  have akv := P.polyhedral.a4T he.compatible P.injective
    K hK (hKs.symm ▸ hq) (fun p hp => a29 (hFP (hKs.subset hp))) hPq
  have ackd : fF (k ∘ F) (parameter ε) := by
    simpa only [hKs,parameter,Function.comp_def] using akv
  have jU : MapsTo (k ∘ F) (parameter ε) (Rim ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2)) := by
    intro p hp
    obtain ⟨w,hw,hwF⟩ := sW hp
    change k (F p) ∈ _
    rw [← hwF,hleft w (kF hw)]
    exact ⟨(P.proper w (kF hw)).mp (hwF.symm ▸ cW (kL hp)),hw.2⟩
  have agO (t : ℝ) (ht : t ∈ J) : k (F (0,t)) = (a t,0) := by
    rw [hcenter t ht,← P.central _ (sphere_subset_closedBall (ha ht))]
    exact hleft _ ⟨sphere_subset_closedBall (ha ht),by norm_num⟩
  refine ⟨ε,k,hε,au7,hkc,hleft,wL,ackd,?_,jU,agO,
    fun p hp => wL _ (hFP hp),?_⟩
  · intro p hp q hq heq
    apply hFi (kL hp) (kL hq)
    exact (wL _ (hFP hp)).symm.trans
      ((congrArg P.map heq).trans (wL _ (hFP hq)))
  · intro p hp
    constructor
    · intro ht
      apply (hzero p (kL hp)).mp
      have hc := jU hp
      refine ⟨(k (F p)).1,sphere_subset_closedBall hc.1,?_⟩
      have heq : ((k (F p)).1,(0 : ℝ)) = k (F p) := Prod.ext rfl ht.symm
      exact (P.central _ (sphere_subset_closedBall hc.1)).symm.trans
        ((congrArg P.map heq).trans (wL _ (hFP hp)))
    · intro hp0
      have heq : p = (0,p.2) := Prod.ext hp0 rfl
      rw [heq,agO _ hp.2]
end PoincareMT.aY.dO.Annuli.aqN
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aqN
open aht aht.aAr aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "V3" => (Fin 3 → ℝ)
def cW1 (j : Bool) (z : C3) : ℝ :=
  (if j then -z.1.2 else z.1.2) - z.1.1
theorem acki
    (r δ t₀ t₁ : ℝ) (j b : Bool) (p : P2) :
    cW1 j (bEl r (b, if j then !b else b)
      (dvw δ t₀ t₁ b p)) = δ * p.1 := by
  rw [cM5]
  cases j <;> cases b <;>
    simp [cW1, bEl, bpI, sign]
theorem ackj
    (r δ t₀ t₁ : ℝ) (j b o : Bool) (s t : ℝ) :
    cW1 j (bEl r (b, if j then !b else b)
      (dvw δ t₀ t₁ b (sign o * s, t))) = δ * (sign o * s) :=
  acki r δ t₀ t₁ j b _
end PoincareMT.aY.dO.Annuli.aqN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT
variable {M : Type u} [Qa M] [Qc M] [Qf M]
  [Qd (Qb ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [T2Space M] [T3Space M]
  [SecondCountableTopology M]
  {N : aPs (M := M)}
def z40
    (I : bf9 N) (C : f2y I)
    (S : moG I C) :
    qnj C.pieces (I.global.certificate.flow.slice 0) where
  assembly := C.assembly
  j46 := C.j46
  iGF := C.iGF
  iGB := fun j => ⟨S.iGB j⟩
theorem z41 [SimplyConnectedSpace M]
    (I : bf9 N) :
    Nonempty (moN (I.global.certificate.flow.slice 0)) := by
  obtain ⟨C, ⟨S⟩⟩ := z42 I
  exact z43 C.pieces (I.global.certificate.flow.slice 0)
    (z40 I C S)
end PoincareMT
end
