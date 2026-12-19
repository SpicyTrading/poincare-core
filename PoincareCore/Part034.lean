/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright (c) 2026 The PoincareLib contributors. -/
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.InnerProductSpace.PiL2
import PoincareCore.Part030
import PoincareCore.Part028
import PoincareCore.Part029
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => OpenPartialHomeomorph
local notation:max "Qc" => AffineBasis
local notation:max "Qd" => ContDiffOn
local notation:max "Qe" => ContMDiffOn
local notation:max "Qf" => TopologicalSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private instance : Fact (Module.finrank Real E3 = 2+1) := ⟨by simp⟩
def dfh (q : E2) : E3 :=
  vector (q 0) (q 1) (-Real.sqrt (1 - ‖q‖^2))
theorem qvx {q : E2} (hq : q ∈ ball (0 : E2) 1) :
    dfh q ∈ sphere (0 : E3) 1 := by
  have hn := mem_ball_zero_iff.mp hq
  have hp : 0 ≤ 1 - ‖q‖^2 := by nlinarith [norm_nonneg q]
  have he : ‖dfh q‖^2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, dfh,
      c3L, drX, cKR, neg_sq, Real.sq_sqrt hp]
    rw [bBd]
    ring
  rw [mem_sphere_zero_iff_norm]
  nlinarith [norm_nonneg (dfh q)]
theorem zK7 :
    Qd Real ∞ dfh (ball (0 : E2) 1) := by
  apply (contDiffOn_piLp 2).mpr
  intro i
  fin_cases i
  · change Qd Real ∞ (fun q : E2 => q 0) _
    fun_prop
  · change Qd Real ∞ (fun q : E2 => q 1) _
    fun_prop
  · change Qd Real ∞ (fun q : E2 => -Real.sqrt (1-‖q‖^2)) _
    exact (((contDiff_const.sub (contDiff_id.norm_sq Real)).contDiffOn.sqrt
      (fun q hq => ne_of_gt (by
        change 0 < 1-‖q‖^2
        have hn := mem_ball_zero_iff.mp hq
        nlinarith [norm_nonneg q]))).neg)
private def dGL (q : E2) : S2 :=
  Plane.aNj bGI (dfh q)
private theorem ezB {q : E2} (hq : q ∈ ball (0 : E2) 1) :
    (dGL q : E3) = dfh q := by
  exact congrArg Subtype.val (Plane.cDd bGI
    ⟨dfh q, qvx hq⟩)
private theorem qvy :
    Qe (𝓡 2) (𝓡 2) ∞ dGL (ball (0 : E2) 1) := by
  apply (Plane.eeD (n := 2) (m := ∞) bGI).comp
    zK7.contMDiffOn
  intro q hq
  exact ne_zero_of_mem_unit_sphere ⟨dfh q, qvx hq⟩
private theorem qvz {p : S2} (hp : (p : E3) 2 < 0) :
    horizontal p ∈ ball (0 : E2) 1 := by
  have hn := EuclideanSpace.norm_sq_eq (p : E3)
  simp only [norm_eq_of_mem_sphere, one_pow, Fin.sum_univ_three,
    Real.norm_eq_abs, sq_abs] at hn
  have hh : ‖horizontal p‖^2 = ((p : E3) 0)^2 + ((p : E3) 1)^2 := bBd _
  rw [mem_ball_zero_iff]
  nlinarith [norm_nonneg (horizontal p), sq_pos_of_neg hp]
private theorem zK8 {p : S2} (hp : (p : E3) 2 < 0) :
    dfh (horizontal p) = (p : E3) := by
  have hn := EuclideanSpace.norm_sq_eq (p : E3)
  simp only [norm_eq_of_mem_sphere, one_pow, Fin.sum_univ_three,
    Real.norm_eq_abs, sq_abs] at hn
  have hh : ‖horizontal p‖^2 = ((p : E3) 0)^2 + ((p : E3) 1)^2 := bBd _
  have hs : 1 - ‖horizontal p‖^2 = ((p : E3) 2)^2 := by linarith
  ext i
  fin_cases i
  · rfl
  · rfl
  · simp [dfh, hs, Real.sqrt_sq_eq_abs, abs_of_neg hp]
def cvX : Qb E2 S2 where
  toFun := dGL
  invFun p := horizontal p
  source := ball 0 1
  target := {p | (p : E3) 2 < 0}
  map_source' q hq := by
    change (dGL q : E3) 2 < 0
    rw [ezB hq]
    change -Real.sqrt (1-‖q‖^2) < 0
    have hn := mem_ball_zero_iff.mp hq
    exact neg_neg_of_pos (Real.sqrt_pos.mpr (by nlinarith [norm_nonneg q]))
  map_target' _ hp := qvz hp
  left_inv' q hq := by
    rw [ezB hq]
    ext i
    fin_cases i <;> rfl
  right_inv' p hp := by
    apply Subtype.ext
    rw [ezB (qvz hp)]
    exact zK8 hp
  open_source := isOpen_ball
  open_target := isOpen_lt
    ((EuclideanSpace.proj (𝕜 := Real) (2 : Fin 3)).continuous.comp continuous_subtype_val)
    continuous_const
  continuousOn_toFun := qvy.continuousOn
  continuousOn_invFun := (j7k.continuous.comp continuous_subtype_val).continuousOn
theorem zKC : cvX.source = ball (0 : E2) 1 := rfl
theorem j7r {q : E2} (hq : q ∈ cvX.source) :
    (cvX q : E3) = dfh q := ezB hq
theorem mtP :
    Qe (𝓡 2) (𝓡 2) ∞ cvX cvX.source :=
  qvy
theorem mtQ :
    ContMDiff (𝓡 2) (𝓡 2) ∞ cvX.symm :=
  j7k.contMDiff.comp (contMDiff_coe_sphere (n := 2))
theorem quM : cvX 0 = bGI := by
  apply Subtype.ext
  rw [j7r (mem_ball_self (by norm_num))]
  ext i
  fin_cases i <;> simp [dfh, bGI]
theorem zJU {q : E2} (hq : q ∈ cvX.source) :
    height (cvX q) = mtR q := by
  rw [bga, j7r hq]
  rfl
end Poincare.Manifold.kG.Saddle
end
end
section
noncomputable section
open Set Metric
namespace Poincare.Manifold.kG.Saddle.Nested
private abbrev E2 := Qa Real (Fin 2)
def eYS (q : E2) : Real := ‖q‖^2 + (a68 q)^2
theorem mtU : Continuous eYS := by
  unfold eYS a68
  fun_prop
def frl : Set E2 := {q | eYS q ≤ 1} ∪ closedBall 0 (79 / 100)
theorem quQ : IsCompact frl := by
  have hsub : {q : E2 | eYS q ≤ 1} ⊆ closedBall 0 1 := by
    intro q hq
    rw [mem_closedBall_zero_iff]
    change ‖q‖^2 + (a68 q)^2 ≤ 1 at hq
    nlinarith [sq_nonneg (a68 q), norm_nonneg q]
  exact ((isCompact_closedBall 0 1).of_isClosed_subset
    (isClosed_le mtU continuous_const) hsub).union
      (isCompact_closedBall 0 (79 / 100))
theorem zJ7 {q : E2} (hq : q ∈ sphere 0 (79 / 100)) :
    eYS q < 1 := by
  have hn := mem_sphere_zero_iff_norm.mp hq
  have hxy : (q 0)^2 + (q 1)^2 = (79 / 100 : Real)^2 := by
    rw [← bBd, hn]
  have hx : -(79 / 100 : Real) ≤ q 0 ∧ q 0 ≤ 79 / 100 := by
    constructor <;> nlinarith [sq_nonneg (q 1)]
  have hz : (1389 / 10000 : Real) ≤ a68 q ∧ a68 q ≤ 6129 / 10000 := by
    dsimp [a68]
    constructor <;> nlinarith [hx.1, hx.2]
  have hs : 0 ≤ ((6129 / 10000 : Real) - a68 q) *
      ((6129 / 10000 : Real) + a68 q) :=
    mul_nonneg (by linarith [hz.2]) (by linarith [hz.1])
  dsimp [eYS]
  rw [hn]
  nlinarith
theorem quR : ezE ⊆ ball (0 : E2) (79 / 100) := by
  intro q hq
  have hz := quS hq
  have hroot : (63 / 100 : Real) < bt6 := by
    have hs := Real.sq_sqrt (by norm_num : (0 : Real) ≤ 19)
    have hn := Real.sqrt_nonneg (19 : Real)
    dsimp [bt6]
    nlinarith
  have he := (frm q).mp (fqT ▸ Or.inr hq)
  rw [mem_ball_zero_iff]
  nlinarith [hz.1, sq_nonneg (a68 q - 63 / 100), norm_nonneg q]
private theorem zJ8 :
    {q : E2 | eYS q < 1} ⊆ interior frl :=
  (isOpen_lt mtU continuous_const).subset_interior_iff.mpr
    (fun q hq => Or.inl (show eYS q ≤ 1 from le_of_lt hq))
private theorem zJ9 :
    ball (0 : E2) (79 / 100) ⊆ interior frl :=
  isOpen_ball.subset_interior_iff.mpr (fun _ hq => Or.inr (ball_subset_closedBall hq))
theorem zKa : frontier frl ⊆ dr4 := by
  intro q hq
  have hnot : q ∉ interior frl := hq.2
  have aqU := frontier_union_subset {q : E2 | eYS q ≤ 1}
    (closedBall (0 : E2) (79 / 100)) hq
  rcases aqU with hs | hr
  · have he := frontier_le_subset_eq mtU continuous_const hs.1
    have oW : q ∈ deZ := (frm q).mpr he
    rcases fqT ▸ oW with ho | hi
    · exact ho
    · exact (hnot (zJ9
        (quR hi))).elim
  · rw [frontier_closedBall _ (by norm_num : (79 / 100 : Real) ≠ 0)] at hr
    exact (hnot (zJ8
      (zJ7 hr.2))).elim
end Poincare.Manifold.kG.Saddle.Nested
end
end
section
open Set Metric
namespace Homeomorph
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [ProperSpace E] [Nontrivial E]
theorem eX9
    (F H : E ≃ₜ E) (hdim : 1 < Module.rank Real E)
    (fq : F '' sphere (0 : E) 1 = H '' sphere (0 : E) 1) :
    F '' closedBall (0 : E) 1 = H '' closedBall (0 : E) 1 := by
  have cW : F '' sphere (0 : E) 1 = frontier (H '' ball (0 : E) 1) := by
    rw [← H.image_frontier, frontier_ball (0 : E) (by norm_num : (1 : Real) ≠ 0)]
    exact fq
  have hconn : IsConnected (H '' ball (0 : E) 1) :=
    ((convex_ball (0 : E) 1).isConnected (by simp)).image H H.continuous.continuousOn
  have hbounded : Bornology.IsBounded (H '' ball (0 : E) 1) :=
    ((isCompact_closedBall (0 : E) 1).image H.continuous).isBounded.subset
      (image_mono ball_subset_closedBall)
  have h := F.toOpenPartialHomeomorph.qnw hdim
    (by simp) (H.isOpenMap _ isOpen_ball) hconn hbounded cW
  rw [← H.image_closure, closure_ball (0 : E) (by norm_num : (1 : Real) ≠ 0)] at h
  exact h
theorem f2G
    (F H : E ≃ₜ E) (hdim : 1 < Module.rank Real E)
    (fq : F '' sphere (0 : E) 1 = H '' sphere (0 : E) 1) :
    F '' ball (0 : E) 1 = H '' ball (0 : E) 1 := by
  have h := congrArg interior (F.eX9 H hdim fq)
  simpa only [← F.image_interior, ← H.image_interior,
    interior_closedBall (0 : E) (by norm_num : (1 : Real) ≠ 0)] using h
end Homeomorph
namespace Poincare.Manifold.kG
end Poincare.Manifold.kG
end
section
open Set
namespace Poincare.Topology.Plane.anf
noncomputable def cAj (b : Qc (Fin 3) ℝ Plane) : Plane →ᵃ[ℝ] ℝ :=
  b.coord 1 - b.coord 2
@[simp] theorem nv9 (b : AffineBasis (Fin 3) ℝ Plane) :
    cAj b (b 0) = 0 := by simp [cAj]
@[simp] theorem r0g (b : AffineBasis (Fin 3) ℝ Plane) :
    cAj b (b 1) = 1 := by simp [cAj]
@[simp] theorem adE8 (b : AffineBasis (Fin 3) ℝ Plane) :
    cAj b (b 2) = -1 := by simp [cAj]
theorem uPI (b : Qc (Fin 3) ℝ Plane) :
    Function.Surjective (cAj b) := by
  intro t
  exact ⟨AffineMap.lineMap (b 0) (b 1) t, by
    rw [AffineMap.apply_lineMap, nv9, r0g]
    simp [AffineMap.lineMap_apply_ring]⟩
theorem oIH
    (b : Qc (Fin 3) ℝ Plane) {K : Set Plane}
    (kH : (∀ z ∈ K, 0 ≤ cAj b z) ∨
      (∀ z ∈ K, cAj b z ≤ 0)) :
    K ∩ (segment ℝ (b 0) (b 1) ∪ segment ℝ (b 0) (b 2)) =
        K ∩ segment ℝ (b 0) (b 1) ∨
      K ∩ (segment ℝ (b 0) (b 1) ∪ segment ℝ (b 0) (b 2)) =
        K ∩ segment ℝ (b 0) (b 2) := by
  rcases kH with hpos | hneg
  · left
    apply Subset.antisymm
    · rintro z ⟨hzK, hz | hz⟩
      · exact ⟨hzK, hz⟩
      · rw [segment_eq_image_lineMap] at hz
        obtain ⟨t, ht, rfl⟩ := hz
        have h := hpos _ hzK
        rw [AffineMap.apply_lineMap, nv9, adE8,
          AffineMap.lineMap_apply_ring] at h
        have ht0 : t = 0 := by linarith [ht.1]
        simp only [ht0, AffineMap.lineMap_apply_zero] at hzK ⊢
        exact ⟨hzK, left_mem_segment _ _ _⟩
    · exact inter_subset_inter_right K subset_union_left
  · right
    apply Subset.antisymm
    · rintro z ⟨hzK, hz | hz⟩
      · rw [segment_eq_image_lineMap] at hz
        obtain ⟨t, ht, rfl⟩ := hz
        have h := hneg _ hzK
        rw [AffineMap.apply_lineMap, nv9, r0g,
          AffineMap.lineMap_apply_ring] at h
        have ht0 : t = 0 := by linarith [ht.1]
        simp only [ht0, AffineMap.lineMap_apply_zero] at hzK ⊢
        exact ⟨hzK, left_mem_segment _ _ _⟩
      · exact ⟨hzK, hz⟩
    · exact inter_subset_inter_right K subset_union_right
namespace vE
variable (T : vE)
theorem aFJ.d4w {l : Plane →ᵃ[ℝ] ℝ}
    (hmono : T.aFJ l) (t : T.Triangle) :
    (∀ z ∈ T.azs t.1, 0 ≤ l z) ∨
      (∀ z ∈ T.azs t.1, l z ≤ 0) := by
  rcases hmono t.1 t.2 with hpos | hneg
  · left
    apply convexHull_min
    · rintro _ ⟨v, hv, rfl⟩
      exact hpos v hv
    · exact (convex_Ici (0 : ℝ)).affine_preimage l
  · right
    apply convexHull_min
    · rintro _ ⟨v, hv, rfl⟩
      exact hneg v hv
    · exact (convex_Iic (0 : ℝ)).affine_preimage l
end vE
end Poincare.Topology.Plane.anf
end
section
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.Topology.Surface
universe u
variable {M : Type u} [Qf M] [T2Space M]
  [ChartedSpace (Qa ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
theorem adKT {I : Type*} [Finite I]
    (x : M) (edge : I → aVx M) (S : Finset M) {a b r R : ℝ}
    (ha : 0 < a) (hab : a < b) (hbr : b < r) (hrR : r < R)
    (hR : closedBall (chartAt (Qa ℝ (Fin 2)) x x) R ⊆
      (chartAt (Qa ℝ (Fin 2)) x).target) :
    ∃ ρ ∈ Ioo a b,
      (∀ y ∈ S, y ∉ (chartAt (Qa ℝ (Fin 2)) x).symm ''
        sphere (chartAt (Qa ℝ (Fin 2)) x x) ρ) ∧
      ∀ i,
        ((edge i).map '' Icc (0 : ℝ) 1 ∩
          (chartAt (Qa ℝ (Fin 2)) x).symm ''
            sphere (chartAt (Qa ℝ (Fin 2)) x x) ρ).Finite ∧
        (edge i).map 0 ∉ (chartAt (Qa ℝ (Fin 2)) x).symm ''
          sphere (chartAt (Qa ℝ (Fin 2)) x x) ρ ∧
        (edge i).map 1 ∉ (chartAt (Qa ℝ (Fin 2)) x).symm ''
          sphere (chartAt (Qa ℝ (Fin 2)) x x) ρ ∧
        ∀ t ∈ Ioo (0 : ℝ) 1,
          (edge i).map t ∈ (chartAt (Qa ℝ (Fin 2)) x).symm ''
            sphere (chartAt (Qa ℝ (Fin 2)) x x) ρ →
          deriv (fun u => ‖chartAt (Qa ℝ (Fin 2)) x ((edge i).map u) -
            chartAt (Qa ℝ (Fin 2)) x x‖ ^ 2) t ≠ 0 := by
  classical
  let e := chartAt (Qa ℝ (Fin 2)) x
  have hr : 0 < r := ha.trans (hab.trans hbr)
  have aQe : closedBall (e x) r ⊆ e.target :=
    (closedBall_subset_closedBall hrR.le).trans hR
  obtain ⟨g, hg, heq, hge⟩ := adKC x hr hrR hR
  obtain ⟨c, hc, kO, hreg⟩ := adKN edge g hg
    (S.image g) ((sq_lt_sq₀ ha.le (ha.trans hab).le).mpr hab)
  have hcpos : 0 ≤ c := (sq_nonneg a).trans hc.1.le
  have hsq : (Real.sqrt c) ^ 2 = c := Real.sq_sqrt hcpos
  have hρa : a < Real.sqrt c :=
    (sq_lt_sq₀ ha.le (Real.sqrt_nonneg _)).mp (hsq.symm ▸ hc.1)
  have hρb : Real.sqrt c < b :=
    (sq_lt_sq₀ (Real.sqrt_nonneg _) (ha.trans hab).le).mp (hsq.symm ▸ hc.2)
  have hρr : Real.sqrt c < r := hρb.trans hbr
  have hcr : c < r ^ 2 := by
    rw [← hsq]
    exact (sq_lt_sq₀ (Real.sqrt_nonneg _) hr.le).mpr hρr
  have r2n : g ⁻¹' {c} ⊆ e.symm '' ball (e x) r := by
    intro y hy
    by_contra azk
    have h := hge y azk
    change g y = c at hy
    rw [hy] at h
    exact (not_le_of_gt hcr) h
  have oW : g ⁻¹' {c} = e.symm '' sphere (e x) (Real.sqrt c) := by
    ext y
    constructor
    · intro hy
      obtain ⟨z, hz, rfl⟩ := r2n hy
      have adKU := aQe (ball_subset_closedBall hz)
      refine ⟨z, ?_, rfl⟩
      have hval := heq (e.symm z) ⟨z, ball_subset_closedBall hz, rfl⟩
      change g (e.symm z) = ‖e (e.symm z) - e x‖ ^ 2 at hval
      rw [e.right_inv adKU] at hval
      rw [mem_sphere, dist_eq_norm]
      have hgy : g (e.symm z) = c := hy
      exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
        (hval.symm.trans (hgy.trans hsq.symm))
    · rintro ⟨z, hz, rfl⟩
      have hzr : z ∈ closedBall (e x) r :=
        closedBall_subset_closedBall hρr.le (sphere_subset_closedBall hz)
      have hval := heq (e.symm z) ⟨z, hzr, rfl⟩
      change g (e.symm z) = ‖e (e.symm z) - e x‖ ^ 2 at hval
      change g (e.symm z) = c
      rw [hval, e.right_inv (aQe hzr), ← dist_eq_norm, mem_sphere.mp hz, hsq]
  refine ⟨Real.sqrt c, ⟨hρa, hρb⟩, ?_, fun i => ?_⟩
  · intro y hy adKV
    have hgy : g y = c := by
      change y ∈ g ⁻¹' {c}
      rw [oW]
      exact adKV
    exact kO (Finset.mem_image.mpr ⟨y, hy, hgy⟩)
  · change ((_ '' Icc (0 : ℝ) 1) ∩ e.symm '' sphere (e x) (Real.sqrt c)).Finite ∧ _
    rw [← oW]
    refine ⟨(hreg i).2.2.1, (hreg i).1, (hreg i).2.1, ?_⟩
    intro t ht hgt
    have hball := r2n hgt
    have hcont : ContinuousAt (edge i).map t :=
      ((edge i).smooth.continuousOn t ⟨ht.1.le, ht.2.le⟩).continuousAt
        (Icc_mem_nhds ht.1 ht.2)
    have fpT : (fun u => g ((edge i).map u)) =ᶠ[𝓝 t]
        (fun u => ‖e ((edge i).map u) - e x‖ ^ 2) := by
      filter_upwards [hcont ((nw3 x aQe).mem_nhds hball)] with u hu
      exact heq _ (image_mono ball_subset_closedBall hu)
    rw [← fpT.deriv_eq]
    exact (hreg i).2.2.2 t ht hgt
end PoincareMT.Topology.Surface
end
section
open Set
open scoped Manifold ContDiff Topology Matrix
open Poincare.Topology.Plane.Curves Poincare.Topology.Plane.Triangles
namespace PoincareMT.Topology.Surface
universe u
variable {M : Type u} [Qf M] [T2Space M]
  [ChartedSpace (Qa ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
theorem adMi
    (F : Qb (Qa ℝ (Fin 2)) M)
    (hF : Qe (𝓡 2) (𝓡 2) ∞ F F.source)
    (auc : Qe (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    {lo hi : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hlo : Qd ℝ ∞ lo U) (hhi : Qd ℝ ∞ hi U)
    (o8 : ∀ t ∈ U, lo t < hi t)
    {a b : ℝ} (hab : a < b) (hI : Icc a b ⊆ U)
    (sW : m8 ⁻¹'
      {q : ℝ × ℝ | q.1 ∈ Icc a b ∧ lo q.1 ≤ q.2 ∧ q.2 ≤ hi q.1} ⊆ F.source)
    (p : M) (lC : F.target ⊆ (chartAt (Qa ℝ (Fin 2)) p).source) :
    ∃ f g : auq M,
      f.map = (fun z => F (m8.symm
        (a5k lo hi (m8 z)))) ∧
      g.map = f.map ∧
      f.source = convexHull ℝ (range (bdz hab zero_lt_one)) ∧
      g.source = convexHull ℝ (range (bmf hab zero_lt_one)) ∧
      InjOn f.map f.source ∧ InjOn g.map g.source ∧
      f.carrier ∪ g.carrier = F '' (m8 ⁻¹'
        {q : ℝ × ℝ | q.1 ∈ Icc a b ∧ lo q.1 ≤ q.2 ∧ q.2 ≤ hi q.1}) ∧
      f.carrier ∩ g.carrier = (f.boundary 1).map '' Icc (0 : ℝ) 1 ∧
      f.boundary 1 = g.boundary 1 ∧
      (∀ t : ℝ, (f.boundary 2).map t =
        F (m8.symm (a + t * (b - a), lo (a + t * (b - a))))) ∧
      (∀ t : ℝ, (g.boundary 0).map t =
        F (m8.symm (a + t * (b - a), hi (a + t * (b - a))))) ∧
      (∀ t : ℝ, (f.boundary 0).map t =
        F (m8.symm (b, lo b + t * (hi b - lo b)))) ∧
      (∀ t : ℝ, (g.boundary 2).map t =
        F (m8.symm (a, lo a + t * (hi a - lo a)))) := by
  let L := m8
  let G := dm8 hU hlo hhi o8
  let H := (L.toHomeomorph.toOpenPartialHomeomorph.trans G).trans
    L.symm.toHomeomorph.toOpenPartialHomeomorph
  let C := H.trans F
  have hG : Qd ℝ ∞ G G.source := jyj hlo hhi
  have apS : Qd ℝ ∞ G.symm G.target := jyk hlo hhi o8
  have hH : Qd ℝ ∞ H H.source :=
    L.symm.contDiff.comp_contDiffOn
      ((hG.comp L.contDiff.contDiffOn (fun _ hz => hz.1.2)))
  have aNc : Qd ℝ ∞ H.symm H.target :=
    L.symm.contDiff.comp_contDiffOn
      (apS.comp L.contDiff.contDiffOn (fun _ hz => hz.2.1))
  have hC : Qe (𝓡 2) (𝓡 2) ∞ C C.source :=
    hF.comp (hH.contMDiffOn.mono (fun _ hz => hz.1)) (fun _ hz => hz.2)
  have aHi : Qe (𝓡 2) (𝓡 2) ∞ C.symm C.target :=
    aNc.contMDiffOn.comp (auc.mono (fun _ hz => hz.1)) (fun _ hz => hz.2)
  let R : Set (Qa ℝ (Fin 2)) := {z | z 0 ∈ Icc a b ∧ z 1 ∈ Icc (0 : ℝ) 1}
  let B : Set (Qa ℝ (Fin 2)) := L ⁻¹'
    {q : ℝ × ℝ | q.1 ∈ Icc a b ∧ lo q.1 ≤ q.2 ∧ q.2 ≤ hi q.1}
  have himage : H '' R = B := by
    have heq := i8p (fun t ht => o8 t (hI ht))
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      change L (L.symm (a5k lo hi (L w))) ∈
        {q : ℝ × ℝ | q.1 ∈ Icc a b ∧ lo q.1 ≤ q.2 ∧ q.2 ≤ hi q.1}
      rw [L.apply_symm_apply, ← heq]
      exact ⟨L w, hw, rfl⟩
    · intro hz
      change L z ∈ {q : ℝ × ℝ | q.1 ∈ Icc a b ∧ lo q.1 ≤ q.2 ∧ q.2 ≤ hi q.1} at hz
      rw [← heq] at hz
      obtain ⟨q, hq, he⟩ := hz
      refine ⟨L.symm q, ?_, ?_⟩
      · change L (L.symm q) ∈ Icc a b ×ˢ Icc (0 : ℝ) 1
        simpa only [L.apply_symm_apply] using hq
      · change L.symm (a5k lo hi (L (L.symm q))) = z
        rw [L.apply_symm_apply, he, L.symm_apply_apply]
  have afm : R ⊆ C.source := by
    intro z hz
    refine ⟨⟨⟨mem_univ _, ?_⟩, mem_univ _⟩, ?_⟩
    · exact ⟨hI hz.1, mem_univ _⟩
    · apply sW
      change H z ∈ B
      rw [← himage]
      exact mem_image_of_mem H hz
  obtain ⟨f, g, hf, hg, hfs, hgs, hfi, hgi, hcover, hinter, hdiag, jG, cKU, f29⟩ :=
    adLE C hC aHi hab zero_lt_one
      afm p (fun _ hz => lC hz.1)
  refine ⟨f, g, hf, hg.trans hf.symm, hfs, hgs, hfi, hgi, ?_, hinter, hdiag, ?_, ?_, ?_, ?_⟩
  · rw [hcover]
    change (F ∘ H) '' R = F '' B
    calc
      (F ∘ H) '' R = F '' (H '' R) := (image_image F H R).symm
      _ = F '' B := congrArg (fun S => F '' S) himage
  · intro t
    rw [jG]
    change F (L.symm (a5k lo hi (a + t * (b - a), 0))) = _
    rw [kRW]
  · intro t
    rw [f29 0]
    change F (L.symm (a5k lo hi
      (L (adz _ _ t)))) = _
    have he : L (adz
        (bmf hab zero_lt_one (Fin.succAbove 0 0))
        (bmf hab zero_lt_one (Fin.succAbove 0 1)) t) =
        (a + t * (b - a), 1) := by
      change L (adz !₂[a, 1] !₂[b, 1] t) = _
      ext <;> simp [L, adz]
    rw [he, r0e]
  · intro t
    rw [cKU 0]
    change F (L.symm (a5k lo hi
      (L (adz _ _ t)))) = _
    have he : L (adz
        (bdz hab zero_lt_one (Fin.succAbove 0 0))
        (bdz hab zero_lt_one (Fin.succAbove 0 1)) t) = (b, t) := by
      change L (adz !₂[b, 0] !₂[b, 1] t) = _
      ext <;> simp [L, adz]
    rw [he]
    rfl
  · intro t
    rw [f29 2]
    change F (L.symm (a5k lo hi
      (L (adz _ _ t)))) = _
    have he : L (adz
        (bmf hab zero_lt_one (Fin.succAbove 2 0))
        (bmf hab zero_lt_one (Fin.succAbove 2 1)) t) = (a, t) := by
      change L (adz !₂[a, 0] !₂[a, 1] t) = _
      ext <;> simp [L, adz]
    rw [he]
    rfl
end PoincareMT.Topology.Surface
end
section
open Set
open scoped Topology Manifold ContDiff
namespace PoincareMT.Topology.Surface
private theorem r2T
    (b : Qc (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (i : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    adz (b (i.succAbove 0)) (b (i.succAbove 1)) t ∈
      convexHull ℝ (range b) := by
  apply segment_subset_convexHull (mem_range_self (i.succAbove 0))
    (mem_range_self (i.succAbove 1))
  rw [← affineSegment_eq_segment]
  refine ⟨t, ht, ?_⟩
  simp [adz, AffineMap.lineMap_apply, add_comm]
private theorem r2U
    (b : Qc (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (i j k : Fin 3) (t : ℝ) :
    b.coord i (adz (b j) (b k) t) =
      (1 - t) * (if i = j then 1 else 0) + t * (if i = k then 1 else 0) := by
  have heq : adz (b j) (b k) t = AffineMap.lineMap (b j) (b k) t := by
    simp [adz, AffineMap.lineMap_apply, add_comm]
  rw [heq, AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring,
    b.coord_apply, b.coord_apply]
universe u
variable {M : Type u} [Qf M] [T2Space M]
  [ChartedSpace (Qa ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
omit [T2Space M] in
theorem ffl
    (f : auq M) (F : Qb (Qa ℝ (Fin 2)) M)
    (b : Qc (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (hsource : convexHull ℝ (range b) ⊆ F.source)
    (fq : ∀ i : Fin 3, (f.boundary i).map = F ∘
      adz (b (i.succAbove 0)) (b (i.succAbove 1)))
    {i j : Fin 3} (hij : i ≠ j) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (f.boundary i).map t ∉ (f.boundary j).map '' Icc (0 : ℝ) 1 := by
  rintro ⟨s, hs, heq⟩
  rw [fq i, fq j] at heq
  have h := F.injOn (hsource (r2T b j hs))
    (hsource (r2T b i ⟨ht.1.le, ht.2.le⟩)) heq
  have hc := congrArg (b.coord j) h
  rw [r2U, r2U] at hc
  fin_cases i <;> fin_cases j <;> norm_num at hij <;>
    norm_num [Fin.succAbove, Fin.ext_iff, Fin.lt_def] at hc <;>
    linarith [ht.1, ht.2]
theorem auq.adLF
    (f g : auq M) (i j : Fin 3)
    (adLG : closure (interior f.carrier) = f.carrier)
    (adLH : closure (interior g.carrier) = g.carrier)
    (hinter : f.carrier ∩ g.carrier ⊆ frontier f.carrier)
    (hinj : InjOn (f.boundary i).map (Icc (0 : ℝ) 1))
    (bId : EqOn (f.boundary i).map (g.boundary j).map (Icc (0 : ℝ) 1))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (adLI : ∀ k, k ≠ i → (f.boundary i).map t ∉ (f.boundary k).map '' Icc (0 : ℝ) 1)
    (adLJ : ∀ k, k ≠ j → (g.boundary j).map t ∉ (g.boundary k).map '' Icc (0 : ℝ) 1) :
    (f.boundary i).map t ∈ interior (f.carrier ∪ g.carrier) := by
  let Kf : Set M := ⋃ k : {k : Fin 3 // k ≠ i}, (f.boundary k).map '' Icc (0 : ℝ) 1
  let Kg : Set M := ⋃ k : {k : Fin 3 // k ≠ j}, (g.boundary k).map '' Icc (0 : ℝ) 1
  have hKf : IsCompact Kf := isCompact_iUnion (fun k =>
    isCompact_Icc.image_of_continuousOn (f.boundary k).smooth.continuousOn)
  have hKg : IsCompact Kg := isCompact_iUnion (fun k =>
    isCompact_Icc.image_of_continuousOn (g.boundary k).smooth.continuousOn)
  have hteq := bId ⟨ht.1.le, ht.2.le⟩
  have hnot : (f.boundary i).map t ∉ Kf ∪ Kg := by
    rintro (hf | hg)
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hf
      exact adLI k k.property hk
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hg
      rw [hteq] at hk
      exact adLJ k k.property hk
  have lC : (f.boundary i).map '' Icc (0 : ℝ) 1 ⊆
      (chartAt (Qa ℝ (Fin 2)) f.chart).source :=
    (f.aPE i).trans
      (f.aoL.frontier_subset.trans f.cGO)
  obtain ⟨W, U, V, amu, htW, hWsub, _, _, cqj, cql, _, asY, _⟩ :=
    (f.boundary i).nw6 f.chart hinj lC ht
      ((hKf.union hKg).isClosed.isOpen_compl.mem_nhds hnot)
  have adLK : W ∩ frontier f.carrier ⊆ (f.boundary i).map '' Icc (0 : ℝ) 1 := by
    rintro q ⟨hqW, hqf⟩
    rw [f.bLg] at hqf
    obtain ⟨k, hk⟩ := mem_iUnion.mp hqf
    by_cases hki : k = i
    · simpa only [hki] using hk
    · exact False.elim (hWsub hqW (Or.inl (mem_iUnion.mpr ⟨⟨k, hki⟩, hk⟩)))
  have adLL : W ∩ frontier g.carrier ⊆ (f.boundary i).map '' Icc (0 : ℝ) 1 := by
    rintro q ⟨hqW, hqg⟩
    rw [g.bLg] at hqg
    obtain ⟨k, hk⟩ := mem_iUnion.mp hqg
    by_cases hkj : k = j
    · subst k
      rw [image_congr bId]
      exact hk
    · exact False.elim (hWsub hqW (Or.inr (mem_iUnion.mpr ⟨⟨k, hkj⟩, hk⟩)))
  have hdense : Dense ((f.boundary i).map '' Icc (0 : ℝ) 1)ᶜ :=
    interior_eq_empty_iff_dense_compl.mp (f.jxE i)
  have fLJ : W ⊆ closure (U ∪ V) := by
    rw [← asY]
    intro q hq
    apply mem_closure_iff.mpr
    intro O hO hqO
    obtain ⟨z, ⟨hzO, hzW⟩, hzK⟩ :=
      hdense.inter_open_nonempty (O ∩ W) (hO.inter amu) ⟨q, hqO, hq⟩
    exact ⟨z, hzO, hzW, hzK⟩
  have htf : (f.boundary i).map t ∈ f.carrier := f.aoL.frontier_subset
    (f.aPE i ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩)
  have htg : (f.boundary i).map t ∈ g.carrier := by
    rw [hteq]
    exact g.aoL.frontier_subset
      (g.aPE j ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩)
  have hcover := Poincare.Topology.lgX
    f.aoL g.aoL adLG adLH
    (f.jxF g hinter) htf htg
    (amu.mem_nhds htW) asY cqj.isConnected.isPreconnected
    cql.isConnected.isPreconnected cqj.nonempty cql.nonempty fLJ adLK adLL
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (amu.mem_nhds htW) hcover)
theorem lcD
    (f g : auq M)
    (F G : Qb (Qa ℝ (Fin 2)) M)
    (b c : Qc (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (bLS : convexHull ℝ (range b) ⊆ F.source)
    (caK : convexHull ℝ (range c) ⊆ G.source)
    (dal : f.carrier = F '' convexHull ℝ (range b))
    (gvo : g.carrier = G '' convexHull ℝ (range c))
    (gvp : ∀ k : Fin 3, (f.boundary k).map = F ∘
      adz (b (k.succAbove 0)) (b (k.succAbove 1)))
    (fLc : ∀ k : Fin 3, (g.boundary k).map = G ∘
      adz (c (k.succAbove 0)) (c (k.succAbove 1)))
    (hinter : f.carrier ∩ g.carrier ⊆ frontier f.carrier)
    (i j : Fin 3) (hinj : InjOn (f.boundary i).map (Icc (0 : ℝ) 1))
    (bId : EqOn (f.boundary i).map (g.boundary j).map (Icc (0 : ℝ) 1))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (f.boundary i).map t ∈ interior (f.carrier ∪ g.carrier) := by
  refine f.adLF g i j ?_ ?_ hinter hinj bId ht ?_ ?_
  · rw [dal]
    exact ckN F b bLS
  · rw [gvo]
    exact ckN G c caK
  · intro k hki
    exact ffl f F b bLS gvp hki.symm ht
  · intro k hkj
    exact ffl g G c caK fLc hkj.symm ht
end PoincareMT.Topology.Surface
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.Topology.Surface
universe u v w
variable {M : Type u} [Qf M] [T2Space M]
  [ChartedSpace (Qa ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
theorem adKr
    {F : Type v} {E : Type w} [Finite F] [Finite E]
    (face : F → auq M) (edge : E → aVx M)
    (g2x : F → Fin 3 → E)
    (fq : ∀ f k, (face f).boundary k = edge (g2x f k))
    (aTk : ∀ i, ∃ f k, g2x f k = i)
    (hinj : ∀ i, InjOn (edge i).map (Icc (0 : ℝ) 1))
    (nZ : ∀ i j, i ≠ j →
      (edge i).map '' Icc (0 : ℝ) 1 ∩ (edge j).map '' Icc (0 : ℝ) 1 ⊆
        {(edge i).map 0, (edge i).map 1})
    (coordinates : F → Qb (Qa ℝ (Fin 2)) M)
    (basis : F → Qc (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (hsource : ∀ f, convexHull ℝ (range (basis f)) ⊆ (coordinates f).source)
    (o7 : ∀ f, (face f).carrier = coordinates f '' convexHull ℝ (range (basis f)))
    (hinter : ∀ f g, f ≠ g →
      (face f).carrier ∩ (face g).carrier ⊆ frontier (face f).carrier)
    (hcover : (⋃ f, (face f).carrier) = univ) (i : E) :
    ∃ f g : F, f ≠ g ∧ ∀ h : F,
      (∃ k : Fin 3, g2x h k = i) ↔ h = f ∨ h = g := by
  classical
  let : Fintype F := Fintype.ofFinite F
  let K : Set M := ⋃ j, (edge j).map '' Icc (0 : ℝ) 1
  have hclosed (f : F) : IsClosed (face f).carrier := (face f).aoL
  have l7 (f : F) : closure (interior (face f).carrier) = (face f).carrier := by
    rw [o7 f]
    exact ckN (coordinates f) (basis f) (hsource f)
  have hdisjoint : Pairwise (fun f g =>
      Disjoint (interior (face f).carrier) (interior (face g).carrier)) := by
    intro f g hfg
    exact (face f).jxF (face g) (hinter f g hfg)
  have hbound (f : F) (k : Fin 3) :
      (edge (g2x f k)).map '' Icc (0 : ℝ) 1 ⊆ frontier (face f).carrier := by
    rw [← fq f k]
    exact (face f).aPE k
  have hK : K = ⋃ f, frontier (face f).carrier := by
    apply subset_antisymm
    · intro z hz
      obtain ⟨j, hj⟩ := mem_iUnion.mp hz
      obtain ⟨f, k, hk⟩ := aTk j
      have hb := hbound f k
      rw [hk] at hb
      exact mem_iUnion.mpr ⟨f, hb hj⟩
    · intro z hz
      obtain ⟨f, hf⟩ := mem_iUnion.mp hz
      rw [(face f).bLg] at hf
      obtain ⟨k, hk⟩ := mem_iUnion.mp hf
      rw [fq f k] at hk
      exact mem_iUnion.mpr ⟨g2x f k, hk⟩
  have hdense : Dense Kᶜ := by
    rw [hK]
    simpa only [Finset.mem_univ, iUnion_true] using
      Poincare.Topology.lff Finset.univ
        (fun f => (face f).carrier) (fun f _ => hclosed f)
  obtain ⟨f₀, k₀, hk₀⟩ := aTk i
  have fLI : (edge i).map '' Icc (0 : ℝ) 1 ⊆ frontier (face f₀).carrier := by
    simpa only [hk₀] using hbound f₀ k₀
  have lfh : (edge i).map '' Icc (0 : ℝ) 1 ⊆
      (chartAt (Qa ℝ (Fin 2)) (face f₀).chart).source :=
    fLI.trans ((hclosed f₀).frontier_subset.trans (face f₀).cGO)
  let q := (edge i).map (1 / 2 : ℝ)
  have ht : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have bH1 : q ∈ (edge i).map '' Icc (0 : ℝ) 1 :=
    ⟨1 / 2, ⟨ht.1.le, ht.2.le⟩, rfl⟩
  have aCe : q ∈ frontier (face f₀).carrier := fLI bH1
  have kO (j : E) (hji : j ≠ i) : q ∉ (edge j).map '' Icc (0 : ℝ) 1 := by
    intro hj
    rcases nZ i j hji.symm ⟨bH1, hj⟩ with hzero | hone
    · exact ht.1.ne' (hinj i ⟨ht.1.le, ht.2.le⟩ (by simp) hzero)
    · exact ht.2.ne (hinj i ⟨ht.1.le, ht.2.le⟩ (by simp) hone)
  obtain ⟨W, U, V, amu, hqW, _, _, _, cqj, cql, _, asY, g2y⟩ :=
    nw7 edge i (face f₀).chart (hinj i)
      lfh ht kO (s := univ) Filter.univ_mem
  have fLJ : W ⊆ closure (U ∪ V) := by
    rw [← asY]
    intro z hz
    apply mem_closure_iff.mpr
    intro O hO hzO
    obtain ⟨w, ⟨hwO, hwW⟩, hwK⟩ :=
      hdense.inter_open_nonempty (O ∩ W) (hO.inter amu) ⟨z, hzO, hz⟩
    exact ⟨w, hwO, hwW, hwK⟩
  have cW (f : F) : W ∩ frontier (face f).carrier ⊆ K := by
    intro z hz
    rw [hK]
    exact mem_iUnion.mpr ⟨f, hz.2⟩
  obtain ⟨f, g, hfg, _, _, cHN⟩ :=
    Poincare.Topology.lfj
      (fun f => (face f).carrier) hclosed l7 hdisjoint hcover
      (amu.mem_nhds hqW) asY cqj.isConnected.isPreconnected
      cql.isConnected.isPreconnected cqj.nonempty cql.nonempty
      g2y.1 g2y.2 fLJ cW ⟨f₀, aCe⟩
  have adLM (h : F) : q ∉ interior (face h).carrier := by
    intro hq
    by_cases hh : h = f₀
    · subst h
      exact aCe.2 hq
    · exact (hinter h f₀ hh ⟨interior_subset hq,
        (hclosed f₀).frontier_subset aCe⟩).2 hq
  refine ⟨f, g, hfg, ?_⟩
  intro h
  rw [← cHN h]
  constructor
  · rintro ⟨k, hk⟩
    have hb := hbound h k
    rw [hk] at hb
    exact (hclosed h).frontier_subset (hb bH1)
  · intro hq
    have hqf : q ∈ frontier (face h).carrier := ⟨subset_closure hq, adLM h⟩
    rw [(face h).bLg] at hqf
    obtain ⟨k, hk⟩ := mem_iUnion.mp hqf
    rw [fq h k] at hk
    refine ⟨k, ?_⟩
    by_contra hki
    exact kO (g2x h k) hki hk
end PoincareMT.Topology.Surface
end
section
open Set
open scoped Manifold ContDiff Topology
open Poincare.Topology.Plane.anf
namespace PoincareMT.Topology.Surface
private theorem nxx (a b : Plane) (t : ℝ) :
    adz a b t = AffineMap.lineMap a b t := by
  simp [adz, AffineMap.lineMap_apply, add_comm]
private theorem r3i (a b : Plane) :
    adz a b '' Icc (0 : ℝ) 1 = affineSegment ℝ a b := by
  unfold affineSegment
  congr 1
  funext t
  exact nxx a b t
private theorem r3j
    (b : Qc (Fin 3) ℝ Plane) (i : Fin 3)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    adz (b (i.succAbove 0)) (b (i.succAbove 1)) t ∈
      convexHull ℝ (range b) := by
  apply segment_subset_convexHull (mem_range_self (i.succAbove 0))
    (mem_range_self (i.succAbove 1))
  rw [← affineSegment_eq_segment, ← r3i]
  exact mem_image_of_mem _ ht
private theorem i8G
    (b : Qc (Fin 3) ℝ Plane) {p : Plane}
    (hp : p ∈ convexHull ℝ (range b)) (i : Fin 3) : 0 ≤ b.coord i p := by
  have h : ∀ j, 0 ≤ b.coord j p := by
    simpa only [b.convexHull_eq_nonneg_coord, mem_ofPred_eq] using hp
  exact h i
private theorem r3k
    (b : Qc (Fin 3) ℝ Plane) {p : Plane}
    (hp : p ∈ convexHull ℝ (range b)) (i : Fin 3) (hi : b.coord i p = 0) :
    p ∈ adz (b (i.succAbove 0)) (b (i.succAbove 1)) '' Icc (0 : ℝ) 1 := by
  have n8 := fLW (range b) (b.coord i)
    (by rintro z ⟨j, rfl⟩; rw [b.coord_apply]; split_ifs <;> norm_num)
  have a7e : p ∈ convexHull ℝ (range b ∩ {z | b.coord i z = 0}) := by
    rw [← n8]
    exact ⟨hp, hi⟩
  rw [r3i, affineSegment_eq_segment, ← convexHull_pair]
  apply convexHull_mono ?_ a7e
  rintro z ⟨⟨j, rfl⟩, hj⟩
  have hji : j ≠ i := by
    intro heq
    subst j
    simp at hj
  fin_cases i <;> fin_cases j <;> simp_all [Fin.succAbove, Fin.lt_def, Fin.ext_iff]
private theorem adMI
    (b : Qc (Fin 3) ℝ Plane) (a c : Plane) (hac : a ≠ c)
    (fq : adz a c '' Icc (0 : ℝ) 1 ⊆
      frontier (convexHull ℝ (range b))) :
    ∃ (i : Fin 3) (s t : ℝ), s ∈ Icc (0 : ℝ) 1 ∧ t ∈ Icc (0 : ℝ) 1 ∧ s ≠ t ∧
      ∀ u : ℝ, adz a c u =
        adz (b (i.succAbove 0)) (b (i.succAbove 1)) (s + u * (t - s)) := by
  have hclosed := ((finite_range b).isCompact_convexHull ℝ).isClosed
  have ha : a ∈ frontier (convexHull ℝ (range b)) := by
    apply fq
    exact ⟨0, by simp, by simp [adz]⟩
  have hc : c ∈ frontier (convexHull ℝ (range b)) := by
    apply fq
    exact ⟨1, by simp, by simp [adz]⟩
  have hm : adz a c (1 / 2) ∈ frontier (convexHull ℝ (range b)) :=
    fq ⟨1 / 2, by norm_num, rfl⟩
  have hzero : ∃ i : Fin 3, b.coord i (adz a c (1 / 2)) = 0 := by
    by_contra! hn
    apply hm.2
    rw [b.interior_convexHull]
    intro i
    exact lt_of_le_of_ne (i8G b (hclosed.frontier_subset hm) i)
      (hn i).symm
  obtain ⟨i, hi⟩ := hzero
  rw [nxx, AffineMap.apply_lineMap,
    AffineMap.lineMap_apply_ring] at hi
  have hai : b.coord i a = 0 := by
    linarith [i8G b (hclosed.frontier_subset ha) i,
      i8G b (hclosed.frontier_subset hc) i]
  have hci : b.coord i c = 0 := by
    linarith [i8G b (hclosed.frontier_subset ha) i,
      i8G b (hclosed.frontier_subset hc) i]
  obtain ⟨s, hs, hsa⟩ := r3k b (hclosed.frontier_subset ha) i hai
  obtain ⟨t, ht, htc⟩ := r3k b (hclosed.frontier_subset hc) i hci
  refine ⟨i, s, t, hs, ht, ?_, ?_⟩
  · intro hst
    exact hac (hsa.symm.trans (hst ▸ htc))
  · intro u
    rw [← hsa, ← htc]
    simp only [adz]
    module
private theorem adMJ
    (b : Qc (Fin 3) ℝ Plane) (k : Fin 3) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    adz (b (k.succAbove 0)) (b (k.succAbove 1)) v ∉ range b := by
  rintro ⟨j, hj⟩
  have hne : k.succAbove 0 ≠ k.succAbove 1 := by
    intro h
    have h01 : (0 : Fin 2) = 1 := Fin.succAbove_right_injective h
    norm_num at h01
  have hc := congrArg (b.coord (k.succAbove 0)) hj
  rw [nxx, AffineMap.apply_lineMap,
    AffineMap.lineMap_apply_ring, b.coord_apply_eq, b.coord_apply_ne hne,
    b.coord_apply] at hc
  split_ifs at hc <;> linarith [hv.1, hv.2]
universe u
variable {M : Type u} [Qf M] [T2Space M]
  [ChartedSpace Plane M] [IsManifold (𝓡 2) ∞ M]
structure dm0
    (F : Qb Plane M) (b : Qc (Fin 3) ℝ Plane)
    (S : Finset M) where
  mesh : vE
  face : mesh.Triangle → auq M
  support : mesh.tobzA.support = convexHull ℝ (range b)
  fvV : mesh.tobzA.caI (vE.single b b.ind).tobzA
  ayI : ∀ t, convexHull ℝ (range (acE mesh t)) ⊆ F.source
  map_eq : ∀ t, (face t).map = F
  source_eq : ∀ t, (face t).source = convexHull ℝ (range (acE mesh t))
  aCZ : ∀ t, (face t).carrier = F '' convexHull ℝ (range (acE mesh t))
  injective : ∀ t, InjOn (face t).map (face t).source
  amf : ∀ t k, ((face t).boundary k).map = F ∘
    adz (acE mesh t (k.succAbove 0))
      (acE mesh t (k.succAbove 1))
  bH3 : ∀ t k, InjOn ((face t).boundary k).map (Icc (0 : ℝ) 1)
  cover : (⋃ t, (face t).carrier) = F '' convexHull ℝ (range b)
  intersections : ∀ s t, s ≠ t →
    (∃ k l : Fin 3,
      (face s).carrier ∩ (face t).carrier = ((face s).boundary k).map '' Icc (0 : ℝ) 1 ∧
      ((face s).boundary k).map '' Icc (0 : ℝ) 1 =
        ((face t).boundary l).map '' Icc (0 : ℝ) 1) ∨
    ∃ v : mesh.Vertex, (face s).carrier ∩ (face t).carrier ⊆ {F (mesh.position v)}
  bmb : ∀ s t, s ≠ t →
    (face s).carrier ∩ (face t).carrier ⊆ frontier (face s).carrier
  r3l : (⋃ t, F '' range (acE mesh t)) ∩
    (F '' frontier (convexHull ℝ (range b))) = (S : Set M)
  kz5 : ∀ p ∈ S, ∀ t, p ∈ (face t).carrier →
    p ∈ F '' range (acE mesh t)
  r3m : ∀ t k,
    ((face t).boundary k).map '' Icc (0 : ℝ) 1 ⊆
      F '' frontier (convexHull ℝ (range b)) →
    ∃ (i : Fin 3) (a c : ℝ), a ∈ Icc (0 : ℝ) 1 ∧ c ∈ Icc (0 : ℝ) 1 ∧ a ≠ c ∧
      (∀ v : ℝ, ((face t).boundary k).map v =
        F (adz (b (i.succAbove 0)) (b (i.succAbove 1)) (a + v * (c - a)))) ∧
      ((face t).boundary k).map 0 ∈ S ∧ ((face t).boundary k).map 1 ∈ S
structure jxJ
    (F : Qb Plane M) (b : Qc (Fin 3) ℝ Plane)
    (S : Finset M) extends dm0 F b S where
  a9W : List (Plane →ᵃ[ℝ] ℝ)
  bxF : mesh = (vE.single b b.ind).ac7 a9W
theorem dm0.nxy
    {F : Qb Plane M} {b : Qc (Fin 3) ℝ Plane} {S : Finset M}
    (D : dm0 F b S) (t : D.mesh.Triangle) (k : Fin 3) :
    Disjoint (((D.face t).boundary k).map '' Ioo (0 : ℝ) 1) (S : Set M) := by
  rw [disjoint_left]
  rintro q ⟨v, hv, rfl⟩ hqS
  have go4 : ((D.face t).boundary k).map v ∈ (D.face t).carrier :=
    (D.face t).aoL.frontier_subset
      ((D.face t).aPE k ⟨v, ⟨hv.1.le, hv.2.le⟩, rfl⟩)
  obtain ⟨z, hz, heq⟩ := D.kz5 _ hqS t go4
  rw [D.amf] at heq
  have exz := D.ayI t (subset_convexHull ℝ _ hz)
  have gnP := D.ayI t
    (r3j (acE D.mesh t) k
      ⟨hv.1.le, hv.2.le⟩)
  have hzv := F.injOn exz gnP heq
  exact adMJ (acE D.mesh t) k hv
    (hzv ▸ hz)
theorem oGv
    (F : Qb Plane M)
    (hF : Qe (𝓡 2) (𝓡 2) ∞ F F.source)
    (auc : Qe (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (b : Qc (Fin 3) ℝ Plane) (hsub : convexHull ℝ (range b) ⊆ F.source)
    (S : Finset M) (hS : (S : Set M) ⊆ F '' frontier (convexHull ℝ (range b)))
    (aeu : F '' range b ⊆ (S : Set M)) (p : M)
    (lC : F '' convexHull ℝ (range b) ⊆ (chartAt Plane p).source) :
    ∃ D : jxJ F b S,
      ∀ t, (D.face t).carrier ⊆ (chartAt Plane p).source := by
  classical
  have hclosed := ((finite_range b).isCompact_convexHull ℝ).isClosed
  have cQO : frontier (convexHull ℝ (range b)) ⊆ F.source :=
    hclosed.frontier_subset.trans hsub
  have adMK (i : Fin 3) : b i ∈ F.source :=
    hsub (subset_convexHull ℝ _ (mem_range_self i))
  let T : Finset Plane := S.image F.symm
  have hT : (T : Set Plane) ⊆ frontier (convexHull ℝ (range b)) := by
    intro z hz
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨w, hw, rfl⟩ := hS hq
    rwa [F.left_inv (cQO hw)]
  have adML : range b ⊆ (T : Set Plane) := by
    rintro z ⟨i, rfl⟩
    exact Finset.mem_image.mpr ⟨F (b i), aeu ⟨b i, mem_range_self i, rfl⟩,
      F.left_inv (adMK i)⟩
  have hFT : F '' (T : Set Plane) = (S : Set M) := by
    ext q
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨v, hv, rfl⟩ := hS hw
      change F (F.symm (F v)) ∈ S
      rwa [F.left_inv (cQO hv)]
    · intro hq
      refine ⟨F.symm q, Finset.mem_image.mpr ⟨q, hq, rfl⟩, ?_⟩
      obtain ⟨v, hv, rfl⟩ := hS hq
      rw [F.left_inv (cQO hv)]
  obtain ⟨mesh, hsupport, adMM, adMN, adMO, lines, aIG⟩ :=
    adFt b T hT adML
  have r3n : mesh.tobzA.support ⊆ F.source := by
    rwa [hsupport]
  have r3o : F '' mesh.tobzA.support ⊆ (chartAt Plane p).source := by
    rwa [hsupport]
  obtain ⟨face, hmap, hsource, o7, hinj, fq, nxw, hcover, hinter, afW⟩ :=
    adLN mesh F hF auc r3n p r3o
  have adp (t : mesh.Triangle) :
      convexHull ℝ (range (acE mesh t)) ⊆ F.source :=
    (aMZ mesh t).trans r3n
  have hmark (q : M) (hq : q ∈ S) (t : mesh.Triangle) (hqt : q ∈ (face t).carrier) :
      q ∈ F '' range (acE mesh t) := by
    rw [o7] at hqt
    obtain ⟨z, hz, rfl⟩ := hqt
    have hzT : z ∈ T := by
      have hinv : F.symm (F z) = z := F.left_inv (adp t hz)
      exact Finset.mem_image.mpr ⟨F z, hq, hinv⟩
    have adMP : z ∈ mesh.tobzA.cxE t.1 := by
      change z ∈ convexHull ℝ (mesh.position '' (t.1 : Set mesh.Vertex))
      rwa [aJD] at hz
    refine ⟨z, ?_, rfl⟩
    rw [aJD]
    exact adMN z hzT t.1 t.2 adMP
  have r3p : (⋃ t, F '' range (acE mesh t)) ∩
      (F '' frontier (convexHull ℝ (range b))) = (S : Set M) := by
    apply subset_antisymm
    · rintro q ⟨adMQ, aCe⟩
      obtain ⟨t, z, hz, hzq⟩ := mem_iUnion.mp adMQ
      obtain ⟨w, hw, hwq⟩ := aCe
      have exz : z ∈ F.source := adp t (subset_convexHull ℝ _ hz)
      have hzw : z = w := F.injOn exz (cQO hw) (hzq.trans hwq.symm)
      have avH : z ∈ frontier (convexHull ℝ (range b)) := hzw ▸ hw
      have gem : z ∈ range mesh.position := by
        rw [aJD] at hz
        obtain ⟨v, -, rfl⟩ := hz
        exact mem_range_self v
      have hzT : z ∈ T := by
        change z ∈ (T : Set Plane)
        rw [← adMM]
        exact ⟨gem, avH⟩
      rw [← hFT]
      exact ⟨z, hzT, hzq⟩
    · intro q hq
      have aCe := hS hq
      have eZi : q ∈ ⋃ t, (face t).carrier := by
        rw [hcover, hsupport]
        exact image_mono hclosed.frontier_subset aCe
      obtain ⟨t, hqt⟩ := mem_iUnion.mp eZi
      exact ⟨mem_iUnion.mpr ⟨t, hmark q hq t hqt⟩, aCe⟩
  have adMR (t : mesh.Triangle) (k : Fin 3)
      (o9 : ((face t).boundary k).map '' Icc (0 : ℝ) 1 ⊆
        F '' frontier (convexHull ℝ (range b))) :
      ∃ (i : Fin 3) (a c : ℝ), a ∈ Icc (0 : ℝ) 1 ∧ c ∈ Icc (0 : ℝ) 1 ∧ a ≠ c ∧
        (∀ v : ℝ, ((face t).boundary k).map v =
          F (adz (b (i.succAbove 0)) (b (i.succAbove 1)) (a + v * (c - a)))) ∧
        ((face t).boundary k).map 0 ∈ S ∧ ((face t).boundary k).map 1 ∈ S := by
    let B := acE mesh t
    have hne : B (k.succAbove 0) ≠ B (k.succAbove 1) := by
      intro heq
      have h01 : (0 : Fin 2) = 1 := Fin.succAbove_right_injective (B.ind.injective heq)
      norm_num at h01
    have apm : adz (B (k.succAbove 0)) (B (k.succAbove 1)) ''
        Icc (0 : ℝ) 1 ⊆ frontier (convexHull ℝ (range b)) := by
      rintro z ⟨v, hv, rfl⟩
      have hsrc := adp t (r3j B k hv)
      have adMS : F (adz (B (k.succAbove 0)) (B (k.succAbove 1)) v) ∈
          ((face t).boundary k).map '' Icc (0 : ℝ) 1 := by
        exact ⟨v, hv, by rw [fq]; rfl⟩
      obtain ⟨w, hw, heq⟩ := o9 adMS
      exact F.injOn (cQO hw) hsrc heq ▸ hw
    obtain ⟨i, a, c, ha, hc, hac, u7⟩ :=
      adMI b (B (k.succAbove 0)) (B (k.succAbove 1)) hne apm
    have agu (j : Fin 3) (hj : F (B j) ∈ F '' frontier (convexHull ℝ (range b))) :
        F (B j) ∈ S := by
      rw [← Finset.mem_coe, ← r3p]
      exact ⟨mem_iUnion.mpr ⟨t, mem_image_of_mem F (mem_range_self j)⟩, hj⟩
    refine ⟨i, a, c, ha, hc, hac, ?_, ?_, ?_⟩
    · intro v
      rw [fq]
      change F (adz (B (k.succAbove 0)) (B (k.succAbove 1)) v) = _
      rw [u7]
    · have hzero : ((face t).boundary k).map 0 = F (B (k.succAbove 0)) := by
        simp [fq, adz, B]
      rw [hzero]
      apply agu
      rw [← hzero]
      exact o9 ⟨0, by simp, rfl⟩
    · have hone : ((face t).boundary k).map 1 = F (B (k.succAbove 1)) := by
        simp [fq, adz, B]
      rw [hone]
      apply agu
      rw [← hone]
      exact o9 ⟨1, by simp, rfl⟩
  refine ⟨{
    mesh := mesh
    a9W := lines
    bxF := aIG
    face := face
    support := hsupport
    fvV := adMO
    ayI := adp
    map_eq := hmap
    source_eq := hsource
    aCZ := o7
    injective := hinj
    amf := fq
    bH3 := nxw
    cover := by rwa [hsupport] at hcover
    intersections := hinter
    bmb := afW
    r3l := r3p
    kz5 := hmark
    r3m := adMR }, ?_⟩
  intro t
  rw [o7]
  exact (image_mono (aMZ mesh t)).trans r3o
end PoincareMT.Topology.Surface
end
