/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.UniformSpace.Dini
import PoincareCore.Part240
import PoincareCore.Part242
import PoincareCore.Part241
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => ContMDiffOn
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => IsManifold
local notation:max "Qf" => TangentSpace
local notation:max "Qg" => NormedAddCommGroup
local notation:max "Qh" => ContMDiffAt
local notation:max "Qi" => OpenPartialHomeomorph
local notation:max "Qj" => ContMDiff
local notation:max "Qk" => MDifferentiableAt
local notation:max "Ql" => HasDerivAt
local notation:max "Qm" => NormedSpace
local notation:max "Qn" => MeasurableSpace
local notation:max "Qo" => ContDiffOn
local notation:max "Qp" => BorelSpace
local notation:max "Qq" => HasCompactSupport
local notation:max "Qr" => TangentBundle
local notation:max "Qs" => Continuous
local notation:max "Qt" => ContinuousOn
local notation:max "Qu" => IsCompact
local notation:max "Qv" => ConnectedSpace
local notation:max "Qw" => PartialDiffeomorph
local notation:max "Qx" => AffineBasis
local notation:max "Qy" => UniqueDiffOn
local notation:max "Qz" => DifferentiableAt
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
set_option warningAsError true
open Set Filter
open scoped Topology Manifold ContDiff
namespace PoincareMT
theorem umU {n m : ℕ} {M : Type*}
    [Qb M] [Qd (Qa ℝ (Fin n)) M]
    [Qe (𝓡 n) ∞ M] {e : M → Qa ℝ (Fin m)}
    (yA : q6.aKE (n := n) e) (p : M) :
    ∃ (T : Qa ℝ (Fin m) →L[ℝ] Qa ℝ (Fin n))
      (P : Qa ℝ (Fin n) → M),
      P 0 = p ∧ Qh (𝓡 n) (𝓡 n) ∞ P 0 ∧
        ∀ᶠ q in 𝓝 p, P (T (e q - e p)) = q := by
  obtain ⟨b, hb, T, hT⟩ := yA p
  let c := extChartAt (𝓡 n) b
  have hTp : T (e p) = c p := hT.self_of_nhds
  have hp : p ∈ c.source := hb
  have hcp : c p ∈ c.target := c.map_source hp
  let P : Qa ℝ (Fin n) → M := fun y => c.symm (y + T (e p))
  have hP0 : P 0 = p := by
    simp only [P, zero_add, hTp, c.left_inv hp]
  have hi : Qh (𝓡 n) (𝓡 n) ∞ c.symm (c p) :=
    (contMDiffOn_extChartAt_symm (n := ∞) b).contMDiffAt
      ((isOpen_extChartAt_target b).mem_nhds hcp)
  refine ⟨T, P, hP0, ?_, ?_⟩
  · have hi' : Qh (𝓡 n) (𝓡 n) ∞ c.symm (0 + T (e p)) := by
      simpa only [zero_add, hTp] using hi
    exact hi'.comp 0 (contDiff_id.add contDiff_const).contMDiff.contMDiffAt
  · filter_upwards [hT, (isOpen_extChartAt_source b).mem_nhds hp] with q hq hqs
    change c.symm (T (e q - e p) + T (e p)) = q
    rw [map_sub, sub_add_cancel, hq, c.left_inv hqs]
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff
namespace PoincareMT
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin m)
theorem umM
    (e : M → E) (he : Qj (𝓡 n) (𝓡 m) 1 e)
    (yA : q6.aKE (n := n) e) (p : M) :
    ∃ (U : Set M) (P : M → E →L[ℝ] E), IsOpen U ∧ p ∈ U ∧ Qt P U ∧
      (∀ q ∈ U, ∀ w, P q (mfderiv (𝓡 n) (𝓡 m) e q w) = mfderiv (𝓡 n) (𝓡 m) e q w) ∧
      ∀ q ∈ U, ∀ w, P q w ∈ range (mfderiv (𝓡 n) (𝓡 m) e q) := by
  obtain ⟨b, hb, L, hL⟩ := yA p
  let c := chartAt (Qa ℝ (Fin n)) b
  have hb' : p ∈ c.source := by simpa only [extChartAt_source] using hb
  have hL' : (L ∘ e) =ᶠ[𝓝 p] c := by
    change (fun q => L (e q)) =ᶠ[𝓝 p] c
    simpa only [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp] using hL
  obtain ⟨U, hUsub, hUopen, hpU⟩ := mem_nhds_iff.mp
    (inter_mem (c.open_source.mem_nhds hb') hL')
  let P : M → E →L[ℝ] E := fun q => (fderiv ℝ (e ∘ c.symm) (c q)).comp L
  have hc : c.MDifferentiable (𝓡 n) (𝓡 n) := mdifferentiable_chart b
  have hce (q : M) (hq : q ∈ U) :
      ContDiffAt ℝ 1 (e ∘ c.symm) (c q) := by
    have hi : Qh (𝓡 n) (𝓡 n) 1 c.symm (c q) :=
      (contMDiffOn_chart_symm : Qc (𝓡 n) (𝓡 n) 1 c.symm c.target).contMDiffAt
        (c.open_target.mem_nhds (c.map_source (hUsub hq).1))
    exact contMDiffAt_iff_contDiffAt.mp ((he _).comp _ hi)
  have hde (q : M) (hq : q ∈ U) : fderiv ℝ (e ∘ c.symm) (c q) =
      (mfderiv (𝓡 n) (𝓡 m) e q).comp (mfderiv (𝓡 n) (𝓡 n) c.symm (c q)) := by
    have hh := mfderiv_comp (c q) ((he _).mdifferentiableAt (by simp))
      (hc.mdifferentiableAt_symm (c.map_source (hUsub hq).1))
    rw [mfderiv_eq_fderiv, c.left_inv (hUsub hq).1] at hh
    exact hh
  have hLe (q : M) (hq : q ∈ U) : L.comp (mfderiv (𝓡 n) (𝓡 m) e q) =
      mfderiv (𝓡 n) (𝓡 n) c q := by
    have hlocal : (L ∘ e) =ᶠ[𝓝 q] c := by
      filter_upwards [hUopen.mem_nhds hq] with y hy
      exact (hUsub hy).2
    have hh := hlocal.mfderiv_eq (I := 𝓡 n) (I' := 𝓡 n)
    rw [mfderiv_comp q L.differentiableAt.mdifferentiableAt
      ((he q).mdifferentiableAt (by simp)), mfderiv_eq_fderiv, L.fderiv] at hh
    exact hh
  refine ⟨U, P, hUopen, hpU, ?_, ?_, ?_⟩
  · apply continuousOn_clm_apply.mpr
    intro w q hq
    exact (((hce q hq).continuousAt_fderiv (by simp)).comp
      (c.continuousOn.continuousAt (c.open_source.mem_nhds (hUsub hq).1))).clm_apply
        continuousAt_const |>.continuousWithinAt
  · intro q hq w
    change fderiv ℝ (e ∘ c.symm) (c q) (L (mfderiv (𝓡 n) (𝓡 m) e q w)) = _
    rw [hde q hq]
    change mfderiv (𝓡 n) (𝓡 m) e q
      (mfderiv (𝓡 n) (𝓡 n) c.symm (c q) ((L.comp (mfderiv (𝓡 n) (𝓡 m) e q)) w)) = _
    rw [hLe q hq]
    have hid := congrArg (fun T => T w) (hc.symm_comp_deriv (hUsub hq).1)
    change mfderiv (𝓡 n) (𝓡 n) c.symm (c q) (mfderiv (𝓡 n) (𝓡 n) c q w) = w at hid
    exact congrArg (mfderiv (𝓡 n) (𝓡 m) e q) hid
  · intro q hq w
    refine ⟨mfderiv (𝓡 n) (𝓡 n) c.symm (c q) (L w), ?_⟩
    change _ = fderiv ℝ (e ∘ c.symm) (c q) (L w)
    rw [hde q hq]
    rfl
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff
namespace PoincareMT
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [CompactSpace M] [T2Space M]
local notation "E" => EuclideanSpace ℝ (Fin m)
theorem juM
    (g : RiemannianMetric n M) (e : M → E)
    (he : Qj (𝓡 n) (𝓡 m) 1 e) (yA : q6.aKE (n := n) e) :
    ∃ (B : M → E →L[ℝ] E →L[ℝ] ℝ) (K : ℝ),
      Qs B ∧ 0 ≤ K ∧ (∀ q, ‖B q‖ ≤ K) ∧
      (∀ q v, 0 ≤ B q v v) ∧ (∀ q v w, B q v w = B q w v) ∧
      ∀ (f : aW → M), Qj (𝓡 2) (𝓡 n) 1 f →
        ∀ z, ∀ i j : Fin 2,
          B (f z) (fderiv ℝ (e ∘ f) z (EuclideanSpace.basisFun (Fin 2) ℝ i))
            (fderiv ℝ (e ∘ f) z (EuclideanSpace.basisFun (Fin 2) ℝ j)) =
              xZ g f z i j := by
  classical
  choose U H hU hp hH hpos hsymm acN using umO g e he yA
  obtain ⟨rho, jD⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U hU
    (fun q _ => mem_iUnion.mpr ⟨q, hp q⟩)
  let B : M → E →L[ℝ] E →L[ℝ] ℝ := fun q => ∑ᶠ p, rho p q • H p q
  let : ContinuousAdd (E →L[ℝ] E →L[ℝ] ℝ) :=
    @IsTopologicalAddGroup.toContinuousAdd _ _ _ ContinuousLinearMap.topologicalAddGroup
  have hB : Qs B := jD.continuous_finsum_smul hU hH
  have hbounded : Bornology.IsBounded (range B) := (isCompact_range hB).isBounded
  obtain ⟨A, hA⟩ := hbounded.exists_norm_le
  have heval (q : M) (v w : E) :
      B q v w = ∑ p ∈ rho.finsupport q, rho p q * H p q v w := by
    change (∑ᶠ p, rho p q • H p q) v w = _
    rw [← rho.sum_finsupport_smul_eq_finsum H]
    simp only [sum_apply, smul_apply, smul_eq_mul]
  refine ⟨B, max A 0, hB, le_max_right _ _, ?_, ?_, ?_, ?_⟩
  · intro q
    exact (hA _ (mem_range_self q)).trans (le_max_left _ _)
  · intro q v
    rw [heval]
    exact Finset.sum_nonneg fun p _ => mul_nonneg (rho.nonneg p q) (hpos p q v)
  · intro q v w
    simp only [heval, hsymm]
  · intro f hf z i j
    rw [heval]
    calc
      _ = ∑ p ∈ rho.finsupport (f z), rho p (f z) * xZ g f z i j := by
        apply Finset.sum_congr rfl
        intro p hp
        have hsupport : f z ∈ Function.support (rho p) :=
          (rho.mem_finsupport (f z)).mp hp
        rw [acN p f hf z (jD p (subset_tsupport _ hsupport)) i j]
      _ = xZ g f z i j := by
        rw [← Finset.sum_mul, rho.sum_finsupport (mem_univ _), one_mul]
end PoincareMT
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Cover" => ℝ × ℝ
theorem owj (r t : ℝ) :
    fderiv ℝ afM (r, t) (1, 0) =
      Real.cos (2 * Real.pi * t) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        Real.sin (2 * Real.pi * t) • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
  have h := (((hasDerivAt_id r).mul_const (Real.cos (2 * Real.pi * t))).smul_const
    (EuclideanSpace.basisFun (Fin 2) ℝ 0)).add
      (((hasDerivAt_id r).mul_const (Real.sin (2 * Real.pi * t))).smul_const
        (EuclideanSpace.basisFun (Fin 2) ℝ 1))
  have adD :=
    (bfx.differentiable (by simp) (r, t)).hasFDerivAt.comp_hasDerivAt
    r ((hasDerivAt_id r).prodMk (hasDerivAt_const r t))
  have bFs : Ql (fun s : ℝ => afM (s, t))
      (Real.cos (2 * Real.pi * t) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        Real.sin (2 * Real.pi * t) • EuclideanSpace.basisFun (Fin 2) ℝ 1) r := by
    simpa only [afM, bvw, one_mul, Pi.add_apply, id_eq] using! h
  exact adD.unique bFs
theorem owk (r t : ℝ) :
    fderiv ℝ afM (r, t) (0, 1) =
      (r * (-Real.sin (2 * Real.pi * t) * (2 * Real.pi))) •
        EuclideanSpace.basisFun (Fin 2) ℝ 0 +
      (r * (Real.cos (2 * Real.pi * t) * (2 * Real.pi))) •
        EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
  have ha : Ql (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) t := by
    simpa only [mul_one, id_eq] using! (hasDerivAt_id t).const_mul (2 * Real.pi)
  have h := ((((Real.hasDerivAt_cos (2 * Real.pi * t)).comp t ha).const_mul r).smul_const
    (EuclideanSpace.basisFun (Fin 2) ℝ 0)).add
      ((((Real.hasDerivAt_sin (2 * Real.pi * t)).comp t ha).const_mul r).smul_const
        (EuclideanSpace.basisFun (Fin 2) ℝ 1))
  have bFs : Ql (bvw r)
      ((r * (-Real.sin (2 * Real.pi * t) * (2 * Real.pi))) •
        EuclideanSpace.basisFun (Fin 2) ℝ 0 +
      (r * (Real.cos (2 * Real.pi * t) * (2 * Real.pi))) •
        EuclideanSpace.basisFun (Fin 2) ℝ 1) t := by
    simpa only [Function.comp_def, bvw, Pi.add_apply] using! h
  exact (ov2 r t).unique bFs
theorem k79 (r t : ℝ) :
    (fderiv ℝ afM (r, t) (1, 0)) 0 *
        (fderiv ℝ afM (r, t) (0, 1)) 1 -
      (fderiv ℝ afM (r, t) (1, 0)) 1 *
        (fderiv ℝ afM (r, t) (0, 1)) 0 = 2 * Real.pi * r := by
  rw [owj, owk]
  simp only [EuclideanSpace.basisFun_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, PiLp.single_apply,
    Fin.zero_eq_one_iff, Fin.reduceEq, if_pos, if_false, mul_one, mul_zero, zero_add]
  linear_combination (2 * Real.pi * r) * Real.cos_sq_add_sin_sq (2 * Real.pi * t)
variable {g : RiemannianMetric 2 Plane} (D : aO g)
theorem uje (H : Plane → ℝ) (x v w : Plane) :
    fderiv ℝ H x v * bqy D H x w -
      fderiv ℝ H x w * bqy D H x v =
      (v 0 * w 1 - v 1 * w 0) * g.zR id x *
        g.inner x (D.gradient H x) (D.gradient H x) := by
  rw [ujf, q6.d3K (fderiv ℝ H x) v,
    q6.d3K (fderiv ℝ H x) w]
  simp only [bqy, q6.crh, cQw,
    add_apply, smul_apply, smul_eq_mul, EuclideanSpace.coe_proj]
  ring
theorem k8a {H : Plane → ℝ}
    (hHs : Qc (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    {z : Cover} (hz : z ∈ ajY) :
    b5y D H z =
      (2 * Real.pi * z.1) * g.zR id (afM z) *
        g.inner (afM z) (D.gradient H (afM z))
          (D.gradient H (afM z)) := by
  have hHd := (contMDiffAt_iff_contDiffAt.mp
    (hHs.contMDiffAt (a5t.mem_nhds (bWw hz)))).differentiableAt
      (by simp)
  rw [b5y, fderiv_comp z hHd
    (bfx.differentiable (by simp) z)]
  simp only [aVH, ContinuousLinearMap.comp_apply]
  rw [uje]
  rw [k79 z.1 z.2]
theorem h7l {H : Plane → ℝ}
    (hHs : Qc (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    {z : Cover} (hz : z ∈ ajY) : 0 ≤ b5y D H z := by
  rw [k8a D hHs hz]
  have hr : 0 < z.1 := lt_trans zero_lt_one hz.1
  have jD : 0 < g.zR id (afM z) :=
    (g.aFq (f := id) contMDiffAt_id
      (by simpa using Function.injective_id)).2
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hr.le)
    jD.le) (owl D H _)
theorem owi {H : Plane → ℝ}
    (hHs : Qc (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (ab7 : ∀ x ∈ aaP, D.laplacian H x = 0)
    {r s : ℝ} (hr : r ∈ Ioo (1 : ℝ) 2) (hs : s ∈ Ioo (1 : ℝ) 2) (hrs : r ≤ s) :
    bSC D H r ≤ bSC D H s := by
  have alh := k77 D hHs ab7 hr hs hrs
  have hnon : 0 ≤ ∫ z in Icc (r, (0 : ℝ)) (s, 1), b5y D H z := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
    exact h7l D hHs ⟨hr.1.trans_le hz.1.1, hz.2.1.trans_lt hs.2⟩
  linarith
end PoincareMT.agK
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
omit [Qe (𝓡 n) ∞ M] in
theorem k2a {f : aW → M} {z : aW}
    (hf : Qk (𝓡 2) (𝓡 n) f z) (v : aW) :
    jV (fun r : ℝ => f (z + r • v)) 0 = mfderiv (𝓡 2) (𝓡 n) f z v := by
  have w8 : Ql (fun r : ℝ => z + r • v) v 0 := by
    simpa +instances only [zero_add, one_smul] using!
      (hasDerivAt_const (0 : ℝ) z).add ((hasDerivAt_id (0 : ℝ)).smul_const v)
  have tQi : mfderiv (𝓘(ℝ, ℝ)) (𝓡 2) (fun r : ℝ => z + r • v) 0 1 = v := by
    simpa +instances only [mfderiv_eq_fderiv, fderiv_apply_one_eq_deriv] using! w8.deriv
  have h := mfderiv_comp_apply_of_eq 0 hf w8.differentiableAt.mdifferentiableAt
    (by simp : z + (0 : ℝ) • v = z) (1 : ℝ)
  simpa only [jV, tQi, Function.comp_def] using h
theorem ok6 {g : RiemannianMetric n M}
    (D : aO g) (u : ℝ → aW → M)
    {U : Set (ℝ × aW)} (hU : IsOpen U)
    (hu : Qc ((𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓡 n) ∞ (Function.uncurry u) U)
    {t : ℝ} {z : aW} (htz : (t, z) ∈ U) (v : aW) :
    adf D (fun s => u s z)
      (fun s => mfderiv (𝓡 2) (𝓡 n) (u s) z v) t =
      adf D (fun r => u t (z + r • v))
        (fun r => jV (fun s => u s (z + r • v)) t) 0 := by
  let σ : ℝ × ℝ → ℝ × aW := fun q => (q.2, z + q.1 • v)
  let Ω := σ ⁻¹' U
  let c : ℝ → ℝ → M := fun r s => u s (z + r • v)
  have hσ : Qj (𝓘(ℝ, ℝ × ℝ)) ((𝓘(ℝ, ℝ)).prod (𝓡 2)) ∞ σ :=
    contDiff_snd.contMDiff.prodMk
      (contDiff_const.add (contDiff_fst.smul contDiff_const)).contMDiff
  have hΩ : IsOpen Ω := hU.preimage hσ.continuous
  have hmem : ((0 : ℝ), t) ∈ Ω := by
    simpa only [Ω, σ, mem_preimage, zero_smul, add_zero] using htz
  have hc : Qc (𝓘(ℝ, ℝ × ℝ)) (𝓡 n) ∞
      (fun q : ℝ × ℝ => c q.1 q.2) Ω :=
    hu.comp hσ.contMDiffOn (fun _ hq => hq)
  have bl7 := oY.h4e D c hΩ hc hmem
  have htime : (fun s : ℝ => (s, z)) ⁻¹' U ∈ 𝓝 t :=
    (continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds (hU.mem_nhds htz)
  have heq : (fun s => jV (fun r => u s (z + r • v)) 0) =ᶠ[𝓝 t]
      (fun s => mfderiv (𝓡 2) (𝓡 n) (u s) z v) := by
    filter_upwards [htime] with s hs
    have hsu := (hu (s, z) hs).contMDiffAt (hU.mem_nhds hs)
    have sO : Qk (𝓡 2) (𝓡 n) (u s) z :=
      (hsu.comp z (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
    exact k2a sO v
  have hcongr := oY.bsN D (γ := fun s => u s z) heq
  have tQj : adf D (fun s => u s z)
      (fun s => jV (fun r => u s (z + r • v)) 0) t =
      adf D (fun r => u t (z + r • v))
        (fun r => jV (fun s => u s (z + r • v)) t) 0 := by
    dsimp only [c] at bl7
    have hpoint : z + (0 : ℝ) • v = z := by simp
    rw [hpoint] at bl7
    exact bl7
  exact hcongr.symm.trans tQj
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option synthInstance.maxHeartbeats 400000
open Set Filter Poincare.Analysis.Calculus
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.afq
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qn M] [Qp M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qv M] {K : oz n M}
noncomputable def dF4 (S : afq K)
    (P : agf K) (j k : ℕ) :
    (S.ar9 P 0).apv.f9.carrier →
      (a4G (n := n) (M := M)).carrier :=
  fun x => (((S.ar9 P j).apv.embedding k).toFun
    (0, S.blv P j x)).2
noncomputable def eyG (S : afq K)
    (P : agf K)
    (q : (S.ar9 P 0).apv.f9.carrier) (j k : ℕ) :
    ℝ × Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ :=
  fun z => ((S.cTV j ((S.ar9 P j).apv.subsequence k)).w9
    z.1).c7 (S.dF4 P j k ∘ (extChartAt (𝓡 n) q).symm) z.2
theorem yDB (S : afq K)
    (P : agf K) (j : ℕ)
    (q : (S.ar9 P 0).apv.f9.carrier)
    (t : ℝ) {y : Qa ℝ (Fin n)} (hy : y ∈ (extChartAt (𝓡 n) q).target) :
    ((S.cCQ P j).metric t).c7 (extChartAt (𝓡 n) q).symm y =
      ((S.ar9 P j).apv.m4.w9 t).c7
        (S.blv P j ∘ (extChartAt (𝓡 n) q).symm) y := by
  let e := S.blv P j
  let c := (extChartAt (𝓡 n) q).symm
  have hc : Qk (𝓡 n) (𝓡 n) c y :=
    (((contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) q).mem_nhds hy))).mdifferentiableAt (by simp)
  have hd := mfderiv_comp y (e.contMDiff.mdifferentiable (by simp) (c y)) hc
  ext v w
  change ((S.cCQ P j).metric t).inner (c y)
    (mfderiv (𝓡 n) (𝓡 n) c y v) (mfderiv (𝓡 n) (𝓡 n) c y w) =
      ((S.ar9 P j).apv.m4.w9 t).inner (e (c y))
        (mfderiv (𝓡 n) (𝓡 n) (e ∘ c) y v) (mfderiv (𝓡 n) (𝓡 n) (e ∘ c) y w)
  rw [hd]
  rfl
theorem yDC (S : afq K)
    (P : agf K) (j : ℕ)
    (q : (S.ar9 P 0).apv.f9.carrier) (r : ℕ)
    {A : Set (ℝ × Qa ℝ (Fin n))} (hA : Qu A)
    (hAU : A ⊆ cia j ×ˢ (extChartAt (𝓡 n) q).target) :
    TendstoUniformlyOn (fun k => iteratedFDeriv ℝ r (S.eyG P q j k))
      (iteratedFDeriv ℝ r (fun z : ℝ × Qa ℝ (Fin n) =>
        ((S.drq P).metric z.1).c7
          (extChartAt (𝓡 n) q).symm z.2)) atTop A := by
  let G := (S.ar9 P j).apv
  let e := S.blv P j
  let c := (extChartAt (𝓡 n) q).symm
  have hf : Qc (𝓡 n) (𝓡 n) ∞ (e ∘ c) (extChartAt (𝓡 n) q).target :=
    e.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm (n := ∞) q)
  have hj := G.pgf
    (S.fps P j).aTF (isOpen_extChartAt_target (I := 𝓡 n) q)
    hf r hA hAU
  apply hj.congr_right
  have heq : EqOn
      (fun z : ℝ × Qa ℝ (Fin n) =>
        (G.m4.w9 z.1).c7 (e ∘ c) z.2)
      (fun z : ℝ × Qa ℝ (Fin n) =>
        ((S.drq P).metric z.1).c7 c z.2)
      (cia j ×ˢ (extChartAt (𝓡 n) q).target) := by
    intro z hz
    simp only [S.yDD P j hz.1]
    exact (S.yDB P j q z.1 hz.2).symm
  exact (baA
    (isOpen_Ioo.prod (isOpen_extChartAt_target (I := 𝓡 n) q)) heq r).mono hAU
end PoincareMT.afq
end
section
noncomputable section
set_option maxHeartbeats 400000
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology NNReal
open Poincare.Analysis.acI.aq7
namespace PoincareMT.bY.aAD
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ} (F : bY n M J)
  (e : Qi (Qa ℝ (Fin n)) M)
  (he : Qc (𝓡 n) (𝓡 n) ∞ e e.source)
  (hei : Qc (𝓡 n) (𝓡 n) ∞ e.symm e.target)
local instance : (volume : Measure (l9 n)).IsAddHaarMeasure := by
  change ((volume : Measure (Euclid n)).prod (volume : Measure ℝ)).IsAddHaarMeasure
  infer_instance
include he hei
theorem yCc
    {O : Set (EuclideanSpace ℝ (Fin n))} (hO : IsOpen O)
    (hOc : IsCompact (closure O)) (hconv : Convex ℝ (closure O))
    {α β : ℝ} (hα : 0 < α)
    (hCD : closure O ×ˢ Icc α β ⊆ domain J e)
    {u : l9 n → ℝ} {L : ℝ≥0}
    (hu : LipschitzOnWith L u (closure O ×ˢ Icc α β))
    (sO : ∀ᵐ τ ∂volume.restrict (Ioo α β),
      ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ O → (∀ x, 0 ≤ ψ x) →
      (∫ x in O, (F.metric (-τ)).zR e x * Real.exp (-u (x, τ)) *
        ((-deriv (fun s => u (x, s)) τ + (F.connection (-τ)).aF (e x) -
          (n : ℝ) / (2 * τ)) * ψ x -
          fderiv ℝ ψ x (((F.metric (-τ)).c7 e x).inverse
            (fderiv ℝ (fun y => u (y, τ)) x)))) ≤ 0)
    {φ : l9 n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ O ×ˢ Ioo α β)
    (hφ0 : ∀ z, 0 ≤ φ z) :
    let v := fun z : l9 n => z.2 ^ (-(n : ℝ) / 2) * Real.exp (-u z)
    let B := fun z => density F e z * v z * (-Canonical.ait φ z -
      (F.connection (-z.2)).laplacian (fun y => φ (e.symm y, z.2)) (e z.1))
    IntegrableOn B (O ×ˢ Ioo α β) ∧ (∫ z in O ×ˢ Ioo α β, B z) ≤ 0 := by
  let U := O ×ˢ Ioo α β
  let C := closure O ×ˢ Icc α β
  let v := fun z : l9 n => z.2 ^ (-(n : ℝ) / 2) * Real.exp (-u z)
  let A := fun z => Canonical.ait (fun y => density F e y * v y) z * φ z +
    ∑ i, Canonical.wW i v z *
      ∑ j, bMp F e i j z * Canonical.wW j φ z
  let B := fun (τ : ℝ) x => (F.metric (-τ)).zR e x *
    Real.exp (-u (x, τ)) *
      ((-deriv (fun s => u (x, s)) τ + (F.connection (-τ)).aF (e x) -
        (n : ℝ) / (2 * τ)) * φ (x, τ) -
        fderiv ℝ (fun y => φ (y, τ)) x
          (((F.metric (-τ)).c7 e x).inverse
            (fderiv ℝ (fun y => u (y, τ)) x)))
  have hUC : U ⊆ C := fun z hz => ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
  have hU : IsOpen U := hO.prod isOpen_Ioo
  obtain ⟨Cu, Cw, hv, hw⟩ := yCp F e he hei
    (hOc.prod isCompact_Icc) (hconv.prod (convex_Icc α β)) hCD
    (fun z hz => hα.trans_le hz.2.1) hu
  obtain ⟨hAi, hpair, hEq⟩ := wlU F e he hei
    hU (hUC.trans hCD) (hv.mono hUC) (hw.mono hUC) hφ hφc hφU
  have yCq : Integrable A
      ((volume.restrict O).prod (volume.restrict (Ioo α β))) := by
    rw [Measure.prod_restrict]
    exact hAi.integrableOn
  have heq : A =ᵐ[(volume.restrict O).prod (volume.restrict (Ioo α β))]
      (fun z => z.2 ^ (-(n : ℝ) / 2) * B z.2 z.1) := by
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem hU.measurableSet,
      ae_restrict_of_ae (Poincare.Analysis.crZ.fHg
        volume hU (hu.mono hUC))] with z hz hdu
    exact yCr F e he hei (hdu hz)
      (hφ.differentiable (by simp) z) (hCD (hUC hz)) (hα.trans hz.2.1)
  have yCs := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae heq)
  have hzero : ∀ z ∉ U, A z = 0 := by
    intro z hz
    have hzφ : z ∉ tsupport φ := fun h => hz (hφU h)
    have hφz : φ z = 0 := image_eq_zero_of_notMem_tsupport hzφ
    have hdφ (i : Fin n) : Canonical.wW i φ z = 0 :=
      image_eq_zero_of_notMem_tsupport
        (fun h => hzφ (tsupport_fderiv_apply_subset ℝ (Canonical.ajA i) h))
    simp only [A, hφz, hdφ, mul_zero, Finset.sum_const_zero, zero_add]
  refine ⟨hpair, ?_⟩
  rw [← hEq]
  change (∫ z, A z) ≤ 0
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  change (∫ z in O ×ˢ Ioo α β, A z
    ∂(volume : Measure (Euclid n)).prod (volume : Measure ℝ)) ≤ 0
  rw [← Measure.prod_restrict, integral_prod_symm A yCq]
  apply integral_nonpos_of_ae
  filter_upwards [yCs, sO, ae_restrict_mem measurableSet_Ioo] with τ f0I hsτ hτ
  have hψ : ContDiff ℝ ∞ (fun x => φ (x, τ)) :=
    hφ.comp (contDiff_id.prodMk contDiff_const)
  have jd4 : tsupport (fun x => φ (x, τ)) ⊆ O := by
    intro x hx
    exact (hφU (tsupport_comp_subset_preimage
      (f := fun x : Euclid n => (x, τ)) φ (by fun_prop) hx)).1
  have hψc : HasCompactSupport (fun x => φ (x, τ)) :=
    (hφc.image continuous_fst).of_isClosed_subset (isClosed_tsupport _) (by
      intro x hx
      exact ⟨(x, τ), tsupport_comp_subset_preimage
        (f := fun x : Euclid n => (x, τ)) φ (by fun_prop) hx, rfl⟩)
  change (fun x => A (x, τ)) =ᵐ[volume.restrict O]
    (fun x => τ ^ (-(n : ℝ) / 2) * B τ x) at f0I
  change (∫ x in O, A (x, τ)) ≤ (0 : ℝ)
  rw [integral_congr_ae f0I, integral_const_mul]
  exact mul_nonpos_of_nonneg_of_nonpos
    (Real.rpow_nonneg (hα.trans hτ.1).le _)
      (hsτ _ hψ hψc jd4 (fun x => hφ0 (x, τ)))
end PoincareMT.bY.aAD
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.ahf
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space d5.measurableSpace d5.borelSpace
  d5.abd
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qn M] [Qp M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qv M]
  {K : oz n M} {S : afq K}
theorem yBX
    (G : ahf S) (P : agf K)
    {l : G.limit.carrier.carrier × ℝ → ℝ}
    (hlim : TendstoLocallyUniformlyOn (fun k z => G.aA5 k z.1 z.2)
      l atTop (univ ×ˢ Ioi (0 : ℝ))) {τ eyD : ℝ} (hτ : 0 < τ)
    (hV : Tendsto
      (fun k => bjB K.flow 0 S.reference (S.scale (G.subsequence k) * τ))
      atTop (𝓝 eyD)) :
    ENNReal.ofReal eyD ≤ ∫⁻ x,
      ENNReal.ofReal (τ ^ (-(n : ℝ) / 2) * Real.exp (-l (x, τ)))
        ∂(G.limit.flow.metric (-τ)).e6 := by
  let g := G.limit.flow.metric (-τ)
  let F (k : ℕ) (x : M) : ℝ≥0∞ := ENNReal.ofReal
    (τ ^ (-(n : ℝ) / 2) * Real.exp (-aat K.flow 0 S.reference x
      (S.scale (G.subsequence k) * τ)))
  let f (x : G.limit.carrier.carrier) : ℝ≥0∞ :=
    ENNReal.ofReal (τ ^ (-(n : ℝ) / 2) * Real.exp (-l (x, τ)))
  have hF : ∀ k, Qs (F k) := fun k =>
    ENNReal.continuous_ofReal.comp (continuous_const.mul (Real.continuous_exp.comp
      (P.cvt S.reference (S.scale (G.subsequence k) * τ)
        (mul_pos (S.iO _) hτ)).neg))
  have ajC (k : ℕ) : (∫⁻ x, F k x
      ∂((S.rescaling (G.subsequence k)).flow.metric (-τ)).e6) =
      ENNReal.ofReal (bjB K.flow 0 S.reference (S.scale (G.subsequence k) * τ)) := by
    simpa only [auP] using
      S.p4y P (G.subsequence k) hτ
  have mc0 : Tendsto
      (fun k => ∫⁻ x, F k x ∂((S.rescaling (G.subsequence k)).flow.metric (-τ)).e6)
      atTop (𝓝 (ENNReal.ofReal eyD)) := by
    simpa only [ajC] using ENNReal.tendsto_ofReal hV
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  obtain ⟨R, hR, htail⟩ := S.yBH P hτ
    (show 0 < (ε : ℝ) from hε)
  let U := g.ball G.limit.base (2 * R)
  let : EMetricSpace G.limit.carrier.carrier := G.limit.carrier.bck g
  have hU : IsOpen U := isOpen_lt (continuous_const.edist continuous_id) continuous_const
  have hUc : Qu (closure U) :=
    g.aLd (G.limit.complete (-τ) (neg_neg_of_pos hτ))
      G.limit.base (2 * R)
  have hconv := G.p4E P hlim hτ
    hU.measurableSet hUc
  apply Poincare.Analysis.p4G n
  intro C hC
  have hprod := (ENNReal.Tendsto.mul tendsto_const_nhds
    (Or.inl (pow_ne_zero n (ENNReal.ofReal_ne_zero_iff.mpr (zero_lt_one.trans hC))))
    hconv (Or.inr (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))).add
      (tendsto_const_nhds (x := (ε : ℝ≥0∞)))
  have hlocal : ENNReal.ofReal eyD ≤ ENNReal.ofReal C ^ n *
      (∫⁻ x in U, f x ∂g.e6) + ε := by
    apply le_of_tendsto_of_tendsto mc0 hprod
    filter_upwards [G.p4F (neg_neg_of_pos hτ) hC
      hU hUc F hF,
      G.p4z (neg_neg_of_pos hτ) hR
        (by norm_num : (1 : ℝ) < 2)] with k hk hcover
    let h := (S.rescaling (G.subsequence k)).flow.metric (-τ)
    let B := h.ball (S.base (G.subsequence k)) R
    let : Bundle.RiemannianBundle (Qf (𝓡 n) : M → Type _) :=
      ⟨h.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle (Qa ℝ (Fin n))
        (Qf (𝓡 n) : M → Type _) :=
      ⟨⟨h.inner, h.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
    let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
    have hB : IsOpen B := isOpen_lt (continuous_const.edist continuous_id) continuous_const
    have cfi : (∫⁻ x in Bᶜ, F k x ∂h.e6) ≤ (ε : ℝ≥0∞) := by
      simpa only [auP, ENNReal.ofReal_coe_nnreal] using
        htail (G.subsequence k)
    rw [← lintegral_add_compl (F k) hB.measurableSet]
    exact add_le_add ((lintegral_mono_set hcover).trans hk.1) cfi
  exact hlocal.trans (add_le_add
    (mul_le_mul' le_rfl (by simpa only [setLIntegral_univ] using
      (lintegral_mono_set    (μ := g.e6) (f := f) (subset_univ U)))) le_rfl)
end PoincareMT.ahf
end
section
noncomputable section
open Set Metric Function
open Poincare.Riemannian.ayY Poincare.Geometry.Riemannian.akh
open scoped Topology Manifold ContDiff Bundle ENNReal
namespace PoincareMT.RiemannianMetric
variable {M : Type*} [Qb M] [T2Space M] [T3Space M]
  [Qv M] [NoncompactSpace M] [Qn M] [Qp M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
theorem yIH
    (g : RiemannianMetric 3 M) (D : aO g)
    (hc : mC g) (hsec : D.ahW) (p : M) :
    letI := g.toMetricSpace
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ s₀ : ℝ, 0 < s₀ ∧
      ∀ (ε r : ℝ), 0 < ε → 0 < r → ε ≤ ε₀ → ∀ (Φ : e8 → M),
        IsLocalDiffeomorphOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ Φ
          (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹) →
        (∀ z ∈ univ ×ˢ Icc (-ε⁻¹) ε⁻¹, ∀ w ∈ univ ×ˢ Icc (-ε⁻¹) ε⁻¹,
          Φ z = Φ w ↔ w = z ∨ w = (-z.1, z.2)) →
        acF ε 0 (fun z v w => r⁻¹ ^ 2 * oP g Φ z v w) →
        ∀ q₀ : _root_.PoincareMT.aZ, 2 ≤ a7u p (Φ (q₀, 0)) →
          p ∉ Φ '' (univ ×ˢ Icc (-ε⁻¹ / 2) (ε⁻¹ / 2)) → s₀ ≤ r := by
  let := g.toMetricSpace
  let f := a7u p
  obtain ⟨d, hd, nW⟩ :=
    g.p6z D hc hsec p
  obtain ⟨l, hl, hsmooth⟩ := g.yIL D hc hsec p
  let W := (8 * (Real.pi + 1) + 6) / l
  have hW : 0 < W := by dsimp [W]; positivity
  have hWl : l * W = 8 * (Real.pi + 1) + 6 := by dsimp [W]; field_simp
  obtain ⟨ε₁, hε₁, gLg, aeF⟩ := hsmooth W hW.le
  let K := 4 * Real.pi * (1 + 8 / l)
  have hK : 0 < K := by dsimp [K]; positivity
  let s₀ := min (1 / (2 * (2 * W + 4 * (Real.pi + 1)))) (d / K)
  have hs₀ : 0 < s₀ := lt_min (by positivity) (div_pos hd hK)
  refine ⟨min ε₁ (1 / (W + 1)), lt_min hε₁ (by positivity), s₀, hs₀, ?_⟩
  intro ε r hε hr au7 Φ hΦ aiS lZ q₀ fC7 aKQ
  have p6L := au7.trans (min_le_left _ _)
  have a1J : ε ≤ 1 := by linarith [p6L.trans gLg]
  have c3w : W < ε⁻¹ := by
    have hh := (le_div_iff₀ (by positivity : 0 < W + 1)).mp
      (au7.trans (min_le_right _ _))
    rw [← one_div]
    apply (lt_div_iff₀ hε).mpr
    nlinarith
  by_contra! cQ
  have jg : (2 * W + 4 * (Real.pi + 1)) * r ≤ 1 / 2 := by
    have hh := (lt_div_iff₀ (by positivity : 0 < 2 * (2 * W + 4 * (Real.pi + 1)))).mp
      (cQ.trans_le (min_le_left _ _))
    nlinarith
  have fO4 : K * r < d := by
    have hh := (lt_div_iff₀ hK).mp (cQ.trans_le (min_le_right _ _))
    nlinarith
  obtain ⟨u, V, Q, hu, yJ, hcpos, hcb, hreg, sW, hV, hAV, hVU,
      hQ, hmaps, edR, hinj, bsX, abC⟩ :=
    aeF ε r hε hr p6L c3w Φ hΦ aiS lZ q₀ fC7 jg aKQ
  let U := {x | 1 / 2 < f x ∧ f x < f (Φ (q₀, 0)) + 1 + 1 / 2}
  have hdom {t : ℝ} (ht : t ∈ Icc (-W) W) : t ∈ Ioo (-ε⁻¹) ε⁻¹ :=
    ⟨(neg_lt_neg c3w).trans_le ht.1, ht.2.trans_lt c3w⟩
  have hderiv (q : _root_.PoincareMT.aZ) (t : ℝ) (ht : t ∈ Icc (-W) W) :
      (l / 2) * r ≤ |deriv (fun a : ℝ => u (Φ (q, a))) t| := by
    rw [(yIM Φ hΦ.contMDiffOn hu q (hdom ht)).deriv]
    exact (abC q t ht).2.2
  have hU : Φ '' (univ ×ˢ Ioo (-W) W) ⊆ U := by
    rintro _ ⟨⟨q, t⟩, ht, rfl⟩
    exact (abC q t ⟨ht.2.1.le, ht.2.2.le⟩).1
  have hcenter (q : _root_.PoincareMT.aZ) :
      |u (Φ (q, 0)) - u (Φ (q₀, 0))| < ((l / 2) * r) * W := by
    let x := Φ (q, 0)
    let x₀ := Φ (q₀, 0)
    have hxU : x ∈ U := (abC q 0 (by constructor <;> linarith)).1
    have hxC : x ∈ aDP p (f x₀ + 2) := by
      apply (ceu (by linarith : 0 ≤ f x₀ + 2)).mp
      linarith [hxU.2]
    have yIN : x₀ ∈ aDP p (f x₀ + 2) := by
      apply (ceu (by linarith : 0 ≤ f x₀ + 2)).mp
      linarith
    have hex := (yJ x hxC (by linarith [hxU.1])).trans (min_le_left _ _)
    have hep := (yJ x₀ yIN (by linarith)).trans (min_le_left _ _)
    have hdist : dist x x₀ ≤ (4 * (Real.pi + 1)) * r := by
      have hh := cvx.toReal_edist_center_le g Φ hε a1J hr
        hΦ.contMDiffOn lZ q₀ (z := (q, 0)) (hdom (by constructor <;> linarith))
      simp only [abs_zero, mul_zero, zero_add] at hh
      exact hh
    have meg : |f x - f x₀| ≤ dist x x₀ := by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
        (d3c p).dist_le_mul x x₀
    have aE5 := meg.trans hdist
    have hb : |u x - u x₀| ≤ (4 * (Real.pi + 1) + 2) * r := by
      apply abs_le.mpr
      constructor <;> nlinarith [(abs_le.mp hex).1, (abs_le.mp hex).2,
        (abs_le.mp hep).1, (abs_le.mp hep).2, (abs_le.mp aE5).1, (abs_le.mp aE5).2]
    have hw : ((l / 2) * r) * W = (4 * (Real.pi + 1) + 3) * r := by
      nlinarith [congrArg (fun z : ℝ => z * r) hWl]
    exact hb.trans_lt (by rw [hw]; nlinarith)
  have yIO : ∀ z ∈ univ ×ˢ Ioo (-ε⁻¹) ε⁻¹,
      ∀ w ∈ univ ×ˢ Ioo (-ε⁻¹) ε⁻¹, Φ z = Φ w ↔ w = z ∨ w = (-z.1, z.2) :=
    fun z hz w hw => aiS z ⟨hz.1, hz.2.1.le, hz.2.2.le⟩
      w ⟨hw.1, hw.2.1.le, hw.2.2.le⟩
  obtain ⟨h, hh, ju, _, oW, hP, xO⟩ :=
    yIP Φ hΦ yIO hu U hW c3w
      (mul_pos (by positivity) hr) hU hderiv hcenter
  let P := fun q => Φ (q, h q)
  have u7 (q : _root_.PoincareMT.aZ) (v : TangentSpace (𝓡 2) q) :
      g.cV (P q) (mfderiv (𝓡 2) (𝓡 3) P q v) ≤
        (2 * r * (1 + 8 / l)) * (ady 2).cV q v := by
    have c8J := yIQ g D Φ
      hε.le a1J hr hΦ.contMDiffOn lZ hu hh
      (fun q => hdom ⟨(ju q).1.le, (ju q).2.le⟩)
      (by positivity : 0 < l / 2) (by norm_num : (0 : ℝ) ≤ 2) oW
      (fun q => (abC q _ ⟨(ju q).1.le, (ju q).2.le⟩).2.1)
      (fun q => (abC q _ ⟨(ju q).1.le, (ju q).2.le⟩).2.2) q v
    have heq : 2 * (2 : ℝ) / (l / 2) = 8 / l := by ring
    simpa only [heq] using c8J
  let A := {x | x ∈ U ∧ u x = u (Φ (q₀, 0))}
  have hA : IsCompact A := by
    have heq : A = {x | x ∈ U ∧ u x ∈ Icc 1 (u (Φ (q₀, 0)))} ∩
        u ⁻¹' {u (Φ (q₀, 0))} := by
      ext x
      simp only [A, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_Icc]
      constructor
      · rintro ⟨hx, heq⟩
        exact ⟨⟨hx, heq ▸ hcpos.le, heq.le⟩, heq⟩
      · exact fun hx => ⟨hx.1.1, hx.2⟩
    rw [heq]
    exact sW.inter_right (isClosed_singleton.preimage hu.continuous)
  have hx : P q₀ ∈ A := ⟨hU ⟨(q₀, h q₀), ⟨mem_univ _, ju q₀⟩, rfl⟩, oW q₀⟩
  have es6 (x : M) (hx : x ∈ aDP p (f (Φ (q₀, 0)) + 1 + 1))
      (hpos : 0 < f x) : |u x - f x| ≤ 1 / 8 := by
    apply (yJ x ?_ hpos).trans (min_le_right _ _)
    simpa only [f, add_assoc, one_add_one_eq_two] using hx
  obtain ⟨y, hy, z, hz, hdiam⟩ := nW (f (Φ (q₀, 0)) + 1) (by linarith) u hu hreg
    es6 (Q (P q₀)) (hmaps hx)
  have j4 := g.p6r hu
    hA hV hAV hQ ⟨hmaps, hinj, edR⟩ hx hP (xO q₀) oW
    (by norm_num : (0 : ℝ) < 2) (by positivity : 0 < 2 * r * (1 + 8 / l))
    (fun x hx v hv => bsX x hx.1 hx.2 v hv) u7 hy hz
  have bp0 : dist y z ≤ K * r := by
    have ht := ENNReal.toReal_mono (by simp) j4
    rw [ENNReal.toReal_ofReal (by positivity)] at ht
    change dist y z ≤ _ at ht
    convert ht using 1 <;> dsimp [K] <;> ring
  exact (not_lt_of_ge (hdiam.trans bp0)) fO4
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
theorem yMu
    {n : ℕ} {s' s : ℝ} (hn : 1 ≤ n)
    (aEf : axa n s' s)
    (axL : bvE.{0})
    {J : ℕ → Set ℝ}
    (aeN : ∀ k, bY n (aEf.sequence.carrier k).carrier (J k))
    (d7 : ∀ k, (aeN k).metric = (aEf.sequence.flow k).flow.metric)
    {W : Set ℝ} (hW : IsOpen W) (cKv : W.OrdConnected)
    (ko : Ioo s' s ⊆ W)
    (htime : ∀ a b : ℝ, Icc a b ⊆ W → ∀ᶠ k in atTop, Icc a b ⊆ J k)
    (kq : ∀ a b : ℝ, Icc a b ⊆ W →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop,
        ∀ t ∈ Icc a b, ∀ x : (aEf.sequence.carrier k).carrier,
          ((aeN k).connection t).iQ x ≤ C) :
    ∃ G : adL aEf.sequence,
      letI : TopologicalSpace G.f9.carrier := G.f9.topologicalSpace
      letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) G.f9.carrier :=
        G.f9.chartedSpace
      letI : IsManifold (𝓡 n) ∞ G.f9.carrier := G.f9.isManifold
      ∃ F : bY n G.f9.carrier W,
        F.metric = G.m4.flow.metric ∧
        G.f9.aio (F.metric 0) ∧
        ∀ q' : G.f9.carrier, ∀ m : ℕ,
          ∀ K : Set (ℝ × EuclideanSpace ℝ (Fin n)), IsCompact K →
          K ⊆ W ×ˢ (extChartAt (𝓡 n) q').target → TendstoUniformlyOn
            (fun k => iteratedFDeriv ℝ m
              (fun z : ℝ × EuclideanSpace ℝ (Fin n) =>
                ((aeN (G.subsequence k)).metric z.1).c7
                  ((fun x => ((G.embedding k).toFun (0, x)).2) ∘
                    (extChartAt (𝓡 n) q').symm) z.2))
            (iteratedFDeriv ℝ m
              (fun z : ℝ × EuclideanSpace ℝ (Fin n) =>
                (F.metric z.1).c7
                  (extChartAt (𝓡 n) q').symm z.2)) atTop K := by
  classical
  obtain ⟨σ, hσ, R, ρ, a, b, N, azl, hcovers⟩ :=
    aEf.fTA hn
  let Hsub := aEf.subsequence σ hσ
  let mfN : ∀ k, bY n (Hsub.sequence.carrier k).carrier (J (σ k)) :=
    fun k => aeN (σ k)
  have yMv : ∀ k, (mfN k).metric = (Hsub.sequence.flow k).flow.metric :=
    fun k => d7 (σ k)
  have ix2 : ∀ a b : ℝ, Icc a b ⊆ W →
      ∀ᶠ k in atTop, Icc a b ⊆ J (σ k) := by
    intro a b hab
    exact hσ.tendsto_atTop.eventually (htime a b hab)
  have yMw : ∀ a b : ℝ, Icc a b ⊆ W →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop,
        ∀ t ∈ Icc a b, ∀ x : (Hsub.sequence.carrier k).carrier,
          ((mfN k).connection t).iQ x ≤ C := by
    intro a b hab
    obtain ⟨C, hC, hbound⟩ := kq a b hab
    exact ⟨C, hC, hσ.tendsto_atTop.eventually hbound⟩
  let cover : ∀ k j, j ≤ k →
      axo (Hsub.sequence.flow k).flow.metric
        (Hsub.sequence.flow k).base s' s ((j : ℝ) + 1)
        (R j) (ρ j) (a j) (b j) (N j) :=
    fun k j hjk => (hcovers k j hjk).choose
  obtain ⟨yMx, F, hF, hcomplete, qO⟩ :=
    yMb
      Hsub axL mfN yMv hW cKv ko ix2 yMw cover
      (fun j => (azl j).1) (fun j => (azl j).2.1)
      (fun j => (azl j).2.2.1) (fun j => (azl j).2.2.2)
  exact ⟨yMx.c2f hσ, F, hF, hcomplete, qO⟩
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
theorem oz.wai
    (P : a6Q.{u})
    {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    [Qn M] [Qp M] [T2Space M] [T3Space M]
    [SecondCountableTopology M] [Qv M] [NoncompactSpace M]
    (K : oz 3 M) (p : M) (ray : ℝ → M)
    (azo : ∀ k : ℕ, ((K.flow.metric 0).edist (ray k) p).toReal = k) :
    Tendsto (fun k : ℕ => Real.sqrt ((K.flow.connection 0).aF (ray k)) * k)
      atTop atTop := by
  obtain ⟨A⟩ := P.normalization M K p 0 le_rfl
  have alQ : Tendsto
      (fun k : ℕ => ((A.target.flow.metric 0).edist (ray k) p).toReal) atTop atTop := by
    simp only [A.toReal_edist_zero, azo]
    exact tendsto_natCast_atTop_atTop.const_mul_atTop (Real.sqrt_pos.mpr A.iO)
  have jg := v9t P
    (fun _ : ℕ => A.target) (fun _ => p) (fun k => ray k)
    (fun _ => A.target.dDh (noncompact_univ M))
    (fun _ => A.bk0) alQ
  convert! jg using 1
  funext k
  rw [A.scalar_eq 0 le_rfl, zero_div, zero_add, A.toReal_edist_zero, azo]
  rw [Real.sqrt_div' _ A.iO.le]
  field_simp [(Real.sqrt_pos.mpr A.iO).ne']
end PoincareMT
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
open Poincare.Analysis.acI.aq7
namespace PoincareMT.bY.cbL
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qn M] [Qp M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem wme
    (F : bY n M (Iio (0 : ℝ))) {u : M × ℝ → ℝ}
    (hu : Qc ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ u (univ ×ˢ Ioi (0 : ℝ)))
    (aaj : ∀ φ : M × ℝ → ℝ,
      Qj ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ φ → Qq φ →
      tsupport φ ⊆ univ ×ˢ Ioi (0 : ℝ) → cSB F u φ = 0)
    (x : M) {τ : ℝ} (hτ : 0 < τ) :
    deriv (fun t => u (x, t)) τ -
      (F.connection (-τ)).laplacian (fun y => u (y, τ)) x +
      (F.connection (-τ)).aF x * u (x, τ) = 0 := by
  let e := (chartAt (Qa ℝ (Fin n)) x).symm
  have he : Qc (𝓡 n) (𝓡 n) ∞ e e.source := contMDiffOn_chart_symm
  have hei : Qc (𝓡 n) (𝓡 n) ∞ e.symm e.target := contMDiffOn_chart
  let D := e.source ×ˢ Ioi (0 : ℝ)
  let v : l9 n → ℝ := fun z => u (e z.1, z.2)
  have hD : IsOpen D := e.open_source.prod isOpen_Ioi
  have hUD : D ⊆ aAD.domain (Iio (0 : ℝ)) e := by
    rw [aAD.eSH]
  have hv : Qo ℝ ∞ v D := by
    intro z hz
    have hmap : Qh 𝓘(ℝ, l9 n) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞
        (fun y : l9 n => (e y.1, y.2)) z :=
      ((he.contMDiffAt (e.open_source.mem_nhds hz.1)).comp z
        contDiffAt_fst.contMDiffAt).prodMk contDiffAt_snd.contMDiffAt
    exact (contMDiffAt_iff_contDiffAt.mp
      ((hu.contMDiffAt ((isOpen_univ.prod isOpen_Ioi).mem_nhds
        ⟨mem_univ _, hz.2⟩)).comp z hmap)).contDiffWithinAt
  have hp : x ∈ e.target := mem_chart_source _ x
  have hz : (e.symm x, τ) ∈ D := ⟨e.map_target hp, hτ⟩
  have hEq := aAD.wl3 F e he hei hD hUD hv
    (fun φ hφ hφc hφD =>
      phf F e he hei hu.continuousOn
        aaj hφ hφc hφD) hz
  have hd := (hv.contDiffAt (hD.mem_nhds hz)).differentiableAt (by simp)
  have ht := (hd.hasFDerivAt.comp_hasDerivAt τ
    ((hasDerivAt_const τ (e.symm x)).prodMk (hasDerivAt_id τ))).deriv
  have ht' : Canonical.ait v (e.symm x, τ) = deriv (fun t => u (x, t)) τ := by
    simpa only [Canonical.ait, v, Function.comp_def, e.right_inv hp] using ht.symm
  have sO : (fun y => v (e.symm y, τ)) =ᶠ[𝓝 x] (fun y => u (y, τ)) := by
    filter_upwards [e.open_target.mem_nhds hp] with y hy
    simp only [v, e.right_inv hy]
  rw [ht', e.right_inv hp,
    (F.connection (-τ)).aUf sO] at hEq
  simpa only [v, e.right_inv hp] using hEq
theorem wmf {l : M × ℝ → ℝ}
    (hl : Qc ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ l
      (univ ×ˢ Ioi (0 : ℝ))) :
    Qc ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun z => z.2 ^ (-(n : ℝ) / 2) * Real.exp (-l z)) (univ ×ˢ Ioi (0 : ℝ)) := by
  intro z hz
  have ht : ContDiffAt ℝ ∞ (fun t : ℝ => t ^ (-(n : ℝ) / 2)) z.2 :=
    contDiffAt_id.rpow_const_of_ne hz.2.ne'
  have hlz := hl.contMDiffAt ((isOpen_univ.prod isOpen_Ioi).mem_nhds hz)
  have hexp := Real.contDiff_exp.contMDiff.contMDiffAt.comp z hlz.neg
  exact ((ht.contMDiffAt.comp z contMDiffAt_snd).mul hexp).contMDiffWithinAt
theorem wmg
    (F : bY n M (Iio (0 : ℝ))) {l : M × ℝ → ℝ}
    (hl : Qc ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ l (univ ×ˢ Ioi (0 : ℝ)))
    (aaj : ∀ φ : M × ℝ → ℝ,
      Qj ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ φ → Qq φ →
      tsupport φ ⊆ univ ×ˢ Ioi (0 : ℝ) →
      cSB F (fun z => z.2 ^ (-(n : ℝ) / 2) * Real.exp (-l z)) φ = 0)
    (x : M) {τ : ℝ} (hτ : 0 < τ) :
    deriv (fun t => l (x, t)) τ -
      (F.connection (-τ)).laplacian (fun y => l (y, τ)) x +
      (F.metric (-τ)).inner x
        ((F.connection (-τ)).gradient (fun y => l (y, τ)) x)
        ((F.connection (-τ)).gradient (fun y => l (y, τ)) x) -
      (F.connection (-τ)).aF x + (n : ℝ) / (2 * τ) = 0 := by
  let v : M × ℝ → ℝ := fun z => z.2 ^ (-(n : ℝ) / 2) * Real.exp (-l z)
  have hEq := wme F
    (wmf hl) aaj x hτ
  have hs : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => l (y, τ)) := by
    intro y
    have hly : Qh ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ l (y, τ) :=
      hl.contMDiffAt ((isOpen_univ.prod isOpen_Ioi).mem_nhds
        (show (y, τ) ∈ univ ×ˢ Ioi (0 : ℝ) from ⟨mem_univ y, hτ⟩))
    exact hly.comp y (contMDiffAt_id.prodMk contMDiffAt_const)
  have ht : Qz ℝ (fun t => l (x, t)) τ := by
    have hlx : Qh ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ l (x, τ) :=
      hl.contMDiffAt ((isOpen_univ.prod isOpen_Ioi).mem_nhds
        (show (x, τ) ∈ univ ×ˢ Ioi (0 : ℝ) from ⟨mem_univ x, hτ⟩))
    have hlt : Qh 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t => l (x, t)) τ :=
      hlx.comp τ (contMDiffAt_const.prodMk contMDiffAt_id)
    exact (contMDiffAt_iff_contDiffAt.mp hlt).differentiableAt (by simp)
  have hp := (hasDerivAt_id τ).rpow_const (p := -(n : ℝ) / 2) (Or.inl hτ.ne')
  have hd : deriv (fun t => v (x, t)) τ =
      v (x, τ) * (-(n : ℝ) / (2 * τ) - deriv (fun t => l (x, t)) τ) := by
    have h := (hp.mul ht.hasDerivAt.neg.exp).deriv
    simp only [Pi.mul_apply, Pi.neg_apply, id_eq, one_mul] at h
    change deriv (fun t => t ^ (-(n : ℝ) / 2) * Real.exp (-l (x, t))) τ = _ at h
    change deriv (fun t => t ^ (-(n : ℝ) / 2) * Real.exp (-l (x, t))) τ = _
    rw [h]
    dsimp only [v]
    rw [Real.rpow_sub hτ, Real.rpow_one]
    field_simp
    ring
  have hL : (F.connection (-τ)).laplacian (fun y => v (y, τ)) x =
      v (x, τ) * ((F.metric (-τ)).inner x
        ((F.connection (-τ)).gradient (fun y => l (y, τ)) x)
        ((F.connection (-τ)).gradient (fun y => l (y, τ)) x) -
          (F.connection (-τ)).laplacian (fun y => l (y, τ)) x) := by
    dsimp only [v]
    rw [(F.connection (-τ)).beZ,
      (F.connection (-τ)).wlF hs]
    ring
  change deriv (fun t => v (x, t)) τ -
    (F.connection (-τ)).laplacian (fun y => v (y, τ)) x +
    (F.connection (-τ)).aF x * v (x, τ) = 0 at hEq
  rw [hd, hL] at hEq
  have hv : 0 < v (x, τ) := mul_pos (Real.rpow_pos_of_pos hτ _) (Real.exp_pos _)
  apply (mul_eq_zero.mp (show v (x, τ) *
      (deriv (fun t => l (x, t)) τ -
        (F.connection (-τ)).laplacian (fun y => l (y, τ)) x +
        (F.metric (-τ)).inner x
          ((F.connection (-τ)).gradient (fun y => l (y, τ)) x)
          ((F.connection (-τ)).gradient (fun y => l (y, τ)) x) -
        (F.connection (-τ)).aF x + (n : ℝ) / (2 * τ)) = 0 by
      linear_combination -hEq)).resolve_left hv.ne'
end PoincareMT.bY.cbL
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT.bY.cbL
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qn M] [Qp M] [SecondCountableTopology M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ}
theorem wlr
    (F : bY n M J) {α β V : ℝ} (hαβ : α ≤ β) (hV : 0 ≤ V)
    (ht : ∀ τ ∈ Icc α β, -τ ∈ interior J)
    {u : M × ℝ → ℝ} (hu : Qt u (univ ×ˢ Icc α β))
    (hu0 : ∀ τ ∈ Icc α β, ∀ x, 0 ≤ u (x, τ))
    (al5 : ∀ τ ∈ Icc α β,
      Integrable (fun x => u (x, τ)) (F.metric (-τ)).e6 ∧
      (∫ x, u (x, τ) ∂(F.metric (-τ)).e6) = V)
    (χ : ℕ → M → ℝ) (hχ : ∀ j, Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (χ j))
    (hc : ∀ j, Qq (χ j))
    (bn7 : ∀ j x, χ j x ∈ Icc 0 1)
    (d3R : ∀ x, Tendsto (fun j => χ j x) atTop (𝓝 1))
    {B : ℕ → ℝ} (hB : ∀ j, 0 ≤ B j) (a7x : Tendsto B atTop (𝓝 0))
    (ab7 : ∀ j τ, τ ∈ Icc α β →
      |∫ x, u (x, τ) * (F.connection (-τ)).laplacian (χ j) x
        ∂(F.metric (-τ)).e6| ≤ B j)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : Qq η)
    (hs : tsupport η ⊆ Ioo α β) :
    Tendsto (fun j => cSB F u (fun z => χ j z.1 * η z.2)) atTop (𝓝 0) := by
  let a := fun j τ => deriv η τ * ∫ x, u (x, τ) * χ j x ∂(F.metric (-τ)).e6
  let b := fun j τ => η τ * ∫ x, u (x, τ) * (F.connection (-τ)).laplacian (χ j) x
    ∂(F.metric (-τ)).e6
  let H := fun j τ => ∫ x, u (x, τ) * bmW F (fun z => χ j z.1 * η z.2) (x, τ)
    ∂(F.metric (-τ)).e6
  have heq (j : ℕ) (τ : ℝ) (hτ : τ ∈ Icc α β) : H j τ = a j τ + b j τ :=
    wls F (hu.comp_continuous
      (continuous_id.prodMk continuous_const) (fun x => ⟨mem_univ x, hτ⟩))
      (hχ j) (hc j) hη
  have ha (j : ℕ) : IntegrableOn (a j) (Icc α β) :=
    (((hη.deriv' (n := ∞)).continuous.continuousOn).mul
      (pgS F ht hu (hχ j).continuous (hc j))).integrableOn_Icc
  have hH (j : ℕ) : Integrable (H j) :=
    (lGB F ht hu
      (pgT (hχ j) (hc j) hη hηc hs)).2
  have hb (j : ℕ) : IntegrableOn (b j) (Icc α β) := by
    apply ((hH j).integrableOn.sub (ha j)).congr_fun ?_ measurableSet_Icc
    intro τ hτ
    change H j τ - a j τ = b j τ
    rw [heq j τ hτ]
    ring
  have hbound (j : ℕ) : |∫ τ in Icc α β, b j τ| ≤
      (∫ τ in Icc α β, |η τ|) * B j := by
    have h := norm_integral_le_of_norm_le
      ((hη.continuous.abs.continuousOn.mul_const (B j)).integrableOn_Icc)
      (show ∀ᵐ τ ∂volume.restrict (Icc α β), ‖b j τ‖ ≤ |η τ| * B j from by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
        simp only [b, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (ab7 j τ hτ) (abs_nonneg _))
    simpa only [Real.norm_eq_abs, integral_mul_const] using h
  have c90 : Tendsto (fun j => ∫ τ in Icc α β, b j τ) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    exact squeeze_zero (fun _ => abs_nonneg _) hbound
      (by simpa only [mul_zero] using tendsto_const_nhds.mul a7x)
  have bEX : Tendsto (fun j => ∫ τ in Icc α β, a j τ) atTop (𝓝 0) :=
    wlu F hαβ hV ht hu hu0 al5 χ
      (fun j => (hχ j).continuous) hc bn7 d3R hη hs
  have hsum : Tendsto (fun j => (∫ τ in Icc α β, a j τ) +
      (∫ τ in Icc α β, b j τ)) atTop (𝓝 0) := by
    simpa only [add_zero] using bEX.add c90
  apply hsum.congr
  intro j
  rw [← integral_add (ha j) (hb j)]
  change (∫ τ in Icc α β, a j τ + b j τ) = ∫ τ, H j τ
  rw [← setIntegral_congr_fun measurableSet_Icc (heq j)]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro τ hτ
  apply integral_eq_zero_of_ae
  exact ae_of_all _ (fun x => by
    have hn : (x, τ) ∉ tsupport (fun z : M × ℝ => χ j z.1 * η z.2) := by
      intro hz
      have ht' := hs (lGC (χ j) η hz).2
      exact hτ ⟨ht'.1.le, ht'.2.le⟩
    change u (x, τ) * bmW F (fun z => χ j z.1 * η z.2) (x, τ) = 0
    rw [gDC F hn, mul_zero])
end PoincareMT.bY.cbL
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Bundle Manifold Set Topology Filter
open scoped Manifold ContDiff Bundle
noncomputable section
namespace PoincareMT.oY
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem fIH [T2Space M]
    (D : aO g) (p : M) {gamma : ℝ → M} {x : ℝ}
    (kN : Qk 𝓘(ℝ, ℝ) (𝓡 n) gamma x)
    (hsource : gamma x ∈ (chartAt (Qa ℝ (Fin n)) p).source)
    {U : Set ℝ} (hU : IsOpen U) (hx : x ∈ U)
    (v : ℝ → Qa ℝ (Fin n)) (hv : Qo ℝ ∞ v U) :
    mfderiv (𝓡 n) (𝓡 n) (chartAt (Qa ℝ (Fin n)) p) (gamma x)
      (adf D gamma
        (fun r => PoincareMT.aaE.Variation.Geometry.aaf p (v r) (gamma r)) x) =
      deriv v x + aaH.axl D
        (chartAt (Qa ℝ (Fin n)) p)
        ((chartAt (Qa ℝ (Fin n)) p) (gamma x))
        (mfderiv (𝓡 n) (𝓡 n) (chartAt (Qa ℝ (Fin n)) p) (gamma x)
          (jV gamma x)) (v x) := by
  let e := chartAt (Qa ℝ (Fin n)) p
  have hc : Qc (𝓡 n) (𝓡 n) ∞ e e.source := contMDiffOn_chart
  have hi : Qc (𝓡 n) (𝓡 n) ∞ e.symm e.target := contMDiffOn_chart_symm
  rw [epz D p kN hsource hU hx v hv, map_add]
  have fO : mfderiv (𝓡 n) (𝓡 n) e (gamma x)
      (PoincareMT.aaE.Variation.Geometry.aaf p (deriv v x) (gamma x)) = deriv v x :=
    aaH.cZC hc hi hsource (deriv v x)
  rw [fO]
  congr 1
  have h := aaH.eOm D hc hi (e.map_source hsource)
    (mfderiv (𝓡 n) (𝓡 n) e (gamma x) (jV gamma x)) (v x)
  rw [← aaH.bvt hc hi (e.map_source hsource), e.left_inv hsource] at h
  have hcancel : aaH.ayx e
      (mfderiv (𝓡 n) (𝓡 n) e (gamma x) (jV gamma x)) (gamma x) =
        jV gamma x :=
    (aaH.eqM hc hi hsource).inverse_apply_self _
  rw [hcancel] at h
  exact h.symm
end PoincareMT.oY
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.oY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ} (F : bY n M (Set.Icc a b)) (c : ℝ → ℝ → M)
theorem qaz (hc : aeE F c) {t : ℝ}
    (ht : t ∈ Set.Ioo a b) (x : ℝ) :
    Ql (fun s ↦ (oc F c s x) ^ 2)
      (-2 * (ajm F c t x + abB F c t x) *
        (oc F c t x) ^ 2) t := by
  have hclosed := Set.Ioo_subset_Icc_self ht
  have hopen : IsOpen (Set.univ ×ˢ Set.Ioo a b : Set (ℝ × ℝ)) :=
    isOpen_univ.prod isOpen_Ioo
  have hmem : (x, t) ∈ (Set.univ ×ˢ Set.Ioo a b : Set (ℝ × ℝ)) := ⟨Set.mem_univ _, ht⟩
  have htime : Qk (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ))
      (fun s : ℝ ↦ (x, s)) t :=
    ((differentiableAt_const x).prodMk differentiableAt_id).mdifferentiableAt
  have oD : Qk (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ))
      (fun y : ℝ ↦ (y, t)) x :=
    (differentiableAt_id.prodMk (differentiableAt_const t)).mdifferentiableAt
  have qaA := (((hc.aoa (x, t) hmem).contMDiffAt
    (hopen.mem_nhds hmem)).mdifferentiableAt (by simp)).comp t htime
  have epH := ((((h2o F c hc) (x, t) hmem).contMDiffAt
    (hopen.mem_nhds hmem)).mdifferentiableAt (by simp)).comp t htime
  have jpE := ((((dlO F c hc) (x, t) hmem).contMDiffAt
    (hopen.mem_nhds hmem)).mdifferentiableAt (by simp)).comp x oD
  have hS := (dO3 F c hc hclosed x).mdifferentiableAt (by simp)
  have j1m := (hc.wA_regular t hclosed x).mdifferentiableAt (by norm_num)
  let D := F.connection t
  let X := fun y ↦ jV (n := n) (fun z ↦ c z t) y
  let S := afv F c t
  let H := adK F c t
  let v := oc F c t x
  have hv : v ≠ 0 := (aDl F c hc hclosed x).ne'
  have hX : X x = v • S x := by
    symm
    change v • (v⁻¹ • X x) = X x
    rw [smul_smul, mul_inv_cancel₀ hv, one_smul]
  have hDS : adf D (fun y ↦ c y t) S x = v • H x := by
    symm
    change v • (v⁻¹ • adf D (fun y ↦ c y t) S x) = _
    rw [smul_smul, mul_inv_cancel₀ hv, one_smul]
  have hpair : Ql (fun y ↦ (F.metric t).inner (c y t) (S y) (H y))
      ((F.metric t).inner (c x t)
        (adf D (fun y ↦ c y t) S x) (H x) +
      (F.metric t).inner (c x t) (S x)
        (adf D (fun y ↦ c y t) H x)) x :=
    bSs D j1m hS jpE
  have hzero : (fun y ↦ (F.metric t).inner (c y t) (S y) (H y)) = fun _ : ℝ ↦ 0 := by
    funext y
    rw [(F.metric t).symm (c y t) (S y) (H y)]
    exact gsm F c hc hclosed y
  rw [hzero] at hpair
  have hvalue := hpair.unique (hasDerivAt_const x (0 : ℝ))
  rw [hDS] at hvalue
  simp only [map_smul, smul_apply, smul_eq_mul] at hvalue
  have d2G : (F.metric t).inner (c x t) (S x)
      (adf D (fun y ↦ c y t) H x) =
        -v * abB F c t x := by
    change v * abB F c t x + _ = 0 at hvalue
    linarith
  have mD : (F.metric t).inner (c x t) (X x)
      (adf D (fun y ↦ c y t) H x) =
        -v ^ 2 * abB F c t x := by
    rw [hX]
    simp only [map_smul, smul_apply, smul_eq_mul, d2G]
    ring
  have bn2 := (F.metric t).symm (c x t)
    (adf D (fun y ↦ c y t) H x) (X x)
  rw [mD] at bn2
  obtain ⟨A, hA⟩ := (aaH.isSmoothCovariantTensor_ricciEvaluation D).1 (c x t)
  have jg := A.map_smul_univ (fun _ : Fin 2 ↦ v) (fun _ : Fin 2 ↦ S x)
  rw [← hA, ← hA] at jg
  have m5 : D.e4 (c x t) (X x) (X x) = v ^ 2 * ajm F c t x := by
    rw [hX]
    simpa only [aO.v9, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, ajm, D, S] using jg
  have eLo := h4e D c hopen hc.aoa hmem
  have heq : (fun y ↦ jV (fun s ↦ c y s) t) = H :=
    funext (hc.equation t ht)
  rw [heq] at eLo
  have an1 := fcP F (γ := fun s ↦ c x s)
    (Y := fun s ↦ jV (fun y ↦ c y s) x)
    (Z := fun s ↦ jV (fun y ↦ c y s) x) ht qaA epH epH
  apply (an1.congr_of_eventuallyEq
    (Filter.Eventually.of_forall (fun s ↦ cr6 F c s x))).congr_deriv
  rw [eLo]
  change -2 * D.e4 (c x t) (X x) (X x) +
    (F.metric t).inner (c x t)
      (adf D (fun y ↦ c y t) H x) (X x) +
    (F.metric t).inner (c x t) (X x)
      (adf D (fun y ↦ c y t) H x) = _
  rw [mD, bn2, m5]
  ring
theorem czh (hc : aeE F c) {t : ℝ}
    (ht : t ∈ Set.Ioo a b) (x : ℝ) :
    Ql (fun s ↦ oc F c s x)
      (-(ajm F c t x + abB F c t x) *
        oc F c t x) t := by
  have hv := (aDl F c hc (Set.Ioo_subset_Icc_self ht) x).ne'
  have h := (qaz F c hc ht x).sqrt (pow_ne_zero 2 hv)
  have heq : (fun s ↦ oc F c s x) =ᶠ[𝓝 t]
      (fun s ↦ Real.sqrt (oc F c s x ^ 2)) :=
    Filter.Eventually.of_forall fun s ↦ (Real.sqrt_sq (aPJ F c s x)).symm
  apply (h.congr_of_eventuallyEq heq).congr_deriv
  rw [Real.sqrt_sq (aPJ F c t x)]
  field_simp
end PoincareMT.oY
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Bundle Manifold Set Topology Filter
open scoped Manifold ContDiff Bundle
noncomputable section
namespace PoincareMT.oY.aRX
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ}
theorem yTU {F : bY n M (Set.Icc a b)}
    (G : aRX F) (t : aQq a b) {gamma : ℝ → M}
    {Y : (s : ℝ) → Qf (𝓡 n) (gamma s)} {x : ℝ}
    (kN : Qk 𝓘(ℝ, ℝ) (𝓡 n) gamma x)
    (hY : Qk 𝓘(ℝ, ℝ) (𝓡 n).tangent
      (fun s => (⟨gamma s, Y s⟩ : Qr (𝓡 n) M)) x) :
    G.charts.split (gamma x, t)
      (G.jrx (fun s => (gamma s, t))
        (fun s => G.charts.horizontal (gamma s, t) (Y s)) x) =
      (adf (F.connection t) gamma Y x,
        (F.connection t).e4 (gamma x) (jV gamma x) (Y x)) := by
  let := G.charts.chartedSpace
  let C := G.charts
  let E := Qa ℝ (Fin n)
  let p := gamma x
  let q : C.Point := (p, t)
  let g := F.metric t
  let D := F.connection t
  let cT0 : ℝ → C.Point := fun s => (gamma s, t)
  let bDA : (s : ℝ) → Qf (𝓡 (n + 1)) (cT0 s) :=
    fun s => C.horizontal (cT0 s) (Y s)
  let A := adf G.connection cT0 bDA x
  let U := (C.split q A).1
  let Z0 := adf D gamma Y x
  let V := jV (n := n) gamma x
  have gL0 : MDifferentiableAt (M' := C.Point) 𝓘(ℝ, ℝ) (𝓡 (n + 1)) cT0 x :=
    ((C.iDT t).mdifferentiableAt (by simp)).comp x kN
  have aev : jV cT0 x = C.horizontal q V := by
    have h := mfderiv_comp_apply
      (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 n) (I'' := 𝓡 (n + 1))
      (f := gamma) (g := fun y : M => ((y, t) : C.Point)) x
      ((C.iDT t).mdifferentiableAt (by simp)) kN (1 : ℝ)
    rw [C.mhl] at h
    exact h
  have qaF : Qk 𝓘(ℝ, ℝ) (𝓡 (n + 1)).tangent
      (fun s => (⟨cT0 s, bDA s⟩ : Qr (𝓡 (n + 1)) C.Point)) x := by
    have h := (((C.iDT t).contMDiff_tangentMap (m := ∞)
      (by simp)).mdifferentiableAt (by simp)).comp x hY
    apply h.congr_of_eventuallyEq
    filter_upwards [] with s
    simp only [Function.comp_def, tangentMap, C.mhl, cT0, bDA]
  have hp : p ∈ (chartAt E p).source := mem_chart_source E p
  let L := (mdifferentiable_chart (I := 𝓡 n) p).mfderiv hp
  have hvalue (W : Qf (𝓡 n) p) :
      PoincareMT.aaE.Variation.Geometry.aaf p (L W) p = W := by
    have hi : (mfderiv (𝓡 n) (𝓡 n) (chartAt E p) p).IsInvertible := ⟨L, rfl⟩
    exact hi.inverse_apply_self W
  have af3 (W : Qf (𝓡 n) p) : g.inner p U W = g.inner p Z0 W := by
    let Z := PoincareMT.aaE.Variation.Geometry.aaf p (L W)
    let B := C.aHO p (L W) 0
    have hZ : Qh (𝓡 n) (𝓡 n).tangent ∞ (T% Z) p :=
      (PoincareMT.aaE.Variation.Geometry.biP p (L W)).contMDiffAt
        ((chartAt E p).open_source.mem_nhds hp)
    have hO : IsOpen {r : C.Point | r.1 ∈ (chartAt E p).source} :=
      (chartAt E p).open_source.preimage C.bT9.continuous
    have hB : Qh (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞ (T% B) q :=
      (C.c9p p (L W) 0).contMDiffAt (hO.mem_nhds hp)
    have hZq : Z p = W := hvalue W
    have hBq : B q = C.horizontal q W := by
      change C.horizontal q (Z p) + (0 : ℝ) • C.ajt q = _
      rw [hZq, zero_smul, add_zero]
    have aaL : C.a1y (fun _ : ℝ => Z) = B := by
      funext r
      simp [B, Z, aJa.a1y, aJa.aHO]
    have hreg : Qh (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞
        (T% (C.a1y (fun _ : ℝ => Z))) q := by
      rw [aaL]
      exact hB
    have hconn : G.charts.split q
        (G.connection.connection B q (C.horizontal q V)) =
        (D.connection Z p V, D.e4 p V (Z p)) := by
      have h := G.j1t (fun _ : ℝ => Z) q hreg V
      rw [aaL] at h
      exact h
    have hpair : (fun s => G.metric.inner (cT0 s) (bDA s) (B (cT0 s))) =
        (fun s => g.inner (gamma s) (Y s) (Z (gamma s))) := by
      funext s
      simp only [B, aJa.aHO, zero_smul, add_zero, bDA]
      exact G.iDU (cT0 s) (Y s) (Z (gamma s))
    have aPA := bSs G.connection gL0 qaF
      ((hB.mdifferentiableAt (by simp)).comp x gL0)
    have cQ := bSs D kN hY
      ((hZ.mdifferentiableAt (by simp)).comp x kN)
    rw [hpair] at aPA
    have he := aPA.unique cQ
    rw [dOt G.connection gL0 B (hB.mdifferentiableAt (by simp)),
      dOt D kN Z (hZ.mdifferentiableAt (by simp)), aev] at he
    have kJ : G.metric.inner q (bDA x)
        (G.connection.connection B q (C.horizontal q V)) =
        g.inner p (Y x) (D.connection Z p V) := by
      rw [G.ahN, hconn]
      simp [bDA, C, aJa.horizontal, cT0, q, p, g]
    change G.metric.inner q A (B q) +
      G.metric.inner q (bDA x) (G.connection.connection B q (C.horizontal q V)) =
      g.inner p Z0 (Z p) + g.inner p (Y x) (D.connection Z p V) at he
    rw [kJ, hBq, hZq, G.ahN] at he
    simp only [C, aJa.horizontal, ContinuousLinearEquiv.apply_symm_apply,
      mul_zero, add_zero] at he
    change g.inner p U W + g.inner p (Y x) (D.connection Z p V) =
      g.inner p Z0 W + g.inner p (Y x) (D.connection Z p V) at he
    exact add_right_cancel he
  have aPC : U = Z0 := by
    by_contra hne
    have he := af3 (U - Z0)
    have hz : g.inner p (U - Z0) (U - Z0) = 0 := by
      rw [(g.inner p).map_sub U Z0]
      change g.inner p U (U - Z0) - g.inner p Z0 (U - Z0) = 0
      exact sub_eq_zero.mpr he
    exact (ne_of_gt (g.pos p (U - Z0) (sub_ne_zero.mpr hne))) hz
  have hT := (C.b1a q).mdifferentiableAt (by simp)
  have hzero (s : ℝ) :
      G.metric.inner (cT0 s) (bDA s) (C.ajt (cT0 s)) = 0 := by
    change G.metric.inner (cT0 s) (bDA s) (G.charts.ajt (cT0 s)) = 0
    rw [G.dGd]
    simp [bDA, C, aJa.horizontal]
  have aPA := bSs G.connection gL0 qaF
    (hT.comp x gL0)
  have hconstant : Ql
      (fun s => G.metric.inner (cT0 s) (bDA s) (C.ajt (cT0 s))) 0 x := by
    simpa only [hzero] using hasDerivAt_const x (0 : ℝ)
  have he := aPA.unique hconstant
  rw [dOt G.connection gL0 C.ajt hT, aev] at he
  have hneg : G.metric.inner q (bDA x)
      (G.connection.connection C.ajt q (C.horizontal q V)) = -D.e4 p V (Y x) := by
    rw [G.metric.symm]
    exact G.fIP q V (Y x)
  change G.metric.inner q A (G.charts.ajt q) +
    G.metric.inner q (bDA x) (G.connection.connection C.ajt q (C.horizontal q V)) = 0 at he
  rw [G.dGd, hneg] at he
  apply Prod.ext
  · exact aPC
  · change (C.split q A).2 = D.e4 p V (Y x)
    linarith only [he]
end PoincareMT.oY.aRX
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Bundle Manifold Set Topology Filter
open scoped Manifold ContDiff Bundle
noncomputable section
namespace PoincareMT.oY
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
set_option maxHeartbeats 800000 in
theorem h3P
    (g : RiemannianMetric n M) (D : aO g)
    {circumference : ℝ} (C : a37 circumference)
    (P : bqh C n M)
    (G : RiemannianMetric (n + 1) P.Point) (DG : aO G)
    (hG : ∀ (q : P.Point) (V W : Qf (𝓡 (n + 1)) q),
      G.inner q V W = g.inner q.1 (P.split q V).1 (P.split q W).1 +
        C.abN.inner q.2 (P.split q V).2 (P.split q W).2)
    (q : P.Point) (V W Z T : Qf (𝓡 (n + 1)) q) :
    DG.jW q V W Z T =
      D.jW q.1 (P.split q V).1 (P.split q W).1
        (P.split q Z).1 (P.split q T).1 := by
  let := P.chartedSpace
  let E := Qa ℝ (Fin n)
  let p := q.1
  let X := fun u : E => PoincareMT.aaE.Variation.Geometry.aaf p u
  let A := fun (u : E) (a : ℝ) => P.aHO p u a
  have hp : p ∈ (chartAt E p).source := mem_chart_source E p
  have hfst : Qj (𝓡 (n + 1)) (𝓡 n) ∞ (Prod.fst : P.Point → M) :=
    contMDiff_fst.comp P.aI7
  have hopen : IsOpen {z : P.Point | z.1 ∈ (chartAt E p).source} :=
    (chartAt E p).open_source.preimage hfst.continuous
  have hX (u : E) : Qc (𝓡 n) (𝓡 n).tangent ∞ (T% (X u))
      (chartAt E p).source := PoincareMT.aaE.Variation.Geometry.biP p u
  have hA (u : E) (a : ℝ) : Qc (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞
      (T% (A u a)) {z : P.Point | z.1 ∈ (chartAt E p).source} :=
    P.c9p p u a
  have hconn (u v : E) (a b : ℝ) (z : P.Point)
      (hz : z.1 ∈ (chartAt E p).source) :
      P.split z (DG.connection (A v b) z (A u a z)) =
        (D.connection (X v) z.1 (X u z.1), 0) :=
    fHI g D C P G DG hG p u v a b z hz
  have mD (u v w z : E) (a b c d : ℝ) :
      G.inner q (DG.connection (A v b) q (A u a q))
        (DG.connection (A z d) q (A w c q)) =
      g.inner p (D.connection (X v) p (X u p)) (D.connection (X z) p (X w p)) := by
    rw [hG, hconn u v a b q hp, hconn w z c d q hp]
    simp only [map_zero, add_zero]
    rfl
  have hd (u v w z : E) (a b c d : ℝ) :
      mvfderiv (𝓡 (n + 1))
        (fun y => G.inner y (DG.connection (A w c) y (A v b y)) (A z d y)) q (A u a q) =
      mvfderiv (𝓡 n)
        (fun x => g.inner x (D.connection (X w) x (X v x)) (X z x)) p (X u p) := by
    let f : M → ℝ := fun x => g.inner x (D.connection (X w) x (X v x)) (X z x)
    have hf : Qk (𝓡 n) 𝓘(ℝ, ℝ) f p :=
      ((aaH.b5J D (chartAt E p).open_source
        (hX v) (hX w) (hX z)).contMDiffAt
          ((chartAt E p).open_source.mem_nhds hp)).mdifferentiableAt (by simp)
    have heq : (fun y => G.inner y (DG.connection (A w c) y (A v b y)) (A z d y))
        =ᶠ[𝓝 q] (f ∘ (Prod.fst : P.Point → M)) := by
      filter_upwards [hopen.mem_nhds hp] with y hy
      rw [hG, hconn v w b c y hy]
      dsimp only [A]
      rw [P.bor]
      simp only [map_zero, zero_apply, add_zero]
      rfl
    have heq' := congrArg (fun L => L (A u a q))
      (heq.mfderiv_eq (I := 𝓡 (n + 1)) (I' := 𝓘(ℝ, ℝ)))
    have hc := mvfderiv_comp_apply (f := (Prod.fst : P.Point → M)) (g := f) q hf
      (hfst.mdifferentiableAt (by simp)) (A u a q)
    calc
      _ = mvfderiv (𝓡 (n + 1)) (f ∘ Prod.fst) q (A u a q) := heq'
      _ = _ := by
        rw [hc, ← P.bmo]
        change mvfderiv (𝓡 n) f p (P.split q (P.aHO p u a q)).1 = _
        rw [P.bor]
  have oA (u v w z : E) (a b c d : ℝ) :
      DG.jW q (A u a q) (A v b q) (A w c q) (A z d q) =
        D.jW p (X u p) (X v p) (X w p) (X z p) := by
    have h := iC2 DG hopen
      (hA u a) (hA v b) (hA w c) (hA z d) hp
      (P.eyO p u v a b q hp)
    have hs := iC2 D (chartAt E p).open_source
      (hX u) (hX v) (hX w) (hX z) hp
      (PoincareMT.aaE.Variation.Geometry.cZw p u v p hp)
    rw [hd, mD, hd, mD] at h
    exact h.trans hs.symm
  obtain ⟨v, r, hV⟩ := P.dy7 p q hp V
  obtain ⟨w, s, hW⟩ := P.dy7 p q hp W
  obtain ⟨z, l, hZ⟩ := P.dy7 p q hp Z
  obtain ⟨t, k, hT⟩ := P.dy7 p q hp T
  rw [← hV, ← hW, ← hZ, ← hT]
  rw [P.bor, P.bor,
    P.bor, P.bor]
  exact oA v w z t r s l k
end PoincareMT.oY
end
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
namespace PoincareMT.acL
export PoincareMT.aaE.Variation.Geometry
  (dSc qbZ iiY)
end PoincareMT.acL
end
section
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
local instance afpL :
    Qg (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afpM :
    Qm ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance afpN :
    Qg (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afpO :
    Qm ℝ (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance afpP :
    Qg (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afpQ :
    Qm ℝ (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)) :=
  ContinuousLinearMap.toNormedSpace
local instance afpR :
    Qg (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n)) := ContinuousLinearMap.toNormedAddCommGroup
local instance afpS :
    Qm ℝ (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n)) := ContinuousLinearMap.toNormedSpace
theorem jFH {J C : Set ℝ}
    (F : bY n M J) (T : ℝ) (htime : ∀ s ∈ C, T - s ^ 2 ∈ J)
    {x y : M} (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    {s : ℝ} (hs : s ∈ C) (v w z : Qa ℝ (Fin n)) :
    fderiv ℝ (fun q ↦ ac9 F T x (s, q)) (extChartAt (𝓡 n) x y) v w z =
      ac9 F T x (s, extChartAt (𝓡 n) x y)
        (aEa F T x C (s, extChartAt (𝓡 n) x y) v w) z +
      ac9 F T x (s, extChartAt (𝓡 n) x y) w
        (aEa F T x C (s, extChartAt (𝓡 n) x y) v z) := by
  have hq := (extChartAt (𝓡 n) x).map_source
    (show y ∈ (extChartAt (𝓡 n) x).source by simpa only [extChartAt_source] using hy)
  rw [(bdT (isOpen_extChartAt_target (I := 𝓡 n) x) _
    (btE F T x htime) hs hq).fderiv]
  exact qbL F T htime hy hs v w z
theorem iiR {J C : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) (hC : Qy ℝ C)
    (htime : ∀ s ∈ C, T - s ^ 2 ∈ J)
    {x y : M} (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    {s : ℝ} (hs : s ∈ C) (hsN : C ∈ 𝓝 s) (v a w z : Qa ℝ (Fin n)) :
    ac9 F T x (s, extChartAt (𝓡 n) x y)
        (be2 (aEa F T x C)
          (s, extChartAt (𝓡 n) x y) v a w) z =
      (F.connection (T - s ^ 2)).jW y
        (oX x v y) (oX x a y) (oX x z y) (oX x w y) := by
  let U := (extChartAt (𝓡 n) x).target
  have hq : extChartAt (𝓡 n) x y ∈ U := (extChartAt (𝓡 n) x).map_source
    (by simpa only [extChartAt_source] using hy)
  have hN : C ×ˢ U ∈ 𝓝 (s, extChartAt (𝓡 n) x y) :=
    prod_mem_nhds hsN ((isOpen_extChartAt_target (I := 𝓡 n) x).mem_nhds hq)
  unfold be2
  rw [qbS F jo T hC htime hy hs,
    ← mio _ hN v,
    ← mio _ hN a,
    j1X F T x hC htime hs hq,
    j1X F T x hC htime hs hq]
  rfl
theorem iiS {J C : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) (hC : Qy ℝ C)
    (htime : ∀ s ∈ C, T - s ^ 2 ∈ J)
    {x y : M} (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    {s : ℝ} (hs : s ∈ C) (v w : Qa ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (fun q ↦ ay9 F T x (s, q)))
        (extChartAt (𝓡 n) x y) v w -
      fderiv ℝ (fun q ↦ ay9 F T x (s, q)) (extChartAt (𝓡 n) x y)
        (aEa F T x C (s, extChartAt (𝓡 n) x y) v w) =
      2 * s ^ 2 * (F.connection (T - s ^ 2)).k8
        (F.connection (T - s ^ 2)).aF y (oX x v y) (oX x w y) := by
  let U := (extChartAt (𝓡 n) x).target
  let P := ay9 F T x
  let DP := auF C U P
  have hU : IsOpen U := isOpen_extChartAt_target (I := 𝓡 n) x
  have hq : extChartAt (𝓡 n) x y ∈ U := (extChartAt (𝓡 n) x).map_source
    (by simpa only [extChartAt_source] using hy)
  have hP : Qo ℝ ∞ P (C ×ˢ U) := cRW F jo T x htime
  have fO (q : Qa ℝ (Fin n)) (hq : q ∈ U) :
      fderiv ℝ (fun r ↦ P (s, r)) q = DP (s, q) :=
    (bdT hU P hP hs hq).fderiv
  have iJ : fderiv ℝ (fun r ↦ P (s, r)) =ᶠ[𝓝 (extChartAt (𝓡 n) x y)]
      (fun r ↦ DP (s, r)) := by
    filter_upwards [hU.mem_nhds hq] with r hr
    exact fO r hr
  have kJ := (bdT hU DP
    (btF hC hU P hP) hs hq).fderiv
  change fderiv ℝ (fderiv ℝ (fun q ↦ P (s, q))) (extChartAt (𝓡 n) x y) v w -
    fderiv ℝ (fun q ↦ P (s, q)) (extChartAt (𝓡 n) x y)
      (aEa F T x C (s, extChartAt (𝓡 n) x y) v w) = _
  rw [iJ.fderiv_eq, kJ, fO _ hq]
  exact qbT F jo T hC htime hy hs v w
theorem lvp {J C : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) (hC : Qy ℝ C)
    (htime : ∀ s ∈ C, T - s ^ 2 ∈ J)
    {x y : M} (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    {s : ℝ} (hs : s ∈ C) (hsN : C ∈ 𝓝 s) (v w z : Qa ℝ (Fin n)) :
    ac9 F T x (s, extChartAt (𝓡 n) x y)
        (fderiv ℝ (aEa F T x C) (s, extChartAt (𝓡 n) x y) (1, 0) v w) z =
      2 * s * cuc (F.connection (T - s ^ 2)) y
        (oX x v y) (oX x w y) (oX x z y) := by
  have hq := (extChartAt (𝓡 n) x).map_source
    (show y ∈ (extChartAt (𝓡 n) x).source by simpa only [extChartAt_source] using hy)
  have hN := prod_mem_nhds hsN ((isOpen_extChartAt_target (I := 𝓡 n) x).mem_nhds hq)
  rw [← qbK _ hN,
    qbU F T x hC htime hs hq]
  exact qbV F jo T hC htime hy hs
    (subset_closure (mem_interior_iff_mem_nhds.mpr hN)) v w z
theorem iiT {J C : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) (hC : Qy ℝ C)
    (htime : ∀ s ∈ C, T - s ^ 2 ∈ J)
    {x y : M} (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    {s : ℝ} (hs : s ∈ C) (hsN : C ∈ 𝓝 s) (v w : Qa ℝ (Fin n)) :
    fderiv ℝ (ac9 F T x) (s, extChartAt (𝓡 n) x y) (1, 0) v w =
      4 * s * (F.connection (T - s ^ 2)).e4 y (oX x v y) (oX x w y) := by
  have hq := (extChartAt (𝓡 n) x).map_source
    (show y ∈ (extChartAt (𝓡 n) x).source by simpa only [extChartAt_source] using hy)
  have hN := prod_mem_nhds hsN ((isOpen_extChartAt_target (I := 𝓡 n) x).mem_nhds hq)
  rw [← qbK _ hN, gAg F jo T x hC htime hs hq]
  simp only [smul_apply, smul_eq_mul, fQs jo _ hy]
end PoincareMT.acL
end
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
local notation "V" => EuclideanSpace ℝ (Fin n)
noncomputable def blb {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (γ : ℝ → M) (s : ℝ) : ℝ :=
  (F.metric (T - s ^ 2)).inner (γ s) (jV γ s) (jV γ s)
set_option backward.isDefEq.respectTransparency false in
theorem j3p {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T b : ℝ) (hb : 0 < b)
    (ko : Set.Icc (T - b) T ⊆ J)
    (γ : ℝ → M) (U I : Set ℝ) (hU : IsOpen U) (hIU : I ⊆ U)
    (hI : Qy ℝ I) (hγ : Qc (𝓘(ℝ, ℝ)) (𝓡 n) ∞ γ U)
    (E : agB (n := n) I γ (acy (n := n) γ I))
    (s : ℝ) (hs : s ∈ I) (htime : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (heq : aTN F T γ I E s) :
    Ql (blb F T γ)
      (4 * s ^ 2 * mvfderiv (𝓡 n) (F.connection (T - s ^ 2)).aF
        (γ s) (jV γ s) -
        4 * s * (F.connection (T - s ^ 2)).e4 (γ s)
          (jV γ s) (jV γ s)) s := by
  let p := γ s
  let e := chartAt V p
  let S := U ∩ γ ⁻¹' e.source
  have hS : IsOpen S := hγ.continuousOn.isOpen_inter_preimage hU e.open_source
  have hsS : s ∈ S := ⟨hIU hs, mem_chart_source V p⟩
  let a : ℝ → V := fun r ↦ e (γ r)
  let v : ℝ → V := deriv a
  have hgd : ∀ r ∈ U, Qk (𝓘(ℝ, ℝ)) (𝓡 n) γ r :=
    fun r hr ↦ (hγ.contMDiffAt (hU.mem_nhds hr)).mdifferentiableAt (by simp)
  have drG : Qo ℝ ∞ a S := by
    have h : Qc (𝓘(ℝ, ℝ)) (𝓡 n) ∞ a S :=
      contMDiffOn_chart.comp (hγ.mono Set.inter_subset_left) (fun r hr ↦ hr.2)
    exact h.contDiffOn
  have dOg : ContDiffOn ℝ ∞ v S := drG.deriv_of_isOpen hS (by simp)
  have had : ∀ r ∈ S, Ql a (v r) r :=
    fun r hr ↦ ((drG.contDiffAt (hS.mem_nhds hr)).differentiableAt (by simp)).hasDerivAt
  let K := I ∩ S
  have hKI : K ⊆ I := Set.inter_subset_left
  have hKS : K ⊆ S := Set.inter_subset_right
  have hK : Qy ℝ K := hI.inter hS
  have hsK : s ∈ K := ⟨hs, hsS⟩
  have mlQ : ∀ r ∈ I, Qk (𝓘(ℝ, ℝ)) (𝓡 n) γ r :=
    fun r hr ↦ hgd r (hIU hr)
  let EK := eXI γ I K hKI hI hK mlQ E
  have heK : aTN F T γ K EK s :=
    iFA F T γ I K hKI hI hK mlQ E s hsK heq
  have hvd : Ql v (deriv v s) s :=
    ((dOg.contDiffAt (hS.mem_nhds hsS)).differentiableAt (by simp)).hasDerivAt
  have hw := (mlk F jo T b hb ko
    p γ v S K hS hKS hK dOg (fun r hr ↦ mlQ r hr.1)
    (fun r hr ↦ had r hr.2) (fun r hr ↦ hr.2.2) EK s hsK htime _ hvd).mp heK
  have azn : Ql v
      (aWu (aqy F T p) (a3n F T p)
        (s, (a s, v s))).2 s := hvd.congr_deriv hw
  have hleft (r : ℝ) (hr : r ∈ S) : e.symm (a r) = γ r := e.left_inv hr.2
  have abx (r : ℝ) (hr : r ∈ S) :
      (mfderiv (𝓡 n) (𝓡 n) e.symm (a r) (v r) : V) =
        (jV γ r : V) := by
    have hc := aUn p (v r) (a r) (e.map_source hr.2)
    have hbase : (aaf p (v r) (e.symm (a r)) : V) =
        (aaf p (v r) (γ r) : V) :=
      congrArg (fun q ↦ (aaf p (v r) q : V)) (hleft r hr)
    exact hc.symm.trans (hbase.trans
      (bOK p γ r (v r) hr.2 (hgd r hr.1) (had r hr)))
  have zQ : blb F T γ =ᶠ[𝓝 s]
      (fun r ↦ aqy F T p (r, a r) (v r) (v r)) := by
    filter_upwards [hS.mem_nhds hsS] with r hr
    let Q : M → V → ℝ := fun q z ↦ (F.metric (T - r ^ 2)).inner q z z
    change Q (γ r) (jV γ r) = Q (e.symm (a r))
      (mfderiv (𝓡 n) (𝓡 n) e.symm (a r) (v r))
    exact (congrArg₂ Q (hleft r hr) (abx r hr)).symm
  have hd := y9a F jo T b hb ko p a v s htime
    (e.map_source hsS.2) (had s hsS) azn
  have hd' := hd.congr_of_eventuallyEq zQ
  apply hd'.congr_deriv
  let Q : M → V → ℝ := fun q z ↦
    4 * s ^ 2 * mvfderiv (𝓡 n) (F.connection (T - s ^ 2)).aF q z -
      4 * s * (F.connection (T - s ^ 2)).e4 q z z
  exact congrArg₂ Q (hleft s hsS) (abx s hsS)
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "P" => ModelWithCorners.prod (𝓘(ℝ, ℝ)) (𝓡 n)
set_option backward.isDefEq.respectTransparency false in
theorem mj9 {J : Set ℝ} (F : bY n M J)
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (γ : ℝ → M) (Y : ∀ s, Qf (𝓡 n) (γ s))
    (U K : Set ℝ) (hU : IsOpen U) (hKU : K ⊆ U) (hK : Qu K)
    (hKd : Qy ℝ K) (htime : K ⊆ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (hγ : Qc (𝓘(ℝ, ℝ)) (𝓡 n) ∞ γ U)
    (E : agB K γ Y) :
    Nonempty (agB K γ
      (ajM F (fun r ↦ T - r ^ 2) γ Y K E)) := by
  classical
  let U0 := (U ∩ (fun s ↦ (s, γ s)) ⁻¹' E.domain) ∩
    Set.Ioo (-Real.sqrt b) (Real.sqrt b)
  have hg : Qc (𝓘(ℝ, ℝ)) P ∞ (fun s ↦ (s, γ s)) U :=
    contMDiffOn_id.prodMk hγ
  have hU0 : IsOpen U0 :=
    (hg.continuousOn.isOpen_inter_preimage hU E.acq).inter isOpen_Ioo
  have eXK : K ⊆ U0 := fun s hs ↦ ⟨⟨hKU hs, E.arY s hs⟩, htime hs⟩
  have hγ0 : Qc (𝓘(ℝ, ℝ)) (𝓡 n) ∞ γ U0 := hγ.mono (fun _ h ↦ h.1.1)
  have hY0 : Qc (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ (⟨γ s, E.extension s (γ s)⟩ : Qr (𝓡 n) M)) U0 :=
    E.smooth.comp (hg.mono (fun _ h ↦ h.1.1)) (fun _ h ↦ h.1.2)
  let W : ℝ → Set ℝ := fun t ↦ U0 ∩ γ ⁻¹' (chartAt V (γ t)).source
  have hW (t : ℝ) : IsOpen (W t) :=
    hγ0.continuousOn.isOpen_inter_preimage hU0 (chartAt V (γ t)).open_source
  obtain ⟨S, _, hcover⟩ := hK.elim_nhds_subcover W (fun t ht ↦
    (hW t).mem_nhds ⟨eXK ht, mem_chart_source V (γ t)⟩)
  have asK : K ⊆ ⋃ i : S, W i := by
    intro s hs
    obtain ⟨t, htS, ht⟩ := Set.mem_iUnion₂.mp (hcover hs)
    exact Set.mem_iUnion.mpr ⟨⟨t, htS⟩, ht⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, ℝ))
    hK.isClosed (fun i : S ↦ W i) (fun i ↦ hW i) asK
  let a : S → ℝ → V := fun i s ↦ (chartAt V (γ i)) (γ s)
  let v : S → ℝ → V := fun i s ↦
    (bGz (γ i) (⟨γ s, E.extension s (γ s)⟩ : Qr (𝓡 n) M)).2
  have ha (i : S) : Qo ℝ ∞ (a i) (W i) :=
    (contMDiffOn_chart.comp (hγ0.mono Set.inter_subset_left) (fun _ h ↦ h.2)).contDiffOn
  have hv (i : S) : Qo ℝ ∞ (v i) (W i) :=
    ((cP9 (γ i)).comp (hY0.mono Set.inter_subset_left)
      (fun _ h ↦ h.2)).contDiffOn.snd
  let d : S → ℝ → V := fun i s ↦ deriv (v i) s +
    a9u (aqy F T (γ i)) (s, a i s) (deriv (a i) s) (v i s)
  have hd (i : S) : Qo ℝ ∞ (d i) (W i) := by
    have hC := mla (aqy F T (γ i))
      (Set.Ioo (-Real.sqrt b) (Real.sqrt b) ×ˢ (chartAt V (γ i)).target)
      (isOpen_Ioo.prod (chartAt V (γ i)).open_target)
      (bGy F T b hb ko (γ i))
      (fun z hz w hw ↦ bUs F T (γ i) z hz.2 w hw)
    have hmap : Qo ℝ ∞
        (fun s ↦ ((s, a i s), (deriv (a i) s, v i s))) (W i) :=
      (contDiffOn_id.prodMk (ha i)).prodMk
        (((ha i).deriv_of_isOpen (hW i) (by simp)).prodMk (hv i))
    have hmaps : Set.MapsTo (fun s ↦ ((s, a i s), (deriv (a i) s, v i s))) (W i)
        {q : (ℝ × V) × (V × V) |
          q.1 ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b) ×ˢ (chartAt V (γ i)).target} :=
      fun s hs ↦ ⟨hs.1.2, (chartAt V (γ i)).map_source hs.2⟩
    have hc := hC.comp hmap hmaps
    exact ((hv i).deriv_of_isOpen (hW i) (by simp)).add hc
  have fqc (i : S) (s : ℝ) (hs : s ∈ K ∩ W i) :
      aaf (γ i) (d i s) (γ s) =
        ajM F (fun r ↦ T - r ^ 2) γ Y K E s := by
    symm
    apply fp6 F T b hb ko (γ i) γ Y K (W i) E
      (hW i) (hγ0.mono Set.inter_subset_left) (fun r hr ↦ hr.2) (v i) (hv i)
      ?_ s hs.1 hs.2 (hKd s hs.1) (htime hs.1)
    intro r hr
    exact (bms (γ i) (γ r) (E.extension r (γ r)) hr.2.2).trans
      (E.agrees r hr.1)
  let X : S → ℝ → (x : M) → Qf (𝓡 n) x :=
    fun i s ↦ aaf (γ i) (d i s)
  let D : Set (ℝ × M) := ⋂ i : S,
    ((tsupport (ρ i))ᶜ ×ˢ Set.univ) ∪ (W i ×ˢ (chartAt V (γ i)).source)
  have hD : IsOpen D := isOpen_iInter_of_finite fun i ↦
    ((isClosed_tsupport (ρ i)).isOpen_compl.prod isOpen_univ).union
      ((hW i).prod (chartAt V (γ i)).open_source)
  have r7 : ∀ s ∈ K, (s, γ s) ∈ D := by
    intro s hs
    apply Set.mem_iInter.mpr
    intro i
    by_cases hi : s ∈ tsupport (ρ i)
    · exact Or.inr ⟨hρ i hi, (hρ i hi).2⟩
    · exact Or.inl ⟨hi, Set.mem_univ _⟩
  let H : ℝ → (x : M) → Qf (𝓡 n) x := fun s x ↦ ∑ i : S, ρ i s • X i s x
  have hH : Qc P ((𝓡 n).prod (𝓡 n)) ∞
      (fun z : ℝ × M ↦ (⟨z.2, H z.1 z.2⟩ : Qr (𝓡 n) M)) D :=
    j2N (fun i s ↦ ρ i s)
      (fun i ↦ (ρ i).contMDiff.contDiff) (fun i ↦ W i)
      (fun i ↦ (chartAt V (γ i)).source) (fun i ↦ hW i)
      (fun i ↦ (chartAt V (γ i)).open_source) X
      (fun i ↦ dy6 (γ i) (d i) (W i) (hd i))
  refine ⟨{
    extension := H
    domain := D
    acq := hD
    arY := r7
    smooth := hH
    agrees := ?_
  }⟩
  intro s hs
  have hsum : ∑ i : S, ρ i s = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hs
  calc
    H s (γ s) = ∑ i : S, ρ i s •
        ajM F (fun r ↦ T - r ^ 2) γ Y K E s := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : ρ i s = 0
      · simp [hi]
      · rw [show X i s (γ s) = _ from fqc i s
          ⟨hs, hρ i (subset_tsupport (ρ i) (Function.mem_support.mpr hi))⟩]
    _ = (∑ i : S, ρ i s) •
        ajM F (fun r ↦ T - r ^ 2) γ Y K E s := (Finset.sum_smul ..).symm
    _ = _ := by rw [hsum, one_smul]
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.xT
export PoincareMT.aaE.Variation.Geometry
  (qfG)
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
noncomputable def ey8 (p q : M) (v : Qf (𝓡 n) q) : M → E :=
  fun x ↦ mfderiv (𝓡 n) (𝓡 n) (chartAt E p) x (FiberBundle.extend E v x)
theorem iFv (p q : M) (hq : q ∈ (chartAt E p).source)
    (v : Qf (𝓡 n) q) :
    Qh (𝓡 n) (𝓡 n) ∞ (ey8 p q v) q := by
  have he : Qh (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
      (T% (FiberBundle.extend E v)) q := FiberBundle.contMDiffAt_extend (𝓡 n) E v
  have ht := (cP9 p).contMDiffAt
    (((chartAt E p).open_source.preimage
      (FiberBundle.continuous_proj E (Qf (𝓡 n)))).mem_nhds
      (show (⟨q, FiberBundle.extend E v q⟩ : TangentBundle (𝓡 n) M).proj ∈
        (chartAt E p).source from hq))
  exact (ContinuousLinearMap.snd ℝ E E).contMDiff.contMDiffAt.comp q (ht.comp q he)
theorem iFw (p q x : M) (v : Qf (𝓡 n) q)
    (hx : x ∈ (chartAt E p).source) :
    aaf p (ey8 p q v x) x = FiberBundle.extend E v x :=
  bms p x (FiberBundle.extend E v x) hx
theorem iFx (p q : M) (hq : q ∈ (chartAt E p).source)
    (v : E) : ey8 p q (aaf p v q) q = v := by
  have hi : (mfderiv (𝓡 n) (𝓡 n) (chartAt E p) q).IsInvertible :=
    ⟨(mdifferentiable_chart (I := 𝓡 n) p).mfderiv hq, rfl⟩
  unfold ey8
  rw [FiberBundle.extend_apply_self]
  exact hi.self_apply_inverse v
theorem j3b {g : RiemannianMetric n M}
    (D : aO g) (p q : M) (hq : q ∈ (chartAt E p).source)
    (X : Qf (𝓡 n) q) (A : E →L[ℝ] E)
    (hA : ∀ v : E, D.connection (aaf p v) q X = aaf p (A v) q)
    (v : E) :
    D.connection (FiberBundle.extend E (aaf p v q)) q X =
      aaf p (A v +
        mvfderiv (𝓡 n) (ey8 p q (aaf p v q)) q X) q := by
  have h := qfv D p q hq
    (ey8 p q (aaf p v q))
    ((iFv p q hq _).mdifferentiableAt (by simp))
    (FiberBundle.extend E (aaf p v q)) (by
      filter_upwards [(chartAt E p).open_source.mem_nhds hq] with x hx
      exact (iFw p q x _ hx).symm) X A hA
  rwa [iFx p q hq] at h
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
local notation "V" => EuclideanSpace ℝ (Fin n)
set_option backward.isDefEq.respectTransparency false in
theorem y6V {J : Set ℝ} (F : bY n M J)
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (p : M) (γ : ℝ → M) (U : Set ℝ) (hU : IsOpen U)
    (hγ : Qc (𝓘(ℝ, ℝ)) (𝓡 n) ∞ γ U)
    (hq : ∀ s ∈ U, γ s ∈ (chartAt V p).source)
    (htime : U ⊆ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (v : ℝ → V) (hv : Qo ℝ ∞ v U) :
    Qo ℝ ∞ (fun s ↦ deriv v s +
      a9u (aqy F T p) (s, (chartAt V p) (γ s))
        (deriv (fun r ↦ (chartAt V p) (γ r)) s) (v s)) U := by
  let a : ℝ → V := fun s ↦ (chartAt V p) (γ s)
  have ha : Qo ℝ ∞ a U := (contMDiffOn_chart.comp hγ hq).contDiffOn
  have hC := mla (aqy F T p)
    (Set.Ioo (-Real.sqrt b) (Real.sqrt b) ×ˢ (chartAt V p).target)
    (isOpen_Ioo.prod (chartAt V p).open_target)
    (bGy F T b hb ko p)
    (fun z hz w hw ↦ bUs F T p z hz.2 w hw)
  have hmap : Qo ℝ ∞ (fun s ↦ ((s, a s), (deriv a s, v s))) U :=
    (contDiffOn_id.prodMk ha).prodMk ((ha.deriv_of_isOpen hU (by simp)).prodMk hv)
  have hmaps : Set.MapsTo (fun s ↦ ((s, a s), (deriv a s, v s))) U
      {q : (ℝ × V) × (V × V) |
        q.1 ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b) ×ˢ (chartAt V p).target} :=
    fun s hs ↦ ⟨htime hs, (chartAt V p).map_source (hq s hs)⟩
  have hc := hC.comp hmap hmaps
  exact (hv.deriv_of_isOpen hU (by simp)).add hc
theorem y6W {J : Set ℝ} (F : bY n M J)
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (p : M) (γ : ℝ → M) (Y : ∀ s, TangentSpace (𝓡 n) (γ s))
    (K U : Set ℝ) (E : agB K γ Y)
    (E2 : agB K γ
      (ajM F (fun r ↦ T - r ^ 2) γ Y K E))
    (hU : IsOpen U) (hγ : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓡 n) ∞ γ U)
    (hq : ∀ s ∈ U, γ s ∈ (chartAt V p).source)
    (htime : U ⊆ Set.Ioo (-Real.sqrt b) (Real.sqrt b)) (hKd : UniqueDiffOn ℝ K)
    (v : ℝ → V) (hv : ContDiffOn ℝ ∞ v U)
    (heq : ∀ s ∈ K ∩ U, aaf p (v s) (γ s) = Y s)
    (s : ℝ) (hs : s ∈ K) (hsU : s ∈ U) :
    let a : ℝ → V := fun r ↦ (chartAt V p) (γ r)
    let d : ℝ → V := fun r ↦ deriv v r +
      a9u (aqy F T p) (r, a r) (deriv a r) (v r)
    ajM F (fun r ↦ T - r ^ 2) γ
      (ajM F (fun r ↦ T - r ^ 2) γ Y K E) K E2 s =
        aaf p (deriv d s + a9u (aqy F T p)
          (s, a s) (deriv a s) (d s)) (γ s) := by
  let a : ℝ → V := fun r ↦ (chartAt V p) (γ r)
  let d : ℝ → V := fun r ↦ deriv v r +
    a9u (aqy F T p) (r, a r) (deriv a r) (v r)
  have hd : ContDiffOn ℝ ∞ d U :=
    y6V F T b hb ko p γ U hU hγ hq htime v hv
  have fO (r : ℝ) (hr : r ∈ K ∩ U) :
      aaf p (d r) (γ r) =
        ajM F (fun t ↦ T - t ^ 2) γ Y K E r :=
    (fp6 F T b hb ko p γ Y K U E
      hU hγ hq v hv heq r hr.1 hr.2 (hKd r hr.1) (htime hr.2)).symm
  exact fp6 F T b hb ko p γ _ K U E2
    hU hγ hq d hd fO s hs hsU (hKd s hs) (htime hsU)
theorem y5s {J : Set ℝ} {F : bY n M J}
    {T a b : ℝ} {p : adA F T a b} (iE : ℝ) (aaJ : 0 < iE)
    (ko : Set.Icc (T - iE) T ⊆ J) (R : a1F p)
    (Y : ∀ t, TangentSpace (𝓡 n) (p.curve t)) (Q : bJJ R Y)
    (x0 : M) (U : Set ℝ) (hU : IsOpen U) (hUR : U ⊆ R.domain)
    (hq : ∀ s ∈ U, R.curve s ∈ (chartAt V x0).source)
    (htime : U ⊆ Set.Ioo (-Real.sqrt iE) (Real.sqrt iE))
    (v : ℝ → V) (hv : ContDiffOn ℝ ∞ v U)
    (heq : ∀ s ∈ abF a b ∩ U,
      aaf x0 (v s) (R.curve s) = Q.field s)
    (s : ℝ) (hs : s ∈ abF a b) (hsU : s ∈ U) :
    let c : ℝ → V := fun r ↦ (chartAt V x0) (R.curve r)
    let d : ℝ → V := fun r ↦ deriv v r +
      a9u (aqy F T x0) (r, c r) (deriv c r) (v r)
    Q.eyX s = aaf x0
      (deriv d s + a9u (aqy F T x0)
        (s, c s) (deriv c s) (d s)) (R.curve s) :=
  y6W F T iE aaJ ko x0 R.curve Q.field
    (abF a b) U Q.extension Q.bCX hU (R.smooth.mono hUR)
    hq htime (uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.nonnegative p.ordered))
    v hv heq s hs hsU
end PoincareMT.xT
end
section
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
namespace PoincareMT.aaE.Variation.Construction
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
private theorem zbp (α : ℝ → M)
    (Y : ∀ s, Qf (𝓡 n) (α s)) {U : Set ℝ} (hU : IsOpen U)
    (hα : Qc (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α U)
    (hY : Qc (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ (⟨α s, Y s⟩ : Qr (𝓡 n) M)) U) (z : ℝ) :
    Qc (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ (⟨α s, z • Y s⟩ : Qr (𝓡 n) M)) U := by
  intro s hs
  let e := trivializationAt (Qa ℝ (Fin n)) (Qf (𝓡 n)) (α s)
  have hαs := (hα s hs).contMDiffAt (hU.mem_nhds hs)
  have hYs := (hY s hs).contMDiffAt (hU.mem_nhds hs)
  apply ContMDiffAt.contMDiffWithinAt
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨hαs, ?_⟩
  have jU := (Bundle.contMDiffAt_totalSpace.mp hYs).2
  have hconst : Qh (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) ∞
      (fun _ : ℝ ↦ z) s := contMDiffAt_const
  apply (hconst.smul jU).congr_of_eventuallyEq
  have iJ : ∀ᶠ r in 𝓝 s, α r ∈ e.baseSet :=
    hαs.continuousAt (e.open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt _ _ _))
  filter_upwards [iJ] with r hr
  change (e ⟨α r, z • Y r⟩).2 = z • (e ⟨α r, Y r⟩).2
  simp only [← e.continuousLinearMapAt_apply_of_mem ℝ hr, map_smul]
end PoincareMT.aaE.Variation.Construction
namespace PoincareMT.oz
open aaE.Variation.Geometry aaE.Variation.Construction
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  [Qn M] [Qp M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qv M]
theorem gME (K : oz 2 M)
    {τ : ℝ} (p : adA K.flow 0 0 τ) (α : ℝ → M)
    (Y : ∀ s, Qf (𝓡 2) (α s)) (U : Set ℝ)
    (hU : IsOpen U) (hIU : Icc 0 (Real.sqrt τ) ⊆ U)
    (hα : Qc (𝓘(ℝ, ℝ)) (𝓡 2) ∞ α U)
    (hY : Qc (𝓘(ℝ, ℝ)) ((𝓡 2).prod (𝓡 2)) ∞
      (fun s ↦ (⟨α s, Y s⟩ : Qr (𝓡 2) M)) U)
    (aFy : ∀ s ∈ Icc 0 (Real.sqrt τ), α s = p.curve (s ^ 2))
    (hY0 : Y 0 = 0) :
    ∃ V : b2D K.flow 0 0 τ p,
      V.toaqx.ac1 = α ∧
        ∀ s ∈ Icc 0 (Real.sqrt τ),
          (atq V.toaqx s : Qa ℝ (Fin 2)) = Y s := by
  let eeo : ∀ s, ℝ →L[ℝ] Qf (𝓡 2) (α s) :=
    fun s ↦ ContinuousLinearMap.toSpanSingleton ℝ (Y s)
  have mku (z : ℝ) : Qc (𝓘(ℝ, ℝ)) ((𝓡 2).prod (𝓡 2)) ∞
      (fun s ↦ (⟨α s, eeo s z⟩ : Qr (𝓡 2) M)) U :=
    zbp α Y hU hα hY z
  obtain ⟨f, Ω, N, hΩ, hN, h0N, hIN, hf, hcenter, nT, aev⟩ :=
    j2M α eeo U (Icc 0 (Real.sqrt τ))
      hU isCompact_Icc hIU hα mku
  obtain ⟨ρ, hρ, hρN⟩ := Metric.mem_nhds_iff.mp (hN.mem_nhds h0N)
  have u7 : Ioo (-ρ) ρ ⊆ N := by
    intro z hz
    apply hρN
    simpa only [Real.ball_eq_Ioo, zero_sub, zero_add] using hz
  have bOP : Icc 0 (Real.sqrt τ) ×ˢ Ioo (-ρ) ρ ⊆ Ω :=
    fun z hz ↦ hIN ⟨hz.1, u7 hz.2⟩
  have hf' : Qc ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (𝓡 2) ∞ f Ω := by
    convert! hf using 1 <;> simp only [modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  have mkv : eeo 0 = 0 := by
    ext z
    simp [eeo, hY0]
  obtain ⟨V, _, hVf, _, _⟩ := K.j20
    p f Ω hΩ hf' ρ hρ bOP
    (fun s hs ↦ (hcenter s).trans (aFy s hs))
    (fun z _ ↦ (nT 0 mkv z).trans (hcenter 0).symm)
  refine ⟨V, funext (fun s ↦ (hVf s 0).trans (hcenter s)), ?_⟩
  intro s hs
  have aaL : (atq V.toaqx s : Qa ℝ (Fin 2)) =
      jV (n := 2) (fun z ↦ f (s, z)) 0 :=
    congrArg (fun γ : ℝ → M ↦ (jV γ 0 : Qa ℝ (Fin 2)))
      (funext (hVf s))
  rw [aaL]
  have hc : (fun u : ℝ ↦ f (s, u • (1 : ℝ))) = (fun u ↦ f (s, u)) := by
    funext u
    simp only [smul_eq_mul, mul_one]
  have hv := aev s hs (1 : ℝ)
  rw [hc] at hv
  simpa only [eeo, ContinuousLinearMap.toSpanSingleton_apply_one] using hv
end PoincareMT.oz
end
end
section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
noncomputable section
universe u
namespace PoincareMT.aaE.Variation.Frame
open PoincareMT.aaE.aun
open PoincareMT.aaE.Variation.Geometry
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
local instance afsZ : Qg (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afs0 : Qm ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance afs1 :
    Qg (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afs2 :
    Qm ℝ (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem ml8 {J : Set ℝ}
    (F : bY n M J) (T : ℝ) {x y : M}
    (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source) {s : ℝ}
    (hs : s ∈ interior ((fun r : ℝ ↦ T - r ^ 2) ⁻¹' J))
    (z v w : Qa ℝ (Fin n)) :
    aAB (ac9 F T x) (s, extChartAt (𝓡 n) x y) z v w =
      mvfderiv (𝓡 n) (fun p ↦ (F.metric (T - s ^ 2)).inner p
        (oX x v p) (oX x w p)) y (oX x z y) := by
  let e := extChartAt (𝓡 n) x
  have hy' : y ∈ e.source := by simpa only [e, extChartAt_source] using hy
  have htarget : e y ∈ e.target := e.map_source hy'
  have hd := bPA (aTO F T x) _
    (bhO F T x) ⟨hs, htarget⟩
  have heval := (hd.clm_apply (hasFDerivAt_const v (e y))).clm_apply
    (hasFDerivAt_const w (e y))
  have eea := congrArg (fun A : Qa ℝ (Fin n) →L[ℝ] ℝ ↦ A z) heval.fderiv
  simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply] at eea
  let f : M → ℝ := fun p ↦ (F.metric (T - s ^ 2)).inner p
    (oX x v p) (oX x w p)
  have heq : (fun q ↦ ac9 F T x (s, q) v w) =ᶠ[𝓝 (e y)] f ∘ e.symm := by
    filter_upwards [(isOpen_extChartAt_target (I := 𝓡 n) x).mem_nhds htarget] with q hq
    have hq' : e.symm q ∈ (chartAt (Qa ℝ (Fin n)) x).source := by
      simpa only [e, extChartAt_source] using e.map_target hq
    exact cCW (F.metric (T - s ^ 2)) hq' v w
  calc
    _ = fderiv ℝ (fun q ↦ ac9 F T x (s, q) v w) (e y) z := eea.symm
    _ = fderiv ℝ (f ∘ e.symm) (e y) z :=
      congrArg (fun A : Qa ℝ (Fin n) →L[ℝ] ℝ ↦ A z) (heq.fderiv_eq (𝕜 := ℝ))
    _ = _ := dGg hy f
      ((iD1 _ hy v w).mdifferentiableAt (by simp)) z
theorem zbb {J : Set ℝ}
    (F : bY n M J) (T : ℝ) {x y : M}
    (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source) {s : ℝ}
    (hs : s ∈ interior ((fun r : ℝ ↦ T - r ^ 2) ⁻¹' J))
    (v w : Qa ℝ (Fin n)) :
    Ql (fun r ↦ ac9 F T x (r, extChartAt (𝓡 n) x y) v w)
      (4 * s * (F.connection (T - s ^ 2)).e4 y (oX x v y) (oX x w y)) s := by
  have hy' : y ∈ (extChartAt (𝓡 n) x).source := by simpa only [extChartAt_source] using hy
  have heq : (fun r ↦ ac9 F T x (r, extChartAt (𝓡 n) x y) v w) =
      (fun r ↦ (F.metric (T - r ^ 2)).inner y (oX x v y) (oX x w y)) := by
    funext r
    unfold ac9
    rw [(extChartAt (𝓡 n) x).left_inv hy', cCW _ hy]
    rfl
  rw [heq]
  have fiX : T - s ^ 2 ∈ J :=
    interior_subset (s := (fun r : ℝ ↦ T - r ^ 2) ⁻¹' J) hs
  have aoC := F.equation (T - s ^ 2) fiX y
    (oX x v y) (oX x w y)
  have htime : Ql (fun r : ℝ ↦ T - r ^ 2) (-(2 * s)) s := by
    simpa using (hasDerivAt_pow 2 s).const_sub T
  have ae3 : ∀ᶠ r in 𝓝 s, T - r ^ 2 ∈ J := mem_interior_iff_mem_nhds.mp hs
  convert aoC.comp_hasDerivAt s htime ae3 using 1 <;> first | rfl | ring
theorem miB
    (g : RiemannianMetric n M) (D : aO g) {x y : M}
    (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (v w u : Qa ℝ (Fin n)) :
    2 * g.inner y (D.connection (oX x w) y (oX x v y))
        (oX x u y) =
      mvfderiv (𝓡 n) (fun p ↦ g.inner p (oX x w p) (oX x u p)) y
          (oX x v y) +
        mvfderiv (𝓡 n) (fun p ↦ g.inner p (oX x u p) (oX x v p)) y
          (oX x w y) -
        mvfderiv (𝓡 n) (fun p ↦ g.inner p (oX x v p) (oX x w p)) y
          (oX x u y) := by
  have aaL (a : Qa ℝ (Fin n)) :=
    ((aXO x a y hy).contMDiffAt
      ((chartAt (Qa ℝ (Fin n)) x).open_source.mem_nhds hy)).mdifferentiableAt
      (by simp)
  have h := D.djU (aaL v) (aaL w) (aaL u)
  rw [dbP hy v w, dbP hy w u,
    dbP hy u v] at h
  simpa [aO.aiR] using h
theorem qg0
    {J : Set ℝ} (F : bY n M J) (T s : ℝ) (x y : M)
    (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (hs : s ∈ interior ((fun r : ℝ ↦ T - r ^ 2) ⁻¹' J))
    (v w u : Qa ℝ (Fin n)) :
    (F.metric (T - s ^ 2)).inner y
        ((F.connection (T - s ^ 2)).connection (oX x w) y
          (oX x v y)) (oX x u y) =
      ac9 F T x (s, extChartAt (𝓡 n) x y)
        (bly (ac9 F T x)
          (s, extChartAt (𝓡 n) x y) v w) u := by
  have hy' : y ∈ (extChartAt (𝓡 n) x).source := by simpa only [extChartAt_source] using hy
  have hz : (s, extChartAt (𝓡 n) x y) ∈ aVU F T x :=
    ⟨hs, (extChartAt (𝓡 n) x).map_source hy'⟩
  have hK := miB (F.metric (T - s ^ 2))
    (F.connection (T - s ^ 2)) hy v w u
  rw [← ml8 F T hy hs v w u,
    ← ml8 F T hy hs w u v,
    ← ml8 F T hy hs u v w] at hK
  simp only [aAB, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply] at hK
  have hG := (((bhO F T x) _ hz).contDiffAt
    ((aTO F T x).mem_nhds hz)).differentiableAt (by simp)
  have hsym : ∀ᶠ q in 𝓝 (s, extChartAt (𝓡 n) x y), ∀ v w,
      ac9 F T x q v w = ac9 F T x q w v := by
    filter_upwards [(aTO F T x).mem_nhds hz] with q hq
    exact eXr F T x hq
  rw [c1v _ _ hG hsym (0, w) u v] at hK
  rw [f2c _ _ (drD F T x hz)]
  linarith only [hK]
theorem qgQ
    {J : Set ℝ} (F : bY n M J) (T s : ℝ) (x y : M)
    (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (hs : s ∈ interior ((fun r : ℝ ↦ T - r ^ 2) ⁻¹' J))
    (v w : Qa ℝ (Fin n)) :
    (F.connection (T - s ^ 2)).connection (oX x w) y (oX x v y) =
      oX x (bly (ac9 F T x)
        (s, extChartAt (𝓡 n) x y) v w) y := by
  let : Bundle.RiemannianBundle (Qf (𝓡 n) : M → Type _) :=
    ⟨(F.metric (T - s ^ 2)).toRiemannianMetric⟩
  apply ext_inner_right ℝ
  intro z
  let e := trivializationAt (Qa ℝ (Fin n)) (Qf (𝓡 n)) x
  let u := e.continuousLinearMapAt ℝ y z
  have hu : oX x u y = z := e.symmL_continuousLinearMapAt hy z
  have h := qg0 F T s x y hy hs v w u
  rw [a5H F T hy, hu] at h
  exact h
theorem zbc
    {J : Set ℝ} (F : bY n M J) (T s : ℝ) (x y : M)
    (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (hs : s ∈ interior ((fun r : ℝ ↦ T - r ^ 2) ⁻¹' J))
    (v w : Qa ℝ (Fin n)) :
    fderiv ℝ (ac9 F T x) (s, extChartAt (𝓡 n) x y) (1, 0) v w =
      4 * s * (F.connection (T - s ^ 2)).e4 y (oX x v y) (oX x w y) := by
  have hy' : y ∈ (extChartAt (𝓡 n) x).source := by simpa only [extChartAt_source] using hy
  have hz : (s, extChartAt (𝓡 n) x y) ∈ aVU F T x :=
    ⟨hs, (extChartAt (𝓡 n) x).map_source hy'⟩
  have hG := (((bhO F T x) _ hz).contDiffAt
    ((aTO F T x).mem_nhds hz)).differentiableAt (by simp)
  have hc := hG.hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s (extChartAt (𝓡 n) x y)))
  have heval := (hc.clm_apply (hasDerivAt_const s v)).clm_apply (hasDerivAt_const s w)
  have h := heval.unique (zbb F T hy hs v w)
  simpa only [Function.comp_def, map_zero, add_zero, ContinuousLinearMap.zero_apply,
    zero_add, ContinuousLinearMap.add_apply, ContinuousLinearMap.flip_apply] using h
theorem ml9
    {J : Set ℝ} (F : bY n M J) (T s : ℝ) (x y : M)
    (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (hs : s ∈ interior ((fun r : ℝ ↦ T - r ^ 2) ⁻¹' J))
    (a v : Qa ℝ (Fin n)) (Z : Qf (𝓡 n) y) :
    (F.metric (T - s ^ 2)).inner y
        (oX x (dVZ (ac9 F T x)
          (s, extChartAt (𝓡 n) x y) a v) y +
          (F.connection (T - s ^ 2)).connection (oX x v) y
            (oX x a y)) Z =
      -(2 * s) * (F.connection (T - s ^ 2)).e4 y (oX x v y) Z := by
  let e := trivializationAt (Qa ℝ (Fin n)) (Qf (𝓡 n)) x
  let w := e.continuousLinearMapAt ℝ y Z
  have hw : oX x w y = Z := e.symmL_continuousLinearMapAt hy Z
  rw [← hw, map_add, add_apply, ← a5H F T hy,
    qg0 F T s x y hy hs a v w]
  have hy' : y ∈ (extChartAt (𝓡 n) x).source := by simpa only [extChartAt_source] using hy
  have hz : (s, extChartAt (𝓡 n) x y) ∈ aVU F T x :=
    ⟨hs, (extChartAt (𝓡 n) x).map_source hy'⟩
  rw [mma _ _ (drD F T x hz),
    zbc F T s x y hy hs v w]
  ring
theorem ml6 (s : ℝ) :
    s ∈ interior ((fun r : ℝ ↦ (0 : ℝ) - r ^ 2) ⁻¹' Iic 0) := by
  have h : ((fun r : ℝ ↦ (0 : ℝ) - r ^ 2) ⁻¹' Iic 0) = univ := by
    ext r
    simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
    nlinarith [sq_nonneg r]
  rw [h, interior_univ]
  exact mem_univ s
end PoincareMT.aaE.Variation.Frame
end
end
section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
noncomputable section
universe u
namespace PoincareMT.aaE.Variation.Geometry
open PoincareMT.aaE.aun
open PoincareMT.aaE.Variation.Frame
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
local instance afsJ :
    Qg (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afsK :
    Qm ℝ (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)) :=
  ContinuousLinearMap.toNormedSpace
local instance afsL :
    Qg (Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afsM :
    Qm ℝ (Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)) :=
  ContinuousLinearMap.toNormedSpace
theorem zaY
    {J : Set ℝ} (F : bY n M J) {t : ℝ} (ht : t ∈ interior J) {y : M}
    {Y : (z : M) → TangentSpace (𝓡 n) z}
    (hY : ContMDiffAt (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% Y) y) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨(F.metric t).toRiemannianMetric⟩
    deriv (fun r => (F.connection r).connection Y y) t =
      deriv (fun r => (F.connection r).connection
        (FiberBundle.extend (EuclideanSpace ℝ (Fin n)) (Y y)) y) t := by
  letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  let Z := FiberBundle.extend (EuclideanSpace ℝ (Fin n)) (Y y)
  have hZ := FiberBundle.contMDiffAt_extend (𝓡 n) (EuclideanSpace ℝ (Fin n))
    (k := ∞) (Y y)
  have heq (r : ℝ) :
      (F.connection r).connection Y y - (F.connection t).connection Y y =
        (F.connection r).connection Z y - (F.connection t).connection Z y := by
    have h₁ := (F.connection r).connection.isCovariantDerivativeOnUniv.difference_apply
      (F.connection t).connection.isCovariantDerivativeOnUniv (by simp)
      (hY.mdifferentiableAt (by simp))
    have h₂ := (F.connection r).connection.isCovariantDerivativeOnUniv.difference_apply
      (F.connection t).connection.isCovariantDerivativeOnUniv (by simp)
      (hZ.mdifferentiableAt (by simp))
    simp only [FiberBundle.extend_apply_self] at h₂
    exact h₁.symm.trans h₂
  have h₁ := ((F.dA6 ht hY).differentiableAt (by simp)).hasDerivAt.sub_const
    ((F.connection t).connection Y y)
  have h₂ := ((F.dA6 ht hZ).differentiableAt (by simp)).hasDerivAt.sub_const
    ((F.connection t).connection Z y)
  exact h₁.unique (h₂.congr_of_eventuallyEq (Eventually.of_forall heq))
theorem zaZ
    {J : Set ℝ} (F : bY n M J) {t : ℝ} (ht : t ∈ interior J) {y : M}
    {Y : (z : M) → TangentSpace (𝓡 n) z}
    (hY : ContMDiffAt (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% Y) y)
    (v w : TangentSpace (𝓡 n) y) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨(F.metric t).toRiemannianMetric⟩
    (F.metric t).inner y ((deriv (fun r => (F.connection r).connection Y y) t) v) w =
      -cuc (F.connection t) y v (Y y) w := by
  letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  rw [zaY F ht hY,
    F.gwm ht]
  unfold cuc aOD
  ring
theorem za0
    {J : Set ℝ} (F : bY n M J) (T : ℝ) {s : ℝ}
    (ht : T - s ^ 2 ∈ interior J) {y : M}
    {Y : (z : M) → TangentSpace (𝓡 n) z}
    (hY : ContMDiffAt (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% Y) y)
    (v w : TangentSpace (𝓡 n) y) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨(F.metric (T - s ^ 2)).toRiemannianMetric⟩
    (F.metric (T - s ^ 2)).inner y
        (deriv (fun r => (F.connection (T - r ^ 2)).connection Y y v) s) w =
      2 * s * cuc (F.connection (T - s ^ 2)) y v (Y y) w := by
  letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨(F.metric (T - s ^ 2)).toRiemannianMetric⟩
  have hC := ((F.dA6 ht hY).differentiableAt (by simp)).hasDerivAt
  have hCv := hC.clm_apply (hasDerivAt_const (T - s ^ 2) v)
  have htime : HasDerivAt (fun r : ℝ => T - r ^ 2) (-(2 * s)) s := by
    simpa using (hasDerivAt_pow 2 s).const_sub T
  have hd := (hCv.scomp s htime).deriv
  simp only [Function.comp_def, map_zero, add_zero] at hd
  rw [hd]
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [zaZ F ht hY]
  ring
theorem zaC
    {J : Set ℝ} (F : bY n M J) (T s : ℝ) (x y : M)
    (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (ht : T - s ^ 2 ∈ interior J) (v w z : Qa ℝ (Fin n)) :
    ac9 F T x (s, extChartAt (𝓡 n) x y)
        (fderiv ℝ (cif (ac9 F T x))
          (s, extChartAt (𝓡 n) x y) (1, 0) v w) z =
      2 * s * cuc (F.connection (T - s ^ 2)) y
        (oX x v y) (oX x w y) (oX x z y) := by
  letI : Bundle.RiemannianBundle (Qf (𝓡 n) : M → Type _) :=
    ⟨(F.metric (T - s ^ 2)).toRiemannianMetric⟩
  have hy' : y ∈ (extChartAt (𝓡 n) x).source := by
    simpa only [extChartAt_source] using hy
  have hq : (s, extChartAt (𝓡 n) x y) ∈ aVU F T x :=
    ⟨cUd ht, (extChartAt (𝓡 n) x).map_source hy'⟩
  have hC := ((j3v (ac9 F T x)
    (aVU F T x) (aTO F T x)
    (bhO F T x)
    (fun z hz => drD F T x hz)) _ hq).contDiffAt
      ((aTO F T x).mem_nhds hq)
  have hc := (hC.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s (extChartAt (𝓡 n) x y)))
  have hvw := (hc.clm_apply (hasDerivAt_const s v)).clm_apply (hasDerivAt_const s w)
  simp only [Function.comp_def, map_zero, add_zero] at hvw
  let e := trivializationAt (Qa ℝ (Fin n)) (Qf (𝓡 n)) x
  have hframe := (e.symmL ℝ y).hasFDerivAt.comp_hasDerivAt s hvw
  have heq : (fun r => (F.connection (T - r ^ 2)).connection
      (oX x w) y (oX x v y)) =ᶠ[𝓝 s]
      fun r => e.symmL ℝ y
        (cif (ac9 F T x)
          (r, extChartAt (𝓡 n) x y) v w) := by
    filter_upwards [(continuous_const.sub (continuous_id.pow 2)).continuousAt.preimage_mem_nhds
      (isOpen_interior.mem_nhds ht)] with r hr
    exact za1 F T r x y hy hr v w
  have hd := (hframe.congr_of_eventuallyEq heq).deriv
  have hY := (aXO x w y hy).contMDiffAt
    ((chartAt (Qa ℝ (Fin n)) x).open_source.mem_nhds hy)
  rw [a5H F T hy]
  change (F.metric (T - s ^ 2)).inner y
    (e.symmL ℝ y (fderiv ℝ (cif (ac9 F T x))
      (s, extChartAt (𝓡 n) x y) (1, 0) v w)) (oX x z y) = _
  rw [← hd]
  exact za0 F T ht hY (oX x v y) (oX x z y)
end PoincareMT.aaE.Variation.Geometry
end
end
section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
noncomputable section
universe u
namespace PoincareMT.aaE.Variation.Geometry
open PoincareMT.aaE.aun
open PoincareMT.aaE.Variation.Frame
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
local instance afsN : Qg
    (Qa ℝ (Fin n) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance afsO : Qm ℝ
    (Qa ℝ (Fin n) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance afsP : Qg
    (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afsQ : Qm ℝ
    (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance afsR : Qg
    (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afsS : Qm ℝ
    (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)) :=
  ContinuousLinearMap.toNormedSpace
local instance afsT : Qg
    (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n)) := ContinuousLinearMap.toNormedAddCommGroup
local instance afsU : Qm ℝ
    (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n)) := ContinuousLinearMap.toNormedSpace
theorem qgY
    {J : Set ℝ} (F : bY n M J) (T s : ℝ) (x : M)
    {q : Qa ℝ (Fin n)} (hq : q ∈ (extChartAt (𝓡 n) x).target) :
    ac9 F T x (s, q) =
      (F.metric (T - s ^ 2)).c7 (extChartAt (𝓡 n) x).symm q := by
  let e := extChartAt (𝓡 n) x
  have hy : e.symm q ∈ (chartAt (Qa ℝ (Fin n)) x).source := by
    simpa only [e, extChartAt_source] using e.map_target hq
  ext v w
  have h := a5H F T hy s v w
  rw [e.right_inv hq, f1x hy v,
    f1x hy w, e.right_inv hq] at h
  exact h
theorem qgT
    {J : Set ℝ} (F : bY n M J) (T s : ℝ) (x : M)
    (ht : T - s ^ 2 ∈ interior J)
    {q : Qa ℝ (Fin n)} (hq : q ∈ (extChartAt (𝓡 n) x).target)
    (v w : Qa ℝ (Fin n)) :
    bly (ac9 F T x) (s, q) v w =
      ajp
        ((F.metric (T - s ^ 2)).c7 (extChartAt (𝓡 n) x).symm)
        q v w := by
  let G := ac9 F T x
  let B := (F.metric (T - s ^ 2)).c7 (extChartAt (𝓡 n) x).symm
  have hz : (s, q) ∈ aVU F T x :=
    ⟨cUd ht, hq⟩
  have hG : Qz ℝ G (s, q) :=
    (((bhO F T x) _ hz).contDiffAt
      ((aTO F T x).mem_nhds hz)).differentiableAt (by simp)
  have d7 : G (s, q) = B q := qgY F T s x hq
  have heq : (fun r => G (s, r)) =ᶠ[𝓝 q] B := by
    filter_upwards [(isOpen_extChartAt_target (I := 𝓡 n) x).mem_nhds hq] with r hr
    exact qgY F T s x hr
  have sO := hG.hasFDerivAt.comp q
    ((hasFDerivAt_const s q).prodMk (hasFDerivAt_id q))
  have hD (a b c : Qa ℝ (Fin n)) :
      fderiv ℝ B q a b c = fderiv ℝ G (s, q) (0, a) b c := by
    rw [← heq.fderiv_eq]
    simpa [Function.comp_def] using congrArg (fun L => L a b c) sO.fderiv
  have hsym : ∀ᶠ r in 𝓝 (s, q), ∀ a b, G r a b = G r b a := by
    filter_upwards [(aTO F T x).mem_nhds hz] with r hr
    exact eXr F T x hr
  have hswap := c1v G (s, q) hG hsym (0, w) v
  have hInv : (B q).IsInvertible := (F.metric (T - s ^ 2)).aDh x hq
  apply hInv.injective
  ext z
  have hpair : B q (ajp B q v w) z =
      (2⁻¹ : ℝ) * (fderiv ℝ B q v w z + fderiv ℝ B q w z v -
        fderiv ℝ B q z v w) := by
    have h := congrArg (fun L : Qa ℝ (Fin n) →L[ℝ] ℝ => L z)
      (hInv.self_apply_inverse (asL (fderiv ℝ B q) v w))
    simpa [ajp, asL] using h
  calc
    B q (bly G (s, q) v w) z =
        (1 / 2 : ℝ) * (fderiv ℝ G (s, q) (0, v) w z +
          fderiv ℝ G (s, q) (0, w) v z - fderiv ℝ G (s, q) (0, z) v w) := by
      rw [← d7]
      exact f2c G (s, q) (drD F T x hz) v w z
    _ = B q (ajp B q v w) z := by
      rw [hpair, hD, hD, hD, hswap z]
      ring
private theorem za6
    {J : Set ℝ} (F : bY n M J) (T s : ℝ) (x : M)
    (ht : T - s ^ 2 ∈ interior J)
    {q : Qa ℝ (Fin n)} (hq : q ∈ (extChartAt (𝓡 n) x).target)
    (v a w : Qa ℝ (Fin n)) :
    be2 (cif (ac9 F T x)) (s, q) v a w =
      abq.be2
        ((F.metric (T - s ^ 2)).c7 (extChartAt (𝓡 n) x).symm)
        q v a w := by
  let G := ac9 F T x
  let Γ := cif G
  let B := (F.metric (T - s ^ 2)).c7 (extChartAt (𝓡 n) x).symm
  have hz : (s, q) ∈ aVU F T x :=
    ⟨cUd ht, hq⟩
  have hΓ : Qz ℝ Γ (s, q) :=
    (((j3v G (aVU F T x)
      (aTO F T x) (bhO F T x)
      (fun z hz => drD F T x hz)) _ hz).contDiffAt
        ((aTO F T x).mem_nhds hz)).differentiableAt (by simp)
  have heq (b c : Qa ℝ (Fin n)) :
      (fun r => Γ (s, r) b c) =ᶠ[𝓝 q] fun r => ajp B r b c := by
    filter_upwards [(isOpen_extChartAt_target (I := 𝓡 n) x).mem_nhds hq] with r hr
    exact qgT F T s x ht hr b c
  have hvalue (b c : Qa ℝ (Fin n)) :
      Γ (s, q) b c = ajp B q b c := (heq b c).eq_of_nhds
  have hD (d b c : Qa ℝ (Fin n)) :
      fderiv ℝ (fun r => ajp B r b c) q d =
        fderiv ℝ Γ (s, q) (0, d) b c := by
    rw [← (heq b c).fderiv_eq]
    have hs := hΓ.hasFDerivAt.comp q
      ((hasFDerivAt_const s q).prodMk (hasFDerivAt_id q))
    have hv := (hs.clm_apply (hasFDerivAt_const b q)).clm_apply (hasFDerivAt_const c q)
    simpa using congrArg (fun L => L d) hv.fderiv
  change be2 Γ (s, q) v a w =
    abq.be2 B q v a w
  unfold be2 abq.be2
  rw [hD, hD, hvalue, hvalue, hvalue, hvalue]
  abel
theorem iiR
    {J : Set ℝ} (F : bY n M J) (T s : ℝ) (x y : M)
    (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (ht : T - s ^ 2 ∈ interior J) (v a w z : Qa ℝ (Fin n)) :
    ac9 F T x (s, extChartAt (𝓡 n) x y)
        (be2 (cif (ac9 F T x))
          (s, extChartAt (𝓡 n) x y) v a w) z =
      (F.connection (T - s ^ 2)).jW y
        (oX x v y) (oX x a y) (oX x z y) (oX x w y) := by
  let g := F.metric (T - s ^ 2)
  let D := F.connection (T - s ^ 2)
  let c := extChartAt (𝓡 n) x
  let e := trivializationAt (Qa ℝ (Fin n)) (Qf (𝓡 n)) x
  have hy' : y ∈ c.source := by simpa only [c, extChartAt_source] using hy
  have hq : c y ∈ c.target := c.map_source hy'
  have hframe (b : Qa ℝ (Fin n)) :
      mfderiv (𝓡 n) (𝓡 n) c y (oX x b y) = b := by
    rw [← TangentBundle.continuousLinearMapAt_trivializationAt hy]
    exact e.continuousLinearMapAt_symmL hy b
  have hR := ah8.dM0 g D x hy'
    (oX x v y) (oX x a y) (oX x w y)
  change abq.be2 (g.c7 c.symm) (c y)
      (mfderiv (𝓡 n) (𝓡 n) c y (oX x v y))
      (mfderiv (𝓡 n) (𝓡 n) c y (oX x a y))
      (mfderiv (𝓡 n) (𝓡 n) c y (oX x w y)) =
    mfderiv (𝓡 n) (𝓡 n) c y
      (D.curvature y (oX x v y) (oX x a y) (oX x w y)) at hR
  rw [hframe, hframe, hframe] at hR
  have bvj : oX x
      (be2 (cif (ac9 F T x))
        (s, c y) v a w) y =
      D.curvature y (oX x v y) (oX x a y) (oX x w y) := by
    rw [za6 F T s x ht hq, hR]
    unfold oX
    rw [← TangentBundle.continuousLinearMapAt_trivializationAt hy]
    exact e.symmL_continuousLinearMapAt hy _
  rw [a5H F T hy, bvj]
  rfl
end PoincareMT.aaE.Variation.Geometry
end
end
section
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aaE.Variation.Geometry
open aaE.aun
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
def bUq {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) (x : M) : Set (ℝ × ℝ) :=
  V.awH ∩ (fun z : ℝ × ℝ ↦ V.wJ z.1 z.2) ⁻¹'
    (chartAt (Qa ℝ (Fin n)) x).source
def aDu {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) (x : M) (z : ℝ × ℝ) : Qa ℝ (Fin n) :=
  extChartAt (𝓡 n) x (V.wJ z.1 z.2)
theorem cn5 {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) (x : M) : IsOpen (bUq V x) :=
  V.azM.continuousOn.isOpen_inter_preimage V.aKW
    (chartAt (Qa ℝ (Fin n)) x).open_source
theorem cCX {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) (x : M) :
    Qo ℝ ∞ (aDu V x) (bUq V x) := by
  have h := (contMDiffOn_extChartAt (I := 𝓡 n) (x := x)).comp
    (V.azM.mono inter_subset_left) (fun z hz ↦ by
      simpa only [extChartAt_source] using hz.2)
  apply ContMDiffOn.contDiffOn
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact h
variable {J : Set ℝ} {F : bY n M J} {T τ₁ τ₂ : ℝ}
  {p : adA F T τ₁ τ₂}
theorem iEd (V : aqx F T τ₁ τ₂ p)
    {x : M} {z : ℝ × ℝ} (hz : z ∈ bUq V x) :
    oX x (aue (aDu V x) z) (V.wJ z.1 z.2) =
      jV (n := n) (fun r ↦ V.wJ r z.2) z.1 := by
  have hq := (((cCX V x) z hz).contDiffAt
    ((cn5 V x).mem_nhds hz)).differentiableAt (by simp)
  have hd := (bkj (aDu V x) hq).deriv
  have hα := (((V.azM z hz.1).contMDiffAt
    (V.aKW.mem_nhds hz.1)).mdifferentiableAt (by simp)).comp z.1
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  change deriv ((extChartAt (𝓡 n) x) ∘ (fun r ↦ V.wJ r z.2)) z.1 =
    aue (aDu V x) z at hd
  rw [← hd]
  exact deD hz.2 hα
theorem miH (V : aqx F T τ₁ τ₂ p)
    {x : M} {z : ℝ × ℝ} (hz : z ∈ bUq V x) :
    oX x (apJ (aDu V x) z) (V.wJ z.1 z.2) =
      jV (n := n) (V.wJ z.1) z.2 := by
  have hq := (((cCX V x) z hz).contDiffAt
    ((cn5 V x).mem_nhds hz)).differentiableAt (by simp)
  have hd := (bCn (aDu V x) hq).deriv
  have hα := (((V.azM z hz.1).contMDiffAt
    (V.aKW.mem_nhds hz.1)).mdifferentiableAt (by simp)).comp z.2
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  change deriv ((extChartAt (𝓡 n) x) ∘ V.wJ z.1) z.2 =
    apJ (aDu V x) z at hd
  rw [← hd]
  exact deD hz.2 hα
theorem eXg (V : aqx F T τ₁ τ₂ p)
    {s : ℝ} (hs : s ∈ abF τ₁ τ₂) :
    Qk (𝓘(ℝ, ℝ)) (𝓡 n) V.ac1 s := by
  have hz : (s, (0 : ℝ)) ∈ V.awH :=
    V.aA2 ⟨hs, neg_neg_of_pos V.radius_pos, V.radius_pos⟩
  exact (((V.azM (s, 0) hz).contMDiffAt
    (V.aKW.mem_nhds hz)).mdifferentiableAt (by simp)).comp s
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
theorem eXe (V : aqx F T τ₁ τ₂ p)
    {x : M} {s : ℝ} (hs : s ∈ abF τ₁ τ₂)
    (hx : V.ac1 s ∈ (chartAt (Qa ℝ (Fin n)) x).source) :
    oX x (aue (aDu V x) (s, 0)) (V.ac1 s) =
      acy (n := n) V.ac1 (abF τ₁ τ₂) s := by
  have hzero : (0 : ℝ) ∈ V.afZ := ⟨neg_neg_of_pos V.radius_pos, V.radius_pos⟩
  have h := iEd V (x := x) (z := (s, 0))
    ⟨V.aA2 ⟨hs, hzero⟩, hx⟩
  unfold acy
  dsimp only [abF]
  rw [mfderivWithin_eq_mfderiv
    ((uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.nonnegative p.ordered) s hs).uniqueMDiffWithinAt)
    (eXg V hs)]
  exact h
theorem gMd (V : aqx F T τ₁ τ₂ p)
    {x : M} {s : ℝ} (hs : s ∈ abF τ₁ τ₂)
    (hx : V.ac1 s ∈ (chartAt (Qa ℝ (Fin n)) x).source) :
    oX x (apJ (aDu V x) (s, 0)) (V.ac1 s) =
      atq V s := by
  have hzero : (0 : ℝ) ∈ V.afZ := ⟨neg_neg_of_pos V.radius_pos, V.radius_pos⟩
  exact miH V ⟨V.aA2 ⟨hs, hzero⟩, hx⟩
end PoincareMT.aaE.Variation.Geometry
end
end
section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff Bundle intervalIntegral
namespace PoincareMT.aaE.aun
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem p3d {a b : ℝ} (hab : a ≤ b)
    (α γ : ℝ → M) (hγ : Qs γ) {U : Set ℝ} (hU : IsOpen U)
    (hI : Icc a b ⊆ U) (hα : Qc (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α U)
    (heq : EqOn γ α (Icc a b)) :
    ∃ (m : ℕ) (t : Fin (m + 1) → ℝ) (x : Fin m → M)
      (w : ∀ i : Fin m, aKq (Qa ℝ (Fin n))
        (t i.castSucc) (t i.succ)),
      Monotone t ∧ t 0 = a ∧ t (Fin.last m) = b ∧
      (∀ i, MapsTo γ (Icc (t i.castSucc) (t i.succ))
        (chartAt (Qa ℝ (Fin n)) (x i)).source) ∧
      ∀ i s, s ∈ Icc (t i.castSucc) (t i.succ) →
        extChartAt (𝓡 n) (x i) (γ s) = extChartAt (𝓡 n) (x i) (γ (t i.castSucc)) +
          ∫ r in t i.castSucc..s, w i r := by
  classical
  let V : M → Set (Icc a b) := fun x =>
    (fun s : Icc a b => γ s) ⁻¹' (chartAt (Qa ℝ (Fin n)) x).source
  have hV (x : M) : IsOpen (V x) :=
    (chartAt (Qa ℝ (Fin n)) x).open_source.preimage
      (hγ.comp continuous_subtype_val)
  have hcover : univ ⊆ ⋃ x, V x := by
    intro s _
    exact mem_iUnion.mpr ⟨γ s, mem_chart_source _ _⟩
  obtain ⟨u, hua, cYj, ⟨m, hum⟩, aiE⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc hab hV hcover
  let t : Fin (m + 1) → ℝ := fun i => u i
  have htm : Monotone t := fun i j hij => cYj hij
  have hta : t 0 = a := hua
  have htb : t (Fin.last m) = b := hum m le_rfl
  choose x hx using fun i : Fin m => aiE i.1
  have hsub (i : Fin m) : Icc (t i.castSucc) (t i.succ) ⊆ Icc a b := by
    intro s hs
    exact ⟨(u i.1).2.1.trans hs.1, hs.2.trans (u (i.1 + 1)).2.2⟩
  have hsrc (i : Fin m) : MapsTo γ (Icc (t i.castSucc) (t i.succ))
      (chartAt (Qa ℝ (Fin n)) (x i)).source := by
    intro s hs
    exact hx i (show (⟨s, hsub i hs⟩ : Icc a b) ∈ Icc (u i.1) (u (i.1 + 1)) from hs)
  have iEc (i : Fin m) : MapsTo α (Icc (t i.castSucc) (t i.succ))
      (chartAt (Qa ℝ (Fin n)) (x i)).source := by
    intro s hs
    rw [← heq (hsub i hs)]
    exact hsrc i hs
  have jU (i : Fin m) (s : ℝ) (hs : s ∈ Icc (t i.castSucc) (t i.succ)) :
      ContDiffAt ℝ ∞ ((extChartAt (𝓡 n) (x i)) ∘ α) s := by
    have hc := (contMDiffAt_extChartAt' (I := 𝓡 n) (n := ∞)
      (iEc i hs)).comp s
      ((hα s (hI (hsub i hs))).contMDiffAt (hU.mem_nhds (hI (hsub i hs))))
    exact hc.contDiffAt
  have hLp (i : Fin m) : MemLp (deriv ((extChartAt (𝓡 n) (x i)) ∘ α)) 2
      (volume.restrict (Icc (t i.castSucc) (t i.succ))) := by
    apply (bJE (fun s hs =>
      ((jU i s hs).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt)).mono_exponent
    exact le_top
  let w (i : Fin m) : aKq (Qa ℝ (Fin n)) (t i.castSucc) (t i.succ) :=
    (hLp i).toLp (deriv ((extChartAt (𝓡 n) (x i)) ∘ α))
  refine ⟨m, t, x, w, htm, hta, htb, hsrc, ?_⟩
  intro i s hs
  have ha : t i.castSucc ∈ Icc (t i.castSucc) (t i.succ) :=
    ⟨le_rfl, htm (Fin.castSucc_le_succ i)⟩
  rw [heq (hsub i hs), heq (hsub i ha)]
  exact qg5
    (fun r hr => (jU i r hr).continuousAt.continuousWithinAt)
    (fun r hr => ((jU i r (Ioo_subset_Icc_self hr)).differentiableAt (by simp)).hasDerivAt)
    (hLp i) hs
end PoincareMT.aaE.aun
namespace PoincareMT.oz
open aaE aaE.aun
open aaE.Variation.Geometry
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  [Qn M] [Qp M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qv M]
theorem zcb (K : oz 2 M)
    (p : M) {τ : ℝ} (hτ : 0 < τ) (q : adA K.flow 0 0 τ)
    (S : a1F q) (hq0 : q.curve 0 = p)
    (afT : ag4 K.flow 0 0 τ q.curve =
      2 * Real.sqrt τ * K.aZ9 p τ) :
    ∀ u : ℝ, τ ≤ u → K.aZ9 p u ≤
      fqf
        (fun r => (K.flow.connection (0 - r)).aF (S.curve (Real.sqrt τ)))
        τ (K.aZ9 p τ) u := by
  let : MetricSpace M := byY (K.flow.metric 0)
  have hc : 0 ≤ Real.sqrt τ := Real.sqrt_nonneg τ
  have hI : Icc 0 (Real.sqrt τ) ⊆ S.domain := by
    simpa only [abF, Real.sqrt_zero] using S.adn
  let γ : ℝ → M := fun s => S.curve (projIcc 0 (Real.sqrt τ) hc s)
  have hγ : Qs γ :=
    (continuousOn_iff_continuous_domRestrict.mp (S.smooth.continuousOn.mono hI)).comp
      continuous_projIcc
  have heq : EqOn γ S.curve (Icc 0 (Real.sqrt τ)) := by
    intro s hs
    dsimp only [γ]
    rw [projIcc_of_mem _ hs]
  have hγ0 : γ 0 = p := by
    rw [heq ⟨le_rfl, hc⟩]
    have h := S.agrees 0 (by simpa only [abF, Real.sqrt_zero]
      using (show (0 : ℝ) ∈ Icc 0 (Real.sqrt τ) from ⟨le_rfl, hc⟩))
    simpa only [zero_pow (by norm_num : 2 ≠ 0), hq0] using h
  have cX7 : γ (Real.sqrt τ) = S.curve (Real.sqrt τ) := heq ⟨hc, le_rfl⟩
  obtain ⟨m, t, x, w, ht, ht0, htend, hsrc, anz⟩ :=
    p3d hc S.curve γ hγ S.acq hI S.smooth heq
  have hreg : Qc (𝓘(ℝ, ℝ)) (𝓡 2) 1 γ (Ioo 0 (Real.sqrt τ)) :=
    ((S.smooth.of_le (by simp)).mono (Ioo_subset_Icc_self.trans hI)).congr
      (fun s hs => heq (Ioo_subset_Icc_self hs))
  have htime : ∀ s ∈ Icc (t 0) (t (Fin.last m)), 0 - s ^ 2 ∈ Iic (0 : ℝ) := by
    intro s _
    exact sub_nonpos.mpr (sq_nonneg s)
  have aoS : Qt
      (fun z : ℝ × M => 2 * z.1 ^ 2 * (K.flow.connection (0 - z.1 ^ 2)).aF z.2)
      (Icc (t 0) (t (Fin.last m)) ×ˢ univ) := by
    rw [ht0, htend]
    exact K.eed le_rfl hc univ
  have hsum := (j18 K.flow 0 t ht htime aoS
    γ hγ.continuousOn (by simpa only [ht0, htend] using hreg) x hsrc w anz).2
  have zcc : chR K.flow 0 τ γ = chR K.flow 0 τ S.curve := by
    apply intervalIntegral.integral_congr_Ioo_of_le hc
    intro s hs
    have iJ : γ =ᶠ[𝓝 s] S.curve := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
      exact heq (Ioo_subset_Icc_self hr)
    have hd := iJ.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 2)
    simp only [axb, jV, hd, iJ.eq_of_nhds]
    congr 2
    exact congrArg (fun y : M => (K.flow.metric (0 - s ^ 2)).inner y
      ((mfderiv (𝓘(ℝ, ℝ)) (𝓡 2) S.curve s) 1)
      ((mfderiv (𝓘(ℝ, ℝ)) (𝓡 2) S.curve s) 1)) iJ.eq_of_nhds
  have hsum' : (∑ i, a9q K.flow 0 (x i) (t i.castSucc) (t i.succ) γ (w i)) =
      2 * Real.sqrt τ * K.aZ9 p τ := by
    rw [hsum, ht0, htend]
    change chR K.flow 0 τ γ = _
    rw [zcc, qgW S, afT]
  intro u hu
  have hupos : 0 < 2 * Real.sqrt u := by
    have := hτ.trans_le hu
    positivity
  apply (le_div_iff₀ hupos).mpr
  have hext := K.qg4 hτ hu t ht ht0 htend
    γ hγ x hsrc w anz
  change 2 * Real.sqrt u * aat K.flow 0 (γ 0) (γ (Real.sqrt τ)) u ≤
    (∑ i, a9q K.flow 0 (x i) (t i.castSucc) (t i.succ) γ (w i)) + _ at hext
  rw [hsum', hγ0, cX7] at hext
  have hinf := mul_le_mul_of_nonneg_left
    (K.ees p (S.curve (Real.sqrt τ)) u) hupos.le
  simpa only [fqf, mul_comm] using hinf.trans hext
theorem za4 (K : oz 2 M)
    (p : M) {τ : ℝ} (hτ : 0 < τ) (q : adA K.flow 0 0 τ)
    (S : a1F q) (hq0 : q.curve 0 = p)
    (afT : ag4 K.flow 0 0 τ q.curve =
      2 * Real.sqrt τ * K.aZ9 p τ) :
    ∃ b : ℝ → ℝ, b τ = K.aZ9 p τ ∧
      Ql b ((K.flow.connection (-τ)).aF (S.curve (Real.sqrt τ)) / 2 -
        K.aZ9 p τ / (2 * τ)) τ ∧
      ∀ u : ℝ, τ ≤ u → K.aZ9 p u ≤ b u := by
  have hR : Qt
      (fun r => (K.flow.connection (0 - r)).aF (S.curve (Real.sqrt τ)))
      (Ioi (0 : ℝ)) :=
    (K.flow.evc (S.curve (Real.sqrt τ))).comp
      (continuous_const.sub continuous_id).continuousOn
      (fun r hr => show 0 - r ∈ Iic 0 from by
        change 0 < r at hr
        exact sub_nonpos.mpr hr.le)
  refine ⟨fqf _ τ (K.aZ9 p τ),
    zbs _ hτ _, ?_,
    K.zcb p hτ q S hq0 afT⟩
  apply (zbt _ hR hτ
    (K.aZ9 p τ)).congr_deriv
  exact congrArg (fun r : ℝ =>
    (K.flow.connection r).aF (S.curve (Real.sqrt τ)) / 2 -
      K.aZ9 p τ / (2 * τ)) (zero_sub τ)
end PoincareMT.oz
end
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
local notation "V" => EuclideanSpace ℝ (Fin n)
theorem qfN {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T b : ℝ) (hb : 0 < b)
    (ko : Set.Icc (T - b) T ⊆ J) (p : M) (γ : ℝ → M)
    (I : Set ℝ) (hI : IsOpen I)
    (hγ : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓡 n) ∞ γ I)
    (hq : ∀ s ∈ I, γ s ∈ (chartAt V p).source)
    (E : agB (n := n) I γ (acy (n := n) γ I))
    (s : ℝ) (hs : s ∈ I) (htime : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (heq : aTN F T γ I E s) :
    let a : ℝ → V := fun t ↦ (chartAt V p) (γ t)
    HasDerivAt (fun t ↦ (a t, deriv a t))
      (aWu (aqy F T p) (a3n F T p)
        (s, (a s, deriv a s))) s := by
  let a : ℝ → V := fun t ↦ (chartAt V p) (γ t)
  have ha : ContDiffOn ℝ ∞ a I := (contMDiffOn_chart.comp hγ hq).contDiffOn
  have hv : ContDiffOn ℝ ∞ (deriv a) I := ha.deriv_of_isOpen hI (by simp)
  have had : ∀ t ∈ I, HasDerivAt a (deriv a t) t :=
    fun t ht ↦ ((ha.contDiffAt (hI.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
  have hgd : ∀ t ∈ I, MDifferentiableAt (𝓘(ℝ, ℝ)) (𝓡 n) γ t :=
    fun t ht ↦ (hγ.contMDiffAt (hI.mem_nhds ht)).mdifferentiableAt (by simp)
  have hvd : HasDerivAt (deriv a) (deriv (deriv a) s) s :=
    ((hv.contDiffAt (hI.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
  have hw := (mlk F jo T b hb ko
    p γ (deriv a) I I hI (Set.Subset.refl I) hI.uniqueDiffOn hv hgd had hq E
    s hs htime _ hvd).mp heq
  exact (had s hs).prodMk (hvd.congr_deriv hw)
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
set_option backward.isDefEq.respectTransparency false in
theorem gAk {g : RiemannianMetric n M}
    (D : aO g) (f : M → ℝ) (p : M) (O : Set M)
    (hO : IsOpen O) (hpO : p ∈ O)
    (hf : ContMDiffOn (𝓡 n) (𝓘(ℝ, ℝ)) ∞ f O)
    (U W : TangentSpace (𝓡 n) p) :
    let φ : E → ℝ := fun y ↦ f ((chartAt E p).symm y)
    D.k8 f p U W = fderiv ℝ (fun y ↦ fderiv ℝ φ y W) ((chartAt E p) p) U -
      fderiv ℝ φ ((chartAt E p) p) (D.connection (aaf p W) p U) := by
  let e := chartAt E p
  let V := e.target ∩ e.symm ⁻¹' O
  have he : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target := contMDiffOn_chart_symm
  have hV : IsOpen V := he.continuousOn.isOpen_inter_preimage e.open_target hO
  have hp : e p ∈ V := ⟨e.map_source (mem_chart_source E p), by
    change e.symm (e p) ∈ O
    rwa [e.left_inv (mem_chart_source E p)]⟩
  let φ : E → ℝ := fun y ↦ f (e.symm y)
  let ψ : E → ℝ := fun y ↦ fderiv ℝ φ y W
  have hφ : ContDiffOn ℝ ∞ φ V :=
    (hf.comp (he.mono Set.inter_subset_left) (fun y hy ↦ hy.2)).contDiffOn
  have hψ : ContDiffOn ℝ ∞ ψ V :=
    (hφ.fderiv_of_isOpen hV (by simp)).clm_apply contDiffOn_const
  have heq : f =ᶠ[𝓝 p] (fun q ↦ φ (e q)) := by
    filter_upwards [e.open_source.mem_nhds (mem_chart_source E p)] with q hq
    exact congrArg f (e.left_inv hq).symm
  have hinner : (fun q ↦ mvfderiv (𝓡 n) f q (aaf p W q)) =ᶠ[𝓝 p]
      (fun q ↦ ψ (e q)) := by
    filter_upwards [(hO.inter e.open_source).mem_nhds ⟨hpO, mem_chart_source E p⟩] with q hq
    have hdiff : MDifferentiableAt (𝓡 n) (𝓘(ℝ, ℝ)) f (e.symm (e q)) := by
      rw [e.left_inv hq.2]
      exact (hf.contMDiffAt (hO.mem_nhds hq.1)).mdifferentiableAt (by simp)
    have h := fcA p f (e q) W (e.map_source hq.2) hdiff
    convert! h using 1
    rw [e.left_inv hq.2]
  have fO := fis p
    (fun q ↦ mvfderiv (𝓡 n) f q (aaf p W q)) ψ
    ((hψ.contDiffAt (hV.mem_nhds hp)).differentiableAt (by simp)) hinner U
  have kJ := fis p f φ
    ((hφ.contDiffAt (hV.mem_nhds hp)).differentiableAt (by simp)) heq
    (D.connection (aaf p W) p U)
  rw [qfF, aO.axg, ccs,
    fO, kJ]
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
set_option backward.isDefEq.respectTransparency false in
theorem zcd {J : Set ℝ} (F : bY n M J)
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (p : M) (s : ℝ) (hs : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b)) (v w : E) :
    Qo ℝ ∞ (fun y ↦ a9u (aqy F T p) (s, y) v w)
      (chartAt E p).target := by
  have hC := dCx (aqy F T p)
    (Set.Ioo (-Real.sqrt b) (Real.sqrt b) ×ˢ (chartAt E p).target)
    (isOpen_Ioo.prod (chartAt E p).open_target)
    (bGy F T b hb ko p)
    (fun z hz a ha ↦ bUs F T p z hz.2 a ha)
  have hi : Qo ℝ ∞ (fun y : E ↦ (s, y))
      (chartAt E p).target :=
    contDiffOn_const.prodMk contDiffOn_id
  exact ((hC.comp hi (fun y hy ↦ ⟨hs, hy⟩)).clm_apply contDiffOn_const).clm_apply
    contDiffOn_const
set_option backward.isDefEq.respectTransparency false in
theorem eXD {J : Set ℝ} (F : bY n M J)
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (p : M) (s : ℝ) (hs : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b)) (v w : E) :
    a9u (aqy F T p) (s, (chartAt E p) p) v w =
      ((F.connection (T - s ^ 2)).connection (aaf p w) p v : E) := by
  have h := een F T b hb ko p s hs ((chartAt E p) p)
    ((chartAt E p).map_source (mem_chart_source E p)) v w
  have hp : (chartAt E p).symm ((chartAt E p) p) = p :=
    (chartAt E p).left_inv (mem_chart_source E p)
  change (aaf p (a9u (aqy F T p)
      (s, (chartAt E p) p) v w) ((chartAt E p).symm ((chartAt E p) p)) : E) =
    (F.connection (T - s ^ 2)).connection (aaf p w)
      ((chartAt E p).symm ((chartAt E p) p))
      (aaf p v ((chartAt E p).symm ((chartAt E p) p))) at h
  rw [hp] at h
  simpa only [ccs] using h
set_option backward.isDefEq.respectTransparency false in
theorem qhh {J : Set ℝ} (F : bY n M J)
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (p : M) (s : ℝ) (hs : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b)) (U V W : E) :
    let D := F.connection (T - s ^ 2)
    let C : E → E → E → E := fun y v w ↦
      a9u (aqy F T p) (s, y) v w
    (D.connection (fun q ↦ D.connection (aaf p W) q
      (aaf p V q)) p U : E) =
        C ((chartAt E p) p) U (C ((chartAt E p) p) V W) +
          fderiv ℝ (fun y ↦ C y V W) ((chartAt E p) p) U := by
  let D := F.connection (T - s ^ 2)
  let φ : E → E := fun y ↦ a9u (aqy F T p) (s, y) V W
  let c : M → E := fun q ↦ φ ((chartAt E p) q)
  have hφ : DifferentiableAt ℝ φ ((chartAt E p) p) :=
    ((zcd F T b hb ko p s hs V W).contDiffAt
      ((chartAt E p).open_target.mem_nhds
        ((chartAt E p).map_source (mem_chart_source E p)))).differentiableAt (by simp)
  have hc : MDifferentiableAt (𝓡 n) (𝓡 n) c p := hφ.mdifferentiableAt.comp p
    ((mdifferentiable_chart (I := 𝓡 n) p).mdifferentiableAt (mem_chart_source E p))
  have heq : (fun q ↦ D.connection (aaf p W) q (aaf p V q))
      =ᶠ[𝓝 p] (fun q ↦ aaf p (c q) q) := by
    filter_upwards [(chartAt E p).open_source.mem_nhds (mem_chart_source E p)] with q hq
    have h := een F T b hb ko p s hs ((chartAt E p) q)
      ((chartAt E p).map_source hq) V W
    convert! h.symm using 1 <;> rw [(chartAt E p).left_inv hq]
  have h := y6X D p c hc _ heq U
  rw [qfH p c φ hφ
    (Filter.Eventually.of_forall (fun _ ↦ rfl)) U,
    gLU, iFu,
    ← eXD F T b hb ko p s hs] at h
  exact h
set_option backward.isDefEq.respectTransparency false in
theorem y5X {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u})
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (p : M) (s : ℝ) (hs : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b)) (U V W : E) :
    let C : E → E → E → E := fun y v w ↦
      a9u (aqy F T p) (s, y) v w
    ((F.connection (T - s ^ 2)).curvature p U V W : E) =
      fderiv ℝ (fun y ↦ C y V W) ((chartAt E p) p) U -
      fderiv ℝ (fun y ↦ C y U W) ((chartAt E p) p) V +
      C ((chartAt E p) p) U (C ((chartAt E p) p) V W) -
      C ((chartAt E p) p) V (C ((chartAt E p) p) U W) := by
  let D := F.connection (T - s ^ 2)
  have h := (jo.acO n M (F.metric (T - s ^ 2)) D).2.2.2.2
    (chartAt E p).source (chartAt E p).open_source (aaf p U)
    (aaf p V) (aaf p W)
    (biP p U) (biP p V) (biP p W)
    p (mem_chart_source E p)
  rw [ccs, ccs, ccs] at h
  rw [← h, aO.abO, ccs, ccs,
    cZw p U V p (mem_chart_source E p), map_zero, sub_zero]
  rw [qhh F T b hb ko p s hs U V W,
    qhh F T b hb ko p s hs V U W]
  abel
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem y54 {J : Set ℝ} (F : bY n M J)
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (γ : ℝ → M) (U : Set ℝ) (hU : IsOpen U)
    (htime : U ⊆ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (hγ : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓡 n) ∞ γ U) (s0 : ℝ) (hs0 : s0 ∈ U) :
    ∃ (W : Set ℝ) (d : ℝ), IsOpen W ∧ s0 ∈ W ∧ W ⊆ U ∧ 0 < d ∧
      ∀ t0 ∈ W, ∀ v0 : TangentSpace (𝓡 n) (γ t0),
        let I := Set.Ioo (t0 - d) (t0 + d)
        ∃ P : ∀ t, TangentSpace (𝓡 n) (γ t),
          I ⊆ U ∧ P t0 = v0 ∧
          ContMDiffOn (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
            (fun t ↦ (⟨γ t, P t⟩ : TangentBundle (𝓡 n) M)) I ∧
          ∃ H : agB (n := n) I γ P,
            ∀ t ∈ I, ∀ w : TangentSpace (𝓡 n) (γ t),
              (F.metric (T - t ^ 2)).inner (γ t)
                (ajM F (fun r ↦ T - r ^ 2) γ P I H t) w =
                -(2 * t) * (F.connection (T - t ^ 2)).e4 (γ t) (P t) w := by
  let p := γ s0
  let e := chartAt E p
  let D := U ∩ γ ⁻¹' e.source
  have hD : IsOpen D := hγ.continuousOn.isOpen_inter_preimage hU e.open_source
  have hsD : s0 ∈ D := ⟨hs0, mem_chart_source E p⟩
  let y : ℝ → E := fun t ↦ e (γ t)
  have hy : ContDiffOn ℝ ∞ y D :=
    (contMDiffOn_chart.comp (hγ.mono Set.inter_subset_left) (fun t ht ↦ ht.2)).contDiffOn
  have hdy : ContDiffOn ℝ ∞ (deriv y) D := hy.deriv_of_isOpen hD (by simp)
  let S := Set.Ioo (-Real.sqrt b) (Real.sqrt b) ×ˢ e.target
  have hS : IsOpen S := isOpen_Ioo.prod e.open_target
  have hL := qfb (aqy F T p) S hS
    (bGy F T b hb ko p)
    (fun z hz v hv ↦ bUs F T p z hz.2 v hv)
  let A : ℝ → E →L[ℝ] E := fun t ↦
    c3C (aqy F T p) (t, y t) (deriv y t)
  have u7 : ContDiffOn ℝ ∞ (fun t : ℝ ↦ ((t, y t), deriv y t)) D :=
    (contDiffOn_id.prodMk hy).prodMk hdy
  have hA := hL.comp (f := fun t : ℝ ↦ ((t, y t), deriv y t)) u7
    (fun t ht ↦ ⟨⟨htime ht.1, e.map_source ht.2⟩, Set.mem_univ _⟩)
  obtain ⟨W, d, hW, hsW, hWD, hd, dCK⟩ :=
    y56 D hD A hA s0 hsD
  refine ⟨W, d, hW, hsW, hWD.trans Set.inter_subset_left, hd, ?_⟩
  intro t0 ht0 v0
  let I := Set.Ioo (t0 - d) (t0 + d)
  let a8S : E := mfderiv (𝓡 n) (𝓡 n) e (γ t0) v0
  obtain ⟨v, hID, hv0, hv, azn⟩ := dCK t0 ht0 a8S
  let P : ∀ t, TangentSpace (𝓡 n) (γ t) := fun t ↦ aaf p (v t) (γ t)
  have hIU : I ⊆ U := hID.trans Set.inter_subset_left
  have hq : ∀ t ∈ I, γ t ∈ e.source := fun t ht ↦ (hID ht).2
  have hP : ContMDiffOn (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun t ↦ (⟨γ t, P t⟩ : TangentBundle (𝓡 n) M)) I :=
    (dy6 p v I hv).comp
      (contMDiffOn_id.prodMk (hγ.mono hIU)) (fun t ht ↦ ⟨ht, hq t ht⟩)
  let H : agB (n := n) I γ P :=
    mj6 p γ P v I I isOpen_Ioo (Set.Subset.refl I) hv hq
      (fun _ _ ↦ rfl)
  refine ⟨P, hIU, ?_, hP, H, ?_⟩
  · change aaf p (v t0) (γ t0) = v0
    rw [hv0]
    exact bms p (γ t0) v0 (hWD ht0).2
  · intro t ht w
    have hγt : MDifferentiableAt (𝓘(ℝ, ℝ)) (𝓡 n) γ t :=
      (hγ.contMDiffAt (hU.mem_nhds (hIU ht))).mdifferentiableAt (by simp)
    have hyt : HasDerivAt y (deriv y t) t :=
      ((hy.contDiffAt (hD.mem_nhds (hID ht))).differentiableAt (by simp)).hasDerivAt
    have aev : acy (n := n) γ I t =
        aaf p (deriv y t) (γ t) := by
      unfold acy
      rw [mfderivWithin_eq_mfderiv (isOpen_Ioo.uniqueMDiffWithinAt ht) hγt]
      exact (bOK p γ t (deriv y t) (hq t ht) hγt hyt).symm
    have hpull := qev F (fun r ↦ T - r ^ 2) p γ P v I I
      isOpen_Ioo (Set.Subset.refl I) hv hq (fun _ _ ↦ rfl) t (A t (v t)) (azn t ht)
    change ajM F (fun r ↦ T - r ^ 2) γ P I H t = _ at hpull
    rw [aev] at hpull
    let wc : E := mfderiv (𝓡 n) (𝓡 n) e (γ t) w
    have hw : aaf p wc (γ t) = w :=
      bms p (γ t) w (hq t ht)
    have hpair := mkG F T b hb ko p t (htime (hIU ht))
      (y t) (e.map_source (hq t ht)) (deriv y t) (v t) wc
    dsimp only at hpair
    change (F.metric (T - t ^ 2)).inner (e.symm (e (γ t))) _ _ = _ at hpair
    rw [e.left_inv (hq t ht), hw] at hpair
    rw [hpull]
    exact hpair
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
local notation "Q" => EuclideanSpace ℝ (Fin n)
set_option backward.isDefEq.respectTransparency false in
theorem y5m (A : apa F T iE p)
    (Z W : Qf (𝓡 n) p) (b : ℝ) (hb : 0 < b) (hmax : b < iE)
    (E : agB (abF 0 b)
      (bGx A Z W b hb hmax).toaqx.ac1
      (atq (bGx A Z W b hb hmax).toaqx)) :
    (ajM F (fun s ↦ T - s ^ 2)
      (bGx A Z W b hb hmax).toaqx.ac1
      (atq (bGx A Z W b hb hmax).toaqx)
      (abF 0 b) E 0 : Q) = (2 : ℝ) • W := by
  let : Bundle.RiemannianBundle (Qf (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let V := (bGx A Z W b hb hmax).toaqx
  let H : ℝ × ℝ → M := fun z ↦ V.wJ z.1 z.2
  let Ω := V.awH ∩ H ⁻¹' (chartAt Q p).source
  let f : ℝ × ℝ → Q := fun z ↦ (chartAt Q p) (H z)
  let U := (fun s : ℝ ↦ (s, (0 : ℝ))) ⁻¹' Ω
  let v : ℝ → Q := fun s ↦ deriv (fun u ↦ f (s, u)) 0
  have hH : Qc (𝓘(ℝ, ℝ × ℝ)) (𝓡 n) ∞ H V.awH := by
    convert! V.azM using 1 <;>
      simp only [modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  have hΩ : IsOpen Ω := hH.continuousOn.isOpen_inter_preimage V.aKW
    (chartAt Q p).open_source
  have hf : Qo ℝ ∞ f Ω :=
    (contMDiffOn_chart.comp (hH.mono Set.inter_subset_left) (fun z hz ↦ hz.2)).contDiffOn
  have hU : IsOpen U := hΩ.preimage (continuous_id.prodMk continuous_const)
  have hK : abF 0 b = Set.Icc 0 (Real.sqrt b) := by
    simp [abF]
  have cla : (0 : ℝ) ∈ abF 0 b := by
    rw [hK]
    exact ⟨le_rfl, Real.sqrt_nonneg b⟩
  have hbase : V.ac1 0 = p := by
    rw [show V.ac1 = A.wJ Z from
      j2O A Z W b hb hmax]
    exact A.bFX Z
  have qeT : ((0, 0) : ℝ × ℝ) ∈ Ω := by
    refine ⟨V.aA2 ⟨cla,
      neg_lt_zero.mpr V.radius_pos, V.radius_pos⟩, ?_⟩
    change V.ac1 0 ∈ (chartAt Q p).source
    rw [hbase]
    exact mem_chart_source Q p
  have hv : Qo ℝ ∞ v U := qeU f Ω hΩ hf
  have aaL (s : ℝ) (hs : s ∈ U) :
      aaf p (v s) (V.ac1 s) = atq V s := by
    have sO : Qk (𝓘(ℝ, ℝ)) (𝓡 n) (V.wJ s) 0 :=
      ((hH.contMDiffAt (V.aKW.mem_nhds hs.1)).comp 0
        (show ContMDiffAt (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ)) ∞
          (fun u : ℝ ↦ (s, u)) 0 from
          (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt)).mdifferentiableAt
        (by simp)
    have jU := (bWa p (V.wJ s) 0 hs.2 sO).deriv
    change v s = mfderiv (𝓡 n) (𝓡 n) (chartAt Q p) (V.ac1 s)
      (atq V s) at jU
    rw [jU]
    exact bms p (V.ac1 s) (atq V s) hs.2
  let L : Qf (𝓡 n) p →L[ℝ] Q := mfderiv (𝓡 n) (𝓡 n) (chartAt Q p) p
  let k : ℝ → Q := fun u ↦ L ((2 : ℝ) • (Z + u • W))
  have w8 : Ql (fun u : ℝ ↦ Z + u • W) W 0 := by
    have hsmul : Ql (fun u : ℝ ↦ u • W) W 0 := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const W
    exact hsmul.const_add Z
  have hk := L.hasFDerivAt.comp_hasDerivAt 0 (w8.const_smul (2 : ℝ))
  have nQ : ∀ᶠ u in 𝓝 (0 : ℝ), Ql (fun s ↦ f (s, u)) (k u) 0 := by
    apply Filter.Eventually.of_forall
    intro u
    have hsmooth := (dCA A (Z + u • W) 0
      ⟨le_rfl, Real.sqrt_pos.mpr (hb.trans hmax)⟩).mdifferentiableAt (by simp)
    have hsource : A.wJ (Z + u • W) 0 ∈ (chartAt Q p).source := by
      rw [A.bFX]
      exact mem_chart_source Q p
    have hd := bWa p (A.wJ (Z + u • W)) 0 hsource hsmooth
    change HasDerivAt (fun s ↦ (chartAt Q p) (A.wJ (Z + u • W) s))
      ((mfderiv (𝓡 n) (𝓡 n) (chartAt Q p) (A.wJ (Z + u • W) 0))
        (jV (n := n) (A.wJ (Z + u • W)) 0 : Q)) 0 at hd
    rw [eQZ, A.bFX] at hd
    exact hd
  have hdv : Ql v (L ((2 : ℝ) • W)) 0 :=
    mkp f (hf.contDiffAt (hΩ.mem_nhds qeT)) k _ hk nQ
  have aom : v 0 = 0 := by
    have heq : (fun u : ℝ ↦ f (0, u)) = fun _ ↦ (chartAt Q p) p := by
      funext u
      change (chartAt Q p) (A.wJ (Z + u • W) 0) = _
      rw [A.bFX]
    change deriv (fun u ↦ f (0, u)) 0 = 0
    rw [heq, deriv_const]
  have hγ : Qk (𝓘(ℝ, ℝ)) (𝓡 n) V.ac1 0 := by
    rw [show V.ac1 = A.wJ Z from
      j2O A Z W b hb hmax]
    exact (dCA A Z 0
      ⟨le_rfl, Real.sqrt_pos.mpr (hb.trans hmax)⟩).mdifferentiableAt (by simp)
  have chz : UniqueDiffWithinAt ℝ (abF 0 b) 0 := by
    rw [hK]
    exact uniqueDiffOn_Icc (Real.sqrt_pos.mpr hb) 0 (by simpa only [← hK] using cla)
  have hpull := qew F (fun s ↦ T - s ^ 2)
    p V.ac1 (atq V) (abF 0 b) U E 0
    cla hU qeT chz hγ v hv (fun s hs ↦ hs.2.2)
    (fun s hs ↦ aaL s hs.2) _ hdv aom
  change (ajM F (fun s ↦ T - s ^ 2) V.ac1
    (atq V) (abF 0 b) E 0 : Q) = _
  rw [hpull]
  rw [hbase]
  exact bms p p ((2 : ℝ) • W) (mem_chart_source Q p)
end PoincareMT.xT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Bundle Manifold Set Topology Filter
open scoped Manifold ContDiff Bundle
noncomputable section
namespace PoincareMT.oY.aRX
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ}
set_option maxHeartbeats 800000 in
theorem jrD {F : bY n M (Set.Icc a b)}
    (G : aRX F) (q : G.charts.Point)
    (B C D : Qf (𝓡 n) q.1) :
    G.connection.jW q (G.charts.ajt q)
      (G.charts.horizontal q B) (G.charts.horizontal q C) (G.charts.horizontal q D) =
      (F.connection q.2).j7 (F.connection q.2).v9
        q.1 ![C, B, D] -
      (F.connection q.2).j7 (F.connection q.2).v9
        q.1 ![D, B, C] := by
  let := G.charts.chartedSpace
  let S := G.charts
  let E := Qa ℝ (Fin n)
  let p := q.1
  let Dt := F.connection q.2
  let K := Dt.j7 Dt.v9
  let X := fun v : E => PoincareMT.aaE.Variation.Geometry.aaf p v
  let H := fun v : E => S.aHO p v 0
  let T := S.ajt
  have hp : p ∈ (chartAt E p).source := mem_chart_source E p
  have hO : IsOpen {r : S.Point | r.1 ∈ (chartAt E p).source} :=
    (chartAt E p).open_source.preimage S.bT9.continuous
  have hX (v : E) : Qc (𝓡 n) (𝓡 n).tangent ∞ (T% (X v))
      (chartAt E p).source := PoincareMT.aaE.Variation.Geometry.biP p v
  have hH (v : E) : Qc (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞ (T% (H v))
      {r : S.Point | r.1 ∈ (chartAt E p).source} := S.c9p p v 0
  have hT : Qj (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞ (T% T) := S.b1a
  have aaL (v : E) : S.a1y (fun _ : ℝ => X v) = H v := by
    funext r
    simp [H, X, aJa.a1y, aJa.aHO]
  have hdir (v : E) (r : S.Point) : H v r = S.horizontal r (X v r.1) := by
    simp [H, X, aJa.aHO]
  have hconn (u v : E) (r : S.Point) (hr : r.1 ∈ (chartAt E p).source) :
      G.charts.split r (G.connection.connection (H v) r (H u r)) =
        ((F.connection r.2).connection (X v) r.1 (X u r.1),
          (F.connection r.2).e4 r.1 (X u r.1) (X v r.1)) := by
    have hreg : Qh (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞
        (T% (S.a1y (fun _ : ℝ => X v))) r := by
      rw [aaL]
      exact (hH v).contMDiffAt (hO.mem_nhds hr)
    have h := G.j1t (fun _ : ℝ => X v) r hreg (X u r.1)
    rw [aaL] at h
    simpa only [hdir] using h
  have mD (u v w : E) :
      G.metric.inner q (G.connection.connection (H v) q (H u q))
        (G.connection.connection T q (H w q)) =
        -Dt.e4 p (X w p) (Dt.connection (X v) p (X u p)) := by
    have he := S.mfc q
      (G.connection.connection (H v) q (H u q))
    rw [hconn u v q hp] at he
    rw [G.metric.symm, ← he]
    simp only [S, T, map_add, map_smul, G.dGd, G.qkP,
      smul_eq_mul, mul_zero, add_zero]
    rw [hdir]
    exact G.fIP q (X w p) (Dt.connection (X v) p (X u p))
  have hd (u v w : E) :
      mvfderiv (𝓡 (n + 1))
        (fun r => G.metric.inner r (G.connection.connection (H w) r (H v r)) (T r))
        q (H u q) =
      mvfderiv (𝓡 n) (fun x => Dt.e4 x (X w x) (X v x)) p (X u p) := by
    have hf := (aaH.b5J G.connection hO
      (hH v) (hH w) hT.contMDiffOn).contMDiffAt (hO.mem_nhds hp)
    have hs := S.j4t
      (fun r => G.metric.inner r (G.connection.connection (H w) r (H v r)) (T r)) q
      (hf.mdifferentiableAt (by simp)) (X u p)
    have heq : (fun x : M => G.metric.inner (x, q.2)
        (G.connection.connection (H w) (x, q.2) (H v (x, q.2))) (T (x, q.2))) =ᶠ[𝓝 p]
        (fun x => Dt.e4 x (X w x) (X v x)) := by
      filter_upwards [(chartAt E p).open_source.mem_nhds hp] with x hx
      change G.metric.inner (x, q.2)
        (G.connection.connection (H w) (x, q.2) (H v (x, q.2)))
        (G.charts.ajt (x, q.2)) = _
      rw [G.dGd, hconn v w (x, q.2) hx]
      exact aaH.ricci_symm Dt x (X v x) (X w x)
    have heq' := congrArg (fun L => L (X u p))
      (heq.mfderiv_eq (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ)))
    rw [hdir]
    exact hs.trans heq'
  have gwo (u v w : E) :
      mvfderiv (𝓡 n) (fun x => Dt.e4 x (X v x) (X w x)) p (X u p) =
        K p ![X u p, X v p, X w p] +
          Dt.e4 p (Dt.connection (X v) p (X u p)) (X w p) +
          Dt.e4 p (X v p) (Dt.connection (X w) p (X u p)) := by
    have he := aaH.bWh Dt
      (aaH.isSmoothCovariantTensor_ricciEvaluation Dt) (chartAt E p).open_source
      (X := ![X u, X v, X w])
      (by
        intro i
        fin_cases i
        · exact hX u
        · exact hX v
        · exact hX w) hp
    simp only [aaH.aHm, Fin.sum_univ_succ] at he
    change mvfderiv (𝓡 n) (fun x => Dt.e4 x (X v x) (X w x)) p (X u p) -
      (Dt.e4 p (Dt.connection (X v) p (X u p)) (X w p) +
        (Dt.e4 p (X v p) (Dt.connection (X w) p (X u p)) + 0)) =
          K p ![X u p, X v p, X w p] at he
    linarith only [he]
  have oA (u v w : E) :
      G.connection.jW q (H u q) (H v q) (T q) (H w q) =
        K p ![X u p, X w p, X v p] - K p ![X v p, X w p, X u p] := by
    have hh := iC2 G.connection hO
      (hH u) (hH v) hT.contMDiffOn (hH w) hp
      (S.eyO p u v 0 0 q hp)
    rw [hd, mD, hd, mD, gwo, gwo] at hh
    have hc := aaH.c0x Dt
      (((hX u).contMDiffAt ((chartAt E p).open_source.mem_nhds hp)).mdifferentiableAt (by simp))
      (((hX v).contMDiffAt ((chartAt E p).open_source.mem_nhds hp)).mdifferentiableAt (by simp))
    have hc' : Dt.connection (X v) p (X u p) = Dt.connection (X u) p (X v p) := by
      apply sub_eq_zero.mp
      exact hc.trans
        (PoincareMT.aaE.Variation.Geometry.cZw p u v p hp)
    rw [aaH.ricci_symm Dt p (Dt.connection (X w) p (X u p)) (X v p),
      aaH.ricci_symm Dt p (Dt.connection (X w) p (X v p)) (X u p), hc'] at hh
    linarith only [hh]
  let L := (mdifferentiable_chart (I := 𝓡 n) p).mfderiv hp
  have hvalue (V : Qf (𝓡 n) p) : X (L V) p = V := by
    have hi : (mfderiv (𝓡 n) (𝓡 n) (chartAt E p) p).IsInvertible := ⟨L, rfl⟩
    exact hi.inverse_apply_self V
  have hpoint (V : Qf (𝓡 n) p) : H (L V) q = S.horizontal q V := by
    rw [hdir, hvalue]
  rw [aaH.cf3]
  simpa only [hpoint, hvalue] using oA (L C) (L D) (L B)
end PoincareMT.oY.aRX
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Bundle Manifold Set Topology Filter
open scoped Manifold ContDiff Bundle
noncomputable section
namespace PoincareMT.oY.aRX
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ}
theorem gauss {F : bY n M (Set.Icc a b)}
    (G : aRX F) (q : G.charts.Point)
    (A B C D : Qf (𝓡 n) q.1) :
    G.connection.jW q
      (G.charts.horizontal q A) (G.charts.horizontal q B)
      (G.charts.horizontal q C) (G.charts.horizontal q D) =
      (F.connection q.2).jW q.1 A B C D -
        (F.connection q.2).e4 q.1 B D * (F.connection q.2).e4 q.1 A C +
        (F.connection q.2).e4 q.1 A D * (F.connection q.2).e4 q.1 B C := by
  let := G.charts.chartedSpace
  let S := G.charts
  let E := Qa ℝ (Fin n)
  let p := q.1
  let g := F.metric q.2
  let Dt := F.connection q.2
  let X := fun v : E => PoincareMT.aaE.Variation.Geometry.aaf p v
  let H := fun v : E => S.aHO p v 0
  have hp : p ∈ (chartAt E p).source := mem_chart_source E p
  have hO : IsOpen {r : S.Point | r.1 ∈ (chartAt E p).source} :=
    (chartAt E p).open_source.preimage S.bT9.continuous
  have hX (v : E) : Qc (𝓡 n) (𝓡 n).tangent ∞ (T% (X v))
      (chartAt E p).source := PoincareMT.aaE.Variation.Geometry.biP p v
  have hH (v : E) : Qc (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞ (T% (H v))
      {r : S.Point | r.1 ∈ (chartAt E p).source} := S.c9p p v 0
  have aaL (v : E) : S.a1y (fun _ : ℝ => X v) = H v := by
    funext r
    simp [H, X, aJa.a1y, aJa.aHO]
  have hconn (u v : E) :
      G.charts.split q (G.connection.connection (H v) q (H u q)) =
        (Dt.connection (X v) p (X u p), Dt.e4 p (X u p) (X v p)) := by
    have hreg : Qh (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞
        (T% (S.a1y (fun _ : ℝ => X v))) q := by
      rw [aaL]
      exact (hH v).contMDiffAt (hO.mem_nhds hp)
    have h := G.j1t (fun _ : ℝ => X v) q hreg (X u p)
    rw [aaL] at h
    simpa only [H, aJa.aHO, zero_smul, add_zero] using h
  have mD (u v w z : E) :
      G.metric.inner q (G.connection.connection (H v) q (H u q))
        (G.connection.connection (H z) q (H w q)) =
      g.inner p (Dt.connection (X v) p (X u p)) (Dt.connection (X z) p (X w p)) +
        Dt.e4 p (X u p) (X v p) * Dt.e4 p (X w p) (X z p) := by
    rw [G.ahN, hconn, hconn]
  have hd (u v w z : E) :
      mvfderiv (𝓡 (n + 1))
        (fun r => G.metric.inner r (G.connection.connection (H w) r (H v r)) (H z r))
        q (H u q) =
      mvfderiv (𝓡 n) (fun x => g.inner x (Dt.connection (X w) x (X v x)) (X z x))
        p (X u p) := by
    have hf := (aaH.b5J G.connection hO (hH v) (hH w) (hH z)).contMDiffAt
      (hO.mem_nhds hp)
    have hs := S.j4t
      (fun r => G.metric.inner r (G.connection.connection (H w) r (H v r)) (H z r)) q
      (hf.mdifferentiableAt (by simp)) (X u p)
    have heq : (fun x : M => G.metric.inner (x, q.2)
        (G.connection.connection (H w) (x, q.2) (H v (x, q.2))) (H z (x, q.2))) =ᶠ[𝓝 p]
        (fun x => g.inner x (Dt.connection (X w) x (X v x)) (X z x)) := by
      filter_upwards [(chartAt E p).open_source.mem_nhds hp] with x hx
      exact G.qkO p v w z (x, q.2) hx
    have heq' := congrArg (fun L => L (X u p))
      (heq.mfderiv_eq (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ)))
    have hdir : H u q = S.horizontal q (X u p) := by
      simp [H, X, aJa.aHO, p]
    rw [hdir]
    exact hs.trans heq'
  have oA (u v w z : E) :
      G.connection.jW q (H u q) (H v q) (H w q) (H z q) =
        Dt.jW p (X u p) (X v p) (X w p) (X z p) -
          Dt.e4 p (X v p) (X z p) * Dt.e4 p (X u p) (X w p) +
          Dt.e4 p (X u p) (X z p) * Dt.e4 p (X v p) (X w p) := by
    have hh := iC2 G.connection hO
      (hH u) (hH v) (hH w) (hH z) hp
      (S.eyO p u v 0 0 q hp)
    have hs := iC2 Dt (chartAt E p).open_source
      (hX u) (hX v) (hX w) (hX z) hp
      (PoincareMT.aaE.Variation.Geometry.cZw p u v p hp)
    rw [hd, mD, hd, mD] at hh
    linarith only [hh, hs]
  let L := (mdifferentiable_chart (I := 𝓡 n) p).mfderiv hp
  have hvalue (V : Qf (𝓡 n) p) : X (L V) p = V := by
    have hi : (mfderiv (𝓡 n) (𝓡 n) (chartAt E p) p).IsInvertible := ⟨L, rfl⟩
    exact hi.inverse_apply_self V
  have hpoint (V : Qf (𝓡 n) p) : H (L V) q = S.horizontal q V := by
    change S.horizontal q (X (L V) p) + (0 : ℝ) • S.ajt q = _
    rw [hvalue, zero_smul, add_zero]
  simpa only [hpoint, hvalue] using oA (L A) (L B) (L C) (L D)
end PoincareMT.oY.aRX
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
universe u
namespace PoincareMT.Proofs.wI
theorem ykQ
    {F : kW.{u}} {O : adG F}
    {D : bcN F O} (H : ccb D) :
    pZg H := by
  intro tau kB ht y abf mo
  obtain ⟨path⟩ := abf
  let γ : ℝ → H.e9.history.generalized.point := fun s => path.curve (tau - s)
  have hmaps : MapsTo (fun s : ℝ => tau - s) (Icc 0 tau) (Icc 0 tau) := by
    intro s hs
    exact ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩
  have hγ : Qt γ (Icc 0 tau) := path.bqM.comp
    (continuous_const.sub continuous_id).continuousOn hmaps
  have lB : MonotoneOn (fun s => (γ s).1) (Icc 0 tau) := by
    intro s hs t ht' hst
    have hs' := path.ay6 (tau - s) (hmaps hs)
    have ht'' := path.ay6 (tau - t) (hmaps ht')
    change (γ s).1 = D.time - (tau - s) at hs'
    change (γ t).1 = D.time - (tau - t) at ht''
    change (γ s).1 ≤ (γ t).1
    rw [hs', ht'']
    linarith
  have fO : γ 0 = (⟨D.time - tau, y⟩ : H.e9.history.generalized.point) := by
    change path.curve (tau - 0) = _
    rw [sub_zero, path.aQy]
    exact (H.e9.geometry.ag2 (D.time - tau)).b5T y
  have hlast : γ tau = (⟨D.time, H.center⟩ : H.e9.history.generalized.point) := by
    change path.curve (tau - tau) = _
    rw [sub_self, path.aTy]
    exact (H.e9.geometry.ag2 D.time).b5T H.center
  have hstart : cJ7 H.e9.history.history (γ 0) := by
    rw [fO]
    intro ht'
    exact mo
  have j6 := pLM H.e9.history.history kB.le γ hγ lB hstart
  rw [hlast] at j6
  have hpos := j6 H.agF
  apply D.gKh
  simpa only [H.bfG] using hpos
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology BigOperators
universe u
namespace PoincareMT.Proofs.wI
open aaI
local notation "E" => cZ
local notation "V" => aaT 3
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ
noncomputable local instance afl3 : Qg V :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afl4 : Qm ℝ V :=
  ContinuousLinearMap.toNormedSpace
noncomputable local instance afl5 : Qg (afh 3) :=
  Prod.normedAddCommGroup
noncomputable local instance afl6 : Qm ℝ (afh 3) :=
  Prod.normedSpace
theorem pLd {g0 : k5}
    (S : anL g0) {theta : ℝ} (lX : theta < S.base.lifetime)
    {K : Set E} (hK : Qu K) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 theta,
      ∀ U : Set E, IsOpen U → ∀ A : E → V, Qo ℝ ∞ A U →
      ∀ x ∈ K, x ∈ U → ∀ rho : ℝ, 0 ≤ rho →
      (∀ j ≤ 2, (S.metric t).acp
        ((S.connection t).aaC (k := 2)
          (fun y v => A y (v 0) (v 1) - (S.metric t).inner y (v 0) (v 1)) j) x ≤ rho) →
      ‖aax A x - aax (S.metric t).jd x‖ ≤
        C * rho := by
  obtain ⟨a, ha, B, oq⟩ :=
    rH.iq0 S.base lX hK 3
  let L : ℝ := max B 1
  have hL1 : 1 ≤ L := le_max_right _ _
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  choose C hC hbound using fun j : Fin 3 =>
    rH.lLs j ha hL B
  let C0 : ℝ := 1 + ∑ j : Fin 3, C j
  have hC0 : 0 < C0 := by
    have := Finset.sum_nonneg (s := Finset.univ) (fun j _ => (hC j).le)
    dsimp [C0]
    linarith
  refine ⟨C0, hC0, ?_⟩
  intro t ht U hU A hA x hx hxU rho jD hnorm
  obtain ⟨hell, qO⟩ := oq t ht x hx
  have hframe (b : Fin 3) : (S.metric t).cV x (e b) ≤ L := by
    have hzero := qO 0 (by omega)
    rw [norm_iteratedFDeriv_zero] at hzero
    have hinner : (S.metric t).inner x (e b) (e b) ≤ B := by
      calc
        _ ≤ ‖(S.metric t).jd x (e b) (e b)‖ := le_abs_self _
        _ ≤ ‖(S.metric t).jd x‖ * ‖e b‖ * ‖e b‖ :=
          ((S.metric t).jd x).le_opNorm₂ (e b) (e b)
        _ = ‖(S.metric t).jd x‖ := by
          rw [OrthonormalBasis.norm_eq_one, mul_one, mul_one]
        _ ≤ B := hzero
    unfold RiemannianMetric.cV
    apply (Real.sqrt_le_iff).mpr
    refine ⟨hL.le, ?_⟩
    have hBL : B ≤ L := le_max_left _ _
    nlinarith
  rw [← M36.ewb
    (hA.contDiffAt (hU.mem_nhds hxU)) ((S.metric t).afL x)]
  apply M36.jR5.mpr
  intro j hj
  have hj3 : j < 3 := by omega
  have fnp : C ⟨j, hj3⟩ ≤ C0 := by
    have hs := Finset.single_le_sum (f := C) (fun k _ => (hC k).le)
      (Finset.mem_univ (⟨j, hj3⟩ : Fin 3))
    dsimp [C0]
    linarith
  exact (hbound ⟨j, hj3⟩ (S.connection t) A U hU hA rho jD x hxU hell
    (fun m hm => qO m (by omega)) hframe
    (fun m hm => hnorm m (hm.trans hj))).trans
      (mul_le_mul_of_nonneg_right fnp jD)
theorem yi5 {g0 : k5}
    (P : bTO.{u} g0) {c theta : ℝ}
    (hc : 0 < c) (lX : theta < 1)
    (apU : ∀ t ∈ Ico 0 P.agW.flow.base.lifetime, ∀ x : E,
      c / (1 - t) ≤ (P.agW.flow.connection t).aF x)
    {K : Set E} (hK : Qu K) :
    ∃ eta : ℝ, 0 < eta ∧ eta ≤ 1 / 2 ∧ ∀ t ∈ Icc 0 theta,
      ∀ U : Set E, IsOpen U → ∀ A : E → V, Qo ℝ ∞ A U →
      ∀ x ∈ K, x ∈ U →
      (∀ j ≤ 2, (P.agW.flow.metric t).acp
        ((P.agW.flow.connection t).aaC (k := 2)
          (fun y v => A y (v 0) (v 1) -
            (P.agW.flow.metric t).inner y (v 0) (v 1)) j) x ≤ eta) →
      c / (2 * (1 - t)) ≤ rH.aFc (aax A x) := by
  obtain ⟨delta, hdelta, hscalar⟩ :=
    yiO P hc lX apU hK
  obtain ⟨C, hC, hbound⟩ := pLd
    P.agW.flow (by simpa only [P.agW.aNY] using lX) hK
  let eta : ℝ := min (1 / 2) (delta / C)
  have jh : 0 < eta := lt_min (by norm_num) (div_pos hdelta hC)
  refine ⟨eta, jh, min_le_left _ _, ?_⟩
  intro t ht U hU A hA x hx hxU hnorm
  apply hscalar t ht x hx
  apply (hbound t ht U hU A hA x hx hxU eta jh.le hnorm).trans
  have h : eta ≤ delta / C := min_le_right _ _
  have := (le_div_iff₀ hC).mp h
  nlinarith
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.Proofs.wI
theorem pZz
    (P : aqZ.{u}) (S : afB.{u})
    {F : kW.{u}} (ab5 : ai7 F)
    {origin duration B r : ℝ} (a1V : 0 ≤ duration)
    (hB : bcJ S ≤ B) (hr : 0 < r)
    (tO : 64 * B * r⁻¹ ^ 2 * duration ≤ 1)
    (htime : Icc (origin - duration) origin ⊆ F.vO)
    (aMu : ∃ top : ℝ, origin < top ∧ top ∈ F.vO)
    (U : Set (F.slice origin).carrier) (hU : IsOpen U) (hne : U.Nonempty)
    (hscalar : ∀ x ∈ U, (F.connection origin).aF x ≤ 2 * r⁻¹ ^ 2)
    (mo : ∀ x ∈ U, ¬ auT F origin x)
    (ae8 : ∀ t ∈ Icc (origin - duration) origin,
      ∀ x : (F.slice t).carrier, r⁻¹ ^ 2 ≤ (F.connection t).aF x →
        ajR F t x F.parameters.epsilon S.setup.C)
    (hcap : ∀ t ∈ Ioc (origin - duration) origin,
      ∀ (hT : t ∈ F.lG) [Nonempty (F.slice t).carrier],
      ∀ i : Fin (F.event t hT).w6,
      ∀ x ∈ ((F.event t hT).caps i).carrier,
        4 * r⁻¹ ^ 2 < (F.connection t).aF x) :
    ∃ e : rJ F (F.slice origin) origin 1 (Icc (-duration) 0) U,
      (∀ h x, x ∈ U → HEq (e.forward 0 h x) x) ∧
      ∀ s hs x, x ∈ U →
        (F.connection (origin + s / 1)).aF (e.forward s hs x) ≤
          4 * r⁻¹ ^ 2 := by
  have am1 : 0 < B := (exy S).trans_le hB
  have aB6 : 0 ≤ 64 * B * r⁻¹ ^ 2 := by positivity
  have adh (c : ℝ) (hc : c ∈ Icc (-duration) 0)
      (e : rJ F (F.slice origin) origin 1 (Icc c 0) U)
      (he : ∀ h x, x ∈ U → HEq (e.forward 0 h x) x)
      (x : (F.slice origin).carrier) (hx : x ∈ U) :
      ∀ s ∈ Icc c 0, aUQ e x s ≤ 4 * r⁻¹ ^ 2 := by
    have hpoint : (⟨origin + 0 / 1, e.forward 0 ⟨hc.2, le_rfl⟩ x⟩ :
        (t : ℝ) × (F.slice t).carrier) = ⟨origin, x⟩ :=
      Sigma.ext (by simp) (he _ x hx)
    have hzero := congrArg (fun p : (t : ℝ) × (F.slice t).carrier =>
      (F.connection p.1).aF p.2) hpoint
    have cRB : ¬ auT F (origin + 0 / 1)
        (e.forward 0 ⟨hc.2, le_rfl⟩ x) := by
      have hp := congrArg (fun p : (t : ℝ) × (F.slice t).carrier =>
        auT F p.1 p.2) hpoint
      rw [hp]
      exact mo x hx
    apply yly P S ab5 e hx hc.2 hB hr
      cRB _ _ _
    · rw [byR e x 0 ⟨hc.2, le_rfl⟩, hzero]
      exact hscalar x hx
    · intro s hs _ tW
      apply ae8 (origin + s / 1)
        (by simp only [div_one]; constructor <;> linarith [hc.1, hs.1, hs.2])
      simpa only [byR e x s (Ioo_subset_Icc_self hs)] using tW
    · exact (mul_le_mul_of_nonneg_left (by linarith only [hc.1] : -c ≤ duration)
        aB6).trans tO
  obtain ⟨top, htop, ylz⟩ := aMu
  have horigin : origin ∈ F.vO := htime ⟨by linarith, le_rfl⟩
  have ylA : ∀ s ∈ Ico 0 (top - origin), origin + s / 1 ∈ F.vO := by
    intro s hs
    apply F.aJc.out horigin ylz
    simp only [div_one]
    constructor <;> linarith [hs.1, hs.2]
  obtain ⟨c, hc, _hcTop, initial, z5⟩ :=
    rH.pof F zero_lt_one (sub_pos.mpr htop) ylA U
  have l9D : Icc (0 : ℝ) 0 ⊆ Ico 0 c := by
    intro s hs
    exact ⟨hs.1, hs.2.trans_lt hc⟩
  let ylB := initial.restrict l9D ordConnected_Icc (Subset.refl U)
  obtain ⟨e, he⟩ := ylC P ab5
    (neg_nonpos.mpr a1V) (by simpa only [sub_eq_add_neg] using htime)
    U hU hne ylB (fun h x hx => z5 _ x hx) (by
      intro c hc e he hT _
      rintro _ ⟨x, hx, rfl⟩
      apply pNd F hT
        (hcap (origin + c / 1)
          (by simp only [div_one]; constructor <;> linarith [hc.1, hc.2]) hT)
      have h := adh c ⟨hc.1.le, hc.2⟩ e he x hx c ⟨le_rfl, hc.2⟩
      simpa only [mem_ofPred_eq, byR e x c ⟨le_rfl, hc.2⟩] using h)
  refine ⟨e, he, ?_⟩
  intro s hs x hx
  have h := adh (-duration) ⟨le_rfl, neg_nonpos.mpr a1V⟩ e he x hx s hs
  simpa only [byR e x s hs] using h
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology
universe u
open PoincareMT.adY
namespace PoincareMT.M45
open M36 rH aaI
local notation "E" => EuclideanSpace ℝ (Fin 3)
noncomputable local instance afm0 :
    Qg (aaT 3) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afm1 :
    Qm ℝ (aaT 3) :=
  ContinuousLinearMap.toNormedSpace
variable {epsilon : ℝ} (S : b2x.{u} epsilon)
noncomputable def b2x.maA (hepsilon : 0 < epsilon) (n : ℕ) :
    (S.input n).p0C (mul_pos (S.beta_pos n) hepsilon)
      (S.eWn n) (S.point n) :=
  Classical.choice ((S.input n).yp8
    (mul_pos (S.beta_pos n) hepsilon) (S.eWn n)
    (S.point n) (S.iBw hepsilon n))
theorem b2x.p0Q (hepsilon : 0 < epsilon) :
    aSW (fun n p =>
      (S.input n).dVt (S.point n) (-(S.input n).aBI) p -
        apG (-(S.input n).aBI) p)
      (fun _ => 0) atTop := by
  have he (n : ℕ) : 0 < S.beta n * epsilon := mul_pos (S.beta_pos n) hepsilon
  have he0 : Tendsto (fun n => S.beta n * epsilon) atTop (𝓝 0) := by
    simpa only [zero_mul] using S.gKu.mul_const epsilon
  apply maz he he0
    (fun n => ⟨neg_le_neg (S.fo2 n).le,
      neg_nonpos.mpr (S.input n).dqI.le⟩) (fun n => ?_)
    (S.iBw hepsilon)
  obtain ⟨hs, bound, hbound, qO⟩ := (S.input n).fXS
  have ht : -(S.input n).aBI ∈ Icc (-(S.input n).aBI) (0 : ℝ) :=
    ⟨le_rfl, neg_nonpos.mpr (S.input n).dqI.le⟩
  exact ⟨hs _ ht, bound, hbound, qO _ ht⟩
theorem b2x.yqn (hepsilon : 0 < epsilon)
    {d : ℝ} (hd : d ∈ Icc (0 : ℝ) 1)
    (hlim : Tendsto (fun n => (S.input n).aBI) atTop (𝓝 d)) :
    ∀ m, blq m (fun n => (S.maA hepsilon n).phi)
      (fun _ => 0) atTop := by
  let T := S.maA hepsilon
  let A := fun n => (S.input n).dVt (S.point n)
    (-(S.input n).aBI)
  let C := fun n => (S.input n).dd9 (S.point n) 0
  let r := fun n => (S.input n).aNh.b9.scale ^ 2
  have hCs (n : ℕ) : ContDiffAt ℝ ∞ (C n) 0 :=
    ((T n).gKr 0).smooth.contDiffAt
      ((T n).dFM.mem_nhds (T n).gKq)
  have hA : a9m A (fun _ => 0) (apG (-d)) 0 atTop :=
    S.maB hepsilon hlim S.point (S.iBw hepsilon)
  have hC : a9m C (fun _ => 0) (apG 0) 0 atTop :=
    S.p0R hepsilon
  have hr : Tendsto r atTop (𝓝 (1 + d)) := S.p0S hepsilon hd.1 hlim
  have abK := hC.yqm hr hCs
    (b2f 0).contDiffAt
  have htarget (n : ℕ) : edx
      (fun p => r n • C n p) (T n).target :=
    ((T n).gKr 0).smul (sq_pos_of_pos (S.input n).aNh.b9.iO)
  have hH := S.jYX hepsilon (fun _ => 0) (fun _ => by norm_num)
  have fO := yqo
    (S.p0Q hepsilon) hH
    (fun n => ⟨neg_le_neg (S.fo2 n).le,
      neg_nonpos.mpr (S.input n).dqI.le⟩)
    (fun n => (S.gKv n).le) (fun n => (T n).center)
    (fun n v w => ?_)
  · apply yqp
      (fun n => (T n).c3k) (fun n => (T n).dFM)
      (fun n => (T n).f0k) (fun n => (T n).gKq)
      (fun n => ((T n).iBt _).smooth) (fun n => (htarget n).smooth)
      (fun n => ((T n).iBt _).invertible) (fun n => (htarget n).invertible)
      (fun n => (htarget n).symmetric) (fun n => (T n).smooth)
      (fun n => (T n).mapsTo) (fun n => (T n).center) (fun n p hp v w => ?_)
      hA abK (b2f (-d)).contDiffAt
      ((b2f 0).const_smul (1 + d)).contDiffAt
      (fo1 (by linarith [hd.1]) 0)
      (ypo (by linarith [hd.1]) (by norm_num) 0)
      fO
    exact congrArg (fun B : aaT 3 => B v w) ((T n).exb p hp)
  · exact congrArg (fun B : aaT 3 => B v w)
      ((T n).exb 0 (T n).f0k)
end PoincareMT.M45
end
section
set_option maxSynthPendingDepth 8
open Set MeasureTheory
open scoped Manifold ContDiff
namespace PoincareMT.nD
open aDt
variable {g : RiemannianMetric 3 cZ} (e : ahQ g)
  {dH dA dS : ℕ} (qH : FH 3 ≃L[ℝ] Qa ℝ (Fin dH))
  (qA : FA 3 ≃L[ℝ] Qa ℝ (Fin dA))
  (qS : FS 3 ≃L[ℝ] Qa ℝ (Fin dS))
  {J : Set ℝ} (F : bY 3 cZ J) (p : aoG e)
noncomputable def dEv (j : ℕ) : ℝ → ℝ :=
  letI := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
  letI := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓡 3) (n := ∞)
  cJE (aoG e) (aj6 e)
    qH qA qS (aSU e)
    (bhG e F j (by have := Nat.cast_nonneg (α := ℝ) j; linarith))
    (ebF e) p
noncomputable def pvi (j : ℕ) (t : ℝ) : ℝ :=
  letI := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
  letI := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓡 3) (n := ∞)
  letI : Qn cZ := borel _
  letI : Qp cZ := ⟨rfl⟩
  ∫ x in tsupport (aSU e), bP1
    (aoG e) (aj6 e) qH qA qS
    (bhG e F j (by have := Nat.cast_nonneg (α := ℝ) j; linarith))
    (ebF e) p t x
theorem lPa (j : ℕ) (t : ℝ) :
    0 ≤ dEv e qH qA qS F p j t :=
  pth _ _ qH qA qS _ _ _ _ t
theorem wVt {K : Set ℝ} (hK : Qu K)
    (hKJ : K ⊆ J ∩ Ico 0 1) (j : ℕ) :
    Qt (dEv e qH qA qS F p j) K :=
  lNS
    (aoG e) (aj6 e) qH qA qS
    (c2D e).1.continuous (bXN e).1
    (cBY e) _ _ _ hK hKJ
theorem wVu {t : ℝ}
    (ht : t ∈ interior (J ∩ Ico 0 1)) (j : ℕ) :
    Qz ℝ (dEv e qH qA qS F p j) t :=
  lNT
    (aoG e) (aj6 e) qH qA qS
    (c2D e).1.continuous (bXN e).1
    (cBY e) _ _ _ ht
theorem wVv (oC : F.metric 0 = g) (j : ℕ) :
    dEv e qH qA qS F p j 0 = 0 :=
  lNK
    (aoG e) (aj6 e) qH qA qS (aSU e)
    _ _ p 0 (wVw e F oC j
      (by have := Nat.cast_nonneg (α := ℝ) j; linarith))
omit F p in
theorem wVy :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {J : Set ℝ} (F : bY 3 cZ J)
      (p : aoG e) {t : ℝ}, t ∈ J ∩ Ico 0 1 → ∀ j : ℕ,
      pvi e qH qA qS F p (j + 1) t ≤
        C * (dEv e qH qA qS F p j t +
          dEv e qH qA qS F p (j + 1) t +
          dEv e qH qA qS F p (j + 2) t) := by
  let := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓡 3) (n := ∞)
  let : Qn cZ := borel _
  let : Qp cZ := ⟨rfl⟩
  obtain ⟨C, hC, acM⟩ := pvj e qH qA qS
  refine ⟨C, hC, ?_⟩
  intro J F p t ht
  have hj (j : ℕ) : -3 < (j : ℝ) := by have := Nat.cast_nonneg (α := ℝ) j; linarith
  apply acM (fun j => bhG e F j (hj j)) (fun _ => ebF e) p ht
  · intro i j r hr hij x hx u v
    have hrpos : -3 < r := by rcases hr with rfl | rfl | rfl <;> norm_num
    have hrs : -3 < r + (j : ℝ) := by rw [← hij]; exact hj i
    simpa only [← hij] using lPb e F p r hrpos j (hj j) hrs t x hx u v
  · intro _i _j r hr _hij x hx u v
    have hrpos : -3 < r := by rcases hr with rfl | rfl | rfl <;> norm_num
    exact wVz e p r hrpos t x hx u v
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD.bAX
open aaI aaI.Bootstrap
variable {g0 : k5} {A : brj g0}
  (G : bAX A)
theorem lQP (m : ℕ) {t : ℝ} (ht : t ∈ Ico 0 A.time)
    (x : cZ) :
    Tendsto (fun k => iteratedFDeriv ℝ m (A.coefficients (G.subsequence k) t) x)
      atTop (𝓝 (G.dc8 m (t, x))) := by
  by_cases hzero : t = 0
  · subst t
    rw [G.fV6]
    apply tendsto_const_nhds.congr'
    filter_upwards [G.strictMono.tendsto_atTop.eventually
      (eUe g0 (isCompact_singleton (x := x)))] with k hk
    exact (A.fV1 (G.subsequence k) m (hk (mem_singleton x))).symm
  · have htpos : t ∈ Ioo 0 A.time := ⟨lt_of_le_of_ne ht.1 (Ne.symm hzero), ht.2⟩
    rw [G.eUb m htpos]
    exact G.fVX m htpos x
set_option synthInstance.maxHeartbeats 400000 in
theorem lQQ (m : ℕ) {t : ℝ} (ht : t ∈ Ico 0 A.time)
    (x : cZ) :
    Tendsto (fun k => ah6 m
      (fun p : ℝ × cZ => A.coefficients (G.subsequence k) p.1 p.2) (t, x))
      atTop (𝓝 (ah6 m G.aHv (t, x))) := by
  apply tendsto_pi_nhds.mpr
  intro j
  exact G.lQP j ht x
set_option synthInstance.maxHeartbeats 400000 in
theorem lQm (P : kD.{0})
    {t : ℝ} (ht : t ∈ Ico 0 A.time) (x : cZ) :
    Tendsto (fun k => aax (A.coefficients (G.subsequence k) t) x) atTop
      (𝓝 (aax (G.adP P t).jd x)) := by
  have h := (aEy 3).continuous.tendsto
    (ah6 2 G.aHv (t, x)) |>.comp
      (G.lQQ 2 ht x)
  simpa only [Function.comp_def, aRi,
    G.ebN P t] using h
end PoincareMT.nD.bAX
end
section
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD.bGf
open aaI
variable {aEB : RiemannianMetric 3 cZ} {aCD : ℕ → Type}
  [∀ k, Qb (aCD k)] [∀ k, Qd cZ (aCD k)]
  [∀ k, Qe (𝓡 3) ∞ (aCD k)]
  {A : brk aEB aCD}
  (G : bGf A) (aVS : aO aEB)
theorem lQk (P : kD.{0})
    {t : ℝ} (ht : t ∈ Ico 0 A.time) (x : cZ) :
    ((G.cB0 aVS P).connection t).iQ x ≤ A.apC 0 := by
  classical
  have hex (k : ℕ) :
      ∃ data : Σ g : RiemannianMetric 3 cZ, aO g,
        x ∈ A.source (G.subsequence k) →
          aax data.1.jd x =
              aax (A.coefficients (G.subsequence k) t) x ∧
            data.2.iQ x ≤ A.apC 0 := by
    by_cases hx : x ∈ A.source (G.subsequence k)
    · obtain ⟨g, D, nQ, hnorm⟩ := A.lQl
        (G.subsequence k) ⟨ht.1, ht.2.le⟩ hx
      exact ⟨⟨g, D⟩, fun _ => ⟨nQ, hnorm⟩⟩
    · exact ⟨G.cTc aVS P t, fun h => (hx h).elim⟩
  choose data z4 using hex
  have hsource : ∀ᶠ k : ℕ in atTop, x ∈ A.source (G.subsequence k) := by
    filter_upwards [G.strictMono.tendsto_atTop.eventually
      (A.ewA _ (isCompact_singleton (x := x)))] with k hk
    exact hk (mem_singleton x)
  have nQ : Tendsto (fun k => aax (data k).1.jd x) atTop
      (𝓝 (aax (G.adP aVS P t).jd x)) := by
    apply (G.lQm aVS P ht x).congr'
    filter_upwards [hsource] with k hk
    exact (z4 k hk).1.symm
  have hnorm := aO.kIJ
    (fun k => (data k).2) (G.dED aVS P t) x
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    nQ.fst_nhds nQ.snd_nhds.fst_nhds nQ.snd_nhds.snd_nhds
  apply le_of_tendsto hnorm
  filter_upwards [hsource] with k hk
  exact (z4 k hk).2
theorem jQw (P : kD.{0})
    {t : ℝ} (ht : t ∈ Ico 0 A.time) (x : cZ) :
    |((G.cB0 aVS P).connection t).iQ x| ≤ A.apC 0 := by
  have hn : 0 ≤ ((G.cB0 aVS P).connection t).iQ x :=
    Real.sqrt_nonneg _
  rw [abs_of_nonneg hn]
  exact G.lQk aVS P ht x
end PoincareMT.nD.bGf
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 8
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD.bAX
variable {g0 : k5} {A : brj g0}
  (G : bAX A)
theorem lP6 (P : kD.{0})
    {t : ℝ} (ht : t ∈ Ico 0 A.time) (x v : cZ) :
    Real.exp (-6 * A.apC 0 * t) * g0.metric.inner x v v ≤
        (G.adP P t).inner x v v ∧
      (G.adP P t).inner x v v ≤
        Real.exp (6 * A.apC 0 * t) * g0.metric.inner x v v := by
  by_cases hzero : t = 0
  · subst t
    simp [G.isW]
  · have htpos : t ∈ Ioo 0 A.time := ⟨lt_of_le_of_ne ht.1 (Ne.symm hzero), ht.2⟩
    have heq := congrArg (fun B => B x v v) (G.ebN P t)
    dsimp only at heq
    rw [G.ebL htpos] at heq
    change (G.adP P t).inner x v v = G.coefficients (t, x) v v at heq
    rw [heq]
    exact G.dqc P htpos x v
theorem lP7 (P : kD.{0})
    {t : ℝ} (ht : t ∈ Ico 0 A.time) (x v : cZ) :
    g0.metric.cV x v ≤
      Real.exp (3 * A.apC 0 * t) * (G.adP P t).cV x v := by
  have h := mul_le_mul_of_nonneg_left (G.lP6 P ht x v).1
    (Real.exp_nonneg (6 * A.apC 0 * t))
  have hcancel : Real.exp (6 * A.apC 0 * t) *
      Real.exp (-6 * A.apC 0 * t) = 1 := by
    rw [← Real.exp_add, show 6 * A.apC 0 * t +
      -6 * A.apC 0 * t = 0 by ring, Real.exp_zero]
  have d7 : g0.metric.inner x v v ≤ Real.exp (6 * A.apC 0 * t) *
      (G.adP P t).inner x v v := by
    simpa only [← mul_assoc, hcancel, one_mul] using h
  have hexp : Real.exp (6 * A.apC 0 * t) =
      Real.exp (3 * A.apC 0 * t) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  have yT := Real.sqrt_le_sqrt d7
  rw [hexp, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_nonneg _)] at yT
  exact yT
theorem lP8 (P : kD.{0})
    {t : ℝ} (ht : t ∈ Ico 0 A.time) : mC ((G.cB0 P).metric t) := by
  exact RiemannianMetric.jPT
    g0.metric (G.adP P t) 0 g0.complete (Real.exp_pos _)
    (G.lP7 P ht)
end PoincareMT.nD.bAX
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff
namespace PoincareMT.nD
theorem jQt (k : ℕ) : (3 : ℝ) ≤ (k : ℝ) + 5 := by
  linarith [Nat.cast_nonneg (α := ℝ) k]
abbrev wZ6 (g0 : k5) (k : ℕ) :=
  dqe g0.s9 (jQt k)
namespace byP
variable {g0 : k5} {F : ao0 g0} {S : ℝ}
  (L : byP F S) (P : byI)
  (E0 : aHV g0) {B : ℝ} (hS : 0 < S) (hSF : S ≤ F.lifetime) (hB : 0 < B)
  (kL : ∀ t ∈ Ico 0 S, ∀ x : cZ,
    (F.flow.connection t).iQ x ≤ B)
theorem lQf (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ) (hR : 3 ≤ R),
      ∀ D : aO (fVZ g0.s9
        (L.metric P.curvature E0 hS hSF hB kL) hR),
      ∀ q : dqe g0.s9 hR, D.aah m q ≤ C := by
  obtain ⟨C, hC, hbound⟩ := L.wZ7
    P.curvature E0 hS hSF hB kL m
  refine ⟨C, hC, fun R hR D q => ?_⟩
  let h := L.metric P.curvature E0 hS hSF hB kL
  let Dh := (dc1 g0.s9 h R).a6k
  exact wZ8 g0.s9 h hR Dh m (hbound R Dh) D q
theorem wZ9 (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ) (hR : 3 ≤ R),
      ∀ D : aO (fVZ g0.s9
        (L.metric P.curvature E0 hS hSF hB kL) hR),
      ∀ j ≤ k, ∀ q : dqe g0.s9 hR, D.aah j q ≤ C := by
  induction k with
  | zero =>
      obtain ⟨C, hC, hb⟩ := L.lQf P E0 hS hSF hB kL 0
      refine ⟨C, hC, fun R hR D j hj q => ?_⟩
      have hj0 : j = 0 := by omega
      subst j
      exact hb R hR D q
  | succ k ih =>
      obtain ⟨C, hC, hb⟩ := ih
      obtain ⟨A, hA, ha⟩ := L.lQf P E0 hS hSF hB kL (k + 1)
      refine ⟨max C A, le_max_of_le_left hC, fun R hR D j hj q => ?_⟩
      by_cases hjk : j ≤ k
      · exact (hb R hR D j hjk q).trans (le_max_left _ _)
      · have hjs : j = k + 1 := by omega
        subst j
        exact (ha R hR D q).trans (le_max_right _ _)
theorem w0a :
    ∃ τ K : ℝ, 0 < τ ∧ 0 < K ∧ ∀ (R : ℝ) (hR : 3 ≤ R),
      ∃ H : bY 3 (dqe g0.s9 hR) (Icc 0 τ),
        H.metric 0 = fVZ g0.s9
          (L.metric P.curvature E0 hS hSF hB kL) hR ∧
        ∀ t ∈ Icc 0 τ, ∀ q : dqe g0.s9 hR,
          (H.connection t).iQ q ≤ K := by
  obtain ⟨A, hA, hbound⟩ := L.lQf P E0 hS hSF hB kL 0
  let C := A + 1
  have hC : 0 < C := by dsimp [C]; linarith
  let τ : ℝ := 1 / (23328 * C)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have cQ : 16 * (3 : ℝ) ^ 6 * C * τ ≤ 1 / 2 := by
    have aYC : C ≠ 0 := ne_of_gt hC
    dsimp [τ]
    norm_num
    field_simp
    nlinarith
  refine ⟨τ, 2 * C, hτ, by positivity, fun R hR => ?_⟩
  let h := fVZ g0.s9 (L.metric P.curvature E0 hS hSF hB kL) hR
  obtain ⟨D⟩ := ctC h
  obtain ⟨H, hH, hnorm⟩ := pwL
    (P.dpJ 3 (dqe g0.s9 hR)) h D hC hτ cQ (fun q => by
      rw [← D.aXU]
      exact (hbound R hR D q).trans (by dsimp [C]; linarith))
  exact ⟨H, hH, hnorm⟩
theorem w0b {T K : ℝ} (hT : 0 < T) (hK : 0 < K) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ) (hR : 3 ≤ R)
      (H : bY 3 (dqe g0.s9 hR) (Icc 0 T)),
      H.metric 0 = fVZ g0.s9
        (L.metric P.curvature E0 hS hSF hB kL) hR →
      (∀ t ∈ Icc 0 T, ∀ q : dqe g0.s9 hR,
        (H.connection t).iQ q ≤ K) →
      ∀ t ∈ Icc 0 T, ∀ q : dqe g0.s9 hR,
        (H.connection t).aah k q ≤ C := by
  obtain ⟨A, _hA, hA⟩ := L.wZ9 P E0 hS hSF hB kL k
  have hKA : 0 < max K A := hK.trans_le (le_max_left _ _)
  obtain ⟨C, hC, hest⟩ := pu4 P.curvature 3 k hKA hT
  refine ⟨C, hC, fun R hR H hH kq => ?_⟩
  apply hest (dqe g0.s9 hR) H
  · exact fun t ht q => (kq t ht q).trans (le_max_left _ _)
  · have oC : ∀ D : aO (H.metric 0), ∀ j ≤ k,
        ∀ q : dqe g0.s9 hR, D.aah j q ≤ A := by
      rw [hH]
      exact hA R hR
    exact fun j hj q => (oC (H.connection 0) j hj q).trans (le_max_right _ _)
theorem wZO :
    Nonempty (brk (L.metric P.curvature E0 hS hSF hB kL)
      (wZ6 g0)) := by
  classical
  obtain ⟨T, K, hT, hK, is0⟩ := L.w0a P E0 hS hSF hB kL
  choose H oC kq using fun k : ℕ => is0 ((k : ℝ) + 5) (jQt k)
  choose C hC hderiv using fun m =>
    L.w0b P E0 hS hSF hB kL hT hK m
  refine ⟨{
    time := T
    af7 := hT
    flow := H
    source := fun k => bjs g0.s9 (((k : ℝ) + 5) - 1)
    dEA := fun k => bMA _ (by linarith [Nat.cast_nonneg (α := ℝ) k])
    chart := fun k => jQu g0.s9 (jQt k) false
    a4n := fun k => w0d _ _ _
    is3 := fun k x hx => w0e _ _ _ hx
    pwS := ?_
    ewA := ?_
    apC := C
    bound_pos := hC
    fV0 := fun m k => hderiv m ((k : ℝ) + 5) (jQt k)
      (H k) (oC k) (kq k) }⟩
  · intro k x hx
    rw [oC k]
    exact w0f _ _ _ _ hx
  · intro K hK
    have heq (k : ℕ) : ((k : ℝ) + 5) - 1 = (k : ℝ) + 4 := by ring
    simpa only [heq] using w0g g0.s9 hK
end byP
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open Set
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.nD
open aDt
theorem wQk
    {n dH dA dS : ℕ}
    (qH : FH n ≃L[ℝ] EuclideanSpace ℝ (Fin dH))
    (qA : FA n ≃L[ℝ] EuclideanSpace ℝ (Fin dA))
    (qS : FS n ≃L[ℝ] EuclideanSpace ℝ (Fin dS))
    {a : ℝ} (ha : 0 < a) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : Set (V n)) (hU : IsOpen U) (hNE : Nonempty U),
      letI := hNE
      letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
      letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
      ∀ {J J' : Set ℝ} (F : bY n U J) (F' : bY n U J')
        (R R' : ℝ → U → FS n),
        (∀ t x u v w, R t x u v w = (F.connection t).curvature x u v w) →
        (∀ t x u v w, R' t x u v w = (F'.connection t).curvature x u v w) →
        ∀ p : U,
          let r := (extChartAt (𝓡 n) p).symm
          let H : ℝ × V n → FH n := fun z =>
            (F.metric z.1).inner (r z.2) - (F'.metric z.1).inner (r z.2)
          let A : ℝ × V n → FA n := fun z => CovariantDerivative.difference
            (F.connection z.1).connection (F'.connection z.1).connection (r z.2)
          let S := fun z : ℝ × V n => R z.1 (r z.2) - R' z.1 (r z.2)
          ∀ t ∈ interior (J ∩ J'), ∀ x ∈ U,
            let B0 := (F.metric t).c7 r
            let B1 := (F'.metric t).c7 r
            (∀ j ≤ 3, ‖iteratedFDeriv ℝ j B0 x‖ ≤ M) →
            (∀ j ≤ 3, ‖iteratedFDeriv ℝ j B1 x‖ ≤ M) →
            (∀ v, a * ‖v‖ ^ 2 ≤ B0 x v v) →
            (∀ v, a * ‖v‖ ^ 2 ≤ B1 x v v) →
            ∀ ε : ℝ, 0 < ε →
              (∑ alpha : Fin dA, 2 * qA (A (t, x)) alpha *
                fderiv ℝ (fun z => qA (A z) alpha) (t, x) (1, 0)) ≤
                ε * (∑ beta : Fin dS × Fin n,
                  (fderiv ℝ (fun y => qS (S (t, y)) beta.1) x
                    (EuclideanSpace.single beta.2 1)) ^ 2) +
                  (C / ε + C) * ((∑ j, qH (H (t, x)) j ^ 2) +
                    (∑ j, qA (A (t, x)) j ^ 2) + (∑ j, qS (S (t, x)) j ^ 2)) := by
  obtain ⟨C, hC, hbound⟩ := wQl qH qA qS ha M
  refine ⟨C, hC, ?_⟩
  intro U hU hNE
  let := hNE
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro J J' F F' R R' hR hR' p r H A S t ht x hx B0 B1 hj0 hj1 he0 he1 ε hε
  have ht0 : t ∈ interior J := interior_mono inter_subset_left ht
  have ht1 : t ∈ interior J' := interior_mono inter_subset_right ht
  have hr : r x = (⟨x, hx⟩ : U) := flO hU p ⟨x, hx⟩
  have d7 : B0 x - B1 x = H (t, x) := by
    dsimp only [H, B0, B1, r]
    rw [gFz U hU (F.metric t) p x hx,
      gFz U hU (F'.metric t) p x hx]
  have hAc : ContDiffOn (F := FA n) ℝ ∞ A ((J ∩ J') ×ˢ U) :=
    lND U hU qA F F' p
  have hderiv (alpha : Fin dA) :
      deriv (fun s => qA (A (s, x)) alpha) t =
        fderiv ℝ (fun z => qA (A z) alpha) (t, x) (1, 0) := by
    have hc : ContDiffOn ℝ ∞ (fun z => qA (A z) alpha)
        ((interior (J ∩ J')) ×ˢ U) :=
      ((EuclideanSpace.proj alpha : EuclideanSpace ℝ (Fin dA) →L[ℝ] ℝ).contDiff.comp_contDiffOn
        (qA.contDiff.comp_contDiffOn hAc)).mono (Set.prod_mono interior_subset subset_rfl)
    have hd := (hc.differentiableOn (by simp) (t, x) ⟨ht, hx⟩).differentiableAt
      ((isOpen_interior.prod hU).mem_nhds ⟨ht, hx⟩)
    have hs : HasDerivAt (fun s => qA (A (s, x)) alpha)
        (fderiv ℝ (fun z => qA (A z) alpha) (t, x) (1, 0)) t := by
      simpa using! (hd.hasFDerivAt.comp t
        ((hasDerivAt_id t).hasFDerivAt.prodMk (hasDerivAt_const t x).hasFDerivAt)).hasDerivAt
    exact hs.deriv
  have hb := hbound U hU hNE F F' R R' hR hR' t ht0 ht1 p ⟨x, hx⟩
    hj0 hj1 he0 he1 ε hε
  have wQm (s : ℝ) : CovariantDerivative.difference
      (F.connection s).connection (F'.connection s).connection (⟨x, hx⟩ : U) = A (s, x) := by
    dsimp only [A]
    rw [hr]
  simpa only [wQm, ← d7, hderiv] using hb
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
private local instance {J : Set ℝ} {L : akC.{u} J} :
    Qb L.carrier.carrier := L.carrier.topologicalSpace
private local instance {J : Set ℝ} {L : akC.{u} J} :
    Qd E₃ L.carrier.carrier := L.carrier.chartedSpace
private local instance {J : Set ℝ} {L : akC.{u} J} :
    Qe (𝓡 3) ∞ L.carrier.carrier := L.carrier.isManifold
variable {M : Type u} [Qb M]
  [Qd E₃ M] [Qe (𝓡 3) ∞ M]
  [T3Space M] [Qn M] [Qp M] [SecondCountableTopology M]
  {I : mO} {F : bY 3 M I.domain}
  (R : asF F.metric I)
local notation "G" => aza (I := I) (F := F) R
theorem psx
    (p : ℕ → (G).point) (hp : ∀ k, 0 < (G).scalar (p k))
    (hd : Tendsto (fun k => (G).scalar (p k)) atTop atTop) {J : Set ℝ}
    (C : ab9 (bo4 (G) p hp hd) J)
    (hJ : UniqueDiffOn ℝ J) (N : d9 (C.limit.flow.metric 0))
    (m : ℕ) (hm : m + 1 ≤ Nat.floor N.epsilon⁻¹)
    {K : Set C.limit.rS.carrier} (hK : IsCompact K) (hNK : N.carrier ⊆ K)
    (tau : ℝ) (kB : 0 < tau)
    (hold : ∀ (q : aZ) (s : ℝ), s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
      ∀ j ≤ m, ∀ a b : Fin 3,
        ‖iteratedFDeriv ℝ j (fun y =>
          vh (fun z v w => N.scale⁻¹ ^ 2 *
            oP (C.limit.flow.metric 0) N.cO z v w)
              (chartAt E₂ q) y a b - ab6 0 (chartAt E₂ q) y a b) (0, s)‖ ≤
                tau / 2) :
    ∀ᶠ k : ℕ in atTop, K ⊆ C.exhaustion.space k ∧
      let h := M13.ado (F.metric (p (C.subsequence k)).1)
        ((G).scalar (p (C.subsequence k))) (hp (C.subsequence k))
      let B : abl := fun z v w => N.scale⁻¹ ^ 2 *
        oP h (dpY R p hp hd C k ∘ N.cO) z v w
      akJ N.epsilon B ∧
      ∀ (q : aZ) (s : ℝ), s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
      ∀ j ≤ m, ∀ a b : Fin 3,
        ‖iteratedFDeriv ℝ j (fun y => vh B
          (chartAt E₂ q) y a b - ab6 0 (chartAt E₂ q) y a b) (0, s)‖ ≤ tau := by
  filter_upwards [wP2
    R p hp hd C hJ N m hm hK hNK tau kB hold] with k hk
  let h : RiemannianMetric 3 M := M13.ado (F.metric (p (C.subsequence k)).1)
    ((G).scalar (p (C.subsequence k))) (hp (C.subsequence k))
  let A : abl := fun z v w => N.scale⁻¹ ^ 2 *
    avJ (C.embedding k) N.cO 0 z v w
  let B : abl := fun z v w => N.scale⁻¹ ^ 2 *
    oP h (dpY R p hp hd C k ∘ N.cO) z v w
  have heq : ∀ z : e8, z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
      ∀ v w : aiK z, A z v w = B z v w := by
    intro z hz v w
    have jU := (N.acz.contMDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hz⟩)).mdifferentiableAt
        (by simp)
    exact congrArg (fun r : ℝ => N.scale⁻¹ ^ 2 * r)
      (wO4 R p hp hd C k jU
        (hk.1 (hNK (N.a4z hz))) v w).symm
  refine ⟨hk.1, hk.2.1.congr_cylinder heq, ?_⟩
  intro q s hs j hj a b
  have hcoeff : (fun y => vh A (chartAt E₂ q) y a b -
      ab6 0 (chartAt E₂ q) y a b) =ᶠ[𝓝 (0, s)]
        (fun y => vh B (chartAt E₂ q) y a b -
          ab6 0 (chartAt E₂ q) y a b) := by
    filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds
      (show (0, s) ∈ (univ : Set E₂) ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ from
        ⟨mem_univ _, hs⟩)] with y hy
    exact congrArg (fun r => r - ab6 0 (chartAt E₂ q) y a b)
      (heq ((chartAt E₂ q).symm y.1, y.2) hy.2 _ _)
  rw [← (hcoeff.iteratedFDeriv ℝ j).self_of_nhds]
  exact hk.2.2 q s hs j hj a b
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem flA
    {n : ℕ} {T' T : ℝ}
    (H : axa n T' T) :
    Nonempty (b17 H) := by
  exact wWu H aXQ.{0}
end PoincareMT
end
section
set_option maxSynthPendingDepth 8
open Set MeasureTheory
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.nD
open aDt
theorem wZh
    {g : RiemannianMetric 3 cZ} (e : ahQ g)
    {dH dA dS : ℕ} (qH : FH 3 ≃L[ℝ] EuclideanSpace ℝ (Fin dH))
    (qA : FA 3 ≃L[ℝ] EuclideanSpace ℝ (Fin dA))
    (qS : FS 3 ≃L[ℝ] EuclideanSpace ℝ (Fin dS)) :
    letI := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
      (I := 𝓡 3) (n := ∞)
    letI : MeasurableSpace cZ := borel _
    letI : BorelSpace cZ := ⟨rfl⟩
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {J J' : Set ℝ}
      (F : bY 3 cZ J) (F' : bY 3 cZ J')
      (p : aoG e) {t : ℝ}, t ∈ J ∩ J' →
      let dc := b6O qH qA qS (F.connection t) (F'.connection t)
      let rho := fun j : ℕ => bP1
        (aoG e) (aj6 e) qH qA qS
        (bhG e F j (by have := Nat.cast_nonneg (α := ℝ) j; linarith))
        (bhG e F' j (by have := Nat.cast_nonneg (α := ℝ) j; linarith)) p t
      let B := (∫ x, c2G e x ^ 2 * dc x) +
        (∫ x, aSU e x ^ 2 * rho 0 x) +
        (∫ x, aSU e x ^ 2 * rho 1 x)
      (∫ x in tsupport (c2G e), dc x) ≤ C * B ∧
        (∫ x in tsupport (aSU e), rho 0 x) ≤ C * B := by
  let := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓡 3) (n := ∞)
  let : MeasurableSpace cZ := borel _
  let : BorelSpace cZ := ⟨rfl⟩
  obtain ⟨Cb, hCb, sW⟩ := wZu e qH qA qS
  obtain ⟨D, hD, acM⟩ := pwC e qH qA qS 0 (by norm_num)
    (bXN e).1 (cBY e)
  let C := max Cb (D * Cb)
  refine ⟨C, hCb.trans (le_max_left _ _), ?_⟩
  intro J J' F F' p t ht dc rho B
  have hc : Continuous dc := lON qH qA qS F F' ht
  have hd0 (x) : 0 ≤ dc x := fVA qH qA qS _ _ x
  have hr0 (j : ℕ) (x : cZ) : 0 ≤ rho j x :=
    flS _ _ qH qA qS _ _ p t x
  have hB : 0 ≤ B := add_nonneg
    (add_nonneg (integral_nonneg (fun x => mul_nonneg (sq_nonneg _) (hd0 x)))
      (integral_nonneg (fun x => mul_nonneg (sq_nonneg _) (hr0 0 x))))
    (integral_nonneg (fun x => mul_nonneg (sq_nonneg _) (hr0 1 x)))
  have hci : IntegrableOn dc {x | ax0 e x ≤ 6} :=
    ContinuousOn.integrableOn_compact (dT2 e 6) hc.continuousOn
  have hb : (∫ x in {x | ax0 e x ≤ 6}, dc x) ≤ Cb * B := sW F F' p ht
  have wZA : tsupport (aSU e) ⊆ {x | ax0 e x ≤ 6} := by
    intro x hx
    have hh := (jQm e hx).2
    change ax0 e x ≤ 6
    linarith
  constructor
  · exact ((setIntegral_mono_set hci (Filter.Eventually.of_forall hd0)
      (Filter.Eventually.of_forall (pwq e))).trans hb).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hB)
  · have hec : ContinuousOn (rho 0) (aoG e) :=
      fVp _ _ qH qA qS _ _ p ht
    have hei : IntegrableOn (rho 0) (tsupport (aSU e)) :=
      ContinuousOn.integrableOn_compact (bXN e).1
        (hec.mono (cBY e))
    have hdi : IntegrableOn dc (tsupport (aSU e)) :=
      ContinuousOn.integrableOn_compact (bXN e).1 hc.continuousOn
    have hpoint (x) (hx : x ∈ tsupport (aSU e)) : rho 0 x ≤ D * dc x := by
      have hh := (acM F F' p t x hx).1
      simpa only [rho, Nat.cast_zero, jQo e
        (cBY e hx)] using hh
    calc
      _ ≤ ∫ x in tsupport (aSU e), D * dc x :=
        setIntegral_mono_on hei (hdi.const_mul D) (isClosed_tsupport _).measurableSet hpoint
      _ = D * ∫ x in tsupport (aSU e), dc x := integral_const_mul _ _
      _ ≤ D * ∫ x in {x | ax0 e x ≤ 6}, dc x :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_set hci
          (Filter.Eventually.of_forall hd0) (Filter.Eventually.of_forall wZA)) hD
      _ ≤ D * (Cb * B) := mul_le_mul_of_nonneg_left hb hD
      _ = (D * Cb) * B := by ring
      _ ≤ C * B := mul_le_mul_of_nonneg_right (le_max_right _ _) hB
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open Set MeasureTheory
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.nD
open aDt
theorem wZi
    {g : RiemannianMetric 3 cZ} (e : ahQ g)
    {dH dA dS : ℕ} (qH : FH 3 ≃L[ℝ] EuclideanSpace ℝ (Fin dH))
    (qA : FA 3 ≃L[ℝ] EuclideanSpace ℝ (Fin dA))
    (qS : FS 3 ≃L[ℝ] EuclideanSpace ℝ (Fin dS)) :
    letI := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
      (I := 𝓡 3) (n := ∞)
    letI : MeasurableSpace cZ := borel _
    letI : BorelSpace cZ := ⟨rfl⟩
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {J J' : Set ℝ}
      (F : bY 3 cZ J) (F' : bY 3 cZ J')
      (p : aoG e) {t : ℝ}, t ∈ J ∩ J' →
      let rho := fun j : ℕ => bP1
        (aoG e) (aj6 e) qH qA qS
        (bhG e F j (by have := Nat.cast_nonneg (α := ℝ) j; linarith))
        (bhG e F' j (by have := Nat.cast_nonneg (α := ℝ) j; linarith)) p t
      ∀ j : ℕ, (∫ x in tsupport (aSU e), rho (j + 1) x) ≤
        C * ((∫ x, aSU e x ^ 2 * rho j x) +
          (∫ x, aSU e x ^ 2 * rho (j + 1) x) +
          (∫ x, aSU e x ^ 2 * rho (j + 2) x)) := by
  let := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓡 3) (n := ∞)
  let : MeasurableSpace cZ := borel _
  let : BorelSpace cZ := ⟨rfl⟩
  obtain ⟨C, hC, acM⟩ := pvj e qH qA qS
  refine ⟨C, hC, ?_⟩
  intro J J' F F' p t ht
  have hj (j : ℕ) : -3 < (j : ℝ) := by have := Nat.cast_nonneg (α := ℝ) j; linarith
  apply acM (fun j => bhG e F j (hj j))
    (fun j => bhG e F' j (hj j)) p ht
  · intro i j r hr hij x hx u v
    have hrpos : -3 < r := by rcases hr with rfl | rfl | rfl <;> norm_num
    have hrs : -3 < r + (j : ℝ) := by rw [← hij]; exact hj i
    simpa only [← hij] using lPb e F p r hrpos j (hj j) hrs t x hx u v
  · intro i j r hr hij x hx u v
    have hrpos : -3 < r := by rcases hr with rfl | rfl | rfl <;> norm_num
    have hrs : -3 < r + (j : ℝ) := by rw [← hij]; exact hj i
    simpa only [← hij] using lPb e F' p r hrpos j (hj j) hrs t x hx u v
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
open aDt
variable {g : RiemannianMetric 3 cZ} (e : ahQ g)
  {dH dA dS : ℕ} (qH : FH 3 ≃L[ℝ] Qa ℝ (Fin dH))
  (qA : FA 3 ≃L[ℝ] Qa ℝ (Fin dA))
  (qS : FS 3 ≃L[ℝ] Qa ℝ (Fin dS))
  {J J' : Set ℝ} (F : bY 3 cZ J)
  (F' : bY 3 cZ J') (p : aoG e)
theorem wZd {t : ℝ} (h : F.metric t = F'.metric t)
    (i : ℕ) : ebK e qH qA qS F F' p i t = 0 := by
  let := (isOpen_univ : IsOpen (univ : Set (V 3))).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (isOpen_univ : IsOpen (univ : Set (V 3))).isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓡 3) (n := ∞)
  let := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓡 3) (n := ∞)
  cases i with
  | zero =>
    apply lNK _ _ qH qA qS _ _ _ _ t
    apply Bundle.ContMDiffRiemannianMetric.fVP
    intro x
    rw [gFT, gFT, h]
  | succ j =>
    apply lNK _ _ qH qA qS _ _ _ _ t
    apply Bundle.ContMDiffRiemannianMetric.fVP
    intro x
    rw [ewv, ewv, h]
theorem wZe {t : ℝ} (ht : t ∈ J ∩ J')
    (hz : ∀ i, ebK e qH qA qS F F' p i t = 0) :
    F.metric t = F'.metric t := by
  let := (isOpen_univ : IsOpen (univ : Set (V 3))).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (isOpen_univ : IsOpen (univ : Set (V 3))).isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓡 3) (n := ∞)
  let := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓡 3) (n := ∞)
  apply Bundle.ContMDiffRiemannianMetric.fVP
  intro x
  rcases wY4 e x with hc | ⟨j, hj⟩
  · have hh := ptf univ isOpen_univ qH qA qS
      (c2D e).2.continuous (bXN e).2
      (subset_univ _) (b6Q F) (b6Q F') ⟨0, mem_univ _⟩
      ht (hz 0) ⟨x, mem_univ _⟩ (by simpa only [hc] using one_ne_zero)
    simpa only [gFT] using hh
  · have hx : x ∈ tsupport (fVU e j) :=
      subset_tsupport _ (by simpa only [Function.mem_support, hj] using one_ne_zero)
    obtain ⟨y, hy, hyx, j8⟩ := wY3 e j hx
    subst x
    have hs : -3 < (j : ℝ) := by have := Nat.cast_nonneg (α := ℝ) j; linarith
    have hh := ptf
      (aoG e) (aj6 e) qH qA qS
      (c2D e).1.continuous (bXN e).1
      (cBY e)
      (bhG e F j hs) (bhG e F' j hs) p ht (hz (j + 1))
      ⟨y, hy⟩ (by simpa only [j8, hj] using one_ne_zero)
    rw [ewv, ewv] at hh
    obtain ⟨L, hL⟩ := fU6 e hs hy
    ext u v
    have heq := congrArg (fun B : FH 3 => B (L.symm u) (L.symm v)) hh
    change (F.metric t).inner (amH e j y)
      (mfderiv (𝓡 3) (𝓡 3) (amH e j) y (L.symm u))
      (mfderiv (𝓡 3) (𝓡 3) (amH e j) y (L.symm v)) =
      (F'.metric t).inner (amH e j y)
      (mfderiv (𝓡 3) (𝓡 3) (amH e j) y (L.symm u))
      (mfderiv (𝓡 3) (𝓡 3) (amH e j) y (L.symm v)) at heq
    rw [← hL] at heq
    simpa only [ContinuousLinearEquiv.coe_coe, L.apply_symm_apply] using heq
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH.a6X
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {F : kW.{u}} {C : l5.{u}}
  {origin scale : ℝ} {I : Set ℝ} {U : Set C.carrier}
  {e : rJ F C origin scale I U}
  {f : Qw (𝓡 3) (𝓡 3) E C.carrier ∞}
theorem scalar_eq (G : a6X e f) (hU : IsOpen U) (hmap : f.target ⊆ U)
    (s : ℝ) (hs : s ∈ I) (x : (⟨f.target, f.open_target⟩ : Opens C.carrier)) :
    (G.flow.connection s).aF x =
      (F.connection (origin + s / scale)).aF (a4x e f s hs x) /
        scale := by
  have h := lLy (G.flow.connection s) (F.connection (origin + s / scale))
    isOpen_univ (fUO e f hmap s hs).contMDiffOn
    (fun y _ => jOE e hU f hmap s hs y)
    (inv_pos.mpr e.iO) (fun y _ => G.iql s hs y) (mem_univ x)
  rw [div_inv_eq_mul] at h
  exact (eq_div_iff e.iO.ne').mpr h.symm
theorem dyg
    (G : a6X e f) (hU : IsOpen U) (hmap : f.target ⊆ U)
    (s : ℝ) (hs : s ∈ I) (x : (⟨f.target, f.open_target⟩ : Opens C.carrier)) :
    (G.flow.connection s).iQ x =
      (F.connection (origin + s / scale)).iQ
        (a4x e f s hs x) / scale := by
  have h := gFa
    (G.flow.connection s) (F.connection (origin + s / scale))
    isOpen_univ (fUO e f hmap s hs).contMDiffOn
    (fun y _ => jOE e hU f hmap s hs y)
    (inv_pos.mpr e.iO) (fun y _ => G.iql s hs y) (mem_univ x)
  rw [div_inv_eq_mul] at h
  exact (eq_div_iff e.iO.ne').mpr h.symm
theorem jOF
    (P : aqZ.{u}) (G : a6X e f)
    (hU : IsOpen U) (hmap : f.target ⊆ U) (s : ℝ) (hs : s ∈ I)
    (x : (⟨f.target, f.open_target⟩ : Opens C.carrier)) :
    (G.flow.connection s).laplacian (G.flow.connection s).aF x +
        2 * (G.flow.connection s).z6 x =
      ((F.connection (origin + s / scale)).laplacian
          (F.connection (origin + s / scale)).aF (a4x e f s hs x) +
        2 * (F.connection (origin + s / scale)).z6 (a4x e f s hs x)) /
          scale ^ 2 := by
  have h := wHn
    (G.flow.connection s) (F.connection (origin + s / scale))
    isOpen_univ (fUO e f hmap s hs).contMDiffOn
    (fun y _ => jOE e hU f hmap s hs y)
    (inv_pos.mpr e.iO) (fun y _ => G.iql s hs y) (mem_univ x)
    (flo P (G.flow.connection s))
    (flo P (F.connection (origin + s / scale)) _)
  rw [inv_pow, div_inv_eq_mul] at h
  exact (eq_div_iff (sq_pos_of_pos e.iO).ne').mpr h.symm
theorem pqB
    (P : aqZ.{u}) (G : a6X e f)
    (hU : IsOpen U) (hmap : f.target ⊆ U) (s : ℝ) (hs : s ∈ I)
    (x : (⟨f.target, f.open_target⟩ : Opens C.carrier)) {L : ℝ}
    (hbound : |(F.connection (origin + s / scale)).laplacian
        (F.connection (origin + s / scale)).aF (a4x e f s hs x) +
      2 * (F.connection (origin + s / scale)).z6 (a4x e f s hs x)| ≤
        L * (F.connection (origin + s / scale)).aF
          (a4x e f s hs x) ^ 2) :
    |(G.flow.connection s).laplacian (G.flow.connection s).aF x +
      2 * (G.flow.connection s).z6 x| ≤
        L * (G.flow.connection s).aF x ^ 2 := by
  rw [jOF P G hU hmap s hs x, abs_div, abs_of_nonneg (sq_nonneg scale),
    G.scalar_eq hU hmap s hs x, div_pow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hbound (sq_nonneg scale)
theorem wJ8
    (G : a6X e f) (hU : IsOpen U) (hmap : f.target ⊆ U)
    (s : ℝ) (hs : s ∈ I) (x : (⟨f.target, f.open_target⟩ : Opens C.carrier)) (K : ℝ)
    (u v : Qf (𝓡 3) x)
    (horth : aO.afl (G.flow.metric s) x u v)
    (aby : (G.flow.connection s).oH x u v <
      K⁻¹ * (G.flow.connection s).aF x) :
    ∃ p q : Qf (𝓡 3) (a4x e f s hs x),
      aO.afl (F.metric (origin + s / scale))
        (a4x e f s hs x) p q ∧
      (F.connection (origin + s / scale)).oH
          (a4x e f s hs x) p q <
        K⁻¹ * (F.connection (origin + s / scale)).aF
          (a4x e f s hs x) :=
  wJ9
    (G.flow.connection s) (F.connection (origin + s / scale))
    isOpen_univ (fUO e f hmap s hs).contMDiffOn
    (fun y _ => jOE e hU f hmap s hs y)
    (inv_pos.mpr e.iO) (fun y _ => G.iql s hs y) (mem_univ x)
    K u v horth aby
theorem pqC
    (P : aqZ.{u}) (G : a6X e f)
    (hU : IsOpen U) (hmap : f.target ⊆ U) (hconnected : IsPreconnected f.target)
    (s : ℝ) (hs : s ∈ I) (x : (⟨f.target, f.open_target⟩ : Opens C.carrier)) (K : ℝ)
    (u v : Qf (𝓡 3) x)
    (horth : aO.afl (G.flow.metric s) x u v)
    (aby : (G.flow.connection s).oH x u v <
      K⁻¹ * (G.flow.connection s).aF x)
    (y : (⟨f.target, f.open_target⟩ : Opens C.carrier)) :
    ¬ ∃ N : aBD (F.metric (origin + s / scale))
      (F.connection (origin + s / scale)) K, a4x e f s hs y ∈ N.carrier := by
  obtain ⟨p, q, cyR, fTE⟩ := G.wJ8 hU hmap s hs x K u v horth aby
  exact wKa
    (hconnected.image (e.forward s hs) ((e.aa6 s hs).continuousOn.mono hmap))
    (flo P (F.connection (origin + s / scale))).continuous
    (mem_image_of_mem _ x.2) p q cyR fTE.le (mem_image_of_mem _ y.2)
end PoincareMT.rH.a6X
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
local notation "E" => cZ
local notation "V" => E →L[ℝ] E →L[ℝ] ℝ
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {F : kW.{u}} {C : l5.{u}}
  {origin scale : ℝ} {I : Set ℝ} {U : Set C.carrier}
  {e : rJ F C origin scale I U}
  {f : Qw (𝓡 3) (𝓡 3) E C.carrier ∞}
theorem a6X.lL6
    (G : a6X e f) (hmap : f.target ⊆ U)
    (p : (⟨f.target, f.open_target⟩ : Opens C.carrier))
    (s : ℝ) (hs : s ∈ I) {x : E} (hx : x ∈ f.source) (v w : E) :
    (G.flow.metric s).c7 (atK f p) x v w =
      e.abL s hs (f x) (mfderiv (𝓡 3) (𝓡 3) f x v)
        (mfderiv (𝓡 3) (𝓡 3) f x w) := by
  let g := aEY (F.metric (origin + s / scale)) scale e.iO
  have heq : e.forward s hs ∘ f =ᶠ[nhds x]
      a4x e f s hs ∘ atK f p := by
    filter_upwards [f.open_source.mem_nhds hx] with y hy
    change e.forward s hs (f y) = e.forward s hs (atK f p y).1
    rw [cBQ f p hy]
  have hcoeff := fUR (G.flow.metric s) g
    ((fUO e f hmap s hs).mdifferentiable (by simp) _)
    (((ebk f p).contMDiffAt
      (f.open_source.mem_nhds hx)).mdifferentiableAt (by simp)) heq
    (fun a b => (G.iqk s hs (atK f p x) a b).symm)
  have hnorm : (G.flow.metric s).c7 (atK f p) x v w =
      scale * dcS e f s hs x v w := by
    exact congrArg (fun B : V => B v w) hcoeff.symm
  rw [hnorm]
  have hdf := (f.contMDiffOn.contMDiffAt (f.open_source.mem_nhds hx)).mdifferentiableAt
    (by simp)
  have hde := (((e.aa6 s hs).mono hmap).contMDiffAt
    (f.open_target.mem_nhds (f.map_source hx))).mdifferentiableAt (by simp)
  change scale * (F.metric (origin + s / scale)).inner ((e.forward s hs ∘ f) x)
    (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs ∘ f) x v)
    (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs ∘ f) x w) = _
  rw [mfderiv_comp x hde hdf]
  rfl
theorem a6X.poL
    (G : a6X e f) (hmap : f.target ⊆ U)
    (p : (⟨f.target, f.open_target⟩ : Opens C.carrier))
    (s : ℝ) (hs : s ∈ I) {x : E} (hx : x ∈ f.source)
    (g : RiemannianMetric 3 E) (D : aO g) (m : ℕ) :
    aYV g D
      (fun y v => (G.flow.metric s).c7 (atK f p) y (v 0) (v 1))
      m x =
    aYV g D
      (fun y v => e.abL s hs (f y)
        (mfderiv (𝓡 3) (𝓡 3) f y (v 0)) (mfderiv (𝓡 3) (𝓡 3) f y (v 1))) m x := by
  apply jOs
  filter_upwards [f.open_source.mem_nhds hx] with y hy
  funext v
  exact G.lL6 hmap p s hs hy (v 0) (v 1)
end PoincareMT.rH
end
section
open Set Filter Metric
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
local notation "E" => cZ
local notation "Bilin" => E →L[ℝ] E →L[ℝ] ℝ
noncomputable local instance afaF : Qg Bilin :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afaG : Qm ℝ Bilin :=
  ContinuousLinearMap.toNormedSpace
namespace aZ3
variable {g₀ : k5} {S : l5.{u}}
  {g : RiemannianMetric 3 S.carrier} {tip : S.carrier} {scale eta R : ℝ}
  {Q : azy g₀ S g tip scale eta}
noncomputable def adjustment (D : aZ3 Q R) (L : E ≃L[ℝ] E) : E → E :=
  D.aMl ∘ bPW g₀ L
noncomputable def lMb (D : aZ3 Q R)
    (L : E ≃L[ℝ] E) : E → Bilin :=
  fun x => scale⁻¹ ^ 2 • g.c7 (D.map ∘ bPW g₀ L) x
theorem wJB (D : aZ3 Q R) (L : E ≃L[ℝ] E)
    {x : E} (hx : bPW g₀ L x ∈ ball 0 R) :
    D.lMb L x =
      (Q.a0U (D.adjustment L x)).bilinearComp
        (fderiv ℝ (D.adjustment L) x) (fderiv ℝ (D.adjustment L) x) := by
  have ha : ContDiffAt ℝ ∞ (D.adjustment L) x :=
    (D.fUT.contDiffAt (isOpen_ball.mem_nhds hx)).comp x
      (fUU g₀ L).contDiffAt
  have hsource : D.adjustment L x ∈ g₀.metric.ball 0 eta⁻¹ :=
    Q.toPartialDiffeomorph.map_target (D.map_mem _ hx)
  have he : Qk (𝓡 3) (𝓡 3) Q.map (D.adjustment L x) :=
    (Q.agA.contMDiffAt
      (Q.toPartialDiffeomorph.open_source.mem_nhds hsource)).mdifferentiableAt (by simp)
  have hcomp : Q.map ∘ D.adjustment L =ᶠ[𝓝 x] D.map ∘ bPW g₀ L := by
    have hlog := (fUU g₀ L).continuous.continuousAt (x := x)
    filter_upwards [hlog.preimage_mem_nhds (isOpen_ball.mem_nhds hx)] with y hy
    exact Q.z7 (D.map_mem _ hy)
  ext v w
  change scale⁻¹ ^ 2 * g.c7
      (D.map ∘ bPW g₀ L) x v w =
    scale⁻¹ ^ 2 * g.c7 Q.map (D.adjustment L x)
      (fderiv ℝ (D.adjustment L) x v) (fderiv ℝ (D.adjustment L) x w)
  rw [g.gE0 he (ha.differentiableAt (by simp)) hcomp]
end aZ3
variable (g₀ : k5) (S : ℕ → l5.{u})
  (g : (n : ℕ) → RiemannianMetric 3 (S n).carrier)
  (tip : (n : ℕ) → (S n).carrier) (scale eta : ℕ → ℝ) {R : ℝ}
  (Q : (n : ℕ) → azy g₀ (S n) (g n) (tip n) (scale n) (eta n))
  (D : (n : ℕ) → aZ3 (Q n) R)
theorem wJC
    (jh : Tendsto eta atTop (𝓝 0)) (L : E ≃L[ℝ] E)
    (hL : Tendsto (fun n => fderiv ℝ (D n).aMl 0) atTop
      (𝓝 L.toContinuousLinearMap))
    (c1e : ∀ v w, g₀.metric.inner 0 (L v) (L w) = inner ℝ v w) :
    aCh (fun n => (D n).adjustment L) id atTop
      (g₀.metric.ball 0 (R / 2)) := by
  have hR : 0 < R / 2 := half_pos (D 0).radius_pos
  have hU : IsOpen (g₀.metric.ball 0 (R / 2)) := by
    rw [M36.bf2 g₀ hR]
    exact isOpen_ball
  have hlog : aCh (fun _ : ℕ => bPW g₀ L)
      (bPW g₀ L) atTop (g₀.metric.ball 0 (R / 2)) :=
    aCh.constant hU (fUU g₀ L).contDiffOn
  have hconv := (wJD
    g₀ S g tip scale eta Q D jh L hL).comp hlog
      (fun x hx => (lMc g₀ L c1e hR x).mpr hx)
  have heq : bTQ g₀ L ∘ bPW g₀ L = id :=
    funext (lMd g₀ L)
  simpa only [heq, aZ3.adjustment] using hconv
theorem wJE
    (jh : Tendsto eta atTop (𝓝 0)) (L : E ≃L[ℝ] E)
    (hL : Tendsto (fun n => fderiv ℝ (D n).aMl 0) atTop
      (𝓝 L.toContinuousLinearMap))
    (c1e : ∀ v w, g₀.metric.inner 0 (L v) (L w) = inner ℝ v w) :
    aCh (fun n => (D n).lMb L)
      g₀.metric.jd atTop (g₀.metric.ball 0 (R / 2)) := by
  have hB := pqv g₀ S g tip scale eta Q jh
  have ha := wJC g₀ S g tip scale eta Q D
    jh L hL c1e
  have hpull := hB.lLo ha (fun _ _ => mem_univ _)
  apply hpull.congr
  · intro n x hx
    apply (D n).wJB L
    exact (ball_subset_ball (by linarith [(D 0).radius_pos]))
      ((lMc g₀ L c1e (half_pos (D 0).radius_pos) x).mpr hx)
  · intro x _
    ext v w
    simp only [id_eq, fderiv_id, ContinuousLinearMap.bilinearComp_apply,
      ContinuousLinearMap.id_apply]
theorem wJy
    (jh : Tendsto eta atTop (𝓝 0)) (L : E ≃L[ℝ] E)
    (hL : Tendsto (fun n => fderiv ℝ (D n).aMl 0) atTop
      (𝓝 L.toContinuousLinearMap))
    (c1e : ∀ v w, g₀.metric.inner 0 (L v) (L w) = inner ℝ v w)
    {A : ℝ} (hA : 0 < A) (hAR : A < R / 2) (m : ℕ)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ bound : ℝ, bound < epsilon ∧ ∀ᶠ n in atTop, ∀ x ∈ g₀.metric.ball 0 A,
      aYV g₀.metric g₀.connection
        (fun y v => (D n).lMb L y (v 0) (v 1)) m x ≤ bound := by
  have hK : Qu (closure (g₀.metric.ball 0 A)) := by
    rw [M36.dcR g₀ hA]
    exact M36.byJ g₀ hA.le
  have hKU : closure (g₀.metric.ball 0 A) ⊆ g₀.metric.ball 0 (R / 2) := by
    rw [M36.dcR g₀ hA]
    intro x hx
    exact hx.trans_lt (ENNReal.ofReal_lt_ofReal_iff (half_pos (D 0).radius_pos) |>.mpr hAR)
  obtain ⟨bound, hb, he⟩ := pqo g₀.metric g₀.connection
    (wJE g₀ S g tip scale eta Q D jh L hL c1e)
    hK hKU m hepsilon
  exact ⟨bound, hb, he.mono fun n hn x hx => hn x (subset_closure hx)⟩
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology ENNReal ContinuousMap
universe u
namespace PoincareMT.rH
noncomputable def flv {K D k : ℝ}
    (hK : 0 < K) (hD : 0 < D) (hk : 0 < k) : ℝ :=
  (lL1.{u} hK hD hk).choose
theorem pqa {K D k : ℝ}
    (hK : 0 < K) (hD : 0 < D) (hk : 0 < k) :
    0 < flv.{u} hK hD hk :=
  (lL1.{u} hK hD hk).choose_spec.1
theorem pqb
    {K D k : ℝ} (hK : 0 < K) (hD : 0 < D) (hk : 0 < k)
    {F : kW.{u}} (O : adG F)
    {constants : agd} (setup : a76 constants)
    {start nO aKn : ℝ}
    (aSb : cbR setup F O start nO aKn)
    (hdelta : aKn ≤ flv.{u} hK hD hk)
    {aKV : ℝ} (hT : aKV ∈ F.lG)
    [Nonempty (F.slice aKV).carrier]
    (htime : aKV ∈ abg O ∩ Ici start)
    (g0 : k5) {R h : ℝ} (hR : 0 < R) (hh : 0 < h)
    (sphere : C(aZ, g0.metric.ball 0 R))
    (transport : C(g0.metric.ball 0 R, (F.event aKV hT).terminal.carrier))
    (hscalar : ∀ x, (F.event aKV hT).aZZ.aF
      (transport x) ≤ K / h ^ 2)
    (hdiam : ∀ x y, (F.event aKV hT).ani.edist (transport x) (transport y) <
      ENNReal.ofReal (h * D))
    (hsmooth : ContMDiff (𝓡 2) (𝓡 3) ∞ (transport.comp sphere))
    (ajq : ∀ z, Function.Injective (mfderiv (𝓡 2) (𝓡 3) (transport.comp sphere) z))
    (adH : ∀ z, ∀ u v : TangentSpace (𝓡 2) z,
      let f := transport.comp sphere
      let Df := mfderiv (𝓡 2) (𝓡 3) f z
      0 < (F.event aKV hT).ani.inner (f z) (Df u) (Df u) *
        (F.event aKV hT).ani.inner (f z) (Df v) (Df v) -
          ((F.event aKV hT).ani.inner (f z) (Df u) (Df v)) ^ 2 →
        k / h ^ 2 < (F.event aKV hT).aZZ.oH
          (f z) (Df u) (Df v)) :
    ∀ i, Disjoint (range transport) ((F.event aKV hT).vP i).b9.lK := by
  intro i
  let event := F.event aKV hT
  let N := (event.vP i).b9
  have cQ : N.epsilon ≤ flv.{u} hK hD hk := by
    change (event.vP i).b9.epsilon ≤ _
    rw [event.bTL]
    exact (aSb.bcC aKV htime).trans hdelta
  apply (lL1.{u} hK hD hk).choose_spec.2
    N cQ g0 R h hR hh sphere transport
  · intro x
    rw [N.connection.aMm event.aZZ]
    exact hscalar x
  · exact hdiam
  · exact hsmooth
  · exact ajq
  · intro z u v
    dsimp only
    intro acN
    rw [N.connection.vTr event.aZZ]
    exact adH z u v acN
theorem wIH
    (P : aqZ.{u})
    {K D k : ℝ} (hK : 0 < K) (hD : 0 < D) (hk : 0 < k)
    {F : kW.{u}} (ab5 : ai7 F)
    (O : adG F)
    {constants : agd} (setup : a76 constants)
    {start nO aKn : ℝ}
    (aSb : cbR setup F O start nO aKn)
    (hdelta : aKn ≤ flv.{u} hK hD hk)
    {origin scale c : ℝ} {U : Set (F.slice origin).carrier}
    (e : rJ F (F.slice origin) origin scale (Ico 0 c) U)
    (hU : IsOpen U) (hconnected : IsPreconnected U)
    (hT : origin + c / scale ∈ F.lG)
    [Nonempty (F.slice (origin + c / scale)).carrier]
    (htime : origin + c / scale ∈ abg O ∩ Ici start)
    (r : ℝ) (hr : r ∈ Ico 0 c)
    (hr' : origin + r / scale ∈ Ico (F.event (origin + c / scale) hT).kQ
      (origin + c / scale))
    (z5 : ∀ h x, x ∈ U → HEq (e.forward 0 h x) x)
    (b6K : ∃ x ∈ U, ∀ s (hs : s ∈ Ico 0 c),
      ∀ ht : origin + s / scale ∈
        Ico (F.event (origin + c / scale) hT).kQ (origin + c / scale),
        ((F.event (origin + c / scale) hT).abr
          ⟨origin + s / scale, ht⟩).symm (e.forward s hs x) ∉
            interior (F.event (origin + c / scale) hT).acu)
    (g0 : k5) {R h : ℝ} (hR : 0 < R) (hh : 0 < h)
    (sphere : C(aZ, g0.metric.ball 0 R))
    (transport : C(g0.metric.ball 0 R,
      (F.event (origin + c / scale) hT).terminal.carrier))
    (himage : range transport = b6L e hU hT r hr hr' '' U)
    (hscalar : ∀ s (hs : s ∈ Ico (0 : ℝ) c), ∀ x ∈ U,
      (F.connection (origin + s / scale)).aF (e.forward s hs x) ≤ K / h ^ 2)
    (hdiam : ∀ x y, (F.event (origin + c / scale) hT).ani.edist
      (transport x) (transport y) < ENNReal.ofReal (h * D))
    (hsmooth : ContMDiff (𝓡 2) (𝓡 3) ∞ (transport.comp sphere))
    (ajq : ∀ z, Function.Injective (mfderiv (𝓡 2) (𝓡 3) (transport.comp sphere) z))
    (adH : ∀ z, ∀ u v : TangentSpace (𝓡 2) z,
      let f := transport.comp sphere
      let Df := mfderiv (𝓡 2) (𝓡 3) f z
      0 < (F.event (origin + c / scale) hT).ani.inner (f z) (Df u) (Df u) *
        (F.event (origin + c / scale) hT).ani.inner (f z) (Df v) (Df v) -
          ((F.event (origin + c / scale) hT).ani.inner (f z) (Df u) (Df v)) ^ 2 →
        k / h ^ 2 < (F.event (origin + c / scale) hT).aZZ.oH
          (f z) (Df u) (Df v)) :
    dcM F e (origin + c / scale) := by
  apply wIp P ab5 e hU hconnected hT r hr hr'
    z5 b6K
  have yP (x : g0.metric.ball 0 R) :
      (F.event (origin + c / scale) hT).aZZ.aF (transport x) ≤
        K / h ^ 2 := by
    have hx : transport x ∈ b6L e hU hT r hr hr' '' U := by
      rw [← himage]
      exact mem_range_self x
    obtain ⟨y, hy, heq⟩ := hx
    rw [← heq]
    exact ppZ P ab5 e hU hT r hr hr' hy
      (fun s hs => hscalar s hs y hy)
  simpa only [himage] using pqb hK hD hk O setup aSb
    hdelta hT htime g0 hR hh sphere transport yP hdiam hsmooth ajq adH
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {F : kW.{u}} {C : l5.{u}}
  {origin scale : ℝ} {I : Set ℝ} {U : Set C.carrier}
theorem a6X.ppX
    {e : rJ F C origin scale I U}
    {f : Qw (𝓡 3) (𝓡 3) E C.carrier ∞}
    (G : a6X e f) (hmap : f.target ⊆ U)
    (p : (⟨f.target, f.open_target⟩ : Opens C.carrier))
    (s : ℝ) (hs : s ∈ I) {x : E} (hx : x ∈ f.source) (v w : E) :
    dcS e f s hs x v w = scale⁻¹ *
      (G.flow.metric s).c7 (atK f p) x v w := by
  have heq : e.forward s hs ∘ f =ᶠ[𝓝 x]
      a4x e f s hs ∘ atK f p := by
    filter_upwards [f.open_source.mem_nhds hx] with y hy
    change e.forward s hs (f y) = e.forward s hs (atK f p y).1
    rw [cBQ f p hy]
  have hdf := ((ebk f p).contMDiffAt
    (f.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hdt := (fUO e f hmap s hs).mdifferentiable (by simp)
    (atK f p x)
  change (F.metric (origin + s / scale)).c7 (e.forward s hs ∘ f)
    x v w = _
  rw [fUP _ heq]
  change (F.metric (origin + s / scale)).inner
    (a4x e f s hs (atK f p x))
    (mfderiv (𝓡 3) (𝓡 3) (a4x e f s hs ∘ atK f p) x v)
    (mfderiv (𝓡 3) (𝓡 3) (a4x e f s hs ∘ atK f p) x w) = _
  rw [mfderiv_comp x hdt hdf]
  exact G.iql s hs _ _ _
theorem wIs
    (P : aqZ.{u}) (ab5 : ai7 F)
    {c : ℝ} (e : rJ F C origin scale (Ico 0 c) U) (hU : IsOpen U)
    (hT : origin + c / scale ∈ F.lG)
    [Nonempty (F.slice (origin + c / scale)).carrier]
    (r : ℝ) (hr : r ∈ Ico 0 c)
    (hr' : origin + r / scale ∈ Ico (F.event (origin + c / scale) hT).kQ
      (origin + c / scale))
    (f : Qw (𝓡 3) (𝓡 3) E C.carrier ∞) (hmap : f.target ⊆ U)
    (G : a6X e f)
    (p : (⟨f.target, f.open_target⟩ : Opens C.carrier))
    (hscalar : ∀ x ∈ U, ∃ K : ℝ, ∀ s (hs : s ∈ Ico (0 : ℝ) c),
      (F.connection (origin + s / scale)).aF (e.forward s hs x) ≤ K)
    {x : E} (hx : x ∈ f.source) (v : E) {L : ℝ}
    (hbound : ∀ s (_hs : s ∈ Ico (0 : ℝ) c),
      (G.flow.metric s).c7 (atK f p) x v v ≤ L) :
    (F.event (origin + c / scale) hT).ani.c7
      (b6L e hU hT r hr hr' ∘ f) x v v ≤ scale⁻¹ * L := by
  let event := F.event (origin + c / scale) hT
  let A := (event.abr ⟨origin + r / scale, hr'⟩).symm ∘ e.forward r hr ∘ f
  have hA : Qc (𝓡 3) (𝓡 3) ∞ A f.source :=
    (event.abr ⟨origin + r / scale, hr'⟩).symm.contMDiff.comp_contMDiffOn
      ((e.aa6 r hr).comp f.contMDiffOn (fun _ hz => hmap (f.map_source hz)))
  have hreg : A x ∈ event.aBF :=
    jOn P ab5 e hT r hr hr'
      (hmap (f.map_source hx)) (hscalar _ (hmap (f.map_source hx)))
  change event.ani.c7 (event.aaA.map ∘ A)
    x v v ≤ scale⁻¹ * L
  apply wIt event (hA.contMDiffAt (f.open_source.mem_nhds hx))
    hreg v
  filter_upwards [Ioo_mem_nhdsLT hr'.2] with t ht
  let s := scale * (t - origin)
  have lB : origin + s / scale = t := by
    dsimp [s]
    field_simp [e.iO.ne']
    ring
  have hrs : r < s := by
    have hrt : r / scale < t - origin := by linarith only [ht.1]
    simpa only [s, mul_comm] using (div_lt_iff₀ e.iO).mp hrt
  have hsc : s < c := by
    have htc : t - origin < c / scale := by linarith only [ht.2]
    simpa only [s, mul_comm] using (lt_div_iff₀ e.iO).mp htc
  have hs : s ∈ Ico (0 : ℝ) c := ⟨hr.1.trans hrs.le, hsc⟩
  have hs' : origin + s / scale ∈ Ico event.kQ (origin + c / scale) := by
    rw [lB]
    exact ⟨hr'.1.trans ht.1.le, ht.2⟩
  have heq := lLV e f.open_source f.contMDiffOn
    (fun _ hz => hmap (f.map_source hz)) hT (fk9 P F ab5 hT)
    r hr hr' s hs hs' hx
  have yA : (event.aiO.metric t).c7 A x v v =
      scale⁻¹ * (G.flow.metric s).c7 (atK f p) x v v := by
    rw [← lB, ← heq]
    exact G.ppX hmap p s hs hx v v
  rw [yA]
  exact mul_le_mul_of_nonneg_left (hbound s hs) (inv_pos.mpr e.iO).le
theorem a6X.wIr
    (P : aqZ.{u}) {c K : ℝ} (hK : 0 ≤ K)
    {e : rJ F C origin scale (Ico 0 c) U}
    {f : Qw (𝓡 3) (𝓡 3) E C.carrier ∞}
    (G : a6X e f)
    (kq : ∀ s ∈ Ico (0 : ℝ) c, ∀ y, (G.flow.connection s).iQ y ≤ K)
    (p : (⟨f.target, f.open_target⟩ : Opens C.carrier))
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) c) (x v : E) :
    (G.flow.metric s).c7 (atK f p) x v v ≤
      Real.exp (6 * K * c) * (G.flow.metric 0).c7
        (atK f p) x v v := by
  have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) c := ⟨le_rfl, hs.1.trans_lt hs.2⟩
  have h := (P.curvature.aj0 3 _ (Ico 0 c) G.flow 0 s K h0 hs hs.1 hK
    (fun t ht => kq t ⟨ht.1, ht.2.trans_lt hs.2⟩)
    (atK f p x) (mfderiv (𝓡 3) (𝓡 3) (atK f p) x v)).2
  change (G.flow.metric s).c7 (atK f p) x v v ≤
    Real.exp (2 * (3 : ℝ) * K * (s - 0)) *
      (G.flow.metric 0).c7 (atK f p) x v v at h
  have hnonneg : 0 ≤ (G.flow.metric 0).c7 (atK f p) x v v := by
    change 0 ≤ (G.flow.metric 0).inner (atK f p x)
      (mfderiv (𝓡 3) (𝓡 3) (atK f p) x v)
      (mfderiv (𝓡 3) (𝓡 3) (atK f p) x v)
    by_cases hv : mfderiv (𝓡 3) (𝓡 3) (atK f p) x v = 0
    · rw [hv, map_zero]
    · exact ((G.flow.metric 0).pos _ _ hv).le
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ hnonneg
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_left hs.2.le (by positivity : 0 ≤ 6 * K)]
end PoincareMT.rH
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT.aO.Dirichlet
variable {n : ℕ} [NeZero n] {M : Type*} [Qb M] [T3Space M]
  [Qn M] [Qp M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M] [PreconnectedSpace M]
  {g : RiemannianMetric n M}
theorem tlz
    (D : aO g) (hc : mC g) {k : ℝ} (hk : 0 ≤ k)
    (m5 : ∀ x (v : Qf (𝓡 n) x),
      -k * g.inner x v v ≤ D.e4 x v v)
    {Ω : ℕ → Set M} (S : ∀ q, Poincare.Manifold.auB n (Ω q))
    (amW : Monotone Ω) (hcover : (⋃ q, Ω q) = univ) (y : M) :
    TendstoLocallyUniformlyOn
      (fun q (p : ℝ × M) => aC1 D (S q) p.1 p.2 y)
      (fun p : ℝ × M => aDy
        (fun q => aC1 D (S q)) p.1 p.2 y)
      atTop (Ioi 0 ×ˢ univ) := by
  apply Monotone.tendstoLocallyUniformlyOn_of_forall_tendsto
  · intro q
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hx : Qs (fun p : (Ioi (0 : ℝ) ×ˢ (univ : Set M)) => p.1.2) :=
      continuous_snd.comp continuous_subtype_val
    have ht : Qs (fun p : (Ioi (0 : ℝ) ×ˢ (univ : Set M)) =>
        (⟨p.1.1, p.2.1⟩ : Ioi (0 : ℝ))) :=
      (continuous_fst.comp continuous_subtype_val).subtype_mk _
    have hmap := (hx.prodMk (continuous_const (y := y))).prodMk ht
    have h := (crM D (S q)).continuous.comp hmap
    exact h
  · intro p hp
    exact D.dlb S amW hp.1 p.2 y
  · have hlim : Qt
        (fun p : (ℝ × M) × M => aDy
          (fun q => aC1 D (S q)) p.1.1 p.1.2 p.2)
        ((Ioi 0 ×ˢ univ) ×ˢ univ) :=
      (fbQ D hc hk m5 S amW hcover).continuousOn
    have hmap : Qt (fun p : ℝ × M => (p, y)) (Ioi 0 ×ˢ univ) :=
      continuousOn_id.prodMk continuousOn_const
    have h := hlim.comp hmap (fun p hp => ⟨hp, mem_univ y⟩)
    exact h
  · intro p hp
    exact tendsto_atTop_ciSup
      (D.dlb S amW hp.1 p.2 y)
      (D.eKa (NeZero.pos n) hc hk m5
        S amW hcover hp.1 p.2 y)
theorem n7I
    (D : aO g) (hc : mC g) {k : ℝ} (hk : 0 ≤ k)
    (m5 : ∀ x (v : Qf (𝓡 n) x),
      -k * g.inner x v v ≤ D.e4 x v v)
    {Ω : ℕ → Set M} (S : ∀ q, Poincare.Manifold.auB n (Ω q))
    (amW : Monotone Ω) (hcover : (⋃ q, Ω q) = univ) (y : M)
    {φ : M → ℝ} (hφ : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ)
    (hφc : Qq φ) {t : ℝ} (ht : 0 < t) :
    Ql
      (fun r => ∫ x, φ x * aDy
        (fun q => aC1 D (S q)) r x y ∂g.e6)
      (∫ x, aDy
        (fun q => aC1 D (S q)) t x y *
          D.laplacian φ x ∂g.e6) t := by
  apply D.n74
    (F := fun q p => aC1 D (S q) p.1 p.2 y)
    (fun q => (S q).isOpen) amW hcover ?_ ?_
    (tlz
      D hc hk m5 S amW hcover y) hφ hφc ht
  · intro q
    have hK := crM D (S q)
    by_cases hy : y ∈ Ω q
    · intro p hp
      have hs := hK.smooth.contMDiffAt (x := ((p.2, y), p.1))
        ((((S q).isOpen.prod (S q).isOpen).prod isOpen_Ioi).mem_nhds
          ⟨⟨hp.2, hy⟩, hp.1⟩)
      exact (hs.comp p
        ((contMDiffAt_snd.prodMk contMDiffAt_const).prodMk contMDiffAt_fst)).contMDiffWithinAt
    · apply contMDiffOn_const.congr
      intro p hp
      exact hK.d4F p.1 hp.1 p.2 y (Or.inr hy)
  · intro q r hr x hx
    exact (crM D (S q)).aKK_equation r hr x hx y
end PoincareMT.aO.Dirichlet
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace Poincare.Analysis.bkf
variable {d : ℕ} {M E F : Type*}
  [Qb M] [Qd (Qa ℝ (Fin d)) M]
  [Qe (𝓡 d) ∞ M]
  [Qg E] [Qm ℝ E]
  [Qg F] [Qm ℝ F]
theorem tix {U : Set E} (hU : IsOpen U)
    {f : E × M → F}
    (hf : Qc (𝓘(ℝ, E).prod (𝓡 d)) 𝓘(ℝ, F) ∞ f (U ×ˢ univ)) :
    Qc (𝓘(ℝ, E).prod (𝓡 d)) 𝓘(ℝ, E →L[ℝ] F) ∞
      (fun p => fderiv ℝ (fun z => f (z, p.2)) p.1) (U ×ˢ univ) := by
  intro p hp
  let c := chartAt (Qa ℝ (Fin d)) p.2
  have hc : p.2 ∈ c.source := mem_chart_source _ _
  have hci : Qh (𝓡 d) (𝓡 d) ∞ c.symm (c p.2) :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (c.map_source hc))
  have hcc : Qh (𝓡 d) (𝓡 d) ∞ c p.2 :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hc)
  have hfs : ContDiffAt ℝ ∞
      (fun q : (E × Qa ℝ (Fin d)) × E => f (q.2, c.symm q.1.2))
      ((p.1, c p.2), p.1) := by
    have htarget : Qh (𝓘(ℝ, E).prod (𝓡 d)) 𝓘(ℝ, F) ∞ f
        (p.1, c.symm (c p.2)) := by
      simpa only [c.left_inv hc] using
        hf.contMDiffAt ((hU.prod isOpen_univ).mem_nhds hp)
    have hmap : Qh 𝓘(ℝ, (E × Qa ℝ (Fin d)) × E)
        (𝓘(ℝ, E).prod (𝓡 d)) ∞
        (fun q => (q.2, c.symm q.1.2)) ((p.1, c p.2), p.1) :=
      contDiffAt_snd.contMDiffAt.prodMk
        (hci.comp ((p.1, c p.2), p.1) contDiffAt_fst.snd.contMDiffAt)
    have h := htarget.comp ((p.1, c p.2), p.1) hmap
    simpa only [Function.comp_def, c.left_inv hc] using h.contDiffAt
  have hd := hfs.fderiv (f := fun q z => f (z, c.symm q.2))
    (g := fun q => q.1) (x₀ := (p.1, c p.2)) contDiffAt_fst (by simp : ∞ + 1 ≤ ∞)
  have h := hd.contMDiffAt.comp p (contMDiffAt_fst.prodMk_space
    (hcc.comp p contMDiffAt_snd))
  apply (h.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [(continuous_snd.tendsto p) (c.open_source.mem_nhds hc)] with q hq
  simp only [Function.comp_def, c.left_inv hq]
theorem kSz {U : Set E} (hU : IsOpen U)
    {f : E × M → F}
    (hf : Qc (𝓘(ℝ, E).prod (𝓡 d)) 𝓘(ℝ, F) ∞ f (U ×ˢ univ))
    (m : ℕ) :
    Qc (𝓘(ℝ, E).prod (𝓡 d)) 𝓘(ℝ, E [×m]→L[ℝ] F) ∞
      (fun p => iteratedFDeriv ℝ m (fun z => f (z, p.2)) p.1) (U ×ˢ univ) := by
  induction m with
  | zero =>
    convert (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.contDiff.contMDiff.comp_contMDiffOn hf using 1
    all_goals rfl
  | succ m ih =>
    have h := tix hU ih
    convert (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F).symm.toContinuousLinearEquiv.contDiff.contMDiff.comp_contMDiffOn h using 1
    all_goals rfl
theorem tiy [Qn M] [Qp M] [T2Space M]
    [SecondCountableTopology M]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
    {U : Set E} (hU : IsOpen U) {f : E × M → F}
    (hf : Qc (𝓘(ℝ, E).prod (𝓡 d)) 𝓘(ℝ, F) ∞ f (U ×ˢ univ))
    {K : Set M} (hK : Qu K) :
    Qo ℝ ∞ (fun x => ∫ y in K, f (x, y) ∂μ) U := by
  have : IsFiniteMeasure (μ.restrict K) := ⟨by
    simpa only [Measure.restrict_apply_univ] using hK.measure_lt_top (μ := μ)⟩
  apply (n7J hU _ _ _).1
  · exact ae_of_all _ (fun y x hx =>
      (((hf.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hx, mem_univ y⟩)).comp x
        (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt).contDiffWithinAt)
  · intro m x hx
    have hj := (kSz hU hf m).continuousOn
    have hc : Qs (fun y => iteratedFDeriv ℝ m (fun z => f (z, y)) x) :=
      continuous_iff_continuousAt.mpr (fun y =>
        (hj.continuousAt ((hU.prod isOpen_univ).mem_nhds ⟨hx, mem_univ y⟩)).comp
          (continuous_const.prodMk continuous_id).continuousAt)
    exact hc.aestronglyMeasurable
  · intro x hx m
    obtain ⟨V, hVc, hxV, hVU⟩ := exists_compact_subset hU hx
    have hj := (kSz hU hf m).continuousOn
    obtain ⟨C, hC⟩ := (hVc.prod hK).exists_bound_of_continuousOn
      (hj.mono (prod_mono hVU (subset_univ K)))
    refine ⟨V, mem_interior_iff_mem_nhds.mp hxV,
      fun _ => C, integrable_const C, ?_⟩
    filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
    intro z hz
    exact hC (z, y) ⟨hz, hy⟩
end Poincare.Analysis.bkf
namespace PoincareMT.aO.Dirichlet
variable {n : ℕ} [NeZero n] {M : Type*} [Qb M]
  [Qn M] [Qp M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [PreconnectedSpace M] {g : RiemannianMetric n M}
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem jmz
    (D : aO g) (hc : mC g) {k : ℝ} (hk : 0 ≤ k)
    (m5 : ∀ x (v : Qf (𝓡 n) x),
      -k * g.inner x v v ≤ D.e4 x v v)
    {Ω : ℕ → Set M} (S : ∀ q, Poincare.Manifold.auB n (Ω q))
    (amW : Monotone Ω) (hcover : (⋃ q, Ω q) = univ)
    {u : M → ℝ} (hu : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
    (huc : Qq u) :
    Qc (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => ∫ y, u y * aDy
        (fun q => aC1 D (S q)) p.1 p.2 y ∂g.e6)
      (Ioi 0 ×ˢ univ) := by
  let : SecondCountableTopology M := g.secondCountableTopology
  let H := aDy (fun q => aC1 D (S q))
  have hH := fbQ D hc hk m5 S amW hcover
  intro p hp
  let c := chartAt E p.2
  have hx : p.2 ∈ c.source := mem_chart_source E p.2
  have hz : (p.1, c p.2) ∈ Ioi 0 ×ˢ c.target := ⟨hp.1, c.map_source hx⟩
  have hU : IsOpen (Ioi (0 : ℝ) ×ˢ c.target) := isOpen_Ioi.prod c.open_target
  have hf : Qc (𝓘(ℝ, ℝ × E).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun z : (ℝ × E) × M => u z.2 * H z.1.1 (c.symm z.1.2) z.2)
      ((Ioi 0 ×ˢ c.target) ×ˢ univ) := by
    intro z hz
    have hci : Qh (𝓡 n) (𝓡 n) ∞ c.symm z.1.2 :=
      contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hz.1.2)
    have ht : Qh (𝓘(ℝ, ℝ × E).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        (fun w : (ℝ × E) × M => w.1.1) z :=
      contDiffAt_fst.contMDiffAt.comp z contMDiffAt_fst
    have hx' : Qh (𝓘(ℝ, ℝ × E).prod (𝓡 n)) (𝓡 n) ∞
        (fun w : (ℝ × E) × M => w.1.2) z :=
      contDiffAt_snd.contMDiffAt.comp z contMDiffAt_fst
    have hm := (ht.prodMk (hci.comp z hx')).prodMk contMDiffAt_snd
    have hHs := hH.contMDiffAt
      (((isOpen_Ioi.prod isOpen_univ).prod isOpen_univ).mem_nhds
        (show ((z.1.1, c.symm z.1.2), z.2) ∈ ((Ioi 0 ×ˢ univ) ×ˢ univ) from
          ⟨⟨hz.1.1, mem_univ _⟩, mem_univ _⟩))
    exact (((hu z.2).comp z contMDiffAt_snd).mul (hHs.comp z hm)).contMDiffWithinAt
  have hi := Poincare.Analysis.bkf.tiy hU hf huc
    (μ := g.e6)
  have hic := (hi.contDiffAt (hU.mem_nhds hz)).contMDiffAt
  have hcc : Qh (𝓡 n) (𝓡 n) ∞ c p.2 :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hx)
  have h := hic.comp p (contMDiffAt_fst.prodMk_space (hcc.comp p contMDiffAt_snd))
  apply (h.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [(continuous_snd.tendsto p) (c.open_source.mem_nhds hx)] with z hz
  dsimp only [Function.comp_def]
  rw [c.left_inv hz]
  nth_rw 1 [← setIntegral_univ]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ
    (subset_univ (tsupport u))
  intro y hy
  rw [image_eq_zero_of_notMem_tsupport hy.2, zero_mul]
end PoincareMT.aO.Dirichlet
end
end
section
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.aO.Dirichlet
variable {n : ℕ} [NeZero n] {M : Type*} [Qb M]
  [Qn M] [Qp M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [PreconnectedSpace M] {g : RiemannianMetric n M}
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem tih
    (D : aO g) (hc : mC g) {k : ℝ} (hk : 0 ≤ k)
    (m5 : ∀ x (v : Qf (𝓡 n) x), -k * g.inner x v v ≤ D.e4 x v v)
    {Ω : ℕ → Set M} (S : ∀ j, Poincare.Manifold.auB n (Ω j))
    (amW : Monotone Ω) (hcover : (⋃ j, Ω j) = univ)
    {f : M → ℝ} (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hfc : Qq f)
    {F : ℝ × M → ℝ}
    (hF : Qc (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ F (Ioi 0 ×ˢ univ))
    (hrep : ∀ t, 0 < t → ∀ x, F (t, x) = ∫ y,
      aDy (fun j => aC1 D (S j)) t x y * f y
        ∂g.e6) (x : M) :
    Tendsto (fun p : ℝ × M => fderiv ℝ
      (fun z => F (p.1, (extChartAt (𝓡 n) x).symm z)) ((extChartAt (𝓡 n) x) p.2))
      (𝓝[Ioi 0 ×ˢ univ] (0, x))
      (𝓝 (fderiv ℝ (f ∘ (extChartAt (𝓡 n) x).symm) ((extChartAt (𝓡 n) x) x))) := by
  let c := chartAt E x
  let z := c x
  have hx : x ∈ c.source := mem_chart_source E x
  have hz : z ∈ c.target := c.map_source hx
  obtain ⟨r, hr, hrc⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (c.open_target.mem_nhds hz)
  have hVc : Qu (closure (Metric.ball z r)) :=
    (isCompact_closedBall z r).of_isClosed_subset isClosed_closure Metric.closure_ball_subset_closedBall
  have hKV : Metric.closedBall z (r / 2) ⊆ Metric.ball z r :=
    Metric.closedBall_subset_ball (half_lt_self hr)
  obtain ⟨C, hC, hbound⟩ := tiC
    D hc hk m5 S amW hcover c.symm contMDiffOn_chart_symm contMDiffOn_chart
    Metric.isOpen_ball hVc (Metric.closure_ball_subset_closedBall.trans hrc)
    (isCompact_closedBall z (r / 2)) hKV (convex_closedBall z (r / 2)) hf hfc
  let l : Filter (ℝ × M) := 𝓝[Ioi 0 ×ˢ (univ : Set M)] (0, x)
  have bH6 : ContinuousAt c x := c.continuousOn.continuousAt (c.open_source.mem_nhds hx)
  have oD : Tendsto (fun p : ℝ × M => c p.2) l (𝓝 z) :=
    (bH6.tendsto.comp continuousAt_snd.tendsto).mono_left nhdsWithin_le_nhds
  have htime : Tendsto (fun p : ℝ × M => p.1) l (𝓝 (0 : ℝ)) :=
    continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds
  have iJ : ∀ᶠ p : ℝ × M in l, 0 < p.1 ∧ c p.2 ∈ Metric.ball z (r / 2) := by
    filter_upwards [self_mem_nhdsWithin, oD.eventually
      (Metric.ball_mem_nhds z (half_pos hr))] with p hp hpz
    exact ⟨hp.1, hpz⟩
  have dw4 : Qo ℝ ∞ (f ∘ c.symm) c.target :=
    contMDiffOn_iff_contDiffOn.mp
      ((hf.contMDiffOn (s := univ)).comp contMDiffOn_chart_symm (fun _ _ => mem_univ _))
  have hdf : Tendsto (fun p : ℝ × M => fderiv ℝ (f ∘ c.symm) (c p.2)) l
      (𝓝 (fderiv ℝ (f ∘ c.symm) z)) :=
    (((dw4.contDiffAt (c.open_target.mem_nhds hz)).fderiv_right
      (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).continuousAt.tendsto).comp oD
  have zL : Tendsto (fun p : ℝ × M =>
      fderiv ℝ (fun w => F (p.1, c.symm w)) (c p.2) - fderiv ℝ (f ∘ c.symm) (c p.2))
      l (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun p => C * p.1) _ (by simpa using htime.const_mul C)
    filter_upwards [iJ] with p hp
    have hpK : c p.2 ∈ interior (Metric.closedBall z (r / 2)) :=
      Metric.ball_subset_interior_closedBall hp.2
    have hpt : c p.2 ∈ c.target := hrc (Metric.ball_subset_closedBall (hKV
      (Metric.ball_subset_closedBall hp.2)))
    have dxn : Qh (𝓡 n) (𝓡 n) ∞ c.symm (c p.2) :=
      contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hpt)
    have kFw : ContDiffAt ℝ ∞ (fun w => F (p.1, c.symm w)) (c p.2) :=
      contMDiffAt_iff_contDiffAt.mp
        ((hF.contMDiffAt (x := (p.1, c.symm (c p.2)))
          ((isOpen_Ioi.prod isOpen_univ).mem_nhds
          ⟨hp.1, mem_univ _⟩)).comp (c p.2) (contMDiffAt_const.prodMk dxn))
    have hfs := dw4.contDiffAt (c.open_target.mem_nhds hpt)
    have heq : (fun w => F (p.1, c.symm w) - f (c.symm w)) =
        (fun w => (∫ y, aDy
          (fun j => aC1 D (S j)) p.1 (c.symm w) y * f y
          ∂g.e6) - f (c.symm w)) := by
      funext w
      rw [hrep p.1 hp.1]
    have hb := hbound p.1 hp.1 (c p.2) hpK
    rw [← heq] at hb
    rw [← fderiv_fun_sub (kFw.differentiableAt (by simp))
      (hfs.differentiableAt (by simp))]
    simpa only [Function.comp_def] using hb
  have h := zL.add hdf
  simpa [sub_add_cancel, zero_add, extChartAt_coe, extChartAt_coe_symm,
    c, z, l, Function.comp_def] using h
end PoincareMT.aO.Dirichlet
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter Metric MeasureTheory Topology
open scoped Topology Manifold ContDiff
namespace PoincareMT.q6
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
def nTh (g : RiemannianMetric n M) : Prop :=
  ∀ (s : ℕ → aZ → M)
    (hs : ∀ j, Qj (𝓡 2) (𝓡 n) 1 (s j))
    (c : ℕ → aZ) (scale : ℕ → ℝ),
    (∀ j, 0 < scale j) →
    ∀ (v : aZ → M), Qj (𝓡 2) (𝓡 n) 1 v →
    aFp v →
    ∀ (d : ℕ) (e : M → Qa ℝ (Fin d)),
    Qj (𝓡 n) (𝓡 d) ∞ e → IsClosedEmbedding e → aKE (n := n) e →
    TendstoLocallyUniformly
      (fun j z => e (s j ((chartAt aW (c j)).symm (scale j • z))))
      (e ∘ v ∘ aeJ) atTop →
    TendstoLocallyUniformly
      (fun j => fderiv ℝ
        (fun z => e (s j ((chartAt aW (c j)).symm (scale j • z)))))
      (fderiv ℝ (e ∘ v ∘ aeJ)) atTop →
    ∀ R : ℝ, 0 < R → ∀ eta : ℝ, 0 < eta →
      ∀ᶠ j in atTop, ∃ h : aZ → M,
        ∃ hh : Qj (𝓡 2) (𝓡 n) 1 h,
          (⟨h, hh.continuous⟩ : C(aZ, M)).Homotopic
            ⟨s j, (hs j).continuous⟩ ∧
          aGY g h ≤ aGY g (s j) -
            (∫ z in ball (0 : aW) R, abV g
              (fun z => s j ((chartAt aW (c j)).symm (scale j • z))) z) +
            (∫ z in (closedBall (0 : aW) R)ᶜ,
              a3S g v z) + eta
end PoincareMT.q6
end
section
open Set Filter
open scoped Topology Manifold ContDiff
noncomputable section
namespace PoincareMT.q6
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local instance aeXX : Qg (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance aeXY : Qm ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance aeXZ :
    Qg (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance aeX0 :
    Qm ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem nUu
    (G : E →L[ℝ] E →L[ℝ] ℝ) (v : Fin 2 → E) (H : Fin 2 → Fin 2 → E)
    {d kappa K : ℝ} (hd : 0 < d) (aaS : 0 < kappa) (hK : ‖G‖ ≤ K)
    (bVM : ∀ w : E, kappa * ‖w‖ ^ 2 ≤ G w w)
    (hden : (∑ i : Fin 2, G (v i) (v i)) ≤ d) :
    ‖crf G v H d‖ ≤
      (4 * K / kappa) * Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, ‖H i j‖ ^ 2) := by
  let S := ∑ i : Fin 2, ‖v i‖ ^ 2
  let P := ‖v 0‖ + ‖v 1‖
  let T := Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, ‖H i j‖ ^ 2)
  have hK0 : 0 ≤ K := (norm_nonneg G).trans hK
  have hT : 0 ≤ T := Real.sqrt_nonneg _
  have hS : kappa * S ≤ d := by
    calc
      _ = ∑ i : Fin 2, kappa * ‖v i‖ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ ∑ i : Fin 2, G (v i) (v i) := Finset.sum_le_sum fun i _ => bVM _
      _ ≤ d := hden
  have hP : P ^ 2 ≤ 2 * S := by
    dsimp [P, S]
    rw [Fin.sum_univ_two]
    nlinarith [sq_nonneg (‖v 0‖ - ‖v 1‖)]
  have hH (i j : Fin 2) : ‖H i j‖ ≤ T := by
    have hh : ‖H i j‖ ^ 2 ≤ ∑ a : Fin 2, ∑ b : Fin 2, ‖H a b‖ ^ 2 :=
      (Finset.single_le_sum (fun k _ => sq_nonneg ‖H i k‖) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg ‖H k l‖)
          (Finset.mem_univ i))
    have ht : T ^ 2 = ∑ a : Fin 2, ∑ b : Fin 2, ‖H a b‖ ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _)
    nlinarith [norm_nonneg (H i j)]
  have sNo (i k : Fin 2) :
      ‖(G (v k) (H k i)) • v i‖ ≤ K * ‖v k‖ * T * ‖v i‖ := by
    rw [norm_smul]
    calc
      _ ≤ (‖G‖ * ‖v k‖ * ‖H k i‖) * ‖v i‖ := by
        gcongr
        exact G.le_opNorm₂ _ _
      _ ≤ K * ‖v k‖ * T * ‖v i‖ := by
        gcongr
        exact hH k i
  have hsum : ‖∑ i : Fin 2, ∑ k : Fin 2, (G (v k) (H k i)) • v i‖ ≤
      K * T * P ^ 2 := by
    calc
      _ ≤ ∑ i : Fin 2, ∑ k : Fin 2, ‖(G (v k) (H k i)) • v i‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
      _ ≤ ∑ i : Fin 2, ∑ k : Fin 2, K * ‖v k‖ * T * ‖v i‖ :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => sNo i k
      _ = K * T * P ^ 2 := by simp only [Fin.sum_univ_two, P]; ring
  have hquot : S / d ≤ 1 / kappa := (div_le_div_iff₀ hd aaS).mpr (by nlinarith)
  calc
    _ = (2 / d) * ‖∑ i : Fin 2, ∑ k : Fin 2, (G (v k) (H k i)) • v i‖ := by
      rw [crf, norm_smul, Real.norm_of_nonneg (by positivity)]
    _ ≤ (2 / d) * (K * T * P ^ 2) := by gcongr
    _ ≤ (2 / d) * (K * T * (2 * S)) := by gcongr
    _ = (4 * K * T) * (S / d) := by ring
    _ ≤ (4 * K * T) * (1 / kappa) := by gcongr
    _ = (4 * K / kappa) * T := by ring
theorem sNp
    (Gamma : E →L[ℝ] E →L[ℝ] E) (G : E →L[ℝ] E →L[ℝ] ℝ)
    (DG : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (v : Fin 2 → E) (dxJ : Fin 2 → ℝ)
    {lambda d c kappa J C D L N : ℝ}
    (aaY : 0 < lambda) (hd : 0 < d) (hc : 0 ≤ c) (aaS : 0 < kappa)
    (ahj : ‖Gamma‖ ≤ C) (hDG : ‖DG‖ ≤ J)
    (bVM : ∀ w : E, kappa * ‖w‖ ^ 2 ≤ G w w)
    (hden : (∑ i : Fin 2, G (v i) (v i)) ≤ d)
    (hv : ∀ i, ‖v i‖ ≤ D) (hl : lambda⁻¹ ≤ L) (nUv : ∀ i, ‖dxJ i‖ ≤ N) :
    ‖dMS Gamma G DG v lambda dxJ d c‖ ≤
      2 * C * D ^ 2 + c * (2 * J * D ^ 2 / kappa + 2 * L * N * D) := by
  let S := ∑ i : Fin 2, ‖v i‖ ^ 2
  let Q := ∑ i : Fin 2, G (v i) (v i)
  have hC : 0 ≤ C := (norm_nonneg Gamma).trans ahj
  have hJ : 0 ≤ J := (norm_nonneg DG).trans hDG
  have hD : 0 ≤ D := (norm_nonneg (v 0)).trans (hv 0)
  have hL : 0 ≤ L := (inv_pos.mpr aaY).le.trans hl
  have hN : 0 ≤ N := (norm_nonneg (dxJ 0)).trans (nUv 0)
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hSq : kappa * S ≤ Q := by
    dsimp only [S]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => bVM _
  have hQ : 0 ≤ Q := (mul_nonneg aaS.le hS).trans hSq
  have hSD : S ≤ 2 * D ^ 2 := by
    simp only [S, Fin.sum_univ_two]
    nlinarith [sq_le_sq₀ (norm_nonneg (v 0)) hD |>.mpr (hv 0),
      sq_le_sq₀ (norm_nonneg (v 1)) hD |>.mpr (hv 1)]
  have hquot : S / d ≤ 1 / kappa :=
    (div_le_div_iff₀ hd aaS).mpr (by nlinarith [hSq.trans hden])
  have nUw : Q / d ≤ 1 := (div_le_one hd).mpr hden
  have sNq : ‖∑ i : Fin 2, Gamma (v i) (v i)‖ ≤ C * S := by
    calc
      _ ≤ ∑ i : Fin 2, ‖Gamma (v i) (v i)‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin 2, C * ‖v i‖ ^ 2 := Finset.sum_le_sum fun i _ => by
        calc
          _ ≤ ‖Gamma‖ * ‖v i‖ * ‖v i‖ := Gamma.le_opNorm₂ _ _
          _ ≤ C * ‖v i‖ ^ 2 := by
            nlinarith [mul_le_mul_of_nonneg_right ahj (sq_nonneg ‖v i‖)]
      _ = C * S := (Finset.mul_sum _ _ _).symm
  have kLV (i : Fin 2) : ‖∑ k : Fin 2, DG (v i) (v k) (v k)‖ ≤ J * ‖v i‖ * S := by
    calc
      _ ≤ ∑ k : Fin 2, ‖DG (v i) (v k) (v k)‖ := norm_sum_le _ _
      _ ≤ ∑ k : Fin 2, J * ‖v i‖ * ‖v k‖ ^ 2 := Finset.sum_le_sum fun k _ => by
        calc
          _ ≤ ‖DG (v i)‖ * ‖v k‖ * ‖v k‖ := (DG (v i)).le_opNorm₂ _ _
          _ ≤ (‖DG‖ * ‖v i‖) * ‖v k‖ * ‖v k‖ := by
            gcongr
            exact DG.le_opNorm _
          _ ≤ (J * ‖v i‖) * ‖v k‖ * ‖v k‖ := by gcongr
          _ = J * ‖v i‖ * ‖v k‖ ^ 2 := by ring
      _ = J * ‖v i‖ * S := (Finset.mul_sum _ _ _).symm
  have hsource (i : Fin 2) : ‖Q * dxJ i / lambda‖ ≤ Q * N * L := by
    rw [norm_div, norm_mul, Real.norm_of_nonneg hQ, Real.norm_of_nonneg aaY.le,
      div_eq_mul_inv]
    gcongr
    exact nUv i
  have hsum : ‖∑ i : Fin 2, ((∑ k : Fin 2, DG (v i) (v k) (v k)) -
      Q * dxJ i / lambda) • v i‖ ≤ J * S ^ 2 + 2 * Q * N * L * D := by
    calc
      _ ≤ ∑ i : Fin 2, ‖((∑ k : Fin 2, DG (v i) (v k) (v k)) -
          Q * dxJ i / lambda) • v i‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin 2, (J * ‖v i‖ * S + Q * N * L) * ‖v i‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right
          ((norm_sub_le _ _).trans (add_le_add (kLV i) (hsource i))) (norm_nonneg _)
      _ = J * S ^ 2 + Q * N * L * (‖v 0‖ + ‖v 1‖) := by
        simp only [Fin.sum_univ_two, S]
        ring
      _ ≤ J * S ^ 2 + 2 * Q * N * L * D := by
        nlinarith [mul_le_mul_of_nonneg_left (hv 0) (show 0 ≤ Q * N * L by positivity),
          mul_le_mul_of_nonneg_left (hv 1) (show 0 ≤ Q * N * L by positivity)]
  calc
    _ ≤ ‖∑ i : Fin 2, Gamma (v i) (v i)‖ +
        ‖(c / d) • ∑ i : Fin 2, ((∑ k : Fin 2, DG (v i) (v k) (v k)) -
          Q * dxJ i / lambda) • v i‖ := by
      simpa only [dMS, norm_neg, Q] using norm_sub_le
        (-(∑ i : Fin 2, Gamma (v i) (v i)))
        ((c / d) • ∑ i : Fin 2, ((∑ k : Fin 2, DG (v i) (v k) (v k)) -
          Q * dxJ i / lambda) • v i)
    _ ≤ C * S + (c / d) * (J * S ^ 2 + 2 * Q * N * L * D) := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hc hd.le)]
      exact add_le_add sNq (mul_le_mul_of_nonneg_left hsum (div_nonneg hc hd.le))
    _ = C * S + c * (J * S * (S / d) + 2 * N * L * D * (Q / d)) := by ring
    _ ≤ C * S + c * (J * S * (1 / kappa) + 2 * N * L * D * 1) := by gcongr
    _ ≤ C * (2 * D ^ 2) + c * (J * (2 * D ^ 2) * (1 / kappa) +
        2 * N * L * D * 1) := by gcongr
    _ = _ := by ring
end PoincareMT.q6
end
end
section
open Set Filter Topology
open scoped Topology Manifold ContDiff
noncomputable section
universe u
namespace PoincareMT.q6
theorem sNd (a : aW) (t R : ℝ) :
    ∃ L N : ℝ, 0 ≤ L ∧ 0 ≤ N ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      let l := fun z : aW => alG (s • (a + t • z))
      ∀ z ∈ Metric.closedBall 0 R, (l z)⁻¹ ≤ L ∧ ‖fderiv ℝ l z‖ ≤ N := by
  let K := Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : aW) R
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  let A := fun q : ℝ × aW => q.1 • (a + t • q.2)
  have hA : Continuous A := by dsimp only [A]; fun_prop
  have hl : Continuous (fun q : ℝ × aW => (alG (A q))⁻¹) :=
    (buW.1.continuous.comp hA).inv₀
      (fun q => (buW.2 (A q)).ne')
  have hd : Continuous (fun q : ℝ × aW =>
      (q.1 * t) • fderiv ℝ alG (A q)) :=
    (continuous_fst.mul continuous_const).smul
      ((buW.1.continuous_fderiv (by simp)).comp hA)
  obtain ⟨L0, hL0⟩ := hK.exists_bound_of_continuousOn hl.continuousOn
  obtain ⟨N0, hN0⟩ := hK.exists_bound_of_continuousOn hd.continuousOn
  refine ⟨max L0 0, max N0 0, le_max_right _ _, le_max_right _ _, ?_⟩
  intro s hs l z hz
  constructor
  · have h := hL0 (s, z) ⟨hs, hz⟩
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (buW.2 _).le)] at h
    exact h.trans (le_max_left _ _)
  · have heq : l = fun y => alG (s • a + (s * t) • y) := by
      funext y
      simp only [l, smul_add, smul_smul]
    rw [heq, dxz]
    have h := hN0 (s, z) ⟨hs, hz⟩
    simpa only [A, smul_add, smul_smul] using h.trans (le_max_left _ _)
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
open abq ah8
theorem sKY
    (g : RiemannianMetric n M) {d : ℕ} (e : M → EuclideanSpace ℝ (Fin d))
    (p : M) (L : EuclideanSpace ℝ (Fin d) →L[ℝ] E)
    (f : aW → M) (hf : ContMDiff (𝓡 2) (𝓡 n) 1 f) (z : aW)
    (hz : f z ∈ (extChartAt (𝓡 n) p).source)
    (yA : (fun q => L (e q)) =ᶠ[𝓝 (f z)] extChartAt (𝓡 n) p) :
    let u := fun y => L (e (f y))
    let G := g.c7 (extChartAt (𝓡 n) p).symm
    2 * agl g f z =
      ∑ i : Fin 2, G (u z) (fderiv ℝ u z (b i)) (fderiv ℝ u z (b i)) := by
  intro u G
  have hg : u =ᶠ[𝓝 z] extChartAt (𝓡 n) p ∘ f :=
    yA.comp_tendsto hf.continuous.continuousAt
  rw [enP g p (hf.mdifferentiable (by simp) z) hz,
    hg.fderiv_eq, hg.self_of_nhds]
  dsimp only [G, Function.comp_apply]
  ring
theorem nTG
    (g : RiemannianMetric n M) {d : ℕ} (e : M → EuclideanSpace ℝ (Fin d))
    (p : M) (L : EuclideanSpace ℝ (Fin d) →L[ℝ] E)
    (f : aW → M) (hf : ContMDiff (𝓡 2) (𝓡 n) 1 f)
    (lambda : aW → ℝ) (rho c : ℝ) (z : aW)
    (hz : f z ∈ (extChartAt (𝓡 n) p).source)
    (yA : (fun q => L (e q)) =ᶠ[𝓝 (f z)] extChartAt (𝓡 n) p)
    (heq : let u := extChartAt (𝓡 n) p ∘ f
      let Gamma := aaZ
        (g.c7 (extChartAt (𝓡 n) p).symm)
      ∑ i : Fin 2, aco Gamma u
        (fun y => (rho ^ 2 + 2 * agl g f y / lambda y) ^ c •
          fderiv ℝ u y (b i)) (b i) z = 0) :
    let u := fun y => L (e (f y))
    let G := g.c7 (extChartAt (𝓡 n) p).symm
    let Gamma := aaZ G
    let Q := fun y => ∑ i : Fin 2, G (u y) (fderiv ℝ u y (b i)) (fderiv ℝ u y (b i))
    ∑ i : Fin 2, aco Gamma u
      (fun y => (rho ^ 2 + Q y / lambda y) ^ c • fderiv ℝ u y (b i)) (b i) z = 0 := by
  intro u G Gamma Q
  let v := extChartAt (𝓡 n) p ∘ f
  have hg : u =ᶠ[𝓝 z] v := yA.comp_tendsto hf.continuous.continuousAt
  have hsource : ∀ᶠ y in 𝓝 z, f y ∈ (extChartAt (𝓡 n) p).source :=
    hf.continuous.continuousAt ((isOpen_extChartAt_source p).mem_nhds hz)
  have hQ : Q =ᶠ[𝓝 z] fun y => 2 * agl g f y := by
    filter_upwards [hg.eventually_nhds, hsource] with y hy hys
    change u =ᶠ[𝓝 y] v at hy
    rw [enP g p (hf.mdifferentiable (by simp) y) hys]
    dsimp only [Q]
    rw [hy.self_of_nhds, hy.fderiv_eq]
    dsimp only [v, G, Function.comp_apply]
    ring
  have aaL (i : Fin 2) :
      (fun y => (rho ^ 2 + Q y / lambda y) ^ c • fderiv ℝ u y (b i)) =ᶠ[𝓝 z]
      (fun y => (rho ^ 2 + 2 * agl g f y / lambda y) ^ c •
        fderiv ℝ v y (b i)) := by
    filter_upwards [hQ, hg.fderiv (𝕜 := ℝ)] with y hy hyd
    rw [hy, hyd]
  calc
    _ = ∑ i : Fin 2, aco Gamma v
        (fun y => (rho ^ 2 + 2 * agl g f y / lambda y) ^ c •
          fderiv ℝ v y (b i)) (b i) z := by
      apply Finset.sum_congr rfl
      intro i _
      rw [e98 Gamma _ hg, b4D Gamma v (aaL i)]
    _ = 0 := heq
end PoincareMT.q6
end
end
section
open Set Filter MeasureTheory Topology
open scoped Topology Manifold ContDiff
noncomputable section
universe u
namespace PoincareMT.q6
private theorem sM9 (a : ℕ → ℝ) (ha : ¬ BddAbove (range a)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ (∀ j, 1 ≤ a (k j)) ∧ Tendsto (a ∘ k) atTop atTop := by
  have htail (B : ℝ) (N : ℕ) : ∃ j > N, B < a j := by
    obtain ⟨P, hP⟩ := ((Finset.range (N + 1)).finite_toSet.image a).bddAbove
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := not_bddAbove_iff.mp ha (max B P)
    refine ⟨j, ?_, (le_max_left _ _).trans_lt hj⟩
    by_contra hjN
    have hmem : j ∈ (Finset.range (N + 1) : Set ℕ) := by
      simp only [Finset.mem_coe, Finset.mem_range]
      omega
    have h := hP ⟨j, hmem, rfl⟩
    exact (not_lt_of_ge h) ((le_max_right _ _).trans_lt hj)
  choose next hnext hvalue using fun (j N : ℕ) => htail ((j : ℝ) + 1) N
  let k : ℕ → ℕ := fun j => Nat.recOn j (next 0 0) (fun j old => next (j + 1) old)
  have hk : StrictMono k := strictMono_nat_of_lt_succ fun j => hnext (j + 1) (k j)
  have hb (j : ℕ) : (j : ℝ) + 1 ≤ a (k j) := by
    cases j with
    | zero => exact (hvalue 0 0).le
    | succ j => exact (hvalue (j + 1) (k j)).le
  refine ⟨k, hk, fun j => ?_, ?_⟩
  · exact (le_add_of_nonneg_left (Nat.cast_nonneg j)).trans (hb j)
  · apply tendsto_atTop_mono (fun j => ?_) tendsto_natCast_atTop_atTop
    change (j : ℝ) ≤ a (k j)
    linarith [hb j]
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem nTH
    (g : RiemannianMetric n M) {alpha : ℝ} {f : aZ → M}
    (hf : ContMDiff (𝓡 2) (𝓡 n) ∞ f) (heq : dxD g alpha f)
    (p : aZ) (a : aW) (s : ℝ) (b : M) (z : aW)
    (hz : f ((chartAt aW p).symm (a + s • z)) ∈ (extChartAt (𝓡 n) b).source) :
    let v := fun y => f ((chartAt aW p).symm (a + s • y))
    let u := extChartAt (𝓡 n) b ∘ v
    let Gamma := abq.aaZ
      (g.c7 (extChartAt (𝓡 n) b).symm)
    let q := fun y => 2 * agl g v y / alG (a + s • y)
    ∑ i : Fin 2, ah8.aco Gamma u
      (fun y => (s ^ 2 + q y) ^ (alpha - 1) •
        fderiv ℝ u y (EuclideanSpace.basisFun (Fin 2) ℝ i))
          (EuclideanSpace.basisFun (Fin 2) ℝ i) z = 0 := by
  intro v u Gamma q
  let F := f ∘ (chartAt aW p).symm
  let U := extChartAt (𝓡 n) b ∘ F
  let Q := fun y => 2 * agl g F y / alG y
  have hQ (y : aW) : 0 ≤ Q y :=
    div_nonneg (mul_nonneg (by norm_num) (ckr g F y))
      (buW.2 y).le
  have hq (y : aW) : q y = s ^ 2 * Q (a + s • y) := by
    have h := kLa g F
      ((hf.comp (aTh p)).mdifferentiable (by simp)) a s y
    change agl g v y = _ at h
    dsimp only [q, Q]
    rw [h]
    ring
  have hbase := heq p b (a + s • z) hz
  have h := nTb Gamma U Q hQ a s 1 alpha z
  simp only [one_pow, mul_one] at h
  change _ = (s ^ 2 * (s ^ 2) ^ (alpha - 1)) •
    (∑ i : Fin 2, ah8.aco Gamma U
      (fun y => (1 + Q y) ^ (alpha - 1) •
        fderiv ℝ U y (EuclideanSpace.basisFun (Fin 2) ℝ i))
          (EuclideanSpace.basisFun (Fin 2) ℝ i) (a + s • z)) at h
  rw [hbase, smul_zero] at h
  simpa only [hq, U, F, u, v, Function.comp_def] using h
theorem sNa [CompactSpace M] [T2Space M]
    (g : RiemannianMetric n M) (f : ℕ → aZ → M)
    (hf : ∀ j, Qj (𝓡 2) (𝓡 n) ∞ (f j))
    (hn : ∀ j, ¬ aFp (f j)) {B : ℝ}
    (hbound : ∀ j p, 2 * aPv g (f j) p ≤ B) :
    ∃ (v : C(aZ, M)) (k : ℕ → ℕ), StrictMono k ∧
      ¬ aFp v ∧
      Tendsto (fun j => (⟨f (k j), (hf (k j)).continuous⟩ : C(aZ, M)))
        atTop (𝓝 v) := by
  let C := ∫ _ : aZ, (1 + B) ^ (2 : ℝ) ∂auC.e6
  apply nUs g (alpha := 2) (C := C) (by norm_num) f hf hn
  intro j
  apply integral_mono (gmX g 2 (f j) (hf j)) (integrable_const _)
  intro p
  exact Real.rpow_le_rpow (by have := e96 g (f j) p; positivity)
    (by linarith [hbound j p]) (by norm_num)
theorem sMZ
    (g : RiemannianMetric n M) (f : ℕ → aZ → M)
    (hf : ∀ j, ContMDiff (𝓡 2) (𝓡 n) ∞ (f j))
    (hbound : ¬ ∃ B : ℝ, ∀ j p, 2 * aPv g (f j) p ≤ B) :
    ∃ (k : ℕ → ℕ) (center : ℕ → aZ) (scale : ℕ → ℝ),
      StrictMono k ∧ (∀ j, 0 < scale j ∧ scale j ≤ 1) ∧ Tendsto scale atTop (𝓝 0) ∧
      let v := fun j z => f (k j) ((chartAt aW (center j)).symm (scale j • z))
      (∀ j, ContMDiff (𝓡 2) (𝓡 n) ∞ (v j)) ∧
      (∀ j z, 2 * agl g (v j) z / alG (scale j • z) ∈ Icc 0 1) ∧
      (∀ j, agl g (v j) 0 = 1 / 2) ∧
      (∀ j z, agl g (v j) z ≤ 1 / 2) ∧
      (∀ j, Integrable (agl g (v j)) ∧
        (∫ z, agl g (v j) z) = aOV g (f (k j))) := by
  choose p hp using fun j => sKM g ((hf j).of_le (by simp))
  let a := fun j => 2 * aPv g (f j) (p j)
  have ha : ¬ BddAbove (range a) := by
    rintro ⟨B, hB⟩
    apply hbound
    exact ⟨B, fun j x => (hp j x).trans (hB (mem_range_self j))⟩
  obtain ⟨k, hk, hka, kLT⟩ := sM9 a ha
  let center := fun j => p (k j)
  let scale := fun j => (Real.sqrt (a (k j)))⁻¹
  let v := fun j z => f (k j) ((chartAt aW (center j)).symm (scale j • z))
  have hpos (j : ℕ) : 0 < a (k j) := (by norm_num : (0 : ℝ) < 1).trans_le (hka j)
  have hs (j : ℕ) : 0 < scale j := inv_pos.mpr (Real.sqrt_pos.mpr (hpos j))
  have hs1 (j : ℕ) : scale j ≤ 1 := by
    apply (inv_le_one₀ (Real.sqrt_pos.mpr (hpos j))).mpr
    simpa using Real.sqrt_le_sqrt (hka j)
  have hst : Tendsto scale atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp kLT)
  have hnorm (j : ℕ) := sKP g
    ((hf (k j)).of_le (by simp)) (center j) (hp (k j)) (hpos j)
  refine ⟨k, center, scale, hk, fun j => ⟨hs j, hs1 j⟩, hst, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact (hf (k j)).comp ((aTh (center j)).comp
      (contDiff_id.const_smul (scale j)).contMDiff)
  · intro j z
    exact (hnorm j).2.1 z
  · intro j
    exact (hnorm j).2.2.1
  · intro j z
    exact (hnorm j).2.2.2 z
  · intro j
    exact jhv g ((hf (k j)).of_le (by simp)) (center j) (hs j)
end PoincareMT.q6
end
end
section
open Set MeasureTheory Filter
open scoped ContDiff Topology
noncomputable section
namespace PoincareMT.q6
open Poincare.Analysis.Sobolev.Weak
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
private theorem sJC {O : Set Plane} {u p : Plane → ℝ} {i : Fin 2}
    (hw : aaK i p u O) (c : ℝ) :
    aaK i (fun x => c * p x) (fun x => c * u x) O := by
  intro φ hφ hφc hφO
  simp only [mul_assoc]
  rw [integral_const_mul, integral_const_mul, hw φ hφ hφc hφO, mul_neg]
theorem nTc (f : Plane → ℝ) (a : Plane)
    {s : ℝ} (hs : 0 < s) (r : ℝ) :
    (∫ x in Metric.ball 0 r, s ^ 4 * f (a + s • x)) =
      s ^ 2 * ∫ x in Metric.ball a (s * r), f x := by
  calc
    _ = s ^ 2 * ∫ x in Metric.ball 0 r, s ^ 2 * f (a + s • x) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by dsimp only; ring
    _ = _ := by rw [gmD f a hs, g8P a hs]
theorem nTd {E : Type*} [Qg E] [Qm ℝ E]
    (H : Fin 2 → Fin 2 → Plane → E) (a : Plane) {s : ℝ} (hs : 0 < s) (r : ℝ) :
    aJ5 (fun i j x => s ^ 2 • H i j (a + s • x)) (Metric.ball 0 r) =
      s ^ 2 * aJ5 H (Metric.ball a (s * r)) := by
  unfold aJ5
  have heq (x : Plane) : (∑ i : Fin 2, ∑ j : Fin 2, ‖s ^ 2 • H i j (a + s • x)‖ ^ 2) =
      s ^ 4 * (∑ i : Fin 2, ∑ j : Fin 2, ‖H i j (a + s • x)‖ ^ 2) := by
    simp only [norm_smul, Real.norm_of_nonneg (sq_nonneg s), mul_pow,
      ← Finset.mul_sum, ← pow_mul]
  simp_rw [heq]
  exact nTc (fun x => ∑ i : Fin 2, ∑ j : Fin 2, ‖H i j x‖ ^ 2) a hs r
theorem sJD {E : Type*} [Qg E] [Qm ℝ E]
    (H : Fin 2 → Fin 2 → Plane → E) (a : Plane) {s : ℝ} (hs : 0 < s) (r : ℝ) :
    (∫ x in Metric.ball 0 r, ‖∑ i : Fin 2, s ^ 2 • H i i (a + s • x)‖ ^ 2) =
      s ^ 2 * ∫ x in Metric.ball a (s * r), ‖∑ i : Fin 2, H i i x‖ ^ 2 := by
  simp only [← Finset.smul_sum, norm_smul, Real.norm_of_nonneg (sq_nonneg s), mul_pow,
    ← pow_mul]
  exact nTc (fun x => ‖∑ i : Fin 2, H i i x‖ ^ 2) a hs r
theorem sJE :
    ∃ A B : ℝ, 0 < A ∧ 0 ≤ B ∧ ∀ (m : ℕ) (a : Plane) {R : ℝ}, 0 < R →
      ∀ {u : Plane → Qa ℝ (Fin m)}
        {p : Fin 2 → Plane → Qa ℝ (Fin m)}
        {H : Fin 2 → Fin 2 → Plane → Qa ℝ (Fin m)},
      MemLp u 2 (volume.restrict (Metric.ball a R)) →
      (∀ i, MemLp (p i) 2 (volume.restrict (Metric.ball a R))) →
      (∀ i b, aaK i (fun x => p i x b) (fun x => u x b) (Metric.ball a R)) →
      (∀ i j, MemLp (H i j) 2 (volume.restrict (Metric.ball a R))) →
      (∀ i j b, aaK j (fun x => H i j x b) (fun x => p i x b)
        (Metric.ball a R)) →
      ∀ r : ℝ, 0 < r → r ≤ R / 4 →
        aJ5 H (Metric.ball a r) ≤
          A * (r / R) ^ 2 * aJ5 H (Metric.ball a R) +
            B * ∫ x in Metric.ball a R, ‖∑ i : Fin 2, H i i x‖ ^ 2 := by
  obtain ⟨A, B, hA, hB, hbound⟩ := sJF
  refine ⟨A, B, hA, hB, ?_⟩
  intro m a R hR u p H hu hp hw hH hwH r hr hrR
  let v : Plane → Qa ℝ (Fin m) := fun x => u (a + R • x)
  let P : Fin 2 → Plane → Qa ℝ (Fin m) := fun i x => R • p i (a + R • x)
  let J : Fin 2 → Fin 2 → Plane → Qa ℝ (Fin m) :=
    fun i j x => R ^ 2 • H i j (a + R • x)
  have hpre : (fun x : Plane => a + R • x) ⁻¹' Metric.ball a R = Metric.ball 0 1 := by
    simpa only [mul_one] using enD a hR 1
  have hv : MemLp v 2 (volume.restrict (Metric.ball 0 1)) := by
    simpa only [hpre] using dxB hu a hR
  have hP (i) : MemLp (P i) 2 (volume.restrict (Metric.ball 0 1)) := by
    have hm : MemLp (fun x => p i (a + R • x)) 2
        (volume.restrict (Metric.ball 0 1)) := by
      simpa only [hpre] using dxB (hp i) a hR
    exact hm.const_smul R
  have hJ (i j) : MemLp (J i j) 2 (volume.restrict (Metric.ball 0 1)) := by
    have hm : MemLp (fun x => H i j (a + R • x)) 2
        (volume.restrict (Metric.ball 0 1)) := by
      simpa only [hpre] using dxB (hH i j) a hR
    exact hm.const_smul (R ^ 2)
  have hvP (i b) : aaK i (fun x => P i x b) (fun x => v x b)
      (Metric.ball 0 1) := by
    simpa only [P, v, PiLp.smul_apply, smul_eq_mul, hpre] using
      e92 (hw i b) a hR
  have hPJ (i j b) : aaK j (fun x => J i j x b) (fun x => P i x b)
      (Metric.ball 0 1) := by
    have h := sJC (e92 (hwH i j b) a hR) R
    change aaK j (fun x => R * (R * H i j (a + R • x) b))
      (fun x => R * p i (a + R • x) b) _ at h
    change aaK j (fun x => R ^ 2 * H i j (a + R • x) b)
      (fun x => R * p i (a + R • x) b) _
    simpa only [pow_two, mul_assoc, hpre] using h
  have hb := hbound m hv hP hvP hJ hPJ (r / R) (div_pos hr hR)
    ((div_le_iff₀ hR).mpr (by nlinarith))
  change aJ5 J (Metric.ball 0 (r / R)) ≤
    A * (r / R) ^ 2 * aJ5 J (Metric.ball 0 1) +
      B * ∫ x in Metric.ball 0 1, ‖∑ i : Fin 2, J i i x‖ ^ 2 at hb
  simp only [J, nTd H a hR, sJD H a hR,
    mul_div_cancel₀ _ hR.ne', mul_one] at hb
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hR)).mp
  convert hb using 1 <;> first | rfl | ring
end PoincareMT.q6
end
end
section
open Set MeasureTheory Filter
open scoped ContDiff Topology
noncomputable section
namespace PoincareMT.q6
open Poincare.Analysis.Sobolev.Weak
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
private theorem sKA :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : Plane → ℝ}
      {p : Fin 2 → Plane → ℝ} {H : Fin 2 → Fin 2 → Plane → ℝ},
      MemLp u 2 volume → (∀ i, MemLp (p i) 2 volume) →
      (∀ i, aaK i (p i) u univ) →
      (∀ i j, MemLp (H i j) 2 volume) →
      (∀ i j, aaK j (H i j) (p i) univ) →
      (∀ i j x, x ∉ Metric.ball (0 : Plane) (3 / 2) → H i j x = 0) →
      aJ5 H univ ≤ C *
        ((∫ x, ∑ i : Fin 2, p i x ^ 2) + (∫ x, u x ^ 2) +
          ∫ x, (∑ i : Fin 2, H i i x) ^ 2) := by
  have sKB : closure (Metric.ball (0 : Plane) 2) = Metric.closedBall 0 2 :=
    closure_ball _ (by norm_num)
  have nTu : closure (Metric.ball (0 : Plane) (3 / 2)) =
      Metric.closedBall 0 (3 / 2) := closure_ball _ (by norm_num)
  obtain ⟨C, hC, hb⟩ := nTv gmJ
    Metric.isOpen_ball (sKB ▸ isCompact_closedBall _ _) (subset_univ _)
    Metric.isOpen_ball (nTu ▸ isCompact_closedBall _ _)
    (by rw [nTu]; exact Metric.closedBall_subset_ball (by norm_num))
  refine ⟨C, hC, ?_⟩
  intro u p H hu hp hw hH hwH hz
  let f : Plane → ℝ := fun x => -(∑ i : Fin 2, H i i x)
  have hf : MemLp f 2 volume := (memLp_finsetSum _ (fun i _ => hH i i)).neg
  have aqc (j : Fin 2) : MemLp
      (fun x => ∑ i : Fin 2, gmJ.a x i j * p i x) 2 volume := by
    simpa [gmJ, Matrix.one_apply] using hp j
  have heq := nTw
    (fun i => (hp i).restrict (Metric.ball (0 : Plane) 2))
    (fun i => (hH i i).restrict (Metric.ball (0 : Plane) 2))
    (fun i => (hwH i i).restrict Metric.isOpen_ball (subset_univ _))
  obtain ⟨K, hKm, hKw, hKb⟩ := hb hu hf hp hw aqc (by
    intro φ hφ hc hs
    simpa [gmJ, Matrix.one_apply, f,
      Poincare.Analysis.Elliptic.Iteration.aeK] using heq φ hφ hc hs)
  have hae (i j : Fin 2) : K i j =ᵐ[volume.restrict
      (Metric.ball (0 : Plane) (3 / 2))] H i j :=
    aaK.ae_eq Metric.isOpen_ball (hKw i j)
      ((hwH i j).restrict Metric.isOpen_ball (subset_univ _))
      ((hKm i j).locallyIntegrable (by norm_num))
      (((hH i j).restrict _).locallyIntegrable (by norm_num))
  have hident : (∫ x in Metric.ball (0 : Plane) (3 / 2),
      ∑ j : Fin 2, ∑ i : Fin 2, K i j x ^ 2) = aJ5 H univ := by
    calc
      _ = ∫ x in Metric.ball (0 : Plane) (3 / 2),
          ∑ j : Fin 2, ∑ i : Fin 2, H i j x ^ 2 := by
        apply integral_congr_ae
        filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hae i j]
          with x hx
        simp only [hx]
      _ = ∫ x, ∑ j : Fin 2, ∑ i : Fin 2, H i j x ^ 2 :=
        setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun x hx => by simp [hz _ _ x hx])
      _ = _ := by
        simp only [aJ5, Measure.restrict_univ, Real.norm_eq_abs, sq_abs]
        exact integral_congr_ae (Eventually.of_forall fun x => Finset.sum_comm)
  rw [hident] at hKb
  have aMk := integrable_finsetSum Finset.univ fun i _ => (hp i).integrable_sq
  have hfint : Integrable (fun x => (∑ i : Fin 2, H i i x) ^ 2) volume :=
    (memLp_finsetSum _ (fun i _ => hH i i)).integrable_sq
  have gmK : (∫ x in Metric.ball (0 : Plane) 2, ∑ i : Fin 2, p i x ^ 2) ≤
      ∫ x, ∑ i : Fin 2, p i x ^ 2 :=
    setIntegral_le_integral aMk (Eventually.of_forall fun x =>
      Finset.sum_nonneg fun i _ => sq_nonneg (p i x))
  have cYj : (∫ x in Metric.ball (0 : Plane) 2, u x ^ 2) ≤ ∫ x, u x ^ 2 :=
    setIntegral_le_integral hu.integrable_sq
    (Eventually.of_forall fun x => sq_nonneg (u x))
  have hfmono : (∫ x in Metric.ball (0 : Plane) 2, (∑ i : Fin 2, H i i x) ^ 2) ≤
      ∫ x, (∑ i : Fin 2, H i i x) ^ 2 := setIntegral_le_integral hfint
    (Eventually.of_forall fun x => sq_nonneg (∑ i : Fin 2, H i i x))
  simp only [f, neg_sq] at hKb
  exact hKb.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add gmK cYj) hfmono) hC)
theorem kLf {m : ℕ} {μ : Measure Plane}
    {u : Plane → Qa ℝ (Fin m)} (hu : MemLp u 2 μ) :
    (∑ b : Fin m, ∫ x, (u x b) ^ 2 ∂μ) = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  have hc (b : Fin m) : MemLp (fun x => u x b) 2 μ :=
    (EuclideanSpace.proj (𝕜 := ℝ) b).comp_memLp' hu
  rw [← integral_finsetSum _ (fun b _ => (hc b).integrable_sq)]
  exact integral_congr_ae (Eventually.of_forall fun x =>
    (EuclideanSpace.real_norm_sq_eq (u x)).symm)
theorem sJ4 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ)
      {u : Plane → Qa ℝ (Fin m)}
      {p : Fin 2 → Plane → Qa ℝ (Fin m)}
      {H : Fin 2 → Fin 2 → Plane → Qa ℝ (Fin m)},
      MemLp u 2 volume → (∀ i, MemLp (p i) 2 volume) →
      (∀ i b, aaK i (fun x => p i x b) (fun x => u x b) univ) →
      (∀ i j, MemLp (H i j) 2 volume) →
      (∀ i j b, aaK j (fun x => H i j x b) (fun x => p i x b) univ) →
      (∀ i j x, x ∉ Metric.ball (0 : Plane) (3 / 2) → H i j x = 0) →
      aJ5 H univ ≤ C *
        ((∫ x, ∑ i : Fin 2, ‖p i x‖ ^ 2) + (∫ x, ‖u x‖ ^ 2) +
          ∫ x, ‖∑ i : Fin 2, H i i x‖ ^ 2) := by
  obtain ⟨C, hC, hb⟩ := sKA
  refine ⟨C, hC, ?_⟩
  intro m u p H hu hp hw hH hwH hz
  have hc {v : Plane → Qa ℝ (Fin m)} (hv : MemLp v 2 volume) (b : Fin m) :
      MemLp (fun x => v x b) 2 volume := (EuclideanSpace.proj (𝕜 := ℝ) b).comp_memLp' hv
  have hbound (b : Fin m) := hb (hc hu b) (fun i => hc (hp i) b) (fun i => hw i b)
    (fun i j => hc (hH i j) b) (fun i j => hwH i j b)
    (fun i j x hx => by rw [hz i j x hx]; rfl)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun b _ => hbound b
  rw [← kLg
    (fun i j => by simpa only [Measure.restrict_univ] using hH i j)] at hsum
  have aMk (b : Fin m) (i : Fin 2) : Integrable (fun x => (p i x b) ^ 2) volume :=
    ((EuclideanSpace.proj (𝕜 := ℝ) b).comp_memLp' (hp i)).integrable_sq
  have oR : (∑ b : Fin m, ∫ x, ∑ i : Fin 2, (p i x b) ^ 2) =
      ∫ x, ∑ i : Fin 2, ‖p i x‖ ^ 2 := by
    simp_rw [integral_finsetSum _ (fun i _ => aMk _ i)]
    rw [Finset.sum_comm]
    simp_rw [kLf (hp _)]
    exact (integral_finsetSum _ (fun i _ => (hp i).norm.integrable_sq)).symm
  have htrace : (∑ b : Fin m, ∫ x, (∑ i : Fin 2, H i i x b) ^ 2) =
      ∫ x, ‖∑ i : Fin 2, H i i x‖ ^ 2 := by
    have r8 (x : Plane) (b : Fin m) :
        (∑ i : Fin 2, H i i x) b = ∑ i : Fin 2, H i i x b :=
      map_sum (EuclideanSpace.proj (𝕜 := ℝ) b) (fun i : Fin 2 => H i i x) Finset.univ
    simpa only [r8] using
      kLf (memLp_finsetSum Finset.univ (fun i _ => hH i i))
  simpa only [← Finset.mul_sum, Finset.sum_add_distrib, oR,
    kLf hu, htrace] using hsum
end PoincareMT.q6
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {N : Type*} [Qb N] [T3Space N]
  [Qv N] [Qd (Qa ℝ (Fin n)) N]
  [Qe (𝓡 n) ∞ N]
theorem nQl
    (g : RiemannianMetric n N) (D : aO g)
    (hc : mC g) (hsec : D.ahW)
    {o p : N} {c : ℝ}
    (oW : letI := g.toMetricSpace;
      Poincare.Riemannian.ayY.aDP o c = {p}) :
    ∃ e : Diffeomorph (𝓡 n) (𝓡 n) (EuclideanSpace ℝ (Fin n)) N ∞, e 0 = p := by
  obtain ⟨f, Y, Φ, hf, enh, hY, _, sDF, hzero, amZ, hadd, hs, _, _, aao⟩ :=
    g.sDG D hc hsec oW
  exact g.sB4 p hf enh hY sDF
    hzero amZ hadd hs aao
end PoincareMT.RiemannianMetric
end
end
section
open Set
open scoped Topology Manifold ContDiff Bundle
open Poincare.Topology.Plane.Curves
namespace PoincareMT.Topology.Surface.ajc
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  {F : Qi (Qa ℝ (Fin 2)) M}
  {lo : ℝ → ℝ} {a b ua wa ub wb ra rb : ℝ}
  (B : ajc F lo a b ua wa ub wb ra rb)
theorem tfP :
    B.akz = (fun t => B.coordinates (m8.symm (t, 0))) ''
      Icc (0 : ℝ) 1 := by
  have hab : a ≤ b := by
    simpa only [B.cuts.A_zero, B.cuts.cGR] using (B.cuts.separated 0
      ⟨by linarith [B.cuts.radius_pos], B.cuts.radius_pos⟩).le
  have hi : (fun t : ℝ => a + t * (b - a)) '' Icc (0 : ℝ) 1 = Icc a b := by
    simpa using
      ((continuous_const : Qs (fun _ : ℝ => a)).add
        (continuous_id.mul_const (b - a))).continuousOn.image_Icc_of_monotoneOn
        (zero_le_one : (0 : ℝ) ≤ 1) (fun x _ y _ hxy =>
          add_le_add_right (mul_le_mul_of_nonneg_right hxy (sub_nonneg.mpr hab)) a)
  rw [akz, ← hi, image_image]
  exact image_congr (fun t _ => (B.fbM t).symm)
theorem n45 (right : Bool) {q : M}
    (acR : q ∈ B.akz)
    (j8 : q ∈ (B.ajE right).map '' Icc (0 : ℝ) 1) :
    q = (B.ajE right).map 0 := by
  rw [B.tfP] at acR
  obtain ⟨x, hx, acR⟩ := acR
  obtain ⟨t, ht, rfl⟩ := j8
  have hsource {x z : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
      (hz : z ∈ Icc (0 : ℝ) (B.height x)) :
      m8.symm (x, z) ∈ B.coordinates.source := by
    apply B.a2C
    rw [B.a7A]
    simpa only [mem_ofPred_eq, m8.apply_symm_apply, mem_Icc] using
      And.intro hx hz
  rw [B.bSf] at acR
  let e : ℝ := if right then 1 else 0
  have he : e ∈ Icc (0 : ℝ) 1 := by cases right <;> simp [e]
  change B.coordinates (m8.symm (x, 0)) =
    B.coordinates (m8.symm (e, t * B.height e)) at acR
  have hpoint := B.coordinates.injOn
    (hsource hx ⟨le_rfl, (B.height_pos hx).le⟩)
    (hsource he
      ⟨mul_nonneg ht.1 (B.height_pos he).le,
        (mul_le_mul_of_nonneg_right ht.2 (B.height_pos he).le).trans_eq
          (one_mul _)⟩) acR
  have hz := congrArg (fun p => (m8 p).2) hpoint
  simp only [m8.apply_symm_apply] at hz
  have ht0 : t = 0 := (mul_eq_zero.mp hz.symm).resolve_right
    (B.height_pos he).ne'
  rw [ht0]
end PoincareMT.Topology.Surface.ajc
end
section
open Set Filter
open scoped Topology Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf Poincare.Topology.Plane.Curves
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface
private theorem n6R
    {lo : ℝ → ℝ} {a u w : ℝ} (P : c8B lo a u w)
    {Q : (ℝ × ℝ) → ℝ × ℝ} {t η : ℝ}
    (hQ : Qz ℝ Q (t, η)) (hη : η ∈ P.parameter.target)
    (he : (fun z : ℝ => Q (t, z)) =ᶠ[𝓝 η]
      fun z => (a + P.parameter.symm z * u, lo a + P.parameter.symm z * w)) :
    fderiv ℝ Q (t, η) (0, 1) = deriv P.parameter.symm η • (u, w) := by
  have hi := ((P.ce9 η hη).contDiffAt
    (P.parameter.open_target.mem_nhds hη)).differentiableAt (by simp) |>.hasDerivAt
  have hd := hQ.hasFDerivAt.comp_hasDerivAt η
    ((hasDerivAt_const η t).prodMk (hasDerivAt_id η))
  have hr := ((hi.mul_const u).const_add a).prodMk ((hi.mul_const w).const_add (lo a))
  have h := hd.unique (hr.congr_of_eventuallyEq he)
  simpa only [Prod.smul_mk, smul_eq_mul] using h
namespace afO.aE6.azF
variable {S : Type*} [Qb S]
  [Qd Plane S] [Qe (𝓡 2) ∞ S]
  {D : afO (M := S)} {e : D.ajr} {R : D.regions}
  {C : Qi Plane S} {a b : ℝ}
  {G : D.aE6 e R C a b} {ua wa ub wb : ℝ}
  {P : aF9 G.lower (G.parameter a) (G.parameter b) ua wa ub wb}
  {δ ra rb : ℝ} (B : G.azF P δ ra rb)
theorem tfq :
    ∃ r : ℝ, 0 < r ∧ B.cyY 0 = r • G.frame.symm (ua, wa) := by
  let Q := B.faces.cuts.coordinates B.faces.acq B.faces.ajT
  let η := B.faces.height 0
  have sW : m8.symm (0, η) ∈ B.faces.rE := by
    rw [B.faces.a7A]
    simpa only [mem_ofPred_eq, m8.apply_symm_apply] using
      (show (0 : ℝ) ∈ Icc 0 1 ∧ 0 ≤ η ∧ η ≤ B.faces.height 0 from
        ⟨by simp, (B.faces.height_pos (by simp)).le, le_rfl⟩)
  have hs := (B.faces.a2C sW).1.1.2
  change m8 (m8.symm (0, η)) ∈ Q.source at hs
  rw [m8.apply_symm_apply] at hs
  have hQ := ((B.faces.cuts.eoL B.faces.acq B.faces.ajT).contDiffAt
    (Q.open_source.mem_nhds hs)).differentiableAt (by simp)
  have hη : η ∈ B.faces.cuts.left.parameter.target := by
    dsimp only [η]
    rw [B.faces.c8p]
    exact B.faces.cuts.left.parameter.map_source B.faces.interface.ce3
  have he : (fun z : ℝ => Q (0, z)) =ᶠ[𝓝 η] fun z =>
      (G.parameter a + B.faces.cuts.left.parameter.symm z * ua,
        G.lower (G.parameter a) + B.faces.cuts.left.parameter.symm z * wa) := by
    filter_upwards [B.faces.cuts.left.parameter.open_target.mem_nhds hη] with z hz
    exact (B.faces.cuts.a33 _ _ _).trans
      ((fGp _ _ _ _).trans (B.faces.cuts.left.eJS hz))
  have hd := n6R B.faces.cuts.left hQ hη he
  refine ⟨deriv B.faces.cuts.left.parameter.symm η,
    B.faces.cuts.left.n6S hη, ?_⟩
  dsimp only [cyY]
  rw [B.faces.aJ7, B.faces.interface.dyB, ← B.faces.c8p]
  rw [hd, map_smul]
theorem kRZ :
    ∃ r : ℝ, 0 < r ∧ B.cyY (Fin.last B.faces.interface.count) =
      r • G.frame.symm (ub, wb) := by
  let Q := B.faces.cuts.coordinates B.faces.acq B.faces.ajT
  let η := B.faces.height 1
  have sW : m8.symm (1, η) ∈ B.faces.rE := by
    rw [B.faces.a7A]
    simpa only [mem_ofPred_eq, m8.apply_symm_apply] using
      (show (1 : ℝ) ∈ Icc 0 1 ∧ 0 ≤ η ∧ η ≤ B.faces.height 1 from
        ⟨by simp, (B.faces.height_pos (by simp)).le, le_rfl⟩)
  have hs := (B.faces.a2C sW).1.1.2
  change m8 (m8.symm (1, η)) ∈ Q.source at hs
  rw [m8.apply_symm_apply] at hs
  have hQ := ((B.faces.cuts.eoL B.faces.acq B.faces.ajT).contDiffAt
    (Q.open_source.mem_nhds hs)).differentiableAt (by simp)
  have hη : η ∈ B.faces.cuts.right.parameter.target := by
    dsimp only [η]
    rw [B.faces.crF]
    exact B.faces.cuts.right.parameter.map_source B.faces.interface.ce2
  have he : (fun z : ℝ => Q (1, z)) =ᶠ[𝓝 η] fun z =>
      (G.parameter b + B.faces.cuts.right.parameter.symm z * ub,
        G.lower (G.parameter b) + B.faces.cuts.right.parameter.symm z * wb) := by
    filter_upwards [B.faces.cuts.right.parameter.open_target.mem_nhds hη] with z hz
    exact (B.faces.cuts.a33 _ _ _).trans
      ((fbv _ _ _ _).trans (B.faces.cuts.right.eJS hz))
  have hd := n6R B.faces.cuts.right hQ hη he
  refine ⟨deriv B.faces.cuts.right.parameter.symm η,
    B.faces.cuts.right.n6S hη, ?_⟩
  dsimp only [cyY]
  rw [B.faces.aId, B.faces.interface.cGM, ← B.faces.crF]
  rw [hd, map_smul]
theorem kR0 :
    0 < wa - (B.faces.interface.piece B.faces.agr).linear 1 * ua := by
  have h := B.fFY B.faces.agr 0 (Or.inl rfl)
  obtain ⟨r, hr, he⟩ := B.tfq
  rw [he, map_smul] at h
  have hp := (mul_pos_iff_of_pos_left hr).mp h
  simpa only [B.eJ6, G.frame.apply_symm_apply] using hp
theorem n6T :
    0 < wb - (B.faces.interface.piece B.faces.agp).linear 1 * ub := by
  have hlast : B.faces.agp.succ = Fin.last B.faces.interface.count := by
    apply Fin.ext
    dsimp [ajc.agp]
    have hn := B.faces.interface.count_pos
    omega
  have h := B.fFY B.faces.agp
    (Fin.last B.faces.interface.count) (Or.inr hlast.symm)
  obtain ⟨r, hr, he⟩ := B.kRZ
  rw [he, map_smul] at h
  have hp := (mul_pos_iff_of_pos_left hr).mp h
  simpa only [B.eJ6, G.frame.apply_symm_apply] using hp
theorem n6U (c : Qx (Fin 3) ℝ Plane)
    (hc1 : c.coord 1 = -B.aLQ false)
    (hc2 : c.coord 2 = B.aVv false) :
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧
      B.ajX B.faces.agr.succ - B.ajX 0 = r • (c 1 - c 0) ∧
      G.frame.symm (ua, wa) = s • (c 2 - c 0) := by
  let v := B.ajX B.faces.agr.succ - B.ajX 0
  let d := G.frame.symm (ua, wa)
  have htop : (B.aVv false).linear v = 0 := by
    change (B.aEr B.faces.agr).linear
      (B.ajX B.faces.agr.succ -ᵥ B.ajX B.faces.agr.castSucc) = 0
    rw [AffineMap.linearMap_vsub, vsub_eq_sub,
      B.eoN, B.d4E, sub_self]
  have hx : 0 < (G.frame v).1 := by
    simp only [v, map_sub, ajX, G.frame.apply_symm_apply, Prod.fst_sub]
    exact sub_pos.mpr (B.faces.interface.aof
      (Fin.castSucc_lt_succ (i := B.faces.agr)))
  have hv : 0 < (c.coord 1).linear v := by
    have hy := htop
    change (B.aEr B.faces.agr).linear v = 0 at hy
    rw [B.eJ6] at hy
    rw [hc1]
    change 0 < -(B.aLQ false).linear v
    rw [B.eJT]
    simp only [Bool.false_eq_true, ite_false, neg_neg]
    have hp := mul_pos B.kR0 hx
    nlinarith [congrArg (fun r : ℝ => ua * r) hy]
  have hd : 0 < (c.coord 2).linear d := by
    rw [hc2]
    change 0 < (B.aEr B.faces.agr).linear (G.frame.symm (ua, wa))
    simpa only [B.eJ6, G.frame.apply_symm_apply] using
      B.kR0
  have hv2 : (c.coord 2).linear v = 0 := by rw [hc2]; exact htop
  have hd1 : (c.coord 1).linear d = 0 := by
    rw [hc1]
    change -(B.aLQ false).linear d = 0
    rw [B.eJT]
    simp [d, mul_comm]
  refine ⟨(c.coord 1).linear v, (c.coord 2).linear d, hv, hd, ?_, ?_⟩
  · simpa only [hv2, zero_smul, add_zero] using dNX c v
  · simpa only [hd1, zero_smul, zero_add] using dNX c d
theorem kR1 (c : Qx (Fin 3) ℝ Plane)
    (hc1 : c.coord 1 = -B.aLQ true)
    (hc2 : c.coord 2 = B.aVv true) :
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧
      B.ajX B.faces.agp.castSucc - B.ajX B.faces.agp.succ =
        r • (c 1 - c 0) ∧
      G.frame.symm (ub, wb) = s • (c 2 - c 0) := by
  let v := B.ajX B.faces.agp.castSucc - B.ajX B.faces.agp.succ
  let d := G.frame.symm (ub, wb)
  have htop : (B.aVv true).linear v = 0 := by
    change (B.aEr B.faces.agp).linear
      (B.ajX B.faces.agp.castSucc -ᵥ B.ajX B.faces.agp.succ) = 0
    rw [AffineMap.linearMap_vsub, vsub_eq_sub,
      B.eoN, B.d4E, sub_self]
  have hx : (G.frame v).1 < 0 := by
    simp only [v, map_sub, ajX, G.frame.apply_symm_apply, Prod.fst_sub]
    exact sub_neg.mpr (B.faces.interface.aof Fin.castSucc_lt_succ)
  have hv : 0 < (c.coord 1).linear v := by
    have hy := htop
    change (B.aEr B.faces.agp).linear v = 0 at hy
    rw [B.eJ6] at hy
    rw [hc1]
    change 0 < -(B.aLQ true).linear v
    rw [B.eJT]
    simp only [ite_true]
    have hp := mul_neg_of_pos_of_neg B.n6T hx
    nlinarith [congrArg (fun r : ℝ => ub * r) hy]
  have hd : 0 < (c.coord 2).linear d := by
    rw [hc2]
    change 0 < (B.aEr B.faces.agp).linear (G.frame.symm (ub, wb))
    simpa only [B.eJ6, G.frame.apply_symm_apply] using
      B.n6T
  have hv2 : (c.coord 2).linear v = 0 := by rw [hc2]; exact htop
  have hd1 : (c.coord 1).linear d = 0 := by
    rw [hc1]
    change -(B.aLQ true).linear d = 0
    rw [B.eJT]
    simp [d, mul_comm]
  refine ⟨(c.coord 1).linear v, (c.coord 2).linear d, hv, hd, ?_, ?_⟩
  · simpa only [hv2, zero_smul, add_zero] using dNX c v
  · simpa only [hd1, zero_smul, zero_add] using dNX c d
theorem jlF (hab : a ≤ b) :
    B.ajX 0 = C.symm ((D.edge e.1 e.2).map a) + ra • G.frame.symm (ua, wa) := by
  have h := congrArg (fun z => G.frame.symm (m8 z)) (B.ho9 hab)
  simpa only [m8.apply_symm_apply, G.frame.symm_apply_apply,
    ajc.cPi, ajX] using h.symm
theorem n4b (hab : a ≤ b) :
    B.ajX (Fin.last B.faces.interface.count) =
      C.symm ((D.edge e.1 e.2).map b) + rb • G.frame.symm (ub, wb) := by
  have h := congrArg (fun z => G.frame.symm (m8 z)) (B.hp5 hab)
  simpa only [m8.apply_symm_apply, G.frame.symm_apply_apply,
    ajc.cPi, ajX] using h.symm
theorem n6V
    (hC : Qc (𝓡 2) (𝓡 2) ∞ C C.source)
    (hCi : Qc (𝓡 2) (𝓡 2) ∞ C.symm C.target) (hab : a ≤ b) :
    ∃ r : ℝ, 0 < r ∧
      anp (B.faces.adI (B.faces.agr, true))
        (B.faces.aa5 (B.faces.agr, true)) 1 0 =
        r • mfderiv (𝓡 2) (𝓡 2) C (B.ajX 0) (-G.frame.symm (ua, wa)) := by
  have hF := bH0 C G.frame hC hCi
  have h0 : B.bfb 0 = B.ajX 0 := by
    change (m8.trans G.frame.symm) (B.faces.bCg 0) = _
    rw [B.faces.hwX]
    simp [ajX]
  have h2 : B.bfb 2 = C.symm ((D.edge e.1 e.2).map a) := by
    have hbase := G.cYV a (G.bEW (left_mem_Icc.mpr hab))
    change G.frame.symm (G.parameter a, G.lower (G.parameter a)) = _
    rw [← hbase, G.frame.symm_apply_apply]
  have hne : B.ajX 0 ≠ C.symm ((D.edge e.1 e.2).map a) := by
    rw [← h0, ← h2]
    exact B.bfb.ind.injective.ne (by decide)
  have hsource : segment ℝ (B.ajX 0) (C.symm ((D.edge e.1 e.2).map a)) ⊆ C.source := by
    rw [← h0, ← h2]
    exact (subset_union_right).trans B.kR2
  have himage : (fun t : ℝ => B.faces.adI (B.faces.agr, true)
      (AffineMap.lineMap (B.faces.aa5 (B.faces.agr, true) 1)
        (B.faces.aa5 (B.faces.agr, true) 0) t)) '' Icc (0 : ℝ) 1 ⊆
      C '' segment ℝ (B.ajX 0) (C.symm ((D.edge e.1 e.2).map a)) := by
    rw [B.jlF hab, segment_symm, ← B.ho7 hab]
    have j8 : ((B.faces.pair B.faces.agr).upper.boundary 2).map '' Icc (0 : ℝ) 1 =
        B.faces.akV := B.faces.fbO
    rw [← j8]
    have h := B.faces.ckQ (B.faces.agr, true) 2
    change ((B.faces.pair B.faces.agr).upper.boundary 2).map '' Icc (0 : ℝ) 1 = _ at h
    rw [h]
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    have he : adz (B.faces.aa5 (B.faces.agr, true) ((2 : Fin 3).succAbove 0))
        (B.faces.aa5 (B.faces.agr, true) ((2 : Fin 3).succAbove 1)) (1 - t) =
        AffineMap.lineMap (B.faces.aa5 (B.faces.agr, true) 0)
          (B.faces.aa5 (B.faces.agr, true) 1) (1 - t) := by
      rw [show (2 : Fin 3).succAbove 0 = 0 by decide,
        show (2 : Fin 3).succAbove 1 = 1 by decide]
      simp [adz, AffineMap.lineMap_apply, add_comm]
    dsimp only [Function.comp_apply]
    rw [he]
    change B.faces.adI (B.faces.agr, true)
      (AffineMap.lineMap (B.faces.aa5 (B.faces.agr, true) 0)
        (B.faces.aa5 (B.faces.agr, true) 1) (1 - t)) = _
    rw [AffineMap.lineMap_apply_one_sub]
  have hpoint : B.faces.adI (B.faces.agr, true)
      (B.faces.aa5 (B.faces.agr, true) 1) = C (B.ajX 0) := by
    rw [B.faces.b9s]
    exact B.eoY B.faces.agr 0 (Or.inl rfl)
  obtain ⟨r, hr, hv⟩ := kR3
    (B.faces.adI (B.faces.agr, true)) C (B.faces.aa5 (B.faces.agr, true))
    (B.faces.ce5 hF.1 _) (B.faces.ckO hF.2 _)
    hC hCi (B.faces.bdy _) (by decide : (1 : Fin 3) ≠ 0)
    hne hsource himage hpoint
  refine ⟨r * ra, mul_pos hr B.faces.dNY, ?_⟩
  have he : C.symm ((D.edge e.1 e.2).map a) - B.ajX 0 = ra • (-G.frame.symm (ua, wa)) := by
    rw [B.jlF hab]
    module
  rw [he, map_smul, smul_smul] at hv
  exact hv
theorem tfr
    (g : RiemannianMetric 2 S)
    (hC : Qc (𝓡 2) (𝓡 2) ∞ C C.source)
    (hCi : Qc (𝓡 2) (𝓡 2) ∞ C.symm C.target) (hab : a ≤ b)
    (lines : (Fin B.faces.interface.count × Bool) → List (Plane →ᵃ[ℝ] ℝ))
    (c : Qx (Fin 3) ℝ Plane) (hc0 : c 0 = B.ajX 0)
    (hc1 : c.coord 1 = -B.aLQ false)
    (hc2 : c.coord 2 = B.aVv false) :
    (∑ p : Fin B.faces.interface.count × Bool,
      afF g (B.faces.adI p)
        ((vE.single (B.faces.aa5 p) (B.faces.aa5 p).ind).ac7 (lines p))
        (C (c 0))) +
      g.agT (C (c 0))
        ((mfderiv (𝓡 2) (𝓡 2) C (c 0)) (c 1 - c 0))
        ((mfderiv (𝓡 2) (𝓡 2) C (c 0)) (c 2 - c 0)) = Real.pi := by
  let L : Plane →L[ℝ] Plane := mfderiv (𝓡 2) (𝓡 2) C (c 0)
  obtain ⟨r, s, hr, hs, hu, hd⟩ := B.n6U c hc1 hc2
  obtain ⟨r', hr', ht⟩ := B.jmq hC hCi B.faces.agr
  let A : Plane → (Plane →L[ℝ] Plane) := fun z => mfderiv (𝓡 2) (𝓡 2) C z
  have hL : (mfderiv (𝓡 2) (𝓡 2) C (B.ajX 0) : Plane →L[ℝ] Plane) = L :=
    congrArg A hc0.symm
  have ht' : (anp (B.faces.adI (B.faces.agr, true))
      (B.faces.aa5 (B.faces.agr, true)) 1 2 : Plane) =
      (r' * r) • L (c 1 - c 0) := by
    have h : (anp (B.faces.adI (B.faces.agr, true))
        (B.faces.aa5 (B.faces.agr, true)) 1 2 : Plane) =
        r' • L (B.ajX B.faces.agr.succ - B.ajX 0) :=
      ht.trans (congrArg (fun A : Plane →L[ℝ] Plane =>
        r' • A (B.ajX B.faces.agr.succ - B.ajX 0)) hL)
    rwa [hu, map_smul, smul_smul] at h
  obtain ⟨s', hs', hv⟩ := B.n6V hC hCi hab
  have hv' : (anp (B.faces.adI (B.faces.agr, true))
      (B.faces.aa5 (B.faces.agr, true)) 1 0 : Plane) =
      (s' * s) • (-L (c 2 - c 0)) := by
    have h : (anp (B.faces.adI (B.faces.agr, true))
        (B.faces.aa5 (B.faces.agr, true)) 1 0 : Plane) =
        s' • L (-G.frame.symm (ua, wa)) :=
      hv.trans (congrArg (fun A : Plane →L[ℝ] Plane => s' • A (-G.frame.symm (ua, wa))) hL)
    rwa [hd, map_neg, map_smul, ← smul_neg, smul_smul] at h
  have hx : B.faces.vertex (0, true) = C (c 0) := by
    rw [hc0]
    exact B.eoY B.faces.agr 0 (Or.inl rfl)
  have hF := bH0 C G.frame hC hCi
  have ayv := B.faces.n6s g hF.1 hF.2 lines
  rw [hx, ht', hv', g.b9u _ _ _ (mul_pos hr' hr),
    g.cPf _ _ _ (mul_pos hs' hs), g.eJQ] at ayv
  change _ + g.agT (C (c 0)) (L (c 1 - c 0)) (L (c 2 - c 0)) = _
  rw [ayv]
  ring
theorem tfs
    (g : RiemannianMetric 2 S)
    (hC : Qc (𝓡 2) (𝓡 2) ∞ C C.source)
    (hCi : Qc (𝓡 2) (𝓡 2) ∞ C.symm C.target)
    (lines : (Fin B.faces.interface.count × Bool) → List (Plane →ᵃ[ℝ] ℝ))
    (c : Qx (Fin 3) ℝ Plane)
    (hc0 : c 0 = B.ajX (Fin.last B.faces.interface.count))
    (hc1 : c.coord 1 = -B.aLQ true)
    (hc2 : c.coord 2 = B.aVv true) :
    (∑ p : Fin B.faces.interface.count × Bool,
      afF g (B.faces.adI p)
        ((vE.single (B.faces.aa5 p) (B.faces.aa5 p).ind).ac7 (lines p))
        (C (c 0))) +
      g.agT (C (c 0))
        ((mfderiv (𝓡 2) (𝓡 2) C (c 0)) (c 1 - c 0))
        ((mfderiv (𝓡 2) (𝓡 2) C (c 0)) (c 2 - c 0)) = Real.pi := by
  let L : Plane →L[ℝ] Plane := mfderiv (𝓡 2) (𝓡 2) C (c 0)
  have hlast : B.faces.agp.succ = Fin.last B.faces.interface.count := by
    apply Fin.ext
    dsimp [ajc.agp]
    have hn := B.faces.interface.count_pos
    omega
  obtain ⟨r, s, hr, hs, hu, hd⟩ := B.kR1 c hc1 hc2
  obtain ⟨r', hr', ht⟩ := B.jmr hC hCi B.faces.agp
  let A : Plane → (Plane →L[ℝ] Plane) := fun z => mfderiv (𝓡 2) (𝓡 2) C z
  have hL : (mfderiv (𝓡 2) (𝓡 2) C (B.ajX B.faces.agp.succ) : Plane →L[ℝ] Plane) = L := by
    exact congrArg A (by rw [hlast, hc0])
  have ht' : (anp (B.faces.adI (B.faces.agp, true))
      (B.faces.aa5 (B.faces.agp, true)) 2 1 : Plane) =
      (r' * r) • L (c 1 - c 0) := by
    have h : (anp (B.faces.adI (B.faces.agp, true))
        (B.faces.aa5 (B.faces.agp, true)) 2 1 : Plane) =
        r' • L (B.ajX B.faces.agp.castSucc - B.ajX B.faces.agp.succ) :=
      ht.trans (congrArg (fun A : Plane →L[ℝ] Plane =>
        r' • A (B.ajX B.faces.agp.castSucc - B.ajX B.faces.agp.succ)) hL)
    rwa [hu, map_smul, smul_smul] at h
  obtain ⟨s', hs', hv⟩ := B.kRZ
  have hout := B.gpU hC hCi B.faces.agp
  have bOA : (B.faces.b4Y B.faces.agp : Plane) =
      B.faces.interface.height B.faces.agp.succ • L (B.cyY B.faces.agp.succ) :=
    hout.trans (congrArg (fun A : Plane →L[ℝ] Plane =>
      B.faces.interface.height B.faces.agp.succ • A (B.cyY B.faces.agp.succ)) hL)
  rw [hlast, hv, hd, map_smul, map_smul, smul_smul, smul_smul] at bOA
  have hv' : (anp (B.faces.adI (B.faces.agp, false))
      (B.faces.aa5 (B.faces.agp, false)) 2 1 : Plane) =
      (B.faces.interface.height (Fin.last B.faces.interface.count) * (s' * s)) •
        (-L (c 2 - c 0)) := by
    have h := congrArg Neg.neg bOA
    simpa only [ajc.b4Y, neg_neg, smul_neg, mul_assoc] using h
  have hpos : 0 < B.faces.interface.height (Fin.last B.faces.interface.count) * (s' * s) :=
    mul_pos (B.faces.interface.cGQ _).1 (mul_pos hs' hs)
  have hx : B.faces.vertex (Fin.last B.faces.interface.count, true) = C (c 0) := by
    rw [hc0]
    exact B.eoY B.faces.agp _ (Or.inr hlast.symm)
  have hF := bH0 C G.frame hC hCi
  have ayv := B.faces.n6t g hF.1 hF.2 lines
  rw [hx, ht', hv', g.b9u _ _ _ (mul_pos hr' hr),
    g.cPf _ _ _ hpos, g.eJQ] at ayv
  change _ + g.agT (C (c 0)) (L (c 1 - c 0)) (L (c 2 - c 0)) = _
  rw [ayv]
  ring
theorem s92
    (g : RiemannianMetric 2 S)
    (hC : Qc (𝓡 2) (𝓡 2) ∞ C C.source)
    (hCi : Qc (𝓡 2) (𝓡 2) ∞ C.symm C.target) (hab : a ≤ b)
    (M : (Fin B.faces.interface.count × Bool) → vE)
    (lines : (Fin B.faces.interface.count × Bool) → List (Plane →ᵃ[ℝ] ℝ))
    (hM : ∀ p, M p = (vE.single (B.faces.aa5 p)
      (B.faces.aa5 p).ind).ac7 (lines p))
    (c : Qx (Fin 3) ℝ Plane) (hc0 : c 0 = B.ajX 0)
    (hc1 : c.coord 1 = -B.aLQ false)
    (hc2 : c.coord 2 = B.aVv false) :
    (∑ p, afF g (B.faces.adI p) (M p) (C (c 0))) +
      g.agT (C (c 0))
        ((mfderiv (𝓡 2) (𝓡 2) C (c 0)) (c 1 - c 0))
        ((mfderiv (𝓡 2) (𝓡 2) C (c 0)) (c 2 - c 0)) = Real.pi := by
  have heq : M = fun p => (vE.single (B.faces.aa5 p)
      (B.faces.aa5 p).ind).ac7 (lines p) := funext hM
  subst M
  exact B.tfr g hC hCi hab lines c hc0 hc1 hc2
theorem s94
    (g : RiemannianMetric 2 S)
    (hC : Qc (𝓡 2) (𝓡 2) ∞ C C.source)
    (hCi : Qc (𝓡 2) (𝓡 2) ∞ C.symm C.target)
    (M : (Fin B.faces.interface.count × Bool) → vE)
    (lines : (Fin B.faces.interface.count × Bool) → List (Plane →ᵃ[ℝ] ℝ))
    (hM : ∀ p, M p = (vE.single (B.faces.aa5 p)
      (B.faces.aa5 p).ind).ac7 (lines p))
    (c : Qx (Fin 3) ℝ Plane)
    (hc0 : c 0 = B.ajX (Fin.last B.faces.interface.count))
    (hc1 : c.coord 1 = -B.aLQ true)
    (hc2 : c.coord 2 = B.aVv true) :
    (∑ p, afF g (B.faces.adI p) (M p) (C (c 0))) +
      g.agT (C (c 0))
        ((mfderiv (𝓡 2) (𝓡 2) C (c 0)) (c 1 - c 0))
        ((mfderiv (𝓡 2) (𝓡 2) C (c 0)) (c 2 - c 0)) = Real.pi := by
  have heq : M = fun p => (vE.single (B.faces.aa5 p)
      (B.faces.aa5 p).ind).ac7 (lines p) := funext hM
  subst M
  exact B.tfs g hC hCi lines c hc0 hc1 hc2
theorem tft
    (g : RiemannianMetric 2 S)
    (hC : ContMDiffOn (𝓡 2) (𝓡 2) ∞ C C.source)
    (hCi : ContMDiffOn (𝓡 2) (𝓡 2) ∞ C.symm C.target) (hab : a ≤ b)
    (lines : (Fin B.faces.interface.count × Bool) → List (Plane →ᵃ[ℝ] ℝ)) :
    let q := B.ajX 0
    (∑ p : Fin B.faces.interface.count × Bool,
      afF g (B.faces.adI p)
        ((vE.single (B.faces.aa5 p) (B.faces.aa5 p).ind).ac7 (lines p))
        (C q)) +
      g.agT (C q)
        ((mfderiv (𝓡 2) (𝓡 2) C q) (B.ajX B.faces.agr.succ - q))
        ((mfderiv (𝓡 2) (𝓡 2) C q) (G.frame.symm (ua, wa))) = Real.pi := by
  let q := B.ajX 0
  let L : Plane →L[ℝ] Plane := mfderiv (𝓡 2) (𝓡 2) C q
  obtain ⟨r, hr, ht⟩ := B.jmq hC hCi B.faces.agr
  obtain ⟨s, hs, hv⟩ := B.n6V hC hCi hab
  change (B.faces.dyy B.faces.agr : Plane) =
    r • L (B.ajX B.faces.agr.succ - q) at ht
  dsimp only [ajc.dyy] at ht
  change (anp (B.faces.adI (B.faces.agr, true))
    (B.faces.aa5 (B.faces.agr, true)) 1 0 : Plane) =
    s • L (-G.frame.symm (ua, wa)) at hv
  rw [map_neg] at hv
  have hF := bH0 C G.frame hC hCi
  have ayv := B.faces.n6s g hF.1 hF.2 lines
  have hx := B.eoY B.faces.agr 0 (Or.inl rfl)
  rw [hx, ht, hv, g.b9u _ _ _ hr,
    g.cPf _ _ _ hs, g.eJQ] at ayv
  change _ + g.agT (C q) (L (B.ajX B.faces.agr.succ - q))
    (L (G.frame.symm (ua, wa))) = _
  rw [ayv]
  ring
theorem tfu
    (g : RiemannianMetric 2 S)
    (hC : ContMDiffOn (𝓡 2) (𝓡 2) ∞ C C.source)
    (hCi : ContMDiffOn (𝓡 2) (𝓡 2) ∞ C.symm C.target)
    (lines : (Fin B.faces.interface.count × Bool) → List (Plane →ᵃ[ℝ] ℝ)) :
    let q := B.ajX B.faces.agp.succ
    (∑ p : Fin B.faces.interface.count × Bool,
      afF g (B.faces.adI p)
        ((vE.single (B.faces.aa5 p) (B.faces.aa5 p).ind).ac7 (lines p))
        (C q)) +
      g.agT (C q)
        ((mfderiv (𝓡 2) (𝓡 2) C q) (B.ajX B.faces.agp.castSucc - q))
        ((mfderiv (𝓡 2) (𝓡 2) C q) (G.frame.symm (ub, wb))) = Real.pi := by
  let q := B.ajX B.faces.agp.succ
  let L : Plane →L[ℝ] Plane := mfderiv (𝓡 2) (𝓡 2) C q
  have hlast : B.faces.agp.succ = Fin.last B.faces.interface.count := by
    apply Fin.ext
    dsimp [ajc.agp]
    have hn := B.faces.interface.count_pos
    omega
  obtain ⟨r, hr, ht⟩ := B.jmr hC hCi B.faces.agp
  change (B.faces.dk3 B.faces.agp : Plane) =
    r • L (B.ajX B.faces.agp.castSucc - q) at ht
  dsimp only [ajc.dk3] at ht
  obtain ⟨s, hs, hd⟩ := B.kRZ
  have hout := B.gpU hC hCi B.faces.agp
  change (B.faces.b4Y B.faces.agp : Plane) =
    B.faces.interface.height B.faces.agp.succ •
      L (B.cyY B.faces.agp.succ) at hout
  rw [hlast, hd, map_smul, smul_smul] at hout
  have hv : (anp (B.faces.adI (B.faces.agp, false))
      (B.faces.aa5 (B.faces.agp, false)) 2 1 : Plane) =
      (B.faces.interface.height (Fin.last B.faces.interface.count) * s) •
        (-L (G.frame.symm (ub, wb))) := by
    have h := congrArg Neg.neg hout
    simpa only [ajc.b4Y, neg_neg, smul_neg] using h
  have hpos := mul_pos (B.faces.interface.cGQ (Fin.last B.faces.interface.count)).1 hs
  have hF := bH0 C G.frame hC hCi
  have ayv := B.faces.n6t g hF.1 hF.2 lines
  have hx := B.eoY B.faces.agp
    (Fin.last B.faces.interface.count) (Or.inr hlast.symm)
  have hx' : B.faces.vertex (Fin.last B.faces.interface.count, true) = C q := by
    simpa only [q, hlast] using hx
  rw [hx', ht, hv, g.b9u _ _ _ hr,
    g.cPf _ _ _ hpos, g.eJQ] at ayv
  change _ + g.agT (C q) (L (B.ajX B.faces.agp.castSucc - q))
    (L (G.frame.symm (ub, wb))) = _
  rw [ayv]
  ring
end afO.aE6.azF
end PoincareMT.Topology.Surface
end
end
section
open Set Filter Classical
open scoped Topology Manifold ContDiff Bundle Matrix
open Poincare.Topology.Plane.anf Poincare.Topology.Plane.Triangles
namespace PoincareMT.Topology.Surface.ajc
variable {S : Type*} [Qb S] [T2Space S]
  [Qd (Qa ℝ (Fin 2)) S] [Qe (𝓡 2) ∞ S]
  {F : Qi Plane S}
  {lo : ℝ → ℝ} {a b ua wa ub wb ra rb : ℝ}
  (B : ajc F lo a b ua wa ub wb ra rb)
omit [T2Space S] in
theorem n6P (v : Fin (B.interface.count + 1) × Bool) :
    B.vertex v ∈ frontier B.carrier := by
  obtain ⟨i, hi⟩ : ∃ i : Fin B.interface.count, v.1 = i.castSucc ∨ v.1 = i.succ := by
    by_cases h : v.1.val < B.interface.count
    · exact ⟨⟨v.1.val, h⟩, Or.inl (Fin.ext rfl)⟩
    · refine ⟨B.agp, Or.inr (Fin.ext ?_)⟩
      have hn := B.interface.count_pos
      have hv := v.1.isLt
      simp only [agp, Fin.val_succ]
      omega
  have ht : B.cut v.1 ∈ Icc (B.cut i.castSucc) (B.cut i.succ) := by
    rcases hi with hi | hi
    · rw [hi]
      exact left_mem_Icc.mpr (B.aof Fin.castSucc_lt_succ).le
    · rw [hi]
      exact right_mem_Icc.mpr (B.aof Fin.castSucc_lt_succ).le
  have hh : B.height (B.cut v.1) = B.interface.height v.1 := by
    rw [B.ce4 ht]
    rcases hi with hi | hi
    · rw [hi]
      exact (B.a1s i).1
    · rw [hi]
      exact (B.a1s i).2
  have hunit : B.cut v.1 ∈ Icc (0 : ℝ) 1 := by
    constructor
    · simpa only [B.aJ7] using B.aof.monotone (Fin.zero_le v.1)
    · simpa only [B.aId] using B.aof.monotone (Fin.le_last v.1)
  apply B.hv9
  · rw [B.a7A]
    simp only [mem_ofPred_eq, m8.apply_symm_apply, hh]
    refine ⟨hunit, ?_⟩
    have hpos := (B.interface.cGQ v.1).1
    cases v.2 <;> simp [hpos.le]
  · simp only [m8.apply_symm_apply, hh]
    cases v.2 <;> simp
omit [T2Space S] in
theorem n6Q {q : S}
    (hnew : ∀ v, q ≠ B.vertex v) (s : Bool) {i j : Fin B.interface.count}
    (hi : q ∈ (B.face (i, s)).carrier) (hj : q ∈ (B.face (j, s)).carrier) : i = j := by
  wlog hij : i < j generalizing i j
  · rcases lt_trichotomy i j with hlt | heq | hgt
    · exact this hi hj hlt
    · exact heq
    · exact (this hj hi hgt).symm
  have hp := (B.pair i).c8D hi
  have hq := (B.pair j).c8D hj
  have hle : i.succ ≤ j.castSucc := hij
  have aap : (m8 (B.coordinates.symm q)).1 = B.cut i.succ :=
    le_antisymm hp.1.2 ((B.aof.monotone hle).trans hq.1.1)
  have tfi : (m8 (B.coordinates.symm q)).1 = B.cut j.castSucc :=
    le_antisymm (hp.1.2.trans (B.aof.monotone hle)) hq.1.1
  cases s
  · exact False.elim (hnew (j.castSucc, false) ((B.pair j).fGr hj tfi))
  · apply False.elim (hnew (i.succ, true) ?_)
    simpa only [vertex, if_true, (B.a1s i).2] using
      (B.pair i).fbN hi aap
private theorem tfj {q : S} (hq : q ∈ interior B.carrier)
    (p : Fin B.interface.count × Bool)
    (hunique : ∀ r, q ∈ (B.face r).carrier → r = p) :
    q ∈ interior (B.face p).carrier := by
  have kO : ∀ᶠ z in 𝓝 q, ∀ r, r ≠ p → z ∉ (B.face r).carrier := by
    apply Filter.eventually_all.mpr
    intro r
    by_cases hr : r = p
    · exact Filter.Eventually.of_forall fun _ h => False.elim (h hr)
    · have he := (B.face r).aoL.isOpen_compl.mem_nhds
        (fun h => hr (hunique r h))
      filter_upwards [he] with z hz
      exact fun _ => hz
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [mem_interior_iff_mem_nhds.mp hq, kO] with z hz kO
  obtain ⟨r, hr⟩ := mem_iUnion.mp hz
  by_cases he : r = p
  · simpa only [he] using hr
  · exact False.elim (kO r he hr)
private theorem tfk {q : S}
    (hnew : ∀ v, q ≠ B.vertex v) (p r : Fin B.interface.count × Bool) (hrp : r ≠ p)
    (hq : q ∈ interior (B.face p).carrier) : q ∉ (B.face r).carrier := by
  intro hr
  rcases B.kRV p r (Ne.symm hrp) with ⟨k, l, _, hinter⟩ | ⟨v, hv⟩
  · have he : q ∈ ((B.face p).boundary k).map '' Icc (0 : ℝ) 1 :=
      hinter ▸ ⟨interior_subset hq, hr⟩
    exact ((B.face p).aPE k he).2 hq
  · exact hnew v (hv ⟨interior_subset hq, hr⟩)
omit [T2Space S] in
private theorem tfl {p : Fin B.interface.count × Bool} {z : Plane}
    (hz : z ∈ convexHull ℝ (range (B.aa5 p)))
    (hq : B.adI p z ∈ interior (B.face p).carrier) :
    z ∈ interior (convexHull ℝ (range (B.aa5 p))) := by
  let E := B.adI p
  have hs : z ∈ E.source := B.bdy p hz
  have hopen : IsOpen (E.source ∩ E ⁻¹' interior (B.face p).carrier) :=
    E.continuousOn.isOpen_inter_preimage E.open_source isOpen_interior
  apply mem_interior_iff_mem_nhds.mpr
  apply mem_of_superset (hopen.mem_nhds ⟨hs, hq⟩)
  intro w hw
  rw [B.aLP] at hw
  obtain ⟨v, hv, he⟩ := interior_subset hw.2
  exact E.injOn (B.bdy p hv) hw.1 he ▸ hv
omit [T2Space S] in
private theorem tfm {p : Fin B.interface.count × Bool} {z : Plane}
    (hz : z ∈ interior (convexHull ℝ (range (B.aa5 p)))) :
    B.adI p z ∈ interior (B.face p).carrier := by
  have hopen := (B.adI p).isOpen_image_of_subset_source isOpen_interior
    ((interior_subset (s := convexHull ℝ (range (B.aa5 p)))).trans
      (B.bdy p))
  apply hopen.subset_interior_iff.mpr _ (mem_image_of_mem _ hz)
  rw [B.aLP]
  exact image_mono interior_subset
omit [T2Space S] in
theorem tfn
    (g : RiemannianMetric 2 S)
    (hF : Qc (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qc (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (p : Fin B.interface.count × Bool) (lines : List (Plane →ᵃ[ℝ] ℝ))
    {q : S} (hq : q ∈ interior B.carrier)
    (aTk : q ∈ (B.face p).carrier →
      ∃ (u : ((vE.single (B.aa5 p) (B.aa5 p).ind).ac7 lines).Triangle)
        (v : ((vE.single (B.aa5 p) (B.aa5 p).ind).ac7 lines).Vertex),
        v ∈ u.1 ∧ B.adI p
          (((vE.single (B.aa5 p) (B.aa5 p).ind).ac7 lines).position v) = q) :
    afF g (B.adI p)
      ((vE.single (B.aa5 p) (B.aa5 p).ind).ac7 lines) q =
      if q ∈ (B.face p).carrier then
        if q ∈ interior (B.face p).carrier then 2 * Real.pi else Real.pi else 0 := by
  split_ifs with hp hi
  · obtain ⟨u, v, hv, heq⟩ := aTk hp
    rw [← heq]
    apply gpv g (B.adI p)
      (B.aa5 p) lines (B.ce5 hF p)
      (B.ckO hFi p) (B.bdy p) u v hv
    rw [vE.bxH, vE.bH4]
    apply B.tfl
    · have hm := aMZ
        ((vE.single (B.aa5 p) (B.aa5 p).ind).ac7 lines) u
        (subset_convexHull ℝ _ (by rw [aJD]; exact ⟨v, hv, rfl⟩))
      simpa only [vE.bxH, vE.bH4] using hm
    · exact heq ▸ hi
  · obtain ⟨u, v, hv, heq⟩ := aTk hp
    rw [← heq]
    apply jme g (B.adI p)
      (B.aa5 p) lines (B.ce5 hF p)
      (B.ckO hFi p) (B.bdy p) u v hv
    · exact fun hz => hi (heq ▸ B.tfm hz)
    · rintro ⟨k, hk⟩
      have hvq : B.vertex (B.cyU p k) = q :=
        (B.b9s p k).symm.trans (congrArg (B.adI p) hk |>.trans heq)
      exact (hvq ▸ B.n6P (B.cyU p k)).2 hq
  · exact B.dNO g p lines hp
theorem kQw
    (g : RiemannianMetric 2 S)
    (hF : Qc (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qc (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (lines : (Fin B.interface.count × Bool) → List (Plane →ᵃ[ℝ] ℝ))
    {q : S} (hq : q ∈ interior B.carrier)
    (aTk : ∀ p, q ∈ (B.face p).carrier →
      ∃ (u : ((vE.single (B.aa5 p) (B.aa5 p).ind).ac7 (lines p)).Triangle)
        (v : ((vE.single (B.aa5 p) (B.aa5 p).ind).ac7 (lines p)).Vertex),
        v ∈ u.1 ∧ B.adI p
          (((vE.single (B.aa5 p) (B.aa5 p).ind).ac7 (lines p)).position v) = q) :
    (∑ p : Fin B.interface.count × Bool,
      afF g (B.adI p)
        ((vE.single (B.aa5 p) (B.aa5 p).ind).ac7 (lines p)) q) =
      2 * Real.pi := by
  have hnew (v) : q ≠ B.vertex v := fun he => (he ▸ B.n6P v).2 hq
  simp_rw [B.tfn g hF hFi _ _ hq (aTk _)]
  by_cases hi : ∃ p, q ∈ interior (B.face p).carrier
  · obtain ⟨p, hp⟩ := hi
    rw [Finset.sum_eq_single p]
    · simp only [if_pos (interior_subset hp), if_pos hp]
    · intro r _ hr
      rw [if_neg (B.tfk hnew p r hr hp)]
    · simp
  · have d4A (p) : q ∉ interior (B.face p).carrier := fun hp => hi ⟨p, hp⟩
    simp_rw [if_neg (d4A _)]
    have kH (s : Bool) : ∃ i, q ∈ (B.face (i, s)).carrier := by
      by_contra hnone
      have hnot (i) : q ∉ (B.face (i, s)).carrier := fun hi => hnone ⟨i, hi⟩
      obtain ⟨p, hp⟩ := mem_iUnion.mp (interior_subset hq)
      apply d4A p
      apply B.tfj hq p
      rintro ⟨i, t⟩ ht
      have hps : p.2 ≠ s := by
        intro he
        exact hnot p.1 (he ▸ hp)
      have hts : t ≠ s := fun he => hnot i (he ▸ ht)
      have htp : t = p.2 := by
        cases hs : s <;> cases ht' : t <;> cases hp' : p.2 <;> simp_all
      apply Prod.ext
      · exact B.n6Q hnew t ht (htp.symm ▸ hp)
      · exact htp
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hs (s : Bool) : (∑ i : Fin B.interface.count,
        if q ∈ (B.face (i, s)).carrier then Real.pi else 0) = Real.pi := by
      obtain ⟨i, hi⟩ := kH s
      rw [Finset.sum_eq_single i]
      · exact if_pos hi
      · intro j _ hji
        exact if_neg (fun hj => hji (B.n6Q hnew s hj hi))
      · simp
    simp_rw [hs]
    simp only [Fintype.sum_bool]
    ring
end PoincareMT.Topology.Surface.ajc
end
section
open Set Classical
open scoped Manifold ContDiff Bundle Matrix
open Poincare.Topology.Plane.anf Poincare.Topology.Plane.Triangles
open Poincare.Topology.Plane.Curves
namespace PoincareMT.Topology.Surface.ajc
variable {S : Type*} [Qb S]
  [Qd (Qa ℝ (Fin 2)) S] [Qe (𝓡 2) ∞ S]
  {F : Qi Plane S}
  {lo : ℝ → ℝ} {a b ua wa ub wb ra rb : ℝ}
  (B : ajc F lo a b ua wa ub wb ra rb)
private theorem hu9 (p : Fin B.interface.count × Bool) {w : Plane}
    (hw : w ∈ convexHull ℝ (range (B.aa5 p))) :
    w 0 ∈ Icc (B.cut p.1.castSucc) (B.cut p.1.succ) ∧ w 1 ∈ Icc (0 : ℝ) 1 := by
  change w ∈ {z : Plane | z 0 ∈ Icc (B.cut p.1.castSucc) (B.cut p.1.succ) ∧
    z 1 ∈ Icc (0 : ℝ) 1}
  rw [← dNS (B.aof Fin.castSucc_lt_succ) zero_lt_one]
  rcases p with ⟨i, s⟩
  cases s
  · exact Or.inl hw
  · exact Or.inr hw
theorem n6I (p : Fin B.interface.count × Bool) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) {w : Plane}
    (hw : w ∈ convexHull ℝ (range (B.aa5 p)))
    (heq : B.adI p w = B.coordinates (m8.symm (t, 0))) :
    w = m8.symm (t, 0) := by
  have afm := B.hu9 p hw
  have hsource : m8.symm
      (a5k (fun _ => 0) (B.aur p.1) (m8 w)) ∈
      B.coordinates.source := (B.bdy p hw).2
  have hp := m8.symm.injective
    (B.coordinates.injOn hsource (B.te1 ht).1 heq)
  have hx : w 0 = t := congrArg Prod.fst hp
  have hy : w 1 * B.aur p.1 (w 0) = 0 := by
    have h : 0 + w 1 * (B.aur p.1 (w 0) - 0) = 0 := congrArg Prod.snd hp
    simpa only [sub_zero, zero_add] using h
  have hy0 : w 1 = 0 := (mul_eq_zero.mp hy).resolve_right
    ((B.pair p.1).gap (w 0) afm.1).ne'
  ext k
  fin_cases k <;> simp [m8, hx, hy0]
private theorem te2 (i : Fin B.interface.count) (t : ℝ) :
    B.adI (i, false) (m8.symm (t, 0)) =
      B.coordinates (m8.symm (t, 0)) := by
  change B.coordinates (m8.symm
    (a5k (fun _ => 0) (B.aur i)
      (m8 (m8.symm (t, 0))))) = _
  simp [a5k]
private theorem te3 (i : Fin B.interface.count) {t : ℝ}
    (ht : t ∈ Icc (B.cut i.castSucc) (B.cut i.succ)) :
    m8.symm (t, 0) ∈ convexHull ℝ (range (B.aa5 (i, false))) := by
  rw [show B.aa5 (i, false) = bdz
    (B.aof Fin.castSucc_lt_succ) zero_lt_one from rfl,
    fGm]
  simp only [m8, sub_zero, div_one]
  refine ⟨le_rfl, div_nonneg (sub_nonneg.mpr ht.1)
    (sub_pos.mpr (B.aof Fin.castSucc_lt_succ)).le, ?_⟩
  exact (div_le_one (sub_pos.mpr (B.aof Fin.castSucc_lt_succ))).mpr
    (sub_le_sub_right ht.2 _)
private theorem kRJ {i j : Fin B.interface.count} {t : ℝ}
    (hi : t ∈ Ioo (B.cut i.castSucc) (B.cut i.succ))
    (hj : t ∈ Icc (B.cut j.castSucc) (B.cut j.succ)) : j = i := by
  rcases lt_trichotomy j i with hji | hji | hij
  · have hle : j.succ ≤ i.castSucc := hji
    exact False.elim (not_lt_of_ge (hj.2.trans (B.aof.monotone hle)) hi.1)
  · exact hji
  · have hle : i.succ ≤ j.castSucc := hij
    exact False.elim (not_lt_of_ge ((B.aof.monotone hle).trans hj.1) hi.2)
theorem n6J (i : Fin B.interface.count) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1)
    (hi : t ∈ Ioo (B.cut i.castSucc) (B.cut i.succ))
    (p : Fin B.interface.count × Bool) :
    B.coordinates (m8.symm (t, 0)) ∈ (B.face p).carrier ↔ p = (i, false) := by
  constructor
  · rw [B.aLP]
    rintro ⟨w, hw, heq⟩
    have hpos := B.n6I p ht hw heq
    rw [hpos] at hw
    have hr := B.hu9 p hw
    have hcell : p.1 = i := B.kRJ hi hr.1
    rcases p with ⟨j, s⟩
    dsimp at hcell
    subst j
    cases s
    · rfl
    · have hh := (gpO
        (B.aof (Fin.castSucc_lt_succ (i := i))) zero_lt_one
        (m8.symm (t, 0))).mp hw
      have hpos : 0 < (t - B.cut i.castSucc) / (B.cut i.succ - B.cut i.castSucc) :=
        div_pos (sub_pos.mpr hi.1) (sub_pos.mpr (B.aof Fin.castSucc_lt_succ))
      have hle : (t - B.cut i.castSucc) / (B.cut i.succ - B.cut i.castSucc) ≤ 0 := by
        simpa [m8] using hh.2.1
      exact False.elim (not_lt_of_ge hle hpos)
  · rintro rfl
    rw [B.aLP]
    exact ⟨m8.symm (t, 0), B.te3 i ⟨hi.1.le, hi.2.le⟩,
      B.te2 i t⟩
theorem te4 (i : Fin B.interface.count) {t : ℝ}
    (hi : t ∈ Ioo (B.cut i.castSucc) (B.cut i.succ)) :
    m8.symm (t, 0) ∈ openSegment ℝ
      (B.aa5 (i, false) 0) (B.aa5 (i, false) 1) := by
  rw [openSegment_eq_image_lineMap]
  let s := (t - B.cut i.castSucc) / (B.cut i.succ - B.cut i.castSucc)
  have hd : 0 < B.cut i.succ - B.cut i.castSucc :=
    sub_pos.mpr (B.aof Fin.castSucc_lt_succ)
  have hs : s ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (sub_pos.mpr hi.1) hd,
      (div_lt_one hd).mpr (sub_lt_sub_right hi.2 _)⟩
  refine ⟨s, hs, ?_⟩
  have he : s * (B.cut i.succ - B.cut i.castSucc) = t - B.cut i.castSucc :=
    div_mul_cancel₀ _ hd.ne'
  ext k
  fin_cases k <;>
    simp [aa5, bCf.aa5, AffineMap.lineMap_apply,
      vsub_eq_sub, vadd_eq_add, m8]
  linarith
private theorem kRK (p : Fin B.interface.count × Bool)
    (lines : List (Plane →ᵃ[ℝ] ℝ))
    (u : ((vE.single (B.aa5 p) (B.aa5 p).ind).ac7 lines).Triangle)
    (x : ((vE.single (B.aa5 p) (B.aa5 p).ind).ac7 lines).Vertex)
    (hx : x ∈ u.1) :
    ((vE.single (B.aa5 p) (B.aa5 p).ind).ac7 lines).position x ∈
      convexHull ℝ (range (B.aa5 p)) := by
  let M := (vE.single (B.aa5 p) (B.aa5 p).ind).ac7 lines
  have hr : M.position x ∈ range (acE M u) := by
    rw [aJD]
    exact ⟨x, hx, rfl⟩
  have hs := aMZ M u (subset_convexHull ℝ _ hr)
  simpa only [M, vE.bxH, vE.bH4] using hs
theorem te5 (g : RiemannianMetric 2 S)
    (hF : Qc (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qc (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (lines : (Fin B.interface.count × Bool) → List (Plane →ᵃ[ℝ] ℝ))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (aTk : ∃ (p : Fin B.interface.count × Bool)
      (u : ((vE.single (B.aa5 p) (B.aa5 p).ind).ac7 (lines p)).Triangle)
      (x : ((vE.single (B.aa5 p) (B.aa5 p).ind).ac7 (lines p)).Vertex),
      x ∈ u.1 ∧ B.adI p
        (((vE.single (B.aa5 p) (B.aa5 p).ind).ac7 (lines p)).position x) =
          B.coordinates (m8.symm (t, 0))) :
    (∑ p : Fin B.interface.count × Bool,
      afF g (B.adI p)
        ((vE.single (B.aa5 p) (B.aa5 p).ind).ac7 (lines p))
        (B.coordinates (m8.symm (t, 0)))) = Real.pi := by
  by_cases j8 : ∃ k : Fin (B.interface.count + 1), B.cut k = t
  · obtain ⟨k, hk⟩ := j8
    have hkpos : 0 < k.val := by
      have h : (0 : Fin (B.interface.count + 1)) < k := B.aof.lt_iff_lt.mp
        (by simpa only [B.aJ7, hk] using ht.1)
      exact h
    have eoE : k.val < B.interface.count := by
      have h : k < Fin.last B.interface.count := B.aof.lt_iff_lt.mp
        (by simpa only [B.aId, hk] using ht.2)
      exact h
    let i : Fin B.interface.count := ⟨k.val - 1, by omega⟩
    let j : Fin B.interface.count := ⟨k.val, eoE⟩
    have hi : i.succ = k := by
      apply Fin.ext
      simp only [i, Fin.val_succ]
      omega
    have hj : j.castSucc = k := Fin.ext rfl
    have hp : B.coordinates (m8.symm (t, 0)) = B.vertex (i.succ, false) := by
      simp only [vertex, Bool.false_eq_true, if_false, hi, hk]
    rw [hp]
    exact B.te6 g hF hFi lines i j (hi.trans hj.symm)
  · have aTf : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    rw [← B.dkT] at aTf
    obtain ⟨i, hi⟩ := mem_iUnion.mp aTf
    have hio : t ∈ Ioo (B.cut i.castSucc) (B.cut i.succ) :=
      ⟨lt_of_le_of_ne hi.1 (fun h => j8 ⟨i.castSucc, h⟩),
        lt_of_le_of_ne hi.2 (fun h => j8 ⟨i.succ, h.symm⟩)⟩
    obtain ⟨p, u, x, hx, hpoint⟩ := aTk
    have fbI := B.kRK p (lines p) u x hx
    have o7 : B.coordinates (m8.symm (t, 0)) ∈ (B.face p).carrier := by
      rw [B.aLP]
      exact ⟨_, fbI, hpoint⟩
    have hp := (B.n6J i ht hio p).mp o7
    subst p
    have bSi := B.n6I (i, false) ht fbI hpoint
    have ayv := kRf g (B.adI (i, false))
      (B.aa5 (i, false)) (lines (i, false)) 2
      (B.ce5 hF (i, false)) (B.ckO hFi (i, false))
      (B.bdy (i, false)) u x hx
      (by rw [bSi]; exact B.te4 i hio)
    rw [hpoint] at ayv
    calc
      _ = afF g (B.adI (i, false))
          ((vE.single (B.aa5 (i, false))
            (B.aa5 (i, false)).ind).ac7 (lines (i, false)))
          (B.coordinates (m8.symm (t, 0))) := by
        apply Finset.sum_eq_single (i, false)
        · intro p _ hp
          exact B.dNO g p (lines p)
            ((B.n6J i ht hio p).not.mpr hp)
        · simp
      _ = Real.pi := ayv
theorem s7A (g : RiemannianMetric 2 S)
    (hF : Qc (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qc (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (lines : (Fin B.interface.count × Bool) → List (Plane →ᵃ[ℝ] ℝ))
    {q : S} (hq : q ∈ B.akz)
    (hq0 : q ≠ B.vertex (0, false))
    (hq1 : q ≠ B.vertex (Fin.last B.interface.count, false))
    (aTk : ∃ (p : Fin B.interface.count × Bool)
      (u : ((vE.single (B.aa5 p) (B.aa5 p).ind).ac7 (lines p)).Triangle)
      (x : ((vE.single (B.aa5 p) (B.aa5 p).ind).ac7 (lines p)).Vertex),
      x ∈ u.1 ∧ B.adI p
        (((vE.single (B.aa5 p) (B.aa5 p).ind).ac7 (lines p)).position x) = q) :
    (∑ p : Fin B.interface.count × Bool,
      afF g (B.adI p)
        ((vE.single (B.aa5 p) (B.aa5 p).ind).ac7 (lines p)) q) =
      Real.pi := by
  obtain ⟨x, hx, hxq⟩ := hq
  have hab : a < b := by
    simpa only [B.cuts.A_zero, B.cuts.cGR] using B.cuts.separated 0
      (show (0 : ℝ) ∈ Ioo (-B.cuts.radius) B.cuts.radius from
        ⟨by linarith [B.cuts.radius_pos], B.cuts.radius_pos⟩)
  let t := (x - a) / (b - a)
  have aTf : t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hab).le,
      (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right hx.2 a)⟩
  have a2E : a + t * (b - a) = x := by
    dsimp only [t]
    rw [div_mul_cancel₀ _ (sub_pos.mpr hab).ne']
    ring
  have hpoint : B.coordinates (m8.symm (t, 0)) = q := by
    rw [B.fbM, a2E]
    exact hxq
  have ht0 : t ≠ 0 := by
    intro heq
    apply hq0
    rw [← hpoint, heq]
    simp [vertex, B.aJ7]
  have ht1 : t ≠ 1 := by
    intro heq
    apply hq1
    rw [← hpoint, heq]
    simp [vertex, B.aId]
  have ht : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne aTf.1 ht0.symm, lt_of_le_of_ne aTf.2 ht1⟩
  rw [← hpoint] at aTk ⊢
  exact B.te5 g hF hFi lines ht aTk
end PoincareMT.Topology.Surface.ajc
end
section
open Set Classical
open scoped Topology Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf Poincare.Topology.Plane.Triangles
namespace PoincareMT.Topology.Surface.ajc
variable {S : Type*} [Qb S] [T2Space S]
  [Qd (Qa ℝ (Fin 2)) S] [Qe (𝓡 2) ∞ S]
  {F : Qi Plane S}
  {lo : ℝ → ℝ} {a b ua wa ub wb ra rb : ℝ}
  (B : ajc F lo a b ua wa ub wb ra rb)
omit [T2Space S] in
theorem fGq (right : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    m8 (B.coordinates.symm ((B.ajE right).map t)) =
      (if right then 1 else 0, t * B.height (if right then 1 else 0)) := by
  have he : (B.ajE right).map t = B.coordinates
      (m8.symm (if right then 1 else 0,
        t * B.height (if right then 1 else 0))) := B.bSf right t
  have hb : m8.symm (if right then 1 else 0,
      t * B.height (if right then 1 else 0)) ∈ B.rE := by
    rw [B.a7A]
    simp only [mem_ofPred_eq, m8.apply_symm_apply]
    have hr : (if right then 1 else 0 : ℝ) ∈ Icc (0 : ℝ) 1 := by cases right <;> simp
    exact ⟨hr, mul_nonneg ht.1 (B.height_pos hr).le,
      (mul_le_mul_of_nonneg_right ht.2 (B.height_pos hr).le).trans_eq (one_mul _)⟩
  rw [he, B.coordinates.left_inv (B.a2C hb), m8.apply_symm_apply]
omit [T2Space S] in
theorem kRU (right : Bool) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (v : Fin (B.interface.count + 1) × Bool) :
    (B.ajE right).map t ≠ B.vertex v := by
  intro he
  have jU := congrArg (fun q => m8 (B.coordinates.symm q)) he
  rw [B.fGq right (Ioo_subset_Icc_self ht), B.jmo] at jU
  have hx := congrArg Prod.fst jU
  have hy := congrArg Prod.snd jU
  cases right
  · simp only [Bool.false_eq_true, ↓reduceIte] at hx hy
    have hv : v.1 = 0 := B.aof.injective (by simpa only [B.aJ7] using hx.symm)
    have ju : B.interface.height v.1 = B.height 0 := by
      rw [hv, B.interface.dyB, B.c8p]
    rw [ju] at hy
    have hh := B.height_pos (by norm_num : (0 : ℝ) ∈ Icc 0 1)
    cases hvb : v.2 <;> simp only [hvb, Bool.false_eq_true, ↓reduceIte] at hy <;> nlinarith [ht.1, ht.2]
  · simp only [↓reduceIte] at hx hy
    have hv : v.1 = Fin.last B.interface.count := B.aof.injective
      (by simpa only [B.aId] using hx.symm)
    have ju : B.interface.height v.1 = B.height 1 := by
      rw [hv, B.interface.cGM, B.crF]
    rw [ju] at hy
    have hh := B.height_pos (by norm_num : (1 : ℝ) ∈ Icc 0 1)
    cases hvb : v.2 <;> simp only [hvb, Bool.false_eq_true, ↓reduceIte] at hy <;> nlinarith [ht.1, ht.2]
theorem n6O (right : Bool) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (p : Fin B.interface.count × Bool) :
    (B.ajE right).map t ∈ (B.face p).carrier ↔
      p = if right then (B.agp, false) else (B.agr, true) := by
  constructor
  · intro hp
    have u7 := (B.pair p.1).c8D hp
    rw [B.fGq right (Ioo_subset_Icc_self ht)] at u7
    rcases p with ⟨i, s⟩
    cases right
    · have hi : i = B.agr := by
        apply Fin.ext
        have hc : B.cut i.castSucc = B.cut 0 := by
          rw [B.aJ7]
          exact le_antisymm u7.1.1 (by
            simpa only [B.aJ7] using B.aof.monotone (Fin.zero_le i.castSucc))
        have hh := congrArg Fin.val (B.aof.injective hc)
        exact hh
      subst i
      cases s
      · apply False.elim (B.kRU false ht (0, false) ?_)
        exact (B.pair B.agr).fGr hp (by
          rw [B.fGq false (Ioo_subset_Icc_self ht)]
          exact B.aJ7.symm)
      · rfl
    · have hi : i = B.agp := by
        apply Fin.ext
        have hc : B.cut i.succ = B.cut (Fin.last B.interface.count) := by
          rw [B.aId]
          exact le_antisymm (by
            simpa only [B.aId] using B.aof.monotone (Fin.le_last i.succ)) u7.1.2
        have hv := congrArg Fin.val (B.aof.injective hc)
        simp only [Fin.val_succ, Fin.val_last] at hv
        change i.val = B.interface.count - 1
        omega
      subst i
      cases s
      · rfl
      · apply False.elim (B.kRU true ht (B.agp.succ, true) ?_)
        have hx : (m8 (B.coordinates.symm ((B.ajE true).map t))).1 =
            B.cut B.agp.succ := by
          rw [B.fGq true (Ioo_subset_Icc_self ht)]
          have he : B.agp.succ = Fin.last B.interface.count := by
            apply Fin.ext
            have hn := B.interface.count_pos
            simp only [agp, Fin.val_succ, Fin.val_last]
            omega
          exact (congrArg B.cut he |>.trans B.aId).symm
        simpa only [vertex, ↓reduceIte, (B.a1s B.agp).2] using
          (B.pair B.agp).fbN hp hx
  · rintro rfl
    cases right
    · exact (B.pair B.agr).upper.aoL.frontier_subset
        ((B.pair B.agr).upper.aPE 2
          ⟨t, Ioo_subset_Icc_self ht, rfl⟩)
    · exact (B.pair B.agp).lower.aoL.frontier_subset
        ((B.pair B.agp).lower.aPE 0
          ⟨t, Ioo_subset_Icc_self ht, rfl⟩)
theorem s7G
    (g : RiemannianMetric 2 S)
    (hF : Qc (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qc (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (lines : (Fin B.interface.count × Bool) → List (Plane →ᵃ[ℝ] ℝ))
    (right : Bool) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (aTk : ∀ p, (B.ajE right).map t ∈ (B.face p).carrier →
      ∃ (u : ((vE.single (B.aa5 p) (B.aa5 p).ind).ac7 (lines p)).Triangle)
        (v : ((vE.single (B.aa5 p) (B.aa5 p).ind).ac7 (lines p)).Vertex),
        v ∈ u.1 ∧ B.adI p
          (((vE.single (B.aa5 p) (B.aa5 p).ind).ac7 (lines p)).position v) =
            (B.ajE right).map t) :
    (∑ p : Fin B.interface.count × Bool,
      afF g (B.adI p)
        ((vE.single (B.aa5 p) (B.aa5 p).ind).ac7 (lines p))
        ((B.ajE right).map t)) = Real.pi := by
  let p : Fin B.interface.count × Bool :=
    if right then (B.agp, false) else (B.agr, true)
  have hp : (B.ajE right).map t ∈ (B.face p).carrier :=
    (B.n6O right ht p).mpr rfl
  rw [Finset.sum_eq_single p]
  · obtain ⟨u, v, hv, heq⟩ := aTk p hp
    rw [← heq]
    apply jme g (B.adI p)
      (B.aa5 p) (lines p) (B.ce5 hF p)
      (B.ckO hFi p) (B.bdy p) u v hv
    · intro hi
      have hopen := (B.adI p).isOpen_image_of_subset_source isOpen_interior
        ((interior_subset (s := convexHull ℝ (range (B.aa5 p)))).trans
          (B.bdy p))
      have n8 : B.adI p
          (((vE.single (B.aa5 p) (B.aa5 p).ind).ac7 (lines p)).position v) ∈
          interior (B.face p).carrier := by
        apply hopen.subset_interior_iff.mpr _ (mem_image_of_mem _ hi)
        rw [B.aLP]
        exact image_mono interior_subset
      have sW := interior_mono (subset_iUnion (fun p => (B.face p).carrier) p) n8
      exact (B.cPt right ⟨t, Ioo_subset_Icc_self ht, rfl⟩).2 (heq ▸ sW)
    · rintro ⟨k, hk⟩
      exact B.kRU right ht (B.cyU p k)
        (heq.symm.trans ((congrArg (B.adI p) hk).symm.trans (B.b9s p k)))
  · intro r _ hr
    exact B.dNO g r (lines r)
      ((B.n6O right ht r).not.mpr hr)
  · simp
end PoincareMT.Topology.Surface.ajc
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
open Poincare.Topology.Plane.Triangles Poincare.Topology.Plane.Curves
open Poincare.Topology.Plane.anf
namespace PoincareMT.Topology.Surface
variable {S : Type*} [Qb S]
  [Qd (Qa ℝ (Fin 2)) S] [Qe (𝓡 2) ∞ S]
omit [Qe (𝓡 2) ∞ S] in
private theorem s7O
    (F : Qi (Qa ℝ (Fin 2)) S)
    (b : Qx (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (hF : Qc (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qc (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hb : convexHull ℝ (range b) ⊆ F.source) {i j : Fin 3} (hij : i ≠ j)
    {η : ℝ → S} (hη : ∀ t ∈ Icc (0 : ℝ) 1, Qh 𝓘(ℝ, ℝ) (𝓡 2) ∞ η t)
    (hinj : InjOn η (Icc (0 : ℝ) 1))
    (hreg : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) η 0 1 ≠ 0)
    (himage : MapsTo η (Icc (0 : ℝ) 1)
      ((fun t : ℝ => F (AffineMap.lineMap (b i) (b j) t)) '' Icc (0 : ℝ) 1))
    (hpoint : η 0 = F (b i)) :
    ∃ a : ℝ, 0 < a ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 2) η 0 1 = a • anp F b i j := by
  let γ := fun t : ℝ => F (AffineMap.lineMap (b i) (b j) t)
  let e := awf F b
  let p := aAu i
  let v := aAu j - aAu i
  have hmap (t : ℝ) : e.symm (p + t • v) = γ t := by
    simpa only [e, p, v, γ, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
      using fbq F b i j t
  have hv : v ≠ 0 := by
    intro hz
    have h := congrArg (bEV b) (sub_eq_zero.mp hz)
    rw [cGJ, cGJ] at h
    exact hij (b.ind.injective h).symm
  have htarget (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : p + t • v ∈ e.target := by
    change p + t • v ∈ ((bEV b).toHomeomorph.toOpenPartialHomeomorph.trans F).source
    refine ⟨mem_univ _, hb ?_⟩
    change bEV b (p + t • v) ∈ convexHull ℝ (range b)
    have heq : p + t • v = AffineMap.lineMap (aAu i) (aAu j) t := by
      simp [p, v, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
    rw [heq, hoC]
    exact (convex_convexHull ℝ (range b)).lineMap_mem
      (subset_convexHull ℝ _ (mem_range_self i)) (subset_convexHull ℝ _ (mem_range_self j)) ht
  obtain ⟨φ, hφ, hmaps, heq, huniq⟩ := aO.jk6
    e (ce0 F b hFi) p v hv htarget hη (by simpa only [hmap] using himage)
  have heq' : EqOn η (γ ∘ φ) (Icc (0 : ℝ) 1) := by
    intro t ht
    simpa only [Function.comp_apply, hmap] using heq t ht
  have hzero : φ 0 = 0 := by
    apply huniq 0 (by simp) 0 (by simp)
    rw [hmap]
    simpa only [γ, AffineMap.lineMap_apply_zero] using hpoint
  have eJN : InjOn φ (Icc (0 : ℝ) 1) := by
    intro s hs t ht he
    apply hinj hs ht
    rw [heq' hs, heq' ht, Function.comp_apply, Function.comp_apply, he]
  have hcont : Qt φ (Icc (0 : ℝ) 1) :=
    fun t ht => (hφ t ht).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn φ (Icc (0 : ℝ) 1) := by
    rcases hcont.strictMonoOn_of_injOn_Icc' zero_le_one eJN with hm | hm
    · exact hm
    · have hn := hm (by simp : (0 : ℝ) ∈ Icc 0 1) (by simp : (1 : ℝ) ∈ Icc 0 1) zero_lt_one
      have hp := (hmaps (by simp : (1 : ℝ) ∈ Icc 0 1)).1
      rw [hzero] at hn
      exact (not_lt_of_ge hp hn).elim
  have hdiff : DifferentiableAt ℝ φ 0 := (hφ 0 (by simp)).differentiableAt (by simp)
  have hnonneg : 0 ≤ deriv φ 0 := by
    have h := hmono.monotoneOn.derivWithin_nonneg (x := 0)
    rwa [hdiff.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 (by simp))] at h
  have aev := jk7
    ((dkR F b hF hFi hb i j (by simp : (0 : ℝ) ∈ Icc 0 1)).1.mdifferentiableAt (by simp))
    ((hη 0 (by simp)).mdifferentiableAt (by simp)) hdiff hzero heq'
  have hne : deriv φ 0 ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at aev
    exact hreg aev
  exact ⟨deriv φ 0, lt_of_le_of_ne hnonneg hne.symm, aev⟩
namespace afO
variable (D : afO (M := S))
theorem s7P (e : D.ajr) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (D.ahk e true) t 1 =
      -mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (D.edge e.1 e.2).map (1 - t) 1 := by
  have hφ : Ql (fun s : ℝ => 1 - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 1
  have h := aO.dym
    ((D.c8n e).mdifferentiable (by simp) (1 - t)) hφ
  exact h.trans (neg_one_smul ℝ _)
theorem s7Q (e : D.ajr) (terminal : Bool) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (D.ahk e terminal) t 1 ≠ 0 := by
  have hbase (s : ℝ) : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (D.edge e.1 e.2).map s 1 ≠ 0 := by
    intro h
    exact (one_ne_zero : (1 : ℝ) ≠ 0)
      ((D.n2S e s) (h.trans (map_zero _).symm))
  cases terminal
  · exact hbase t
  · have hφ : Ql (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    have h := aO.dym
      ((D.c8n e).mdifferentiable (by simp) (1 - t)) hφ
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (D.ahk e true) t 1 = _ at h
    rw [h]
    exact smul_ne_zero (by norm_num : (-1 : ℝ) ≠ 0) (hbase (1 - t))
namespace aNz
variable {D}
  {P : ∀ p : D.vertices, aeO D.radius (p : S)}
  {region : D.vertices → Bool × Bool → D.regions} {chart : D.regions → S}
  {caps : ∀ p, aeO.aqm (P p)
    (fun s => chart (region p s))}
  {e : D.ajr} {R : D.regions} {a b trim : ℝ} {terminal : Bool}
  {G : D.aE6 e R (chartAt (Qa ℝ (Fin 2)) (chart R)).symm a b}
  (E : D.aNz P region chart caps e R G terminal trim)
noncomputable def cGK :
    Qf (𝓡 2) (D.ahk e terminal trim) :=
  -anp ((caps (D.afi e terminal)).coordinates E.ab0)
    (afS (caps (D.afi e terminal)).iO) E.b0f 0
theorem n2T (he : E.aZt = 2) :
    E.cGK = (caps (D.afi e terminal)).cyS E.ab0.1 := by
  dsimp only [TangentSpace]
  unfold cGK
  have hi := congrArg (fun k : Fin 3 =>
    (anp ((caps (D.afi e terminal)).coordinates E.ab0)
      (afS (caps (D.afi e terminal)).iO) k 0 :
        EuclideanSpace ℝ (Fin 2))) (show E.b0f = 1 by simp [b0f, he])
  exact congrArg Neg.neg (hi.trans ((caps _).jk8 E.ab0.1 E.ab0.2))
theorem n2U (he : E.aZt = 1) :
    E.cGK = (caps (D.afi e terminal)).cyT E.ab0.2 := by
  dsimp only [TangentSpace]
  unfold cGK
  have hi := congrArg (fun k : Fin 3 =>
    (anp ((caps (D.afi e terminal)).coordinates E.ab0)
      (afS (caps (D.afi e terminal)).iO) k 0 :
        EuclideanSpace ℝ (Fin 2))) (show E.b0f = 2 by simp [b0f, he])
  exact congrArg Neg.neg (hi.trans ((caps _).jk9 E.ab0.2 E.ab0.1))
private theorem s7R (t : ℝ) :
    (caps (D.afi e terminal)).coordinates E.ab0
      (AffineMap.lineMap
        (afS (caps (D.afi e terminal)).iO E.b0f)
        (afS (caps (D.afi e terminal)).iO 0) t) =
    (((caps (D.afi e terminal)).face E.ab0).boundary E.aZt).map (1 - t) := by
  rw [(caps _).amf]
  rcases E.eJO with he | he
  all_goals
    simp only [he, b0f]
    rw [← AffineMap.lineMap_apply_one_sub]
    congr 1
    simp [adz, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm,
      Fin.succAbove, Fin.lt_def]
theorem n2V (aIF : trim ∈ Ioo (0 : ℝ) 1) :
    ∃ a : ℝ, 0 < a ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (D.ahk e terminal) trim 1 =
        a • E.cGK := by
  let η := fun t : ℝ => D.ahk e terminal (trim * (1 - t))
  have hη : Qj 𝓘(ℝ, ℝ) (𝓡 2) ∞ η :=
    (D.jla e terminal).comp
      ((contDiff_const.mul (contDiff_const.sub contDiff_id)).contMDiff :
        Qj 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => trim * (1 - t)))
  have apA (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      trim * (1 - t) ∈ Icc (0 : ℝ) trim := by
    constructor <;> nlinarith [aIF.1, ht.1, ht.2]
  have hφ : Ql (fun t : ℝ => trim * (1 - t)) (-trim) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_sub 1).const_mul trim
  have abx := aO.dym (φ := fun t : ℝ => trim * (1 - t))
    ((D.jla e terminal).mdifferentiable (by simp) (trim * (1 - 0))) hφ
  change mfderiv 𝓘(ℝ, ℝ) (𝓡 2) η 0 1 = _ at abx
  dsimp only [TangentSpace] at abx ⊢
  have heval := congrArg (fun t : ℝ =>
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (D.ahk e terminal) t 1 : Qa ℝ (Fin 2)))
    (show trim * (1 - (0 : ℝ)) = trim by ring)
  have dkS := abx.trans (congrArg (fun v : Qa ℝ (Fin 2) => (-trim) • v) heval)
  have fFP : InjOn η (Icc (0 : ℝ) 1) := by
    intro s hs t ht he
    have hst := D.n2W e terminal
      ⟨(apA s hs).1, (apA s hs).2.trans aIF.2.le⟩
      ⟨(apA t ht).1, (apA t ht).2.trans aIF.2.le⟩ he
    nlinarith [aIF.1]
  have s7S : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) η 0 1 ≠ 0 := by
    intro hz
    exact (smul_ne_zero (neg_ne_zero.mpr aIF.1.ne')
      (D.s7Q e terminal trim)) (dkS.symm.trans hz)
  have himage : MapsTo η (Icc (0 : ℝ) 1)
      ((fun t : ℝ => (caps (D.afi e terminal)).coordinates E.ab0
        (AffineMap.lineMap
          (afS (caps (D.afi e terminal)).iO E.b0f)
          (afS (caps (D.afi e terminal)).iO 0) t)) '' Icc (0 : ℝ) 1) := by
    intro t ht
    have hmem : η t ∈ D.ahk e terminal '' Icc 0 trim :=
      ⟨trim * (1 - t), apA t ht, rfl⟩
    rw [← E.jlb] at hmem
    obtain ⟨u, hu, heq⟩ := hmem
    refine ⟨1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, ?_⟩
    exact (E.s7R (1 - u)).trans (by simpa only [sub_sub_cancel] using heq)
  have hpoint : η 0 = (caps (D.afi e terminal)).coordinates E.ab0
      (afS (caps (D.afi e terminal)).iO E.b0f) := by
    simpa [η] using E.hoE.symm
  obtain ⟨c, hc, hcap⟩ := s7O
    ((caps (D.afi e terminal)).coordinates E.ab0)
    (afS (caps (D.afi e terminal)).iO)
    ((caps _).bLd E.ab0) ((caps _).cYR E.ab0)
    ((caps _).aVt E.ab0)
    (show E.b0f ≠ 0 by unfold b0f; split_ifs <;> decide)
    (fun t _ => hη.contMDiffAt) fFP s7S himage hpoint
  refine ⟨c / trim, div_pos hc aIF.1, ?_⟩
  have heq := dkS.symm.trans hcap
  have jg := congrArg (fun v : Qa ℝ (Fin 2) => (-trim)⁻¹ • v) heq
  simp [smul_smul, aIF.1.ne', mul_comm, neg_smul] at jg
  unfold cGK
  convert jg using 1 <;> first | rfl | simp [div_eq_mul_inv, smul_neg]
end aNz
namespace aE6
variable {D} {e : D.ajr} {R : D.regions}
  {C : Qi (Qa ℝ (Fin 2)) S} {a b : ℝ}
  (G : D.aE6 e R C a b)
theorem n2X {t : ℝ} (ht : t ∈ G.parameter.source) :
    0 < deriv G.parameter t := by
  have hd := (G.jlc.contDiffAt (G.parameter.open_source.mem_nhds ht)).differentiableAt
    (by simp)
  have hi := (G.s7T.contDiffAt
    (G.parameter.open_target.mem_nhds (G.parameter.map_source ht))).differentiableAt (by simp)
  have hnonneg := G.kQx.monotoneOn.derivWithin_nonneg (x := t)
  rw [hd.derivWithin (G.parameter.open_source.uniqueDiffOn t ht)] at hnonneg
  have heq : (G.parameter.symm ∘ G.parameter) =ᶠ[𝓝 t] id := by
    filter_upwards [G.parameter.open_source.mem_nhds ht] with s hs
    exact G.parameter.left_inv hs
  have hprod : deriv G.parameter.symm (G.parameter t) * deriv G.parameter t = 1 := by
    rw [← deriv_comp t hi hd, heq.deriv_eq, deriv_id]
  apply lt_of_le_of_ne hnonneg
  intro hz
  rw [← hz, mul_zero] at hprod
  norm_num at hprod
private theorem kQy
    (hC : Qc (𝓡 2) (𝓡 2) ∞ C C.source)
    {u : ℝ} (hu : u ∈ G.parameter.target) :
    Qh 𝓘(ℝ, ℝ) (𝓡 2) ∞ (fun s : ℝ => C (G.frame.symm (s, G.lower s))) u := by
  have hl := G.a9X.contDiffAt (G.parameter.open_target.mem_nhds hu)
  have w8 : Qh 𝓘(ℝ, ℝ) (𝓡 2) ∞
      (fun s : ℝ => G.frame.symm (s, G.lower s)) u :=
    (G.frame.symm.contDiff.contDiffAt.comp u (contDiffAt_id.prodMk hl)).contMDiffAt
  exact (hC.contMDiffAt (C.open_source.mem_nhds (G.kQz u hu))).comp u w8
private theorem n2Y
    (hC : Qc (𝓡 2) (𝓡 2) ∞ C C.source)
    {t : ℝ} (ht : t ∈ G.parameter.source) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (D.edge e.1 e.2).map t 1 =
      deriv G.parameter t • mfderiv 𝓘(ℝ, ℝ) (𝓡 2)
        (fun s : ℝ => C (G.frame.symm (s, G.lower s))) (G.parameter t) 1 := by
  have heq : (D.edge e.1 e.2).map =ᶠ[𝓝 t]
      (fun s : ℝ => C (G.frame.symm (s, G.lower s))) ∘ G.parameter := by
    filter_upwards [G.parameter.open_source.mem_nhds ht] with s hs
    exact G.fFQ s hs
  have hd : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (D.edge e.1 e.2).map t =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 2)
        ((fun s : ℝ => C (G.frame.symm (s, G.lower s))) ∘ G.parameter) t := heq.mfderiv_eq
  have h := congrArg (fun L : ℝ →L[ℝ] Qa ℝ (Fin 2) => L 1) hd
  exact h.trans (aO.dym
    ((G.kQy hC (G.parameter.map_source ht)).mdifferentiableAt (by simp))
    ((G.jlc.contDiffAt (G.parameter.open_source.mem_nhds ht)).differentiableAt
      (by simp)).hasDerivAt)
namespace azF
variable {G} {ua wa ub wb : ℝ}
  {P : aF9 G.lower (G.parameter a) (G.parameter b) ua wa ub wb}
  {δ ra rb : ℝ} (B : G.azF P δ ra rb)
private theorem fFR (i : Fin B.faces.interface.count) (t : ℝ) :
    B.faces.adI (i, false)
      (AffineMap.lineMap (B.faces.aa5 (i, false) 0)
        (B.faces.aa5 (i, false) 1) t) =
      C (G.frame.symm
        (G.parameter a +
          (B.faces.cut i.castSucc + t * (B.faces.cut i.succ - B.faces.cut i.castSucc)) *
            (G.parameter b - G.parameter a),
        G.lower (G.parameter a +
          (B.faces.cut i.castSucc + t * (B.faces.cut i.succ - B.faces.cut i.castSucc)) *
            (G.parameter b - G.parameter a)))) := by
  have h := (B.faces.pair i).n2Z
    (B.faces.interface.aKJ B.faces.acq B.faces.ajT i).parameter.open_target
    contDiffOn_const
    ((B.faces.interface.aKJ B.faces.acq B.faces.ajT i).cPe
      B.faces.ajT) t
  rw [fbl, (B.faces.pair i).fFS] at h
  change B.faces.adI (i, false)
      (AffineMap.lineMap (B.faces.aa5 (i, false) 0)
        (B.faces.aa5 (i, false) 1) t) =
      B.faces.coordinates (m8.symm
        (B.faces.cut i.castSucc + t * (B.faces.cut i.succ - B.faces.cut i.castSucc), 0)) at h
  rw [h, B.bLe, G.jld]
theorem n20 (hab : a < b)
    (hC : Qc (𝓡 2) (𝓡 2) ∞ C C.source) :
    ∃ c : ℝ, 0 < c ∧
      anp (B.faces.adI (B.faces.agr, false))
        (B.faces.aa5 (B.faces.agr, false)) 0 1 =
      c • mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (D.edge e.1 e.2).map a 1 := by
  let w := B.faces.cut B.faces.agr.succ - B.faces.cut B.faces.agr.castSucc
  let d := G.parameter b - G.parameter a
  have hw : 0 < w := sub_pos.mpr (B.faces.aof Fin.castSucc_lt_succ)
  have hd : 0 < d := sub_pos.mpr (G.dyo hab)
  have ha := G.bEW (left_mem_Icc.mpr hab.le)
  have hp := G.n2X ha
  have u7 : Ql (fun t : ℝ => G.parameter a + t * (w * d)) (w * d) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w * d)).const_add (G.parameter a)
  have aak : (fun t : ℝ => B.faces.adI (B.faces.agr, false)
      (AffineMap.lineMap (B.faces.aa5 (B.faces.agr, false) 0)
        (B.faces.aa5 (B.faces.agr, false) 1) t)) =
      (fun s : ℝ => C (G.frame.symm (s, G.lower s))) ∘
        (fun t : ℝ => G.parameter a + t * (w * d)) := by
    funext t
    rw [B.fFR]
    have hz : B.faces.agr.castSucc = 0 := rfl
    simp only [hz, B.faces.aJ7, zero_add, Function.comp_apply, w, d, mul_assoc]
  have hv := aO.dym
    (φ := fun t : ℝ => G.parameter a + t * (w * d))
    (by simpa only [zero_mul, add_zero] using
      (G.kQy hC (G.parameter.map_source ha)).mdifferentiableAt (by simp)) u7
  have he := G.n2Y hC ha
  refine ⟨w * d / deriv G.parameter a, div_pos (mul_pos hw hd) hp, ?_⟩
  dsimp only [TangentSpace] at hv he ⊢
  unfold anp
  rw [aak]
  have hpoint := congrArg (fun t : ℝ =>
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun s : ℝ => C (G.frame.symm (s, G.lower s))) t 1 :
      EuclideanSpace ℝ (Fin 2))) (show G.parameter a + 0 * (w * d) = G.parameter a by ring)
  have hv' := hv.trans (congrArg (fun v : Qa ℝ (Fin 2) => (w * d) • v) hpoint)
  exact hv'.trans (by rw [he, smul_smul, div_mul_cancel₀ _ hp.ne']; congr 2)
theorem n21 (hab : a < b)
    (hC : Qc (𝓡 2) (𝓡 2) ∞ C C.source) :
    ∃ c : ℝ, 0 < c ∧
      anp (B.faces.adI (B.faces.agp, false))
        (B.faces.aa5 (B.faces.agp, false)) 1 0 =
      c • (-mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (D.edge e.1 e.2).map b 1) := by
  let w := B.faces.cut B.faces.agp.succ - B.faces.cut B.faces.agp.castSucc
  let d := G.parameter b - G.parameter a
  have hw : 0 < w := sub_pos.mpr (B.faces.aof Fin.castSucc_lt_succ)
  have hd : 0 < d := sub_pos.mpr (G.dyo hab)
  have hb := G.bEW (right_mem_Icc.mpr hab.le)
  have hp := G.n2X hb
  have u7 : Ql (fun t : ℝ => G.parameter b - t * (w * d)) (-(w * d)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w * d)).const_sub (G.parameter b)
  have aak : (fun t : ℝ => B.faces.adI (B.faces.agp, false)
      (AffineMap.lineMap (B.faces.aa5 (B.faces.agp, false) 1)
        (B.faces.aa5 (B.faces.agp, false) 0) t)) =
      (fun s : ℝ => C (G.frame.symm (s, G.lower s))) ∘
        (fun t : ℝ => G.parameter b - t * (w * d)) := by
    funext t
    rw [← AffineMap.lineMap_apply_one_sub, B.fFR]
    have hlast : B.faces.agp.succ = Fin.last B.faces.interface.count := by
      apply Fin.ext
      have hn := B.faces.interface.count_pos
      simp only [ajc.agp, Fin.val_succ, Fin.val_last]
      omega
    have heq : G.parameter a +
        (B.faces.cut B.faces.agp.castSucc +
          (1 - t) * (B.faces.cut B.faces.agp.succ - B.faces.cut B.faces.agp.castSucc)) *
            (G.parameter b - G.parameter a) = G.parameter b - t * (w * d) := by
      dsimp only [w, d]
      rw [hlast, B.faces.aId]
      ring
    rw [heq]
    rfl
  have hv := aO.dym
    (φ := fun t : ℝ => G.parameter b - t * (w * d))
    (by simpa only [zero_mul, sub_zero] using
      (G.kQy hC (G.parameter.map_source hb)).mdifferentiableAt (by simp)) u7
  have he := G.n2Y hC hb
  refine ⟨w * d / deriv G.parameter b, div_pos (mul_pos hw hd) hp, ?_⟩
  dsimp only [TangentSpace] at hv he ⊢
  unfold anp
  rw [aak]
  have hpoint := congrArg (fun t : ℝ =>
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun s : ℝ => C (G.frame.symm (s, G.lower s))) t 1 :
      EuclideanSpace ℝ (Fin 2))) (show G.parameter b - 0 * (w * d) = G.parameter b by ring)
  have hv' := hv.trans (congrArg (fun v : Qa ℝ (Fin 2) => (-(w * d)) • v) hpoint)
  exact hv'.trans (by rw [he, smul_neg, smul_smul, div_mul_cancel₀ _ hp.ne', neg_smul]; congr 2)
end azF
end aE6
namespace aGE.aPD
variable {D : afO (M := S)}
  {P : ∀ p : D.vertices, aeO D.radius (p : S)}
  {region : D.vertices → Bool × Bool → D.regions} {chart : D.regions → S}
  {caps : ∀ p, aeO.aqm (P p)
    (fun s => chart (region p s))}
  {cut : D.ajr → Bool → ℝ} {e : D.ajr} {R : D.regions}
  {Q : D.aGE e R
    (chartAt (Qa ℝ (Fin 2)) (chart R)).symm (cut e false) (1 - cut e true)}
  (L : D.aNz P region chart caps e R (Q.piece Q.asn) false (cut e false))
  (T : D.aNz P region chart caps e R (Q.piece Q.asR) true (cut e true))
  (K : Q.aPD L.direction T.direction)
  {r δ : ℝ}
theorem s7U
    (B : (Q.piece Q.asn).azF (K.atz Q.asn) δ r r) :
    ∃ a : ℝ, 0 < a ∧
      anp
        (B.faces.adI (B.faces.agr, false))
        (B.faces.aa5 (B.faces.agr, false)) 0 1 = a • L.cGK := by
  have aIF : cut e false ∈ Ioo (0 : ℝ) 1 := by
    simpa only [Q.aJ7] using Q.ceZ 0
  obtain ⟨a, ha, he⟩ := B.n20 (Q.aAR Q.asn)
    (contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞))
  obtain ⟨b, hb, hc⟩ := L.n2V aIF
  dsimp only [TangentSpace] at he hc ⊢
  change mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (D.edge e.1 e.2).map (cut e false) 1 = _ at hc
  have hp := congrArg (fun t : ℝ =>
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (D.edge e.1 e.2).map t 1 : Qa ℝ (Fin 2)))
    (show Q.cut Q.asn.castSucc = cut e false by rw [Q.ceY, Q.aJ7])
  refine ⟨a * b, mul_pos ha hb, ?_⟩
  exact he.trans ((congrArg (fun v : Qa ℝ (Fin 2) => a • v) (hp.trans hc)).trans
    (smul_smul a b _))
theorem s7V
    (B : (Q.piece Q.asR).azF (K.atz Q.asR) δ r r) :
    ∃ a : ℝ, 0 < a ∧
      anp
        (B.faces.adI (B.faces.agp, false))
        (B.faces.aa5 (B.faces.agp, false)) 1 0 = a • T.cGK := by
  have ht := Q.ceZ (Fin.last Q.count)
  rw [Q.aId] at ht
  have aIF : cut e true ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨a, ha, he⟩ := B.n21 (Q.aAR Q.asR)
    (contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞))
  obtain ⟨b, hb, hc⟩ := T.n2V aIF
  dsimp only [TangentSpace] at he hc ⊢
  have hc' := (D.s7P e (cut e true)).symm.trans hc
  have hp := congrArg (fun t : ℝ =>
    (-mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (D.edge e.1 e.2).map t 1 : Qa ℝ (Fin 2)))
    (show Q.cut Q.asR.succ = 1 - cut e true by rw [Q.b9r, Q.aId])
  refine ⟨a * b, mul_pos ha hb, ?_⟩
  exact he.trans ((congrArg (fun v : Qa ℝ (Fin 2) => a • v) (hp.trans hc')).trans
    (smul_smul a b _))
theorem s7W (g : RiemannianMetric 2 S)
    (B : (Q.piece Q.asn).azF (K.atz Q.asn) δ r r)
    (hr : r ≤ 1)
    (lines : (Fin B.faces.interface.count × Bool) →
      List (Qa ℝ (Fin 2) →ᵃ[ℝ] ℝ)) :
    (∑ p : Fin B.faces.interface.count × Bool,
      afF g (B.faces.adI p)
        ((vE.single (B.faces.aa5 p) (B.faces.aa5 p).ind).ac7 (lines p))
        (D.ahk e false (cut e false))) =
      g.agT (D.ahk e false (cut e false))
        L.cGK L.cYS := by
  have jU := bH0
    (chartAt (Qa ℝ (Fin 2)) (chart R)).symm (Q.piece Q.asn).frame
    (contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞))
    (contMDiffOn_chart (I := 𝓡 2) (n := ∞))
  have hpoint : B.faces.vertex (0, false) = D.ahk e false (cut e false) := by
    have h := B.go0 (Q.aAR Q.asn).le
    rw [B.faces.b9s] at h
    simpa [ajc.cyU, ajc.agr,
      Q.ceY, Q.aJ7, ahk] using h
  have ayv := B.faces.n22 g jU.1 jU.2 lines
  obtain ⟨a, ha, hb⟩ := K.s7U L T B
  obtain ⟨b, hbpos, hc⟩ := K.s7X L T B hr
  dsimp only [TangentSpace] at hb hc ⊢
  rw [hpoint] at ayv
  rw [ayv, hb, hc, g.b9u _ _ _ ha,
    g.cPf _ _ _ hbpos]
theorem s7Y (g : RiemannianMetric 2 S)
    (B : (Q.piece Q.asR).azF (K.atz Q.asR) δ r r)
    (hr : r ≤ 1)
    (lines : (Fin B.faces.interface.count × Bool) →
      List (Qa ℝ (Fin 2) →ᵃ[ℝ] ℝ)) :
    (∑ p : Fin B.faces.interface.count × Bool,
      afF g (B.faces.adI p)
        ((vE.single (B.faces.aa5 p) (B.faces.aa5 p).ind).ac7 (lines p))
        (D.ahk e true (cut e true))) =
      g.agT (D.ahk e true (cut e true))
        T.cGK T.cYS := by
  have jU := bH0
    (chartAt (Qa ℝ (Fin 2)) (chart R)).symm (Q.piece Q.asR).frame
    (contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞))
    (contMDiffOn_chart (I := 𝓡 2) (n := ∞))
  have hpoint : B.faces.vertex (Fin.last B.faces.interface.count, false) =
      D.ahk e true (cut e true) := by
    have h := B.go1 (Q.aAR Q.asR).le
    rw [B.faces.b9s] at h
    change B.faces.vertex (B.faces.agp.succ, false) = _ at h
    have hl : B.faces.agp.succ = Fin.last B.faces.interface.count := by
      apply Fin.ext
      have hn := B.faces.interface.count_pos
      simp only [ajc.agp, Fin.val_succ, Fin.val_last]
      omega
    rw [hl] at h
    simpa only [Q.b9r, Q.aId, ahk, if_true] using h
  have ayv := B.faces.n23 g jU.1 jU.2 lines
  obtain ⟨a, ha, hb⟩ := K.s7V L T B
  obtain ⟨b, hbpos, hc⟩ := K.s7Z L T B hr
  dsimp only [TangentSpace] at hb hc ⊢
  rw [hpoint] at ayv
  rw [ayv, hb, hc, g.b9u _ _ _ ha,
    g.cPf _ _ _ hbpos]
end aGE.aPD
end afO
end PoincareMT.Topology.Surface
end
section
set_option maxHeartbeats 600000
open Set Classical
open scoped Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf Poincare.Topology.Plane.Triangles
namespace PoincareMT.Topology.Surface.aeO.aqm
variable {S : Type*} [Qb S] [T2Space S]
  [Qd (Qa ℝ (Fin 2)) S] [Qe (𝓡 2) ∞ S]
  {r : S → ℝ} {p : S} {P : aeO r p}
  {x : Bool × Bool → S} (B : aqm P x)
private theorem tbT (a b : Plane) (t : ℝ) :
    adz a b t = AffineMap.lineMap a b t := by
  simp [adz, AffineMap.lineMap_apply, add_comm]
private theorem hrZ (k : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    adz (afS B.iO (k.succAbove 0))
      (afS B.iO (k.succAbove 1)) t ∈
        convexHull ℝ (range (afS B.iO)) := by
  apply (convex_convexHull ℝ _).segment_subset
    (subset_convexHull ℝ _ (mem_range_self (k.succAbove 0)))
    (subset_convexHull ℝ _ (mem_range_self (k.succAbove 1)))
  rw [segment_eq_image_lineMap]
  exact ⟨t, ht, by simp [adz, AffineMap.lineMap_apply, add_comm]⟩
theorem n5o (i : Bool × Bool) (k l : Fin 3)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ((B.face i).boundary k).map t ∈ ((B.face i).boundary l).map '' Icc (0 : ℝ) 1 ↔
      k = l := by
  constructor
  · rintro ⟨s, hs, heq⟩
    rw [B.amf, B.amf] at heq
    have he := (B.coordinates i).injOn
      (B.aVt i (B.hrZ l hs))
      (B.aVt i (B.hrZ k ⟨ht.1.le, ht.2.le⟩)) heq
    have hc := congrArg ((afS B.iO).coord l) he
    simp only [tbT] at hc
    rw [AffineMap.apply_lineMap, AffineMap.apply_lineMap] at hc
    simp only [AffineMap.lineMap_apply_ring, AffineBasis.coord_apply] at hc
    fin_cases k <;> fin_cases l <;>
      norm_num [Fin.succAbove, Fin.lt_def, Fin.ext_iff] at hc ⊢ <;> linarith [ht.1, ht.2]
  · rintro rfl
    exact ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
theorem d4o (i j : Bool × Bool) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    ((B.face i).boundary 0).map t ∈ (B.face j).carrier ↔ j = i := by
  have hi : ((B.face i).boundary 0).map t ∈ (B.face i).carrier := by
    rw [B.aCZ, B.amf]
    exact ⟨_, B.hrZ 0 ⟨ht.1.le, ht.2.le⟩, rfl⟩
  constructor
  · intro hj
    by_contra hji
    have aQm : ((B.face i).boundary 0).map t ∈
        P.a7B i B.scale ∪ P.a7C i B.scale := by
      rcases B.c1g_sector_sides i hi with h | h
      · exact (disjoint_left.mp (P.jlT (Ne.symm hji)) h
          (B.c1g_sector j hj)).elim
      · exact h
    rcases aQm with h | h
    · rw [← B.c8t] at h
      exact (by decide : (0 : Fin 3) ≠ 2)
        ((B.n5o i 0 2 ht).mp h)
    · rw [← B.dkX] at h
      exact (by decide : (0 : Fin 3) ≠ 1)
        ((B.n5o i 0 1 ht).mp h)
  · rintro rfl
    exact hi
private theorem n5p
    (lines : List (Plane →ᵃ[ℝ] ℝ))
    (u : ((vE.single (afS B.iO)
      (afS B.iO).ind).ac7 lines).Triangle)
    (v : ((vE.single (afS B.iO)
      (afS B.iO).ind).ac7 lines).Vertex) (hv : v ∈ u.1) :
    ((vE.single (afS B.iO)
      (afS B.iO).ind).ac7 lines).position v ∈
        convexHull ℝ (range (afS B.iO)) := by
  let M := (vE.single (afS B.iO)
    (afS B.iO).ind).ac7 lines
  have hr : M.position v ∈ range (acE M u) := by
    rw [aJD]
    exact ⟨v, hv, rfl⟩
  have h := aMZ M u (subset_convexHull ℝ _ hr)
  simpa only [M, vE.bxH, vE.bH4] using h
theorem jli (g : RiemannianMetric 2 S)
    (i : Bool × Bool) (k : Fin 3) (lines : List (Plane →ᵃ[ℝ] ℝ))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (aTk : ∃
      (u : ((vE.single (afS B.iO)
        (afS B.iO).ind).ac7 lines).Triangle)
      (v : ((vE.single (afS B.iO)
        (afS B.iO).ind).ac7 lines).Vertex),
      v ∈ u.1 ∧ B.coordinates i
        (((vE.single (afS B.iO)
          (afS B.iO).ind).ac7 lines).position v) =
            ((B.face i).boundary k).map t) :
    afF g (B.coordinates i)
      ((vE.single (afS B.iO)
        (afS B.iO).ind).ac7 lines)
      (((B.face i).boundary k).map t) = Real.pi := by
  obtain ⟨u, v, hv, heq⟩ := aTk
  have hpos := (B.coordinates i).injOn
    (B.aVt i (B.n5p lines u v hv))
    (B.aVt i (B.hrZ k ⟨ht.1.le, ht.2.le⟩))
    (by simpa only [B.amf, Function.comp_apply] using heq)
  have ayv := kRf g (B.coordinates i)
    (afS B.iO) lines k (B.bLd i)
    (B.cYR i) (B.aVt i) u v hv (by
      rw [hpos, openSegment_eq_image_lineMap]
      exact ⟨t, ht, by simp [adz, AffineMap.lineMap_apply, add_comm]⟩)
  rwa [heq] at ayv
theorem n5q (i : Bool) (j : Bool × Bool)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ((B.face (i, true)).boundary 2).map t ∈ (B.face j).carrier ↔ j.1 = i := by
  have kH : ((B.face (i, true)).boundary 2).map t ∈ P.a7B (i, true) B.scale := by
    rw [← B.c8t]
    exact ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
  have hzero : ((B.face (i, true)).boundary 2).map 0 = p := by
    rw [B.c8l _ 0 (by simp)]
    simpa only [zero_mul, Prod.zero_eq_mk] using P.c8m (i, true)
  have hne : ((B.face (i, true)).boundary 2).map t ≠ p := by
    intro he
    have he0 := B.bH3 (i, true) 2 ⟨ht.1.le, ht.2.le⟩
      (by simp : (0 : ℝ) ∈ Icc 0 1) (he.trans hzero.symm)
    linarith [ht.1]
  constructor
  · intro hj
    by_contra hji
    exact hne (P.hq7 (Ne.symm hji) B.c8r.le
      ⟨kH, B.c1g_sector j hj⟩)
  · intro hji
    apply B.jlU j
    rwa [P.jlV (show (i, true).1 = j.1 from hji.symm) B.scale] at kH
theorem n5r (i : Bool) (j : Bool × Bool)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ((B.face (true, i)).boundary 1).map t ∈ (B.face j).carrier ↔ j.2 = i := by
  have kH : ((B.face (true, i)).boundary 1).map t ∈ P.a7C (true, i) B.scale := by
    rw [← B.dkX]
    exact ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
  have hzero : ((B.face (true, i)).boundary 1).map 0 = p := by
    rw [B.dkV _ 0 (by simp)]
    simpa only [zero_mul, Prod.zero_eq_mk] using P.c8m (true, i)
  have hne : ((B.face (true, i)).boundary 1).map t ≠ p := by
    intro he
    have he0 := B.bH3 (true, i) 1 ⟨ht.1.le, ht.2.le⟩
      (by simp : (0 : ℝ) ∈ Icc 0 1) (he.trans hzero.symm)
    linarith [ht.1]
  constructor
  · intro hj
    by_contra hji
    exact hne (P.hq9 (Ne.symm hji) B.c8r.le
      ⟨kH, B.c1g_sector j hj⟩)
  · intro hji
    apply B.jlW j
    rwa [P.jlX (show (true, i).2 = j.2 from hji.symm) B.scale] at kH
theorem tbU (g : RiemannianMetric 2 S) (i : Bool × Bool)
    (lines : Bool × Bool → List (Plane →ᵃ[ℝ] ℝ))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (aTk : ∃
      (u : ((vE.single (afS B.iO)
        (afS B.iO).ind).ac7 (lines i)).Triangle)
      (v : ((vE.single (afS B.iO)
        (afS B.iO).ind).ac7 (lines i)).Vertex),
      v ∈ u.1 ∧ B.coordinates i
        (((vE.single (afS B.iO)
          (afS B.iO).ind).ac7 (lines i)).position v) =
            ((B.face i).boundary 0).map t) :
    (∑ j : Bool × Bool, afF g (B.coordinates j)
      ((vE.single (afS B.iO)
        (afS B.iO).ind).ac7 (lines j))
      (((B.face i).boundary 0).map t)) = Real.pi := by
  rw [Finset.sum_eq_single i]
  · exact B.jli g i 0 (lines i) ht aTk
  · intro j _ hji
    exact B.dNO g j (lines j)
      ((B.d4o i j ht).not.mpr hji)
  · simp
theorem tbV (g : RiemannianMetric 2 S) (i : Bool)
    (lines : Bool × Bool → List (Plane →ᵃ[ℝ] ℝ))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (aTk : ∀ j : Bool, ∃
      (u : ((vE.single (afS B.iO)
        (afS B.iO).ind).ac7 (lines (i, j))).Triangle)
      (v : ((vE.single (afS B.iO)
        (afS B.iO).ind).ac7 (lines (i, j))).Vertex),
      v ∈ u.1 ∧ B.coordinates (i, j)
        (((vE.single (afS B.iO)
          (afS B.iO).ind).ac7 (lines (i, j))).position v) =
            ((B.face (i, true)).boundary 2).map t) :
    (∑ j : Bool × Bool, afF g (B.coordinates j)
      ((vE.single (afS B.iO)
        (afS B.iO).ind).ac7 (lines j))
      (((B.face (i, true)).boundary 2).map t)) = 2 * Real.pi := by
  have ayv (j : Bool) : afF g (B.coordinates (i, j))
      ((vE.single (afS B.iO)
        (afS B.iO).ind).ac7 (lines (i, j)))
      (((B.face (i, true)).boundary 2).map t) = Real.pi := by
    have he := B.hp7 (i := (i, true)) (j := (i, j)) rfl
      ⟨ht.1.le, ht.2.le⟩
    rw [he]
    apply B.jli g (i, j) 2 (lines (i, j)) ht
    simpa only [he] using aTk j
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp only [ayv, Fintype.sum_bool]
    ring
  · intro j _ hji
    apply Finset.sum_eq_zero
    intro k _
    exact B.dNO g (j, k) (lines (j, k))
      ((B.n5q i (j, k) ht).not.mpr hji)
  · simp
theorem tbW (g : RiemannianMetric 2 S) (i : Bool)
    (lines : Bool × Bool → List (Plane →ᵃ[ℝ] ℝ))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (aTk : ∀ j : Bool, ∃
      (u : ((vE.single (afS B.iO)
        (afS B.iO).ind).ac7 (lines (j, i))).Triangle)
      (v : ((vE.single (afS B.iO)
        (afS B.iO).ind).ac7 (lines (j, i))).Vertex),
      v ∈ u.1 ∧ B.coordinates (j, i)
        (((vE.single (afS B.iO)
          (afS B.iO).ind).ac7 (lines (j, i))).position v) =
            ((B.face (true, i)).boundary 1).map t) :
    (∑ j : Bool × Bool, afF g (B.coordinates j)
      ((vE.single (afS B.iO)
        (afS B.iO).ind).ac7 (lines j))
      (((B.face (true, i)).boundary 1).map t)) = 2 * Real.pi := by
  have ayv (j : Bool) : afF g (B.coordinates (j, i))
      ((vE.single (afS B.iO)
        (afS B.iO).ind).ac7 (lines (j, i)))
      (((B.face (true, i)).boundary 1).map t) = Real.pi := by
    have he := B.hp9 (i := (true, i)) (j := (j, i)) rfl
      ⟨ht.1.le, ht.2.le⟩
    rw [he]
    apply B.jli g (j, i) 1 (lines (j, i)) ht
    simpa only [he] using aTk j
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single i]
  · simp only [ayv, Fintype.sum_bool]
    ring
  · intro j _ hji
    apply Finset.sum_eq_zero
    intro k _
    exact B.dNO g (k, j) (lines (k, j))
      ((B.n5r i (k, j) ht).not.mpr hji)
  · simp
theorem tbX (i j : Bool × Bool) {z : Plane}
    (hz : z ∈ interior (convexHull ℝ (range (afS B.iO)))) :
    B.coordinates i z ∈ (B.face j).carrier ↔ j = i := by
  have hi : B.coordinates i z ∈ (B.face i).carrier := by
    rw [B.aCZ]
    exact ⟨z, interior_subset hz, rfl⟩
  have kH (k : Fin 3) :
      B.coordinates i z ∉ ((B.face i).boundary k).map '' Icc (0 : ℝ) 1 := by
    rintro ⟨t, ht, he⟩
    rw [B.amf] at he
    have hpos := (B.coordinates i).injOn
      (B.aVt i (B.hrZ k ht))
      (B.aVt i (interior_subset hz)) he
    have cW := Euler.hr5 (afS B.iO) k
      (Euler.b9v _ _ ▸ mem_image_of_mem _ ht)
    rw [hpos] at cW
    exact cW.2 hz
  constructor
  · intro hj
    by_contra hji
    rcases B.c1g_sector_sides i hi with h | h | h
    · exact disjoint_left.mp (P.jlT (Ne.symm hji)) h
        (B.c1g_sector j hj)
    · exact kH 2 (B.c8t i ▸ h)
    · exact kH 1 (B.dkX i ▸ h)
  · rintro rfl
    exact hi
theorem kQw (g : RiemannianMetric 2 S) (i : Bool × Bool)
    (lines : Bool × Bool → List (Plane →ᵃ[ℝ] ℝ)) {z : Plane}
    (hz : z ∈ interior (convexHull ℝ (range (afS B.iO))))
    (aTk : ∃
      (u : ((vE.single (afS B.iO)
        (afS B.iO).ind).ac7 (lines i)).Triangle)
      (v : ((vE.single (afS B.iO)
        (afS B.iO).ind).ac7 (lines i)).Vertex),
      v ∈ u.1 ∧ B.coordinates i
        (((vE.single (afS B.iO)
          (afS B.iO).ind).ac7 (lines i)).position v) =
            B.coordinates i z) :
    (∑ j : Bool × Bool, afF g (B.coordinates j)
      ((vE.single (afS B.iO)
        (afS B.iO).ind).ac7 (lines j))
      (B.coordinates i z)) = 2 * Real.pi := by
  obtain ⟨u, v, hv, heq⟩ := aTk
  have hpos := (B.coordinates i).injOn
    (B.aVt i (B.n5p (lines i) u v hv))
    (B.aVt i (interior_subset hz)) heq
  have ayv := gpv g (B.coordinates i)
    (afS B.iO) (lines i) (B.bLd i)
    (B.cYR i) (B.aVt i) u v hv (by
      simpa only [vE.bxH, vE.bH4, hpos] using hz)
  rw [heq] at ayv
  rw [Finset.sum_eq_single i]
  · exact ayv
  · intro j _ hji
    exact B.dNO g j (lines j)
      ((B.tbX i j hz).not.mpr hji)
  · simp
theorem tbY (i : Bool × Bool) {q : S}
    (hq : q ∈ (B.face i).carrier)
    (hne : ∀ k : Fin 3, q ≠ B.coordinates i (afS B.iO k)) :
    (∃ z ∈ interior (convexHull ℝ (range (afS B.iO))),
      B.coordinates i z = q) ∨
    ∃ (k : Fin 3) (t : ℝ), t ∈ Ioo (0 : ℝ) 1 ∧ ((B.face i).boundary k).map t = q := by
  rw [B.aCZ] at hq
  obtain ⟨z, hz, heq⟩ := hq
  by_cases hint : z ∈ interior (convexHull ℝ (range (afS B.iO)))
  · exact Or.inl ⟨z, hint, heq⟩
  right
  have cW : z ∈ frontier (convexHull ℝ (range (afS B.iO))) :=
    ⟨subset_closure hz, hint⟩
  rw [dyu] at cW
  obtain ⟨k, hk⟩ := mem_iUnion.mp cW
  rw [← Euler.b9v] at hk
  obtain ⟨t, ht, htz⟩ := hk
  have ht0 : t ≠ 0 := by
    intro h
    subst t
    simp only [adz, zero_smul, add_zero] at htz
    exact hne _ (heq.symm.trans (congrArg (B.coordinates i) htz.symm))
  have ht1 : t ≠ 1 := by
    intro h
    subst t
    simp only [adz, one_smul, add_sub_cancel] at htz
    exact hne _ (heq.symm.trans (congrArg (B.coordinates i) htz.symm))
  refine ⟨k, t, ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩, ?_⟩
  rw [B.amf]
  exact (congrArg (B.coordinates i) htz).trans heq
theorem tbP (g : RiemannianMetric 2 S)
    (lines : Bool × Bool → List (Plane →ᵃ[ℝ] ℝ)) {q : S}
    (hq : ∃ i, q ∈ (B.face i).carrier) (hcenter : q ≠ p)
    (fO : ∀ i, q ≠ B.akN i)
    (kJ : ∀ i, q ≠ B.akO i)
    (aTk : ∀ i, q ∈ (B.face i).carrier → ∃
      (u : ((vE.single (afS B.iO)
        (afS B.iO).ind).ac7 (lines i)).Triangle)
      (v : ((vE.single (afS B.iO)
        (afS B.iO).ind).ac7 (lines i)).Vertex),
      v ∈ u.1 ∧ B.coordinates i
        (((vE.single (afS B.iO)
          (afS B.iO).ind).ac7 (lines i)).position v) = q) :
    (∑ j : Bool × Bool, afF g (B.coordinates j)
      ((vE.single (afS B.iO)
        (afS B.iO).ind).ac7 (lines j)) q) =
      if ∃ (i : Bool × Bool) (t : ℝ), t ∈ Ioo (0 : ℝ) 1 ∧
        ((B.face i).boundary 0).map t = q then Real.pi else 2 * Real.pi := by
  split_ifs with ahd
  · obtain ⟨i, t, ht, heq⟩ := ahd
    have hi : q ∈ (B.face i).carrier := heq ▸
      (B.d4o i i ht).mpr rfl
    have ayv := B.tbU g i lines ht
      (by simpa only [heq] using aTk i hi)
    simpa only [heq] using ayv
  · obtain ⟨i, hi⟩ := hq
    have hne (k : Fin 3) : q ≠ B.coordinates i (afS B.iO k) := by
      fin_cases k
      · change q ≠ B.coordinates i (afS B.iO 0)
        rw [B.hoe]
        exact hcenter
      · change q ≠ B.coordinates (i.1, i.2) (afS B.iO 1)
        rw [B.dNK]
        exact fO i.1
      · change q ≠ B.coordinates (i.1, i.2) (afS B.iO 2)
        rw [B.dNL]
        exact kJ i.2
    rcases B.tbY i hi hne with ⟨z, hz, heq⟩ | ⟨k, t, ht, heq⟩
    · have ayv := B.kQw g i lines hz
        (by simpa only [heq] using aTk i hi)
      simpa only [heq] using ayv
    · fin_cases k
      · exact False.elim (ahd ⟨i, t, ht, heq⟩)
      · have he : ((B.face (true, i.2)).boundary 1).map t = q :=
          (B.hp9 (i := (true, i.2)) (j := i) rfl
            ⟨ht.1.le, ht.2.le⟩).trans heq
        have ayv := B.tbW g i.2 lines ht (by
          intro j
          have hj : q ∈ (B.face (j, i.2)).carrier := he ▸
            (B.n5r i.2 (j, i.2) ht).mpr rfl
          simpa only [he] using aTk (j, i.2) hj)
        simpa only [he] using ayv
      · have he : ((B.face (i.1, true)).boundary 2).map t = q :=
          (B.hp7 (i := (i.1, true)) (j := i) rfl
            ⟨ht.1.le, ht.2.le⟩).trans heq
        have ayv := B.tbV g i.1 lines ht (by
          intro j
          have hj : q ∈ (B.face (i.1, j)).carrier := he ▸
            (B.n5q i.1 (i.1, j) ht).mpr rfl
          simpa only [he] using aTk (i.1, j) hj)
        simpa only [he] using ayv
end PoincareMT.Topology.Surface.aeO.aqm
end
section
open Set Filter
open scoped Topology Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface
theorem tcA
    (M : vE) (P : Finset M.Vertex → Prop) {q : Plane}
    (t : M.Triangle) (hqt : q ∈ M.azs t.1)
    (hlocal : ∀ᶠ z in 𝓝 q, z ∈ M.azs t.1 →
      z ∈ (M.amV P).tobzA.support) : P t.1 := by
  obtain ⟨V, hV, hVo, hqV⟩ := mem_nhds_iff.mp hlocal
  have bH5 : q ∈ closure (interior (M.azs t.1)) := by
    rw [M.hr8 t]
    exact hqt
  obtain ⟨z, hzV, hzt⟩ := Set.Nonempty.of_closure
    ⟨q, hVo.inter_closure ⟨hqV, bH5⟩⟩
  have hsub : V ∩ interior (M.azs t.1) ⊆
      (M.amV P).tobzA.support :=
    fun _ hz => hV hz.1 (interior_subset hz.2)
  apply jl6 M P
    ((hVo.inter isOpen_interior).subset_interior_iff.mpr hsub ⟨hzV, hzt⟩) t
  simpa only [vE.azs, aJD] using interior_subset hzt
theorem tcB
    (M : vE) (P Q : Finset M.Vertex → Prop) {q : Plane}
    (hlocal : (M.amV P).tobzA.support =ᶠ[𝓝 q]
      (M.amV Q).tobzA.support)
    (t : M.Triangle) (hqt : q ∈ M.azs t.1) : P t.1 ↔ Q t.1 := by
  have yI (P Q : Finset M.Vertex → Prop)
      (hlocal : (M.amV P).tobzA.support =ᶠ[𝓝 q]
        (M.amV Q).tobzA.support) (ht : P t.1) : Q t.1 := by
    apply tcA M Q t hqt
    filter_upwards [hlocal] with z hz hzt
    apply hz.mp
    rw [vE.toPlaneComplex_support]
    exact mem_iUnion₂.mpr ⟨t.1, (M.bOy P).mpr ⟨t.2, ht⟩, hzt⟩
  exact ⟨yI P Q hlocal, yI Q P hlocal.symm⟩
def gpG (M : vE) (P : Finset M.Vertex → Prop)
    [DecidablePred P] :
    (M.amV P).Triangle ≃ {t : M.Triangle // P t.1} where
  toFun t := ⟨⟨t.1, ((M.bOy P).mp t.2).1⟩,
    ((M.bOy P).mp t.2).2⟩
  invFun t := ⟨t.1.1, (M.bOy P).mpr ⟨t.1.2, t.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
variable {S : Type*} [Qb S]
  [Qd (Qa ℝ (Fin 2)) S] [Qe (𝓡 2) ∞ S]
theorem fbB
    (g : RiemannianMetric 2 S) (F : Qi Plane S)
    (M : vE) (P : Finset M.Vertex → Prop) [DecidablePred P] (x : S) :
    afF g F (M.amV P) x =
      ∑ t : M.Triangle, if P t.1 then
        ∑ k : Fin 3, if F (acE M t k) = x then
          au8 g F (acE M t) k else 0 else 0 := by
  let c (t : M.Triangle) := ∑ k : Fin 3,
    if F (acE M t k) = x then
      au8 g F (acE M t) k else 0
  have heq : afF g F (M.amV P) x =
      ∑ t : {t : M.Triangle // P t.1}, c t.1 := by
    unfold afF
    rw [← (gpG M P).symm.sum_comp]
    apply Finset.sum_congr rfl
    intro t _
    apply d4v g F _ _ _ x
    simp only [aJD]
    rfl
  rw [heq, ← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter fun t : M.Triangle => P t.1)
    (by simp) c).symm
theorem n5P
    (g : RiemannianMetric 2 S) (F : Qi Plane S)
    (M : vE) (P Q : Finset M.Vertex → Prop)
    (hM : M.tobzA.support ⊆ F.source) {q : Plane} (hq : q ∈ F.source)
    (hlocal : (M.amV P).tobzA.support =ᶠ[𝓝 q]
      (M.amV Q).tobzA.support) :
    afF g F (M.amV P) (F q) =
      afF g F (M.amV Q) (F q) := by
  rw [fbB,
    fbB]
  apply Finset.sum_congr rfl
  intro t _
  by_cases hqt : q ∈ M.azs t.1
  · rw [tcB M P Q hlocal t hqt]
  · have hzero : (∑ k : Fin 3, if F (acE M t k) = F q then
        au8 g F (acE M t) k else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      rw [if_neg]
      intro heq
      have hk : acE M t k ∈ convexHull ℝ (range (acE M t)) :=
        subset_convexHull ℝ _ (mem_range_self k)
      have hkp := F.injOn (hM (aMZ M t hk)) hq heq
      apply hqt
      simpa only [vE.azs, ← aJD, hkp] using hk
    simp only [hzero, ite_self]
end PoincareMT.Topology.Surface
end
end
section
open Set
open scoped Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface
variable {S : Type*} [Qb S]
  [Qd (Qa ℝ (Fin 2)) S] [Qe (𝓡 2) ∞ S]
theorem d4n
    (g : RiemannianMetric 2 S) (F : Qi Plane S)
    (M : vE) {q : S} (hq : q ∉ F '' M.tobzA.support) :
    afF g F M q = 0 := by
  unfold afF
  apply Finset.sum_eq_zero
  intro t _
  apply Finset.sum_eq_zero
  intro k _
  rw [if_neg]
  intro heq
  exact hq ⟨acE M t k,
    aMZ M t (subset_convexHull ℝ _ (mem_range_self k)), heq⟩
theorem kRE
    (g : RiemannianMetric 2 S) (F : Qi Plane S)
    (b : Qx (Fin 3) ℝ Plane) (lines : List (Plane →ᵃ[ℝ] ℝ))
    {q : S} (hq : q ∉ F '' convexHull ℝ (range b)) :
    afF g F ((vE.single b b.ind).ac7 lines) q = 0 := by
  apply d4n
  simpa only [vE.bxH, vE.bH4] using hq
theorem td5
    (g : RiemannianMetric 2 S) (F : Qi Plane S)
    (M : vE) (hF : Qc (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qc (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hM : M.tobzA.support ⊆ F.source)
    (u t : M.Triangle) (v : M.Vertex) (hv : v ∈ u.1)
    (lines : List (Plane →ᵃ[ℝ] ℝ)) :
    afF g F
      ((vE.single (acE M t) (acE M t).ind).ac7 lines)
      (F (M.position v)) =
        ∑ k : Fin 3, if F (acE M t k) = F (M.position v) then
          au8 g F (acE M t) k else 0 := by
  have hq : M.position v ∈ F.source := by
    apply hM
    rw [M.toPlaneComplex_support]
    exact mem_iUnion₂.mpr ⟨u.1, u.2, subset_convexHull ℝ _ ⟨v, hv, rfl⟩⟩
  have hb := (aMZ M t).trans hM
  by_cases ht : M.position v ∈ convexHull ℝ (range (acE M t))
  · have hvt := gpA M t u hv ht
    obtain ⟨k, hk⟩ : M.position v ∈ range (acE M t) := by
      rw [aJD]
      exact ⟨v, hvt, rfl⟩
    rw [← hk, hq5 g F _ lines hF hFi hb k]
    have heq (j : Fin 3) : F (acE M t j) = F (acE M t k) ↔ j = k := by
      constructor
      · intro h
        exact (acE M t).ind.injective (F.injOn
          (hb (subset_convexHull ℝ _ (mem_range_self j)))
          (hb (subset_convexHull ℝ _ (mem_range_self k))) h)
      · rintro rfl
        rfl
    simp only [heq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  · have hout : F (M.position v) ∉ F '' convexHull ℝ (range (acE M t)) := by
      rintro ⟨z, hz, heq⟩
      exact ht (F.injOn (hb hz) hq heq ▸ hz)
    rw [kRE g F _ lines hout]
    symm
    apply Finset.sum_eq_zero
    intro k _
    rw [if_neg]
    intro heq
    exact hout ⟨acE M t k, subset_convexHull ℝ _ (mem_range_self k), heq⟩
theorem n5m
    (g : RiemannianMetric 2 S) (F : Qi Plane S)
    (M : vE) (hF : Qc (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qc (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hM : M.tobzA.support ⊆ F.source)
    (lines : M.Triangle → List (Plane →ᵃ[ℝ] ℝ))
    (u : M.Triangle) (v : M.Vertex) (hv : v ∈ u.1) :
    (∑ t : M.Triangle, afF g F
      ((vE.single (acE M t) (acE M t).ind).ac7 (lines t))
      (F (M.position v))) = afF g F M (F (M.position v)) := by
  unfold afF
  apply Finset.sum_congr rfl
  intro t _
  exact td5 g F M hF hFi hM
    u t v hv (lines t)
end PoincareMT.Topology.Surface
end
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.af4.Closing
open Poincare.Geometry.Euclidean
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
theorem mvJ
    {v : E3} (hv : ‖v‖ = 1)
    (A : (Hemisphere.Plane v) ≃ₘ[Real] (Hemisphere.Plane v))
    {a b w η : Real} (hab : a < b) (hw : 0 < w) (hη : 0 < η)
    (N Q : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hQ : ∀ y, inner Real v (Q y) = inner Real v y)
    (hN : EqOn N Q {y | b - η ≤ inner Real v y}) {E : Set E3}
    (aAA : aYk (A '' sphere (0 : Hemisphere.Plane v) 1) a b ⊆ N '' E) :
    (Q.symm '' (agE hv b w hw.ne' A '' ah3 v)) ∩
      {y | inner Real v y = b} ⊆ E := by
  rintro y ⟨⟨z, hz, rfl⟩, hh⟩
  have hzh : inner Real v z = b := by rw [← Q.apply_symm_apply z, hQ]; exact hh
  have lW : z ∈ (fun x : Hemisphere.Plane v => b • v + (A x : E3)) '' sphere 0 1 := by
    have heq := eY7 hv b w hw.ne' A
      (show (0 : Real) ∈ Ico 0 1 by constructor <;> norm_num)
    simp only [mul_zero, add_zero] at heq
    rw [← heq]
    exact ⟨hz, hzh⟩
  have hzN : z ∈ N '' E := by
    apply aAA
    rw [eAr]
    obtain ⟨q, hq, rfl⟩ := lW
    exact ⟨(b, A q), ⟨⟨hab.le, le_rfl⟩, mem_image_of_mem A hq⟩, rfl⟩
  obtain ⟨x, hx, heq⟩ := hzN
  have hn : N (Q.symm z) = z := by
    rw [hN (by change b - η ≤ inner Real v (Q.symm z); rw [hh]; linarith), Q.apply_symm_apply]
  exact N.injective (heq.trans hn.symm) ▸ hx
private theorem qx1
    {v : E3} {b : Real} {E Δ D S : Set E3}
    (hS : S = E ∪ Δ) (hD : D = Δ \ {y | inner Real v y = b})
    (hE : ∀ y ∈ E, inner Real v y ≤ b)
    (hΔ : ∀ y ∈ Δ, b ≤ inner Real v y)
    (lW : Δ ∩ {y | inner Real v y = b} ⊆ E) : S \ D = E := by
  rw [hS, hD]
  apply Subset.antisymm
  · rintro y ⟨hyE | hyΔ, hyD⟩
    · exact hyE
    · exact lW ⟨hyΔ, by by_contra h; exact hyD ⟨hyΔ, h⟩⟩
  · intro y hy
    exact ⟨Or.inl hy, fun hh => hh.2 (le_antisymm (hE y hy) (hΔ y hh.1))⟩
theorem zPL
    {v : E3} (hv : ‖v‖ = 1)
    (A : Fin 2 → (Hemisphere.Plane v) ≃ₘ[Real] (Hemisphere.Plane v))
    (b : Real) (w : Fin 2 → Real) (hw : ∀ i, 0 < w i)
    (Q : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hQ : ∀ y, inner Real v (Q y) = inner Real v y)
    (E M : Fin 2 → Set E3)
    (B L F : Fin 2 → Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hB : ∀ i, B i '' sphere (0 : E3) 1 = E i ∪
      Q.symm '' (agE hv b (w i) (hw i).ne' (A i) '' ah3 v))
    (hL : ∀ i, L i '' sphere (0 : E3) 1 = M i ∪
      Q.symm '' (agE hv b (w i) (hw i).ne' (A i) '' ah3 v))
    (bxR : ∀ i, F i '' E i = M i)
    (dWa : ∃ K : Set E3, Qu K ∧ ∀ y ∉ K, F 0 y = y)
    {ε : Real} (hε : 0 < ε)
    (arE : ∀ i, EqOn (F i) id {y | b - ε ≤ inner Real v y})
    (hsource : B 1 '' closedBall (0 : E3) 1 ⊆ B 0 '' ball (0 : E3) 1 ∨
      Disjoint (B 1 '' closedBall (0 : E3) 1) (B 0 '' closedBall (0 : E3) 1))
    (htarget : L 1 '' closedBall (0 : E3) 1 ⊆ L 0 '' ball (0 : E3) 1 ∨
      Disjoint (L 1 '' closedBall (0 : E3) 1) (L 0 '' closedBall (0 : E3) 1))
    (aRv : ∀ y ∈ E 1, inner Real v y ≤ b)
    (eY8 : ∀ y ∈ M 1, inner Real v y ≤ b)
    (a s : Fin 2 → Real) (ha : ∀ j, a j < b) (hs : ∀ j, s j < 0)
    (N : Fin 2 → Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    {η : Real} (hη : 0 < η)
    (hN : ∀ j, EqOn (N j) Q {y | b - η ≤ inner Real v y})
    (hNE : N 0 '' E 1 =
      agE hv (a 0) (s 0) (hs 0).ne (A 1) '' ah3 v ∪
      aYk (A 1 '' sphere (0 : Hemisphere.Plane v) 1) (a 0) b)
    (hNM : N 1 '' M 1 =
      agE hv (a 1) (s 1) (hs 1).ne (A 1) '' ah3 v ∪
      aYk (A 1 '' sphere (0 : Hemisphere.Plane v) 1) (a 1) b)
    {C : Set E3} (hC : IsClosed C) (b0Q : ∀ y ∈ C, b ≤ inner Real v y)
    (hBC : (B 1 '' closedBall (0 : E3) 1) ∩ C ⊆
      Q.symm '' (agE hv b (w 1) (hw 1).ne' (A 1) '' ah3 v))
    (hLC : (L 1 '' closedBall (0 : E3) 1) ∩ C ⊆
      Q.symm '' (agE hv b (w 1) (hw 1).ne' (A 1) '' ah3 v)) :
    ∃ K : Set E3, Qu K ∧
      ∃ G : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
        (∀ y ∉ K, G y = y) ∧ EqOn G id C ∧ ∀ i, G '' E i = M i := by
  let Δ (i : Fin 2) := Q.symm ''
    (agE hv b (w i) (hw i).ne' (A i) '' ah3 v)
  have f36 (i : Fin 2) : ∀ y ∈ Δ i, b ≤ inner Real v y := by
    rintro y ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    have hQi (z : E3) : inner Real v (Q.symm z) = inner Real v z := by
      rw [← hQ (Q.symm z), Q.apply_symm_apply]
    rw [hQi, bKP]
    exact le_add_of_nonneg_right (mul_nonneg (hw i).le
      (cUy hx))
  have hFΔ (i : Fin 2) : EqOn (F i) id (Δ i) := by
    intro y hy
    exact arE i (by change b - ε ≤ inner Real v y; linarith [f36 i y hy])
  have bpQ (i : Fin 2) : F i '' (B i '' closedBall (0 : E3) 1) = L i '' closedBall (0 : E3) 1 :=
    (zNT (F i) (B i) (L i) (hB i) (hL i) (bxR i) (hFΔ i)).1
  let E' : Fin 2 → Set E3 := ![E 1, M 1]
  let B' : Fin 2 → Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞ := ![B 1, L 1]
  have zPN (j : Fin 2) : N j '' E' j =
      agE hv (a j) (s j) (hs j).ne (A 1) '' ah3 v ∪
        aYk (A 1 '' sphere (0 : Hemisphere.Plane v) 1) (a j) b := by
    fin_cases j
    · exact hNE
    · exact hNM
  have edp (j : Fin 2) : B' j '' sphere (0 : E3) 1 = E' j ∪ Δ 1 := by
    fin_cases j
    · exact hB 1
    · exact hL 1
  obtain ⟨g, r, hg, hgi, hgd, hr, f3W, edc, hmarks⟩ :=
    zN0 hv (A 1) (hw 1) hη a s ha hs N Q hQ hN
      E' zPN B' edp
  have zPO : g '' closedBall (0 : E2) 1 ⊆ {y | b - ε < inner Real v y} := by
    rw [f3W]
    intro y hy
    change b - ε < inner Real v y
    linarith [f36 1 y hy]
  have gOT : Δ 1 ∩ {y | inner Real v y = b} ⊆ E 1 :=
    mvJ hv (A 1) (ha 0) (hw 1) hη (N 0) Q hQ (hN 0)
      (by rw [hNE]; exact subset_union_right)
  have zPP : Δ 1 ∩ {y | inner Real v y = b} ⊆ M 1 :=
    mvJ hv (A 1) (ha 1) (hw 1) hη (N 1) Q hQ (hN 1)
      (by rw [hNM]; exact subset_union_right)
  have zPQ : (B 1 '' sphere (0 : E3) 1) \ (g '' ball (0 : E2) 1) = E 1 :=
    qx1 (hB 1) edc aRv (f36 1) gOT
  have zPR : (L 1 '' sphere (0 : E3) 1) \ (g '' ball (0 : E2) 1) = M 1 :=
    qx1 (hL 1) edc eY8 (f36 1) zPP
  obtain ⟨K, G, _, _, _, efc, _, b0u, ⟨J, hJ, bXY⟩, hGC, _⟩ :=
    zPA (B 0) (B 1) (L 0) (L 1) (F 0) (F 1)
      (bpQ 0) (bpQ 1) dWa
      (isOpen_lt continuous_const (continuous_const.inner continuous_id)) hC
      (fun y hy => by change b - ε < inner Real v y; linarith [b0Q y hy])
      (fun y hy => arE 0 (le_of_lt hy)) (fun y hy => arE 1 (le_of_lt hy))
      hsource htarget g hg hgi hgd hr (hmarks 0) (hmarks 1) zPO
      (by rw [f3W]; exact hBC) (by rw [f3W]; exact hLC)
  refine ⟨J, hJ, (F 0).trans G, bXY, hGC, ?_⟩
  intro i
  fin_cases i
  · change (G ∘ F 0) '' E 0 = M 0
    rw [image_comp, bxR 0]
    have hfix : EqOn G id (M 0) := by
      intro y hy
      apply efc
      exact Or.inl (Or.inr ((hL 0).symm ▸ Or.inl hy))
    rw [image_congr hfix, image_id]
  · change (G ∘ F 0) '' E 1 = M 1
    rw [image_comp]
    simpa only [zPQ, zPR] using b0u
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
noncomputable section
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
namespace adw
variable {v : E3} {g : S2 → E3} {B : Set Real}
def dHf (D : adw v g B) (K : Real) (p : S2) : Real := by
  classical
  exact if p ∈ D.chart '' ball 0 1 then
    eAE D.center D.scale K (inner Real v (g p)) - inner Real v (g p)
  else 0
theorem mw2 (D : adw v g B)
    (hg : Qj (𝓡 2) (𝓡 3) ∞ g) (K : Real)
    {p : S2} (hp : p ∉ D.chart '' ball 0 1) :
    D.dHf K =ᶠ[𝓝 p] 0 := by
  classical
  by_cases cvg : p ∈ D.chart '' closedBall 0 1
  · have bMe : p ∈ D.chart '' sphere 0 1 :=
      D.mw1 ▸ ⟨cvg, hp⟩
    have ju := D.cv4 p bMe
    have hnorm : Qs (fun q : S2 => (inner Real v (g q) - D.center) / D.scale) :=
      (((innerSL Real v).continuous.comp hg.continuous).sub continuous_const).div_const _
    have iJ : ∀ᶠ q in 𝓝 p, (inner Real v (g q) - D.center) / D.scale < 1 / 4 :=
      hnorm.continuousAt.eventually_lt_const (by
        change (inner Real v (g p) - D.center) / D.scale < 1 / 4
        rw [ju]
        norm_num)
    filter_upwards [iJ] with q hq
    by_cases hqD : q ∈ D.chart '' ball 0 1
    · simp only [dHf, if_pos hqD,
        qz3 _ _ _ D.aIq hq.le, sub_self, Pi.zero_apply]
    · simp only [dHf, if_neg hqD, Pi.zero_apply]
  · have hclosed : IsClosed (D.chart '' closedBall 0 1) :=
      ((isCompact_closedBall 0 1).image_of_continuousOn
        (D.chart.continuousOn.mono D.source)).isClosed
    filter_upwards [hclosed.isOpen_compl.mem_nhds cvg] with q hq
    have hqD : q ∉ D.chart '' ball 0 1 := fun h => hq (image_mono ball_subset_closedBall h)
    simp only [dHf, if_neg hqD, Pi.zero_apply]
theorem zVT (D : adw v g B)
    (hg : Qj (𝓡 2) (𝓡 3) ∞ g) (K : Real) :
    Qj (𝓡 2) 𝓘(Real, Real) ∞ (D.dHf K) := by
  classical
  have hh : Qj (𝓡 2) 𝓘(Real, Real) ∞ (fun p => inner Real v (g p)) :=
    (innerSL Real v).contMDiff.comp hg
  intro p
  by_cases hp : p ∈ D.chart '' ball 0 1
  · have hopen := D.chart.isOpen_image_of_subset_source isOpen_ball
      (ball_subset_closedBall.trans D.source)
    have hlocal := (((qz2 D.center D.scale K).contMDiff.comp hh).sub hh) p
    apply hlocal.congr_of_eventuallyEq
    filter_upwards [hopen.mem_nhds hp] with q hq
    simp only [dHf, if_pos hq, Function.comp_apply]
  · exact contMDiffAt_const.congr_of_eventuallyEq (D.mw2 hg K hp)
private instance : Std.Symm (fun (D E : adw v g B) =>
    Disjoint (D.chart '' closedBall 0 1) (E.chart '' closedBall 0 1)) where
  symm _ _ h := h.symm
def iJB (L : List (adw v g B))
    (K : adw v g B → Real) (p : S2) : Real := by
  classical
  exact inner Real v (g p) + ∑ D ∈ L.toFinset, D.dHf (K D) p
theorem zVU (L : List (adw v g B))
    (hg : Qj (𝓡 2) (𝓡 3) ∞ g) (K : adw v g B → Real) :
    Qj (𝓡 2) 𝓘(Real, Real) ∞ (iJB L K) := by
  classical
  exact ((innerSL Real v).contMDiff.comp hg).add
    (contMDiff_finsetSum (fun D _ => D.zVT hg (K D)))
theorem zVV
    (L : List (adw v g B))
    (hg : Qj (𝓡 2) (𝓡 3) ∞ g) (K : adw v g B → Real)
    {C : Set S2} (hC : C = (⋃ D ∈ L, D.chart '' ball 0 1)ᶜ)
    {p : S2} (hp : p ∈ C) :
    iJB L K =ᶠ[𝓝 p] (fun q => inner Real v (g q)) := by
  classical
  have iJ : ∀ᶠ q in 𝓝 p, ∀ D ∈ L.toFinset, D.dHf (K D) q = 0 := by
    apply (L.toFinset.eventually_all).mpr
    intro D hD
    apply D.mw2 hg (K D)
    intro hpD
    rw [hC] at hp
    exact hp (mem_iUnion_of_mem D (mem_iUnion_of_mem (List.mem_toFinset.mp hD) hpD))
  filter_upwards [iJ] with q hq
  simp only [iJB, Finset.sum_eq_zero hq, add_zero]
theorem qz4
    (L : List (adw v g B))
    (hpair : L.Pairwise (fun D E => Disjoint
      (D.chart '' closedBall 0 1) (E.chart '' closedBall 0 1)))
    (hg : Qj (𝓡 2) (𝓡 3) ∞ g) (K : adw v g B → Real)
    (D : adw v g B) (hD : D ∈ L)
    {p : S2} (hp : p ∈ D.chart '' ball 0 1) :
    iJB L K =ᶠ[𝓝 p]
      (fun q => eAE D.center D.scale (K D) (inner Real v (g q))) := by
  classical
  have hopen := D.chart.isOpen_image_of_subset_source isOpen_ball
    (ball_subset_closedBall.trans D.source)
  have iJ : ∀ᶠ q in 𝓝 p, ∀ E ∈ L.toFinset, E ≠ D → E.dHf (K E) q = 0 := by
    apply (L.toFinset.eventually_all).mpr
    intro E hE
    by_cases heq : E = D
    · exact Filter.Eventually.of_forall (fun _ h => (h heq).elim)
    · have hpE : p ∉ E.chart '' ball 0 1 := fun hpE =>
        Set.disjoint_left.mp (hpair.forall hD (List.mem_toFinset.mp hE) (Ne.symm heq))
          (image_mono ball_subset_closedBall hp) (image_mono ball_subset_closedBall hpE)
      exact (E.mw2 hg (K E) hpE).mono (fun _ h _ => h)
  filter_upwards [iJ, hopen.mem_nhds hp] with q hq hqD
  have hsum : ∑ E ∈ L.toFinset, E.dHf (K E) q = D.dHf (K D) q := by
    apply Finset.sum_eq_single D
    · exact fun E hE hED => hq E hE hED
    · exact fun h => (h (List.mem_toFinset.mpr hD)).elim
  change inner Real v (g q) + ∑ E ∈ L.toFinset, E.dHf (K E) q = _
  rw [hsum, dHf, if_pos hqD]
  ring
private theorem zVW
    (D : adw v g B)
    (hg : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ g)
    {p : S2} (hp : p ∈ D.chart '' closedBall 0 1)
    (hpos : 0 < (inner Real v (g p) - D.center) / D.scale)
    (hlt : (inner Real v (g p) - D.center) / D.scale < 1) :
    mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (g q)) p ≠ 0 := by
  apply D.qzZ hg hp
  have heq : inner Real v (g p) - (D.center + D.scale / 2) =
      D.scale * ((inner Real v (g p) - D.center) / D.scale - 1 / 2) := by
    field_simp [D.aIq]
    ring
  rw [heq, abs_mul]
  have habs : |(inner Real v (g p) - D.center) / D.scale - 1 / 2| < 1 / 2 :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  nlinarith [mul_lt_mul_of_pos_left habs (abs_pos.mpr D.aIq)]
private theorem zVX {h : S2 → Real}
    (hh : Qj (𝓡 2) 𝓘(Real, Real) ∞ h)
    {φ : Real → Real} (hφ : ContDiff Real ∞ φ) {p : S2}
    (hder : deriv φ (h p) ≠ 0)
    (hreg : mfderiv (𝓡 2) 𝓘(Real, Real) h p ≠ 0) :
    mfderiv (𝓡 2) 𝓘(Real, Real) (φ ∘ h) p ≠ 0 := by
  rw [mfderiv_comp p (hφ.contMDiff.mdifferentiable (by simp) (h p))
    (hh.mdifferentiable (by simp) p), mfderiv_eq_fderiv]
  intro hzero
  apply hreg
  ext w
  have hw := congrArg (fun L => L w) hzero
  change (fderiv Real φ (h p)) ((mfderiv (𝓡 2) 𝓘(Real, Real) h p) w) = 0 at hw
  rw [fderiv_eq_deriv_mul] at hw
  exact (mul_eq_zero.mp hw).resolve_left hder
theorem qz5
    (L : List (adw v g B))
    (hpair : L.Pairwise (fun D E => Disjoint
      (D.chart '' closedBall 0 1) (E.chart '' closedBall 0 1)))
    (hg : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ g)
    {C : Set S2} (hC : C = (⋃ D ∈ L, D.chart '' ball 0 1)ᶜ)
    (a b : Real) :
    ∃ h : S2 → Real,
      Qj (𝓡 2) 𝓘(Real, Real) ∞ h ∧
      (∀ p ∈ C, h =ᶠ[𝓝 p] (fun q => inner Real v (g q))) ∧
      (∀ p, h p ∈ Icc a b →
        (mfderiv (𝓡 2) 𝓘(Real, Real) h p = 0 ↔ p ∈ C ∧
          mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (g q)) p = 0)) ∧
      (∀ D ∈ L, ∀ p ∈ D.chart '' ball 0 1,
        (inner Real v (g p) - D.center) / D.scale < 1 / 4 →
          h =ᶠ[𝓝 p] (fun q => inner Real v (g q))) := by
  classical
  choose K hK kO using fun D : adw v g B =>
    zVS a b D.center D.aIq
  let h := iJB L K
  have hh := zVU L hg.contMDiff K
  have lP : ∀ {p : S2}, p ∈ C → h =ᶠ[𝓝 p] (fun q => inner Real v (g q)) :=
    fun hp => zVV L hg.contMDiff K hC hp
  have ju : Qj (𝓡 2) 𝓘(Real, Real) ∞ (fun p => inner Real v (g p)) :=
    (innerSL Real v).contMDiff.comp hg.contMDiff
  refine ⟨h, hh, fun p hp => lP hp, ?_, ?_⟩
  · intro p hp
    by_cases hpC : p ∈ C
    · rw [(lP hpC).mfderiv_eq]
      simp only [hpC, true_and]
    · have edf : p ∈ ⋃ D ∈ L, D.chart '' ball 0 1 := by
        simpa only [hC, mem_compl_iff, not_not] using hpC
      obtain ⟨D, hD, hpD⟩ := mem_iUnion₂.mp edf
      have heq := qz4 L hpair hg.contMDiff K D hD hpD
      have htpos := D.f4a hpD
      have bLf : (inner Real v (g p) - D.center) / D.scale < 1 / 2 := by
        by_contra! hge
        apply kO D _ hge
        have aC5 : D.center + D.scale *
            ((inner Real v (g p) - D.center) / D.scale) = inner Real v (g p) := by
          field_simp [D.aIq]
          ring
        rw [aC5, ← heq.eq_of_nhds]
        exact hp
      simp only [hpC, false_and, iff_false]
      rw [heq.mfderiv_eq]
      exact zVX ju (qz2 _ _ _)
        (zVR D.center D.aIq (hK D) _).ne'
        (zVW D hg (image_mono ball_subset_closedBall hpD)
          htpos (by linarith))
  · intro D hD p hpD hpt
    have heq := qz4 L hpair hg.contMDiff K D hD hpD
    have hnorm : Qs (fun q : S2 => (inner Real v (g q) - D.center) / D.scale) :=
      (ju.continuous.sub continuous_const).div_const _
    have iJ := hnorm.continuousAt.eventually_lt_const hpt
    filter_upwards [heq, iJ] with q hq hqt
    exact hq.trans (qz3 _ _ _ D.aIq hqt.le)
theorem zVz
    (L : List (adw v g B))
    (hpair : L.Pairwise (fun D E => Disjoint
      (D.chart '' closedBall 0 1) (E.chart '' closedBall 0 1)))
    (hg : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ g)
    {C : Set S2} (hC : C = (⋃ D ∈ L, D.chart '' ball 0 1)ᶜ)
    (a b : Real)
    (l7 : ∀ p ∈ C,
      mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (g q)) p ≠ 0) :
    ∃ h : S2 → Real,
      Qj (𝓡 2) 𝓘(Real, Real) ∞ h ∧
      (∀ p ∈ C, h =ᶠ[𝓝 p] (fun q => inner Real v (g q))) ∧
      (∀ p, h p ∈ Icc a b → mfderiv (𝓡 2) 𝓘(Real, Real) h p ≠ 0) ∧
      (∀ D ∈ L, ∀ p ∈ D.chart '' ball 0 1,
        (inner Real v (g p) - D.center) / D.scale < 1 / 4 →
          h =ᶠ[𝓝 p] (fun q => inner Real v (g q))) := by
  obtain ⟨h, hh, lP, aqb, nW⟩ :=
    qz5 L hpair hg hC a b
  refine ⟨h, hh, lP, ?_, nW⟩
  intro p hp hc
  obtain ⟨hpC, hpc⟩ := (aqb p hp).mp hc
  exact l7 p hpC hpc
end adw
end Poincare.Manifold.kG
end
end
