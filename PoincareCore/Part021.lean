/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright (c) 2026 The PoincareLib contributors. -/
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.GromovHausdorff
import Mathlib.Topology.Sequences
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Topology.TietzeExtension
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Connected.Clopen
import Mathlib.Data.Setoid.Basic
import Mathlib.Data.Fintype.Quotient
import Mathlib.Topology.Connected.LocallyConnected
import PoincareCore.Part014
import PoincareCore.Part016
import PoincareCore.Part015
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => IsPathConnected
local notation:max "Qc" => ContinuousOn
local notation:max "Qd" => Continuous
local notation:max "Qe" => OpenPartialHomeomorph
local notation:max "Qf" => IsCompact
local notation:max "Qg" => NormedAddCommGroup
local notation:max "Qh" => TopologicalSpace
local notation:max "Qi" => MetricSpace
local notation:max "Qj" => ContDiffOn
local notation:max "Qk" => ContDiff
local notation:max "Ql" => JoinedIn
local notation:max "Qm" => LipschitzOnWith
local notation:max "Qn" => HasFDerivAt
local notation:max "Qo" => ChartedSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E2 := Qa Real (Fin 2)
def dG3 (f : Real × Real -> E2) (z : Real × Real) : E2 :=
  deriv (fun s => f (z.1, s)) z.2
theorem qth {f : Real × Real -> E2}
    (hf : Qk Real ∞ f) : Qk Real ∞ (dG3 f) := by
  have hA : Qk Real ∞ (fun z : Real × Real =>
      fderiv Real (fun s => f (z.1, s)) z.2) :=
    (hf.comp (contDiff_fst.fst.prodMk contDiff_snd)).fderiv contDiff_snd (by simp)
  exact hA.clm_apply contDiff_const
def dWp (f : Real × Real -> E2) (z : Real × E2) : E2 :=
  f (z.1, z.2 0) + (z.2 1) • cit (dG3 f (z.1, z.2 0))
theorem qs9 {f : Real × Real -> E2}
    (hf : Qk Real ∞ f) : Qk Real ∞ (dWp f) := by
  have hq : Qk Real ∞ (fun z : Real × E2 => (z.1, z.2 0)) :=
    contDiff_fst.prodMk
      ((EuclideanSpace.proj (𝕜 := Real) (0 : Fin 2)).contDiff.comp contDiff_snd)
  exact (hf.comp hq).add
    (((EuclideanSpace.proj (𝕜 := Real) (1 : Fin 2)).contDiff.comp contDiff_snd).smul
    (cit.contDiff.comp ((qth hf).comp hq)))
theorem qti {f : Real × Real -> E2}
    (hf : Qk Real ∞ f) (t : Real) (x : E2) (hx : x 1 = 0) (v : E2) :
    fderiv Real (fun y => dWp f (t, y)) x v =
      (v 0) • dG3 f (t, x 0) +
        (v 1) • cit (dG3 f (t, x 0)) := by
  have sO : Qk Real ∞ (fun s : Real => f (t, s)) :=
    hf.comp (contDiff_const.prodMk contDiff_id)
  have hN : Qk Real ∞ (fun y : E2 =>
      cit (dG3 f (t, y 0))) :=
    cit.contDiff.comp ((qth hf).comp
      (contDiff_const.prodMk (EuclideanSpace.proj (𝕜 := Real) (0 : Fin 2)).contDiff))
  have hd := ((sO.differentiable (by simp) (x 0)).hasFDerivAt.comp x
    (EuclideanSpace.proj (𝕜 := Real) (0 : Fin 2)).hasFDerivAt).add
      ((EuclideanSpace.proj (𝕜 := Real) (1 : Fin 2)).hasFDerivAt.smul
        ((hN.differentiable (by simp) x).hasFDerivAt))
  have heq := congrArg (fun L : E2 →L[Real] E2 => L v) hd.fderiv
  simpa only [dWp, dG3, add_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, EuclideanSpace.coe_proj, hx, zero_smul,
    zero_add, ContinuousLinearMap.comp_apply, Pi.add_def, Pi.smul_apply', Function.comp_def,
    fderiv_eq_smul_deriv] using heq
theorem qs8 {f : Real × Real -> E2}
    (hf : Qk Real ∞ f) (t : Real) (x : E2) (hx : x 1 = 0)
    (abx : deriv (fun s => f (t, s)) (x 0) ≠ 0) :
    Function.Bijective (fderiv Real (fun y => dWp f (t, y)) x) := by
  have hn : inner Real (dG3 f (t, x 0))
      (dG3 f (t, x 0)) ≠ 0 := by
    simpa only [ne_eq, inner_self_eq_zero, dG3] using abx
  have hnn : inner Real (cit (dG3 f (t, x 0)))
      (cit (dG3 f (t, x 0))) ≠ 0 := by
    simpa only [cit.inner_map_map] using hn
  have hi : Function.Injective (fderiv Real (fun y => dWp f (t, y)) x) := by
    intro u v huv
    rw [qti hf t x hx u,
      qti hf t x hx v] at huv
    have fO := congrArg (inner Real (dG3 f (t, x 0))) huv
    simp only [inner_add_right, inner_smul_right, ms6,
      mul_zero, add_zero] at fO
    have hu0 : u 0 = v 0 := mul_right_cancel₀ hn fO
    have kJ := congrArg
      (inner Real (cit (dG3 f (t, x 0)))) huv
    simp only [inner_add_right, inner_smul_right, ms7,
      mul_zero, zero_add] at kJ
    have hu1 : u 1 = v 1 := mul_right_cancel₀ hnn kJ
    ext i
    fin_cases i
    · exact hu0
    · exact hu1
  exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.ahp
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
local notation "IR2" => 𝓘(Real, Real × Real)
theorem zMl
    {ι : Type*} [Finite ι]
    {g : S2 → E3} (hg : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ g)
    {v : E3} (hv : ‖v‖ = 1) {c : Real} (p : S2)
    (hp : inner Real v (g p) = c)
    (a b : ι → Real) (hab : ∀ i, a i ≤ b i)
    {w : Real} (hw : 0 < w) (F : ι → Qe (Real × Real) S2)
    (hsource : ∀ i, (F i).source = Ioo (a i - w) (b i + w) ×ˢ Ioo (-w) w)
    (hF : ∀ i, ContMDiffOn IR2 (𝓡 2) ∞ (F i) (F i).source)
    (ju : ∀ i z, z ∈ (F i).source → inner Real v (g (F i z)) = c + z.2)
    (hdisjoint : Pairwise (fun i j => Disjoint (F i).target (F j).target))
    (aSL : ∀ i, p ∉ F i '' (Icc (a i) (b i) ×ˢ ({0} : Set Real))) :
    ∃ d : Real, 0 < d ∧ d < w ∧ ∃ U : ι → Set (Real ∙ v)ᗮ,
      (∀ i, IsOpen (U i) ∧
        (Real ∙ v)ᗮ.orthogonalProjectionOnto (g p) ∉ U i) ∧
      Pairwise (fun i j => Disjoint (U i) (U j)) ∧
      ∀ i, Icc (a i - d) (b i + d) ×ˢ Icc (-d) d ⊆ (F i).source ∧
        (fun z => (Real ∙ v)ᗮ.orthogonalProjectionOnto (g (F i z))) ''
          (Icc (a i - d) (b i + d) ×ˢ Icc (-d) d) ⊆ U i := by
  let π : S2 → (Real ∙ v)ᗮ := fun q => (Real ∙ v)ᗮ.orthogonalProjectionOnto (g q)
  have qwc : InjOn π {q | inner Real v (g q) = c} := by
    intro q hq z hz heq
    apply hg.isEmbedding.injective
    apply (Poincare.Geometry.Euclidean.aDg hv).symm.injective
    exact Prod.ext (hq.trans hz.symm) heq
  have agO (i : ι) : Icc (a i) (b i) ×ˢ ({0} : Set Real) ⊆ (F i).source := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    have ht0 : t = 0 := ht
    subst t
    rw [hsource i]
    constructor
    · constructor <;> linarith [hs.1, hs.2]
    · constructor <;> linarith
  have eAq (i : ι) (z : Real × Real)
      (hz : z ∈ Icc (a i) (b i) ×ˢ ({0} : Set Real)) :
      inner Real v (g (F i z)) = c := by
    rw [ju i z (agO i hz)]
    have hz0 : z.2 = 0 := hz.2
    rw [hz0, add_zero]
  have zMm : Pairwise (fun i j =>
      Disjoint ((fun z => π (F i z)) '' (Icc (a i) (b i) ×ˢ ({0} : Set Real)))
        ((fun z => π (F j z)) '' (Icc (a j) (b j) ×ˢ ({0} : Set Real)))) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro x ⟨y, hy, hxy⟩ ⟨z, hz, hxz⟩
    have heq : F i y = F j z :=
      qwc (eAq i y hy) (eAq j z hz) (hxy.trans hxz.symm)
    exact disjoint_left.mp (hdisjoint hij) ((F i).map_source (agO i hy))
      (heq ▸ (F j).map_source (agO j hz))
  have zMn (i : ι) :
      (fun z => π (F i z)) '' (Icc (a i) (b i) ×ˢ ({0} : Set Real)) ⊆
        ({π p} : Set (Real ∙ v)ᗮ)ᶜ := by
    rintro x ⟨z, hz, rfl⟩ heq
    have heq' : F i z = p := qwc (eAq i z hz) hp heq
    exact aSL i ⟨z, hz, heq'⟩
  obtain ⟨d, hd, U, hU, eAo, afm⟩ :=
    Poincare.Topology.mpD
      (fun i z => π (F i z)) a b hab (fun i => (F i).source)
      (fun i => (F i).open_source)
      (fun i => (muL hg v (F i) (hF i)).continuousOn)
      agO zMm (fun _ => ({π p} : Set (Real ∙ v)ᗮ)ᶜ)
      (fun _ => isClosed_singleton.isOpen_compl) zMn
  refine ⟨min d (w / 2), lt_min hd (by linarith),
    (min_le_right _ _).trans_lt (by linarith), U, ?_, eAo, ?_⟩
  · intro i
    refine ⟨(hU i).1, ?_⟩
    intro hin
    exact (hU i).2.1 hin rfl
  · intro i
    have cQ : Icc (a i - min d (w / 2)) (b i + min d (w / 2)) ×ˢ
        Icc (-min d (w / 2)) (min d (w / 2)) ⊆
        Icc (a i - d) (b i + d) ×ˢ Icc (-d) d := by
      intro z hz
      exact ⟨⟨by linarith [hz.1.1, min_le_left d (w / 2)],
        by linarith [hz.1.2, min_le_left d (w / 2)]⟩,
        ⟨by linarith [hz.2.1, min_le_left d (w / 2)],
        by linarith [hz.2.2, min_le_left d (w / 2)]⟩⟩
    exact ⟨cQ.trans (afm i).1, (image_mono cQ).trans (afm i).2⟩
theorem zMo
    {ι : Type*} [Finite ι]
    {g : S2 → E3} (hg : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ g)
    {v : E3} (hv : ‖v‖ = 1) {c : Real} (p : S2)
    (hp : inner Real v (g p) = c)
    (a b : ι → Real) (hab : ∀ i, a i ≤ b i)
    {w : Real} (hw : 0 < w) (F : ι → Qe (Real × Real) S2)
    (hsource : ∀ i, (F i).source = Ioo (a i - w) (b i + w) ×ˢ Ioo (-w) w)
    (hF : ∀ i, ContMDiffOn IR2 (𝓡 2) ∞ (F i) (F i).source)
    (hFi : ∀ i, ContMDiffOn (𝓡 2) IR2 ∞ (F i).symm (F i).target)
    (ju : ∀ i z, z ∈ (F i).source → inner Real v (g (F i z)) = c + z.2)
    (hdisjoint : Pairwise (fun i j => Disjoint (F i).target (F j).target))
    (aSL : ∀ i, p ∉ F i '' (Icc (a i) (b i) ×ˢ ({0} : Set Real))) :
    ∃ (d : Real) (U : ι → Set (Real ∙ v)ᗮ)
        (G : ι → Qe (Real × Real) S2),
      0 < d ∧ d < w ∧
      (∀ i, (G i).source = Ioo (a i - d) (b i + d) ×ˢ Ioo (-d) d) ∧
      (∀ i, ContMDiffOn IR2 (𝓡 2) ∞ (G i) (G i).source) ∧
      (∀ i, ContMDiffOn (𝓡 2) IR2 ∞ (G i).symm (G i).target) ∧
      (∀ i z, G i z = F i z) ∧
      (∀ i z, z ∈ (G i).source → inner Real v (g (G i z)) = c + z.2) ∧
      (∀ i, IsOpen (U i) ∧
        (Real ∙ v)ᗮ.orthogonalProjectionOnto (g p) ∉ U i) ∧
      Pairwise (fun i j => Disjoint (U i) (U j)) ∧
      Pairwise (fun i j => Disjoint (G i).target (G j).target) ∧
      ∀ i q, q ∈ (G i).target →
        (Real ∙ v)ᗮ.orthogonalProjectionOnto (g q) ∈ U i := by
  obtain ⟨d, hd, hdw, U, hU, eAo, afm⟩ :=
    zMl hg hv p hp a b hab hw F hsource
      hF ju hdisjoint aSL
  let B (i : ι) : Set (Real × Real) := Ioo (a i - d) (b i + d) ×ˢ Ioo (-d) d
  have hB (i : ι) : IsOpen (B i) := isOpen_Ioo.prod isOpen_Ioo
  have iIW (i : ι) : B i ⊆ Icc (a i - d) (b i + d) ×ˢ Icc (-d) d :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  let G (i : ι) := (F i).restrOpen (B i) (hB i)
  have hGs (i : ι) : (G i).source = B i := by
    rw [(F i).restrOpen_source (B i) (hB i)]
    exact inter_eq_right.mpr ((iIW i).trans (afm i).1)
  have hGU (i : ι) (q : S2) (hq : q ∈ (G i).target) :
      (Real ∙ v)ᗮ.orthogonalProjectionOnto (g q) ∈ U i := by
    have hz : (G i).symm q ∈ B i := hGs i ▸ (G i).map_target hq
    have heq : F i ((G i).symm q) = q := (G i).right_inv hq
    have himg := (afm i).2
      (mem_image_of_mem (fun z => (Real ∙ v)ᗮ.orthogonalProjectionOnto (g (F i z)))
        (iIW i hz))
    rwa [heq] at himg
  refine ⟨d, U, G, hd, hdw, hGs,
    (fun i => (hF i).mono inter_subset_left),
    (fun i => (hFi i).mono inter_subset_left), (fun _ _ => rfl),
    (fun i z hz => ju i z hz.1), hU, eAo, ?_, hGU⟩
  intro i j hij
  apply disjoint_left.mpr
  intro q hqi hqj
  exact disjoint_left.mp (eAo hij) (hGU i q hqi) (hGU j q hqj)
end Poincare.Manifold.kG.ahp
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
def bbk (t : Real) : Real := t / Real.sqrt (1 + Real.sqrt (1 + t^2))
theorem zJK (t : Real) :
    bbk t ^ 2 = Real.sqrt (1 + t^2) - 1 := by
  have hp : 0 < 1 + Real.sqrt (1 + t^2) := by positivity
  have hsq := Real.sq_sqrt (by positivity : 0 ≤ 1 + t^2)
  unfold bbk
  rw [div_pow, Real.sq_sqrt hp.le]
  apply (div_eq_iff hp.ne').mpr
  nlinarith
theorem j7j (t : Real) :
    (bbk t)^4 + 2 * (bbk t)^2 = t^2 := by
  have hs := zJK t
  have hroot := Real.sq_sqrt (by positivity : 0 ≤ 1 + t^2)
  nlinarith [sq_nonneg (bbk t)]
theorem zJL : Qk Real ∞ bbk := by
  unfold bbk
  exact contDiff_id.div
    ((contDiff_const.add ((contDiff_const.add (contDiff_id.pow 2)).sqrt
      (fun t => ne_of_gt (by positivity)))).sqrt (fun t => ne_of_gt (by positivity)))
    (fun t => ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
theorem zJM (x : Real) :
    bbk (x * Real.sqrt (x^2+2)) = x := by
  have hroot := Real.sq_sqrt (by positivity : 0 ≤ x^2+2)
  have heq : 1 + (x * Real.sqrt (x^2+2))^2 = (x^2+1)^2 := by
    rw [mul_pow, hroot]
    ring
  unfold bbk
  rw [heq, Real.sqrt_sq_eq_abs, abs_of_pos (by positivity : 0 < x^2+1),
    show 1 + (x^2+1) = x^2+2 by ring]
  exact mul_div_cancel_right₀ _ (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
def bYk (q : E2) : E3 :=
  vector (bbk (q 0)) (q 1)
    (Real.sqrt (1 - (bbk (q 0))^2 - (q 1)^2) - (bbk (q 0))^2)
theorem iIM {q : E2} (hq : q ∈ ball (0 : E2) 1) :
    0 < 1 - (bbk (q 0))^2 - (q 1)^2 := by
  have hn := mem_ball_zero_iff.mp hq
  have hid := j7j (q 0)
  have hnorm := bBd q
  have hs := sq_nonneg (bbk (q 0))
  have hs4 := sq_nonneg ((bbk (q 0))^2)
  nlinarith [norm_nonneg q]
theorem zCI : Qj Real ∞ bYk (ball (0 : E2) 1) := by
  have hx : Qk Real ∞ (fun q : E2 => bbk (q 0)) :=
    zJL.comp (EuclideanSpace.proj (𝕜 := Real) (0 : Fin 2)).contDiff
  have hy : Qk Real ∞ (fun q : E2 => q 1) :=
    (EuclideanSpace.proj (𝕜 := Real) (1 : Fin 2)).contDiff
  have hz : Qj Real ∞
      (fun q : E2 => Real.sqrt (1 - (bbk (q 0))^2 - (q 1)^2) -
        (bbk (q 0))^2) (ball (0 : E2) 1) :=
    (((contDiff_const.sub (hx.pow 2)).sub (hy.pow 2)).contDiffOn.sqrt
      (fun q hq => (iIM hq).ne')).sub (hx.pow 2).contDiffOn
  have hvec (x y z : Real) : vector x y z =
      x • EuclideanSpace.single 0 1 + y • EuclideanSpace.single 1 1 +
        z • EuclideanSpace.single 2 1 := by
    ext i
    fin_cases i <;> simp [vector]
  unfold bYk
  simp only [hvec]
  exact ((hx.contDiffOn.smul contDiffOn_const).add
    (hy.contDiffOn.smul contDiffOn_const)).add (hz.smul contDiffOn_const)
theorem qrs {q : E2} (hq : q ∈ ball (0 : E2) 1) :
    polynomial (bYk q) = 1 := by
  unfold polynomial bYk
  simp only [c3L, drX, cKR, sub_add_cancel]
  rw [Real.sq_sqrt (iIM hq).le]
  ring
theorem iHN :
    closedBall (0 : E2) (Real.sqrt (3/4)) ⊆ ball (0 : E2) 1 := by
  intro q hq
  have hn := mem_closedBall_zero_iff.mp hq
  rw [mem_ball_zero_iff]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : Real) ≤ 3/4), Real.sqrt_nonneg (3/4)]
theorem zJN {q : E2} (hq : q ∈ ball (0 : E2) 1) :
    1/2 ≤ bYk q 2 ↔ ‖q‖^2 ≤ 3/4 := by
  change 1/2 ≤ Real.sqrt (1 - (bbk (q 0))^2 - (q 1)^2) -
    (bbk (q 0))^2 ↔ _
  have hs := Real.sq_sqrt (iIM hq).le
  have hn := Real.sqrt_nonneg (1 - (bbk (q 0))^2 - (q 1)^2)
  have hid := j7j (q 0)
  rw [bBd]
  constructor <;> intro h
  · nlinarith [sq_nonneg (bbk (q 0)),
      sq_nonneg (Real.sqrt (1 - (bbk (q 0))^2 - (q 1)^2) -
        (bbk (q 0))^2 - 1/2)]
  · nlinarith [sq_nonneg (bbk (q 0))]
def quG (p : E3) : E2 := WithLp.toLp 2 ![p 0 * Real.sqrt ((p 0)^2+2), p 1]
theorem zJO (p : E3) :
    ‖quG p‖^2 = (p 0)^4 + 2*(p 0)^2 + (p 1)^2 := by
  rw [bBd]
  change (p 0 * Real.sqrt ((p 0)^2+2))^2 + (p 1)^2 = _
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  ring
theorem qrt :
    bYk '' closedBall (0 : E2) (Real.sqrt (3/4)) =
      {p | polynomial p = 1 ∧ 1/2 ≤ p 2} := by
  apply Subset.antisymm
  · rintro p ⟨q, hq, rfl⟩
    refine ⟨qrs (iHN hq),
      (zJN (iHN hq)).mpr ?_⟩
    have hn := mem_closedBall_zero_iff.mp hq
    nlinarith [Real.sq_sqrt (by norm_num : (0 : Real) ≤ 3/4),
      Real.sqrt_nonneg (3/4), norm_nonneg q]
  · intro p hp
    let q := quG p
    have hq : q ∈ closedBall (0 : E2) (Real.sqrt (3/4)) := by
      rw [mem_closedBall_zero_iff]
      have hn : ‖q‖^2 = (p 0)^4 + 2*(p 0)^2 + (p 1)^2 := zJO p
      have am5 := hp.1
      unfold polynomial at am5
      nlinarith [hp.2, Real.sq_sqrt (by norm_num : (0 : Real) ≤ 3/4),
        Real.sqrt_nonneg (3/4), norm_nonneg q, sq_nonneg (p 2 - 1/2),
        mul_nonneg (show 0 ≤ p 2 - 1/2 by linarith [hp.2]) (sq_nonneg (p 0))]
    refine ⟨q, hq, ?_⟩
    have hx : bbk (q 0) = p 0 := zJM (p 0)
    have am5 := hp.1
    unfold polynomial at am5
    have hr : 1 - (p 0)^2 - (p 1)^2 = (p 2 + (p 0)^2)^2 := by linarith
    ext i
    fin_cases i
    · exact hx
    · rfl
    · change Real.sqrt (1 - (bbk (q 0))^2 - (p 1)^2) -
        (bbk (q 0))^2 = p 2
      rw [hx, hr, Real.sqrt_sq_eq_abs,
        abs_of_nonneg (by nlinarith [hp.2, sq_nonneg (p 0)] : 0 ≤ p 2 + (p 0)^2)]
      ring
theorem zCJ {q : E2}
    (hq : q ∈ sphere (0 : E2) (Real.sqrt (3/4))) : bYk q 2 = 1/2 := by
  have hq' := iHN (sphere_subset_closedBall hq)
  have hn : (q 0)^2 + (q 1)^2 = 3/4 := by
    rw [← bBd, mem_sphere_zero_iff_norm.mp hq, Real.sq_sqrt (by norm_num)]
  have hid := j7j (q 0)
  have hs := Real.sq_sqrt (iIM hq').le
  have hpos := Real.sqrt_nonneg (1 - (bbk (q 0))^2 - (q 1)^2)
  change Real.sqrt (1 - (bbk (q 0))^2 - (q 1)^2) -
    (bbk (q 0))^2 = 1/2
  nlinarith [sq_nonneg (bbk (q 0))]
theorem zCK {q : E2} (hq : q ∈ ball (0 : E2) 1) :
    bYk q 2 = 1/2 ↔ ‖q‖^2 = 3/4 := by
  have hid := j7j (q 0)
  have hs := Real.sq_sqrt (iIM hq).le
  have hpos := Real.sqrt_nonneg (1 - (bbk (q 0))^2 - (q 1)^2)
  change Real.sqrt (1 - (bbk (q 0))^2 - (q 1)^2) -
    (bbk (q 0))^2 = 1/2 ↔ _
  rw [bBd]
  constructor <;> intro h <;> nlinarith [sq_nonneg (bbk (q 0))]
end Poincare.Manifold.kG.Saddle
end
end
section
noncomputable section
open scoped Manifold ContDiff Topology
open Set
universe u
namespace Poincare.Topology
variable {N : Nat} {M : Type u} [Qh M]
  [Qo (Qa Real (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
def aP3 (e : C(M, Qa Real (Fin N))) (p : M) :
    Submodule Real (Qa Real (Fin N)) :=
  (mfderiv (𝓡 3) (𝓘(Real, Qa Real (Fin N))) e p).range
theorem mxx
    {N : Nat} {M : Type u} [Qh M]
    [Qo (Qa Real (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (e : C(M, Qa Real (Fin N)))
    (p : M) (hi : Function.Injective
      (mfderiv (𝓡 3) (𝓘(Real, Qa Real (Fin N))) e p)) :
    Module.finrank Real (aP3 e p) = 3 := by
  let L := mfderiv (𝓡 3) (𝓘(Real, Qa Real (Fin N))) e p
  calc
    Module.finrank Real (aP3 e p) =
        Module.finrank Real (Qa Real (Fin 3)) :=
      (LinearEquiv.ofInjective L.toLinearMap hi).finrank_eq.symm
    _ = 3 := finrank_euclideanSpace_fin
set_option maxHeartbeats 2000000 in
theorem qAR [T2Space M] [CompactSpace M] [Nonempty M]
    (e : C(M, Qa Real (Fin N)))
    (hs : ContMDiff (𝓡 3) (𝓘(Real, Qa Real (Fin N))) ∞ e)
    (he : _root_.Topology.IsClosedEmbedding e)
    (hi : ∀ p : M, Function.Injective
      (mfderiv (𝓡 3) (𝓘(Real, Qa Real (Fin N))) e p))
    (epsilon : NNReal) (hepsilon : 0 < epsilon) :
    ∃ rho : Real, 0 < rho ∧ ∀ p : M,
      ∃ g : Qe (aP3 e p) M,
        g.source = Metric.ball 0 (2 * rho) ∧
        g 0 = p ∧
        (∀ v ∈ g.source,
          (aP3 e p).orthogonalProjectionOnto (e (g v) - e p) = v) ∧
        Qm epsilon
          (fun v : aP3 e p =>
            e (g v) - e p - (v : Qa Real (Fin N))) g.source ∧
        (∀ q : M, dist (e q) (e p) < rho → q ∈ g.target) := by
  classical
  have hlocal : ∀ p0 : M, ∃ U : Set M, IsOpen U ∧ p0 ∈ U ∧
      ∃ r d : Real, 0 < r ∧ 0 < d ∧ ∀ p ∈ U,
        ∃ g : Qe (aP3 e p) M,
          g.source = Metric.ball 0 (2 * r) ∧ g 0 = p ∧
          (∀ v ∈ g.source,
            (aP3 e p).orthogonalProjectionOnto (e (g v) - e p) = v) ∧
          Qm epsilon
            (fun v : aP3 e p =>
              e (g v) - e p - (v : Qa Real (Fin N))) g.source ∧
          (∀ q : M, dist (e q) (e p) < d → q ∈ g.target) := by
    intro p0
    let c := chartAt (Qa Real (Fin 3)) p0
    let F : Qa Real (Fin 3) → Qa Real (Fin N) := e ∘ c.symm
    have hp0 : p0 ∈ c.source := mem_chart_source _ _
    have hx0 : c p0 ∈ c.target := c.map_source hp0
    have hF : Qj Real ∞ F c.target :=
      (hs.comp_contMDiffOn (contMDiffOn_chart_symm (I := 𝓡 3) (x := p0))).contDiffOn
    have hc : c.MDifferentiable (𝓡 3) (𝓡 3) := mdifferentiable_chart p0
    have hderiv (x : Qa Real (Fin 3)) (hx : x ∈ c.target) :
        fderiv Real F x =
          (mfderiv (𝓡 3) (𝓘(Real, Qa Real (Fin N))) e (c.symm x)).comp
            (mfderiv (𝓡 3) (𝓡 3) c.symm x) := by
      rw [← mfderiv_eq_fderiv]
      exact mfderiv_comp x ((hs.mdifferentiable (by simp)).mdifferentiableAt)
        (hc.symm.mdifferentiableAt hx)
    have hFi : Function.Injective (fderiv Real F (c p0)) := by
      rw [hderiv _ hx0]
      exact (hi (c.symm (c p0))).comp (hc.symm.mfderiv_injective hx0)
    obtain ⟨R, r, hR, hr, hball, bdH⟩ :=
      zYY F c.target c.open_target hF (c p0) hx0 hFi
        epsilon hepsilon
    let U := c.source ∩ c ⁻¹' Metric.ball (c p0) (R / 2)
    let V := c.source ∩ c ⁻¹' Metric.ball (c p0) R
    let K := c.symm '' Metric.closedBall (c p0) (R / 2)
    have hU : IsOpen U := c.isOpen_inter_preimage Metric.isOpen_ball
    have hV : IsOpen V := c.isOpen_inter_preimage Metric.isOpen_ball
    have hcb : Metric.closedBall (c p0) (R / 2) ⊆ c.target := by
      intro x hx
      apply hball
      exact Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (by linarith))
    have hK : Qf K :=
      (isCompact_closedBall (c p0) (R / 2)).image_of_continuousOn
        (c.symm.continuousOn.mono hcb)
    have hKV : K ⊆ V := by
      rintro p ⟨x, hx, rfl⟩
      refine ⟨c.symm.map_source (hcb hx), ?_⟩
      change dist (c (c.symm x)) (c p0) < R
      rw [c.right_inv (hcb hx)]
      exact lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (by linarith)
    have hUK : U ⊆ K := by
      intro p hp
      exact ⟨c p, Metric.mem_closedBall.mpr (le_of_lt (Metric.mem_ball.mp hp.2)),
        c.left_inv hp.1⟩
    have hsep : Disjoint (e '' K) (e '' Vᶜ) := by
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, heq⟩
      have hqp : q = p := he.injective heq
      exact hq (hqp ▸ hKV hp)
    obtain ⟨delta, hdelta, hdist⟩ := Metric.exists_pos_forall_lt_edist
      (hK.image e.continuous) ((isClosed_compl_iff.mpr hV).isCompact.image e.continuous).isClosed
      hsep
    have dB9 : 0 < (delta : Real) := hdelta
    refine ⟨U, hU, ⟨hp0, by simpa using half_pos hR⟩,
      r, min r (delta : Real), hr, lt_min hr dB9, ?_⟩
    intro p hp
    have hpc : c p ∈ Metric.ball (c p0) R :=
      Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hp.2) (by linarith))
    have hcp : c p ∈ c.target := c.map_source hp.1
    have hT : (fderiv Real F (c p)).range = aP3 e p := by
      rw [hderiv _ hcp]
      change LinearMap.range
        ((mfderiv (𝓡 3) (𝓘(Real, Qa Real (Fin N))) e (c.symm (c p))).toLinearMap.comp
          (mfderiv (𝓡 3) (𝓡 3) c.symm (c p)).toLinearMap) = _
      rw [LinearMap.range_comp_of_range_eq_top _
        (LinearMap.range_eq_top.mpr (hc.symm.mfderiv_surjective hcp))]
      rw [c.left_inv hp.1]
      rfl
    obtain ⟨g0, zYZ, hg00, zY0, zY1, zY2, zY3⟩ := bdH (c p) hpc
    have hFp : F (c p) = e p := congrArg e (c.left_inv hp.1)
    have dOc : ∃ g : Qe (aP3 e p)
          (Qa Real (Fin 3)),
        g.source = Metric.ball 0 (2 * r) ∧ g 0 = c p ∧
        g.target ⊆ Metric.ball (c p0) (4 * R) ∧
        (∀ v ∈ g.source, (aP3 e p).orthogonalProjectionOnto
          (e (c.symm (g v)) - e p) = v) ∧
        Qm epsilon (fun v : aP3 e p =>
          e (c.symm (g v)) - e p - (v : Qa Real (Fin N))) g.source ∧
        (∀ q ∈ Metric.ball (c p0) R, dist (F q) (e p) < r → q ∈ g.target) := by
      rw [← hT]
      refine ⟨g0, zYZ, hg00, zY0, ?_, ?_, ?_⟩
      · simpa only [F, Function.comp_apply, c.left_inv hp.1] using zY1
      · simpa only [F, Function.comp_apply, c.left_inv hp.1] using zY2
      · simpa only [hFp] using zY3
    obtain ⟨g, hgs, hg0, hgt, bQy, ccH, bSN⟩ := dOc
    let G := g.trans c.symm
    have hGs : G.source = g.source := by
      change g.source ∩ g ⁻¹' c.target = g.source
      exact Set.inter_eq_left.mpr (fun v hv => hball (hgt (g.map_source hv)))
    refine ⟨G, hGs.trans hgs, ?_, ?_, ?_, ?_⟩
    · change c.symm (g 0) = p
      rw [hg0, c.left_inv hp.1]
    · rw [hGs]
      simpa only [G, OpenPartialHomeomorph.coe_trans, Function.comp_apply] using bQy
    · rw [hGs]
      simpa only [G, OpenPartialHomeomorph.coe_trans, Function.comp_apply] using ccH
    · intro q hq
      have hqV : q ∈ V := by
        by_contra hnq
        have hh := hdist (e p) ⟨p, hUK hp, rfl⟩ (e q) ⟨q, hnq, rfl⟩
        have hhR : (delta : Real) < dist (e p) (e q) := by
          simpa only [edist_dist, ← ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_lt_ofReal_iff_of_nonneg delta.coe_nonneg] using hh
        rw [dist_comm] at hhR
        exact (not_lt_of_ge (le_of_lt (lt_of_lt_of_le hq (min_le_right _ _)))) hhR
      change q ∈ c.source ∩ c ⁻¹' g.target
      refine ⟨hqV.1, bSN (c q) hqV.2 ?_⟩
      have hFq : F (c q) = e q := congrArg e (c.left_inv hqV.1)
      rw [hFq]
      exact lt_of_lt_of_le hq (min_le_left _ _)
  choose U hUo hUc r d hr hd hG using hlocal
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo
    (fun p _ => Set.mem_iUnion.mpr ⟨p, hUc p⟩)
  have hbound : ∃ rho : Real, 0 < rho ∧ ∀ i ∈ t, rho ≤ min (r i) (d i) := by
    clear ht
    induction t using Finset.induction_on with
    | empty => exact ⟨1, by norm_num, by simp⟩
    | @insert i t hi ih =>
        obtain ⟨rho, hpos, hb⟩ := ih
        refine ⟨min rho (min (r i) (d i)), lt_min hpos (lt_min (hr i) (hd i)), ?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (hb j hj)
  obtain ⟨rho, jD, hbound⟩ := hbound
  refine ⟨rho, jD, ?_⟩
  intro p
  obtain ⟨i, hi, hp⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ p))
  obtain ⟨g, hgs, hg0, bQy, ccH, bSN⟩ := hG i p hp
  have d49 : rho ≤ r i := (hbound i hi).trans (min_le_left _ _)
  have dnH : rho ≤ d i := (hbound i hi).trans (min_le_right _ _)
  let G := g.restrOpen (Metric.ball 0 (2 * rho)) Metric.isOpen_ball
  have hGs : G.source = Metric.ball 0 (2 * rho) := by
    rw [OpenPartialHomeomorph.restrOpen_source, hgs]
    exact Set.inter_eq_right.mpr (Metric.ball_subset_ball (by linarith))
  refine ⟨G, hGs, hg0, ?_, ?_, ?_⟩
  · intro v hv
    exact bQy v hv.1
  · exact ccH.mono Set.inter_subset_left
  · intro q hq
    have hqt : q ∈ g.target := bSN q (lt_of_lt_of_le hq dnH)
    change q ∈ g.target ∩ g.symm ⁻¹' Metric.ball 0 (2 * rho)
    refine ⟨hqt, ?_⟩
    have jU := bQy (g.symm q) (g.map_target hqt)
    rw [g.right_inv hqt] at jU
    have hn : ‖g.symm q‖ ≤ dist (e q) (e p) := by
      rw [← jU, dist_eq_norm]
      exact (aP3 e p).norm_orthogonalProjectionOnto_apply_le _
    change dist (g.symm q) 0 < 2 * rho
    rw [dist_zero_right]
    exact lt_of_le_of_lt hn (lt_trans hq (by linarith))
end Poincare.Topology
end
end
section
open scoped BigOperators
universe u v
namespace Poincare.Topology
theorem mxM
    {I : Type u} {V : Type v}
    (support : I → Finset V) (c : I → V → Real)
    (hsupport : ∀ i, (support i).Nonempty)
    (dWS : ∀ i v, 0 ≤ c i v)
    (hc_pos : ∀ i v, 0 < c i v ↔ v ∈ support i)
    (s : Finset I) (w : I → Real)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (heq : (∑ i ∈ s, w i • c i) = 0) :
    ∀ i ∈ s, w i = 0 := by
  intro i hi
  obtain ⟨v, hv⟩ := hsupport i
  have hcv : 0 < c i v := (hc_pos i v).2 hv
  have heval : (∑ k ∈ s, w k • c k) v = 0 :=
    congrArg (fun q : V → Real => q v) heq
  have doK : ∑ k ∈ s, w k * c k v = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using heval
  have hzero : ∀ k ∈ s, w k * c k v = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun k hk => mul_nonneg (hw k hk) (dWS k v))).mp doK
  rcases mul_eq_zero.mp (hzero i hi) with hwi | hci
  · exact hwi
  · exact (ne_of_gt hcv hci).elim
theorem qBo
    {I : Type u} [PartialOrder I]
    {V : Type v}
    (support : I → Finset V) (c : I → V → Real)
    (hsupport : ∀ i, (support i).Nonempty)
    (horder : ∀ i j, i ≤ j ↔ support i ⊆ support j)
    (dWS : ∀ i v, 0 ≤ c i v)
    (hc_pos : ∀ i v, 0 < c i v ↔ v ∈ support i)
    (s : Finset I) (w w' : I → Real)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hw' : ∀ i ∈ s, 0 ≤ w' i)
    (hchain : ∀ i ∈ s, ∀ j ∈ s, w i ≠ 0 → w j ≠ 0 → i ≤ j ∨ j ≤ i)
    (dw3 : ∀ i ∈ s, ∀ j ∈ s, w' i ≠ 0 → w' j ≠ 0 → i ≤ j ∨ j ≤ i)
    (heq : (∑ i ∈ s, w i • c i) = ∑ i ∈ s, w' i • c i) :
    ∀ i ∈ s, w i = w' i := by
  classical
  let hstrict : ∀ {i j : I}, i < j → support i ⊂ support j := by
    intro i j hij
    refine ⟨(horder i j).mp hij.le, ?_⟩
    intro hsub
    exact (not_le_of_gt hij) ((horder j i).mpr hsub)
  refine Finset.strongInduction
    (p := fun t => ∀ (a a' : I → Real),
      (∀ i ∈ t, 0 ≤ a i) → (∀ i ∈ t, 0 ≤ a' i) →
      (∀ i ∈ t, ∀ j ∈ t, a i ≠ 0 → a j ≠ 0 → i ≤ j ∨ j ≤ i) →
      (∀ i ∈ t, ∀ j ∈ t, a' i ≠ 0 → a' j ≠ 0 → i ≤ j ∨ j ≤ i) →
      (∑ i ∈ t, a i • c i) = ∑ i ∈ t, a' i • c i →
      ∀ i ∈ t, a i = a' i)
    (fun t ih a a' ha ha' hca qBp heqa => by
      let A : Finset I := t.filter (fun i => a i ≠ 0)
      let B : Finset I := t.filter (fun i => a' i ≠ 0)
      have jKl : ∀ i ∈ A, ∀ j ∈ A, i ≤ j ∨ j ≤ i := by
        intro i hi j hj
        exact hca i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1
          (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
      have qBq : ∀ i ∈ B, ∀ j ∈ B, i ≤ j ∨ j ≤ i := by
        intro i hi j hj
        exact qBp i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1
          (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
      by_cases jTz : A = ∅
      · have hazero : ∀ i ∈ t, a i = 0 := by
          intro i hi
          by_contra hne
          have hmem : i ∈ A := Finset.mem_filter.mpr ⟨hi, hne⟩
          simp [jTz] at hmem
        have hsum : (∑ i ∈ t, a' i • c i) = 0 := by
          rw [← heqa]
          apply Finset.sum_eq_zero
          intro i hi
          simp [hazero i hi]
        have z0h := mxM support c hsupport
          dWS hc_pos t a' ha' hsum
        intro i hi
        exact (hazero i hi).trans (z0h i hi).symm
      · have iel : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr jTz
        by_cases gPj : B = ∅
        · have aDA : ∀ i ∈ t, a' i = 0 := by
            intro i hi
            by_contra hne
            have hmem : i ∈ B := Finset.mem_filter.mpr ⟨hi, hne⟩
            simp [gPj] at hmem
          have hsum : (∑ i ∈ t, a i • c i) = 0 := by
            rw [heqa]
            apply Finset.sum_eq_zero
            intro i hi
            simp [aDA i hi]
          have hazero := mxM support c hsupport
            dWS hc_pos t a ha hsum
          intro i hi
          exact (hazero i hi).trans (aDA i hi).symm
        · have qBr : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr gPj
          obtain ⟨ia, hia⟩ := Finset.exists_maximal iel
          obtain ⟨ib, hib⟩ := Finset.exists_maximal qBr
          have j80 : ia ∈ A := hia.1
          have j81 : ib ∈ B := hib.1
          have dpe : ∀ k ∈ A, k ≤ ia := by
            intro k hk
            rcases jKl k hk ia j80 with hki | hik
            · exact hki
            · exact hia.2 hk hik
          have cRM : ∀ k ∈ B, k ≤ ib := by
            intro k hk
            rcases qBq k hk ib j81 with hki | hik
            · exact hki
            · exact hib.2 hk hik
          have eZo : ia ∈ t := (Finset.mem_filter.mp j80).1
          have qBs : ib ∈ t := (Finset.mem_filter.mp j81).1
          have z0i : support ia ⊆ support ib := by
            intro v hv
            by_contra hvb
            have aFu : ∑ k ∈ t, a' k * c k v = 0 := by
              apply Finset.sum_eq_zero
              intro k hk
              by_cases hkw : a' k = 0
              · simp [hkw]
              · have hkB : k ∈ B := Finset.mem_filter.mpr ⟨hk, hkw⟩
                have hkle : k ≤ ib := cRM k hkB
                have hsub := (horder k ib).mp hkle
                have hvk : v ∉ support k := fun hvk => hvb (hsub hvk)
                have hck : c k v = 0 := by
                  apply le_antisymm
                  · exact not_lt.mp (fun hpos => hvk ((hc_pos k v).mp hpos))
                  · exact dWS k v
                simp [hck]
            have hwi : 0 < a ia := by
              exact lt_of_le_of_ne (ha ia eZo)
                (fun h => (Finset.mem_filter.mp j80).2 h.symm)
            have hci : 0 < c ia v := (hc_pos ia v).2 hv
            have alq : 0 < ∑ k ∈ t, a k * c k v := by
              have hterm : 0 < a ia * c ia v := mul_pos hwi hci
              exact lt_of_lt_of_le hterm (Finset.single_le_sum
                (fun k hk => mul_nonneg (ha k hk) (dWS k v)) eZo)
            have heval : (∑ k ∈ t, a k • c k) v = (∑ k ∈ t, a' k • c k) v :=
              congrArg (fun q : V → Real => q v) heqa
            have doK : (∑ k ∈ t, a k * c k v) = ∑ k ∈ t, a' k * c k v := by
              simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using heval
            have : (∑ k ∈ t, a k * c k v) = 0 := doK.trans aFu
            exact (ne_of_gt alq) this
          have z0j : support ib ⊆ support ia := by
            intro v hv
            by_contra hva
            have bZW : ∑ k ∈ t, a k * c k v = 0 := by
              apply Finset.sum_eq_zero
              intro k hk
              by_cases hkw : a k = 0
              · simp [hkw]
              · have hkA : k ∈ A := Finset.mem_filter.mpr ⟨hk, hkw⟩
                have hkle : k ≤ ia := dpe k hkA
                have hsub := (horder k ia).mp hkle
                have hvk : v ∉ support k := fun hvk => hva (hsub hvk)
                have hck : c k v = 0 := by
                  apply le_antisymm
                  · exact not_lt.mp (fun hpos => hvk ((hc_pos k v).mp hpos))
                  · exact dWS k v
                simp [hck]
            have hwi : 0 < a' ib := by
              exact lt_of_le_of_ne (ha' ib qBs)
                (fun h => (Finset.mem_filter.mp j81).2 h.symm)
            have hci : 0 < c ib v := (hc_pos ib v).2 hv
            have aja : 0 < ∑ k ∈ t, a' k * c k v := by
              have hterm : 0 < a' ib * c ib v := mul_pos hwi hci
              exact lt_of_lt_of_le hterm (Finset.single_le_sum
                (fun k hk => mul_nonneg (ha' k hk) (dWS k v)) qBs)
            have heval : (∑ k ∈ t, a k • c k) v = (∑ k ∈ t, a' k • c k) v :=
              congrArg (fun q : V → Real => q v) heqa
            have doK : (∑ k ∈ t, a k * c k v) = ∑ k ∈ t, a' k * c k v := by
              simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using heval
            have : (∑ k ∈ t, a' k * c k v) = 0 := bZW ▸ doK.symm
            exact (ne_of_gt aja) this
          have dsC : ia = ib := by
            apply le_antisymm
            · exact (horder ia ib).mpr z0i
            · exact (horder ib ia).mpr z0j
          have z0k := j82
            support hsupport hstrict A iel jKl
          obtain ⟨ip, hip, vp, hvp, cUE⟩ := z0k
          have afv7 : ip = ia := by
            by_contra hne
            have hle : ip ≤ ia := dpe ip hip
            have hlt : ip < ia := lt_of_le_of_ne hle hne
            obtain ⟨hsub, _⟩ := hstrict hlt
            exact cUE ia j80 (Ne.symm hne) (hsub hvp)
          have z0l := j82
            support hsupport hstrict B qBr qBq
          obtain ⟨jp, hjp, vq, hvq, qBt⟩ := z0l
          have afv8 : jp = ib := by
            by_contra hne
            have hle : jp ≤ ib := cRM jp hjp
            have hlt : jp < ib := lt_of_le_of_ne hle hne
            obtain ⟨hsub, _⟩ := hstrict hlt
            exact qBt ib j81 (Ne.symm hne) (hsub hvq)
          subst ib
          subst jp
          subst ip
          have z0m : 0 < c ia vp := (hc_pos ia vp).2 hvp
          have gmF : ∑ k ∈ t, a k * c k vp = a ia * c ia vp := by
            apply Finset.sum_eq_single ia
            · intro k hk hki
              by_cases hkw : a k = 0
              · simp [hkw]
              · have hkA : k ∈ A := Finset.mem_filter.mpr ⟨hk, hkw⟩
                have mxN : vp ∉ support k := cUE k hkA hki
                have hck : c k vp = 0 := by
                  apply le_antisymm
                  · exact not_lt.mp (fun hpos => mxN ((hc_pos k vp).mp hpos))
                  · exact dWS k vp
                simp [hck]
            · intro mxO
              exact (mxO eZo).elim
          have z0n : a' ia * c ia vp ≤ ∑ k ∈ t, a' k * c k vp :=
            Finset.single_le_sum
              (fun k hk => mul_nonneg (ha' k hk) (dWS k vp)) eZo
          have heval : (∑ k ∈ t, a k • c k) vp = (∑ k ∈ t, a' k • c k) vp :=
            congrArg (fun q : V → Real => q vp) heqa
          have doK : (∑ k ∈ t, a k * c k vp) = ∑ k ∈ t, a' k * c k vp := by
            simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using heval
          have hle : a' ia * c ia vp ≤ a ia * c ia vp := by
            calc
              a' ia * c ia vp ≤ ∑ k ∈ t, a' k * c k vp := z0n
              _ = ∑ k ∈ t, a k * c k vp := doK.symm
              _ = a ia * c ia vp := gmF
          have z0o : a' ia ≤ a ia := le_of_mul_le_mul_right hle z0m
          have enF : ∑ k ∈ t, a' k * c k vq = a' ia * c ia vq := by
            apply Finset.sum_eq_single ia
            · intro k hk hki
              by_cases hkw : a' k = 0
              · simp [hkw]
              · have hkB : k ∈ B := Finset.mem_filter.mpr ⟨hk, hkw⟩
                have mxN : vq ∉ support k := qBt k hkB hki
                have hck : c k vq = 0 := by
                  apply le_antisymm
                  · exact not_lt.mp (fun hpos => mxN ((hc_pos k vq).mp hpos))
                  · exact dWS k vq
                simp [hck]
            · intro mxO
              exact (mxO eZo).elim
          have z0p : a ia * c ia vq ≤ ∑ k ∈ t, a k * c k vq :=
            Finset.single_le_sum
              (fun k hk => mul_nonneg (ha k hk) (dWS k vq)) eZo
          have z0q : (∑ k ∈ t, a k • c k) vq = (∑ k ∈ t, a' k • c k) vq :=
            congrArg (fun q : V → Real => q vq) heqa
          have z0r : (∑ k ∈ t, a k * c k vq) = ∑ k ∈ t, a' k * c k vq := by
            simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using z0q
          have hle' : a ia * c ia vq ≤ a' ia * c ia vq := by
            calc
              a ia * c ia vq ≤ ∑ k ∈ t, a k * c k vq := z0p
              _ = ∑ k ∈ t, a' k * c k vq := z0r
              _ = a' ia * c ia vq := enF
          have z0s : a ia ≤ a' ia :=
            le_of_mul_le_mul_right hle' ((hc_pos ia vq).2 hvq)
          have qBu : a ia = a' ia := le_antisymm z0s z0o
          have z0t : (∑ k ∈ t.erase ia, a k • c k) =
              ∑ k ∈ t.erase ia, a' k • c k := by
            have z0u := Finset.sum_erase_add t (fun k => a k • c k) eZo
            have z0v := Finset.sum_erase_add t (fun k => a' k • c k) eZo
            have hboth :
                (∑ k ∈ t.erase ia, a k • c k) + a ia • c ia =
                  (∑ k ∈ t.erase ia, a' k • c k) + a ia • c ia := by
              calc
                (∑ k ∈ t.erase ia, a k • c k) + a ia • c ia =
                    ∑ k ∈ t, a k • c k := z0u
                _ = ∑ k ∈ t, a' k • c k := heqa
                _ = (∑ k ∈ t.erase ia, a' k • c k) + a' ia • c ia := z0v.symm
                _ = (∑ k ∈ t.erase ia, a' k • c k) + a ia • c ia := by rw [qBu]
            exact add_right_cancel hboth
          have hsub := ih (t.erase ia) (Finset.erase_ssubset eZo)
            a a' (fun k hk => ha k (Finset.mem_of_mem_erase hk))
            (fun k hk => ha' k (Finset.mem_of_mem_erase hk))
            (fun k hk l hl hkw hlw => hca k (Finset.mem_of_mem_erase hk)
              l (Finset.mem_of_mem_erase hl) hkw hlw)
            (fun k hk l hl hkw hlw => qBp k (Finset.mem_of_mem_erase hk)
              l (Finset.mem_of_mem_erase hl) hkw hlw) z0t
          intro k hk
          by_cases hki : k = ia
          · exact hki ▸ qBu
          · exact hsub k (Finset.mem_erase.mpr ⟨hki, hk⟩))
    s w w' hw hw' hchain dw3 heq
theorem j8W
    {I : Type u} [PartialOrder I] [Fintype I] :
    Qf ((aJm I).space) := by
  let K := aJm I
  have hfinite : K.faces.Finite := eZj I
  let : Finite K.faces := hfinite.to_subtype
  have oD : K.space = ⋃ s : K.faces, convexHull ℝ (s.val : Set (I → Real)) := by
    ext x
    simp [Geometry.SimplicialComplex.space]
  rw [oD]
  apply isCompact_iUnion
  intro s
  apply Set.Finite.isCompact_convexHull ℝ
  exact s.val.finite_toSet
end Poincare.Topology
end
section
open Set Metric
open scoped BigOperators Topology
universe u v
namespace Poincare.Topology
theorem zZJ
    {E : Type u} [AddCommGroup E] [Module Real E] [FiniteDimensional Real E]
    (s : Finset E) (y : E) (hy : y ∈ convexHull Real (s : Set E))
    (l : E →ₗ[Real] Real) (efs : l ≠ 0)
    (hmax : ∀ z ∈ s, l z ≤ l y) :
    ∃ t : Finset E, t ⊆ s ∧ t.card ≤ Module.finrank Real E ∧
      y ∈ convexHull Real (t : Set E) := by
  classical
  obtain ⟨I, hI, z, w, hz, hind, ar3, bDH, hwz⟩ :=
    eq_pos_convex_span_of_mem_convexHull hy
  let := hI
  have aqO : ∑ i, w i * l (z i) = l y := by
    simpa only [map_sum, map_smul, smul_eq_mul] using congrArg l hwz
  have cGi : ∑ i, w i * (l y - l (z i)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, aqO, bDH,
      one_mul, sub_self]
  have oW (i : I) : l (z i) = l y := by
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ (Finset.univ : Finset I)) =>
        mul_nonneg (ar3 j).le
          (sub_nonneg.mpr (hmax (z j) (hz (mem_range_self j)))))).mp cGi i
        (Finset.mem_univ i)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hterm).resolve_left (ar3 i).ne')).symm
  have hspan : vectorSpan Real (Set.range z) ≤ LinearMap.ker l := by
    rw [vectorSpan_def]
    apply Submodule.span_le.mpr
    rintro _ ⟨p, ⟨i, rfl⟩, q, ⟨j, rfl⟩, rfl⟩
    change l (z i - z j) = 0
    rw [map_sub, oW, oW, sub_self]
  have hcard : Fintype.card I ≤ Module.finrank Real E := by
    have hc := hind.card_le_finrank_succ
    have hm := Submodule.finrank_mono hspan
    have hk := Module.Dual.finrank_ker_add_one_of_ne_zero efs
    omega
  let t : Finset E := Finset.univ.image z
  have hts : t ⊆ s := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact hz (mem_range_self i)
  refine ⟨t, hts, (Finset.card_image_le.trans hcard), ?_⟩
  exact mem_convexHull_of_exists_fintype w z (fun i => (ar3 i).le) bDH
    (fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩) hwz
theorem zZK
    {E : Type u} [AddCommGroup E] [Module Real E]
    {F : Type v} [Qg F] [InnerProductSpace Real F]
    [FiniteDimensional Real F]
    (A : E →ᵃ[Real] F) (s : Finset E) (a : Real) (ha : 0 < a)
    (o8 : ∀ t : Finset E, t ⊆ s → t.card ≤ Module.finrank Real F →
      ∀ x ∈ convexHull Real (t : Set E), a ≤ ‖A x‖)
    (hzero : ∃ x ∈ convexHull Real (s : Set E), A x = 0)
    (v : E) (hv : v ∈ s) :
    ∃ t : Finset E, t ⊆ s ∧ v ∈ t ∧ t.card = Module.finrank Real F + 1 ∧
      ∃ x ∈ convexHull Real (t : Set E), A x = 0 := by
  classical
  by_cases hAv : A v = 0
  · have hdim : Module.finrank Real F = 0 := by
      by_contra hdim
      have hcard : ({v} : Finset E).card ≤ Module.finrank Real F := by
        simpa using Nat.one_le_iff_ne_zero.mpr hdim
      have h := o8 {v} (by simpa using hv) hcard v (by simp)
      rw [hAv, norm_zero] at h
      exact (not_le_of_gt ha) h
    exact ⟨{v}, by simpa using hv, by simp, by simp [hdim], v, by simp, hAv⟩
  let C : Set F := convexHull Real (↑(s.image A) : Set F)
  have a1D : Qf C := (s.image A).finite_toSet.isCompact_convexHull Real
  have bWl : (0 : F) ∈ C := by
    dsimp only [C]
    rw [Finset.coe_image, ← A.image_convexHull]
    exact hzero
  have bqH : closedBall (0 : F) a ⊆ C := by
    simpa only [C, A.image_convexHull, Finset.coe_image] using
      mxH A s a ha o8 hzero
  have j0l : C ∈ 𝓝 (0 : F) :=
    Filter.mem_of_superset (ball_mem_nhds _ ha)
      (ball_subset_closedBall.trans bqH)
  have qBc : Absorbent Real C := absorbent_nhds_zero j0l
  have zZL : Bornology.IsVonNBounded Real C :=
    (NormedSpace.isVonNBounded_iff Real).mpr a1D.isBounded
  let c := gauge C (-(A v))
  have hc : 0 < c := (gauge_pos qBc zZL).mpr (neg_ne_zero.mpr hAv)
  let y : F := c⁻¹ • (-(A v))
  have hgy : gauge C y = 1 := by
    dsimp only [y]
    rw [gauge_smul_of_nonneg (inv_nonneg.mpr hc.le)]
    exact inv_mul_cancel₀ hc.ne'
  have auv : y ∈ frontier C :=
    mem_frontier_of_gauge_eq_one (convex_convexHull Real _) bWl qBc hgy
  have hyC : y ∈ C := by
    simpa only [a1D.isClosed.closure_eq] using auv.1
  obtain ⟨l, efs, hmax⟩ := geometric_hahn_banach_of_nonempty_interior_point
    (convex_convexHull Real (↑(s.image A) : Set F)) auv.2
      ⟨0, mem_interior_iff_mem_nhds.mpr j0l⟩
  have aj7 : l.toLinearMap ≠ 0 := by
    intro h
    apply efs
    ext z
    exact LinearMap.congr_fun h z
  obtain ⟨t, hts, htcard, hyt⟩ := zZJ
    (s.image A) y hyC l.toLinearMap aj7
      (fun z hz => hmax z (subset_convexHull Real _ hz))
  have hpre (q : t) : ∃ p ∈ s, A p = (q : F) :=
    Finset.mem_image.mp (hts q.property)
  choose p hps hpA using hpre
  let r : Finset E := Finset.univ.image p
  have hrs : r ⊆ s := by
    intro z hz
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hz
    exact hps q
  have cv7 : r.card ≤ Module.finrank Real F := by
    calc
      r.card ≤ Fintype.card t := Finset.card_image_le
      _ = t.card := Fintype.card_coe _
      _ ≤ Module.finrank Real F := htcard
  have f4m : A '' (r : Set E) = (t : Set F) := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hw
      rw [hpA q]
      exact q.property
    · intro hz
      exact ⟨p ⟨z, hz⟩, Finset.mem_image.mpr ⟨⟨z, hz⟩, Finset.mem_univ _, rfl⟩,
        hpA ⟨z, hz⟩⟩
  let R := insert v r
  have hRs : R ⊆ s := Finset.insert_subset hv hrs
  have hrR : r ⊆ R := Finset.subset_insert _ _
  have hvR : A v ∈ convexHull Real (A '' (R : Set E)) :=
    subset_convexHull Real _ (mem_image_of_mem A (Finset.mem_insert_self _ _))
  have hyR : y ∈ convexHull Real (A '' (R : Set E)) := by
    apply convexHull_mono (Set.image_mono hrR)
    rw [f4m]
    exact hyt
  have hc1 : 0 < c + 1 := by linarith
  have hsum : (c + 1)⁻¹ + c / (c + 1) = 1 := by
    field_simp
    ring
  have djW : (c + 1)⁻¹ • A v + (c / (c + 1)) • y = 0 := by
    dsimp only [y]
    rw [smul_smul, smul_neg, ← sub_eq_add_neg]
    have heq : c / (c + 1) * c⁻¹ = (c + 1)⁻¹ := by
      field_simp
    rw [heq, sub_self]
  have aFu : ∃ x ∈ convexHull Real (R : Set E), A x = 0 := by
    have hz := (convex_convexHull Real (A '' (R : Set E))) hvR hyR
      (inv_nonneg.mpr hc1.le) (div_nonneg hc.le hc1.le) hsum
    rw [djW, ← A.image_convexHull] at hz
    exact hz
  have zZM : R.card = Module.finrank Real F + 1 := by
    have hu : R.card ≤ Module.finrank Real F + 1 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right cv7 1)
    have hl : Module.finrank Real F < R.card := by
      by_contra h
      obtain ⟨x, hx, hx0⟩ := aFu
      have hg := o8 R hRs (Nat.le_of_not_gt h) x hx
      rw [hx0, norm_zero] at hg
      exact (not_le_of_gt ha) hg
    omega
  exact ⟨R, hRs, Finset.mem_insert_self _ _, zZM, aFu⟩
end Poincare.Topology
end
section
open Set Metric
universe u v
namespace Poincare.Topology
theorem zZx
    {E : Type u} [Qg E] [NormedSpace Real E]
    [FiniteDimensional Real E]
    {F : Type v} [Qg F] [InnerProductSpace Real F]
    [FiniteDimensional Real F]
    (A : E →ᵃ[Real] F) (s : Finset E) (a : Real) (ha : 0 < a)
    (o8 : ∀ t : Finset E, t ⊆ s → t.card ≤ Module.finrank Real F →
      ∀ x ∈ convexHull Real (t : Set E), a ≤ ‖A x‖)
    (hzero : ∃ x ∈ convexHull Real (s : Set E), A x = 0)
    (B : F ≃L[Real] (vectorSpan Real (s : Set E)))
    (hB : ∀ v : vectorSpan Real (s : Set E), B (A.linear v) = v) :
    ‖B.toContinuousLinearMap‖ ≤ diam (s : Set E) / a := by
  obtain ⟨x0, hx0, ciy⟩ := hzero
  have hball := mxH
    A s a ha o8 ⟨x0, hx0, ciy⟩
  have hbound (q : F) (hq : ‖q‖ ≤ a) : ‖B q‖ ≤ diam (s : Set E) := by
    obtain ⟨x, hx, hAx⟩ := hball (mem_closedBall_zero_iff.mpr hq)
    have hv : x - x0 ∈ vectorSpan Real (s : Set E) :=
      vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan
        (convexHull_subset_affineSpan _ hx) (convexHull_subset_affineSpan _ hx0)
    let v : vectorSpan Real (s : Set E) := ⟨x - x0, hv⟩
    have hAv : A.linear v = q := by
      change A.linear (x - x0) = q
      simpa only [vsub_eq_sub, hAx, ciy, sub_zero] using A.linearMap_vsub x x0
    have hBq : B q = v := by
      rw [← hAv]
      exact hB v
    rw [hBq]
    change ‖x - x0‖ ≤ diam (s : Set E)
    have hd := dist_le_diam_of_mem
      (isBounded_convexHull.mpr s.finite_toSet.isBounded) hx hx0
    simpa only [convexHull_diam, dist_eq_norm] using hd
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg diam_nonneg ha.le)
  intro q hq
  change ‖B q‖ ≤ diam (s : Set E) / a
  have hqa : ‖a • q‖ ≤ a := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, hq, mul_one]
  have h := hbound (a • q) hqa
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ha] at h
  exact (le_div_iff₀ ha).mpr (by simpa only [mul_comm] using h)
end Poincare.Topology
end
section
noncomputable section
open Set Metric
open scoped Topology ContinuousMap unitInterval
universe u
namespace Poincare.Topology
variable {E : Type u} [Qg E] [NormedSpace Real E]
theorem rOw (K : Set E) (hK : Convex Real K)
    (x : E) (hx : x ∈ K) (y : E) (hy : y ∉ K) (a : Real) (ha : 1 ≤ a) :
    x + a • (y - x) ∉ K := by
  intro h
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hm := hK.add_smul_sub_mem hx h
    (show a⁻¹ ∈ Icc (0 : Real) 1 from
      ⟨inv_nonneg.mpr ha0.le, inv_le_one_of_one_le₀ ha⟩)
  rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ha0.ne', one_smul,
    add_sub_cancel] at hm
  exact hy hm
def r02 (K : Set E) (x : E) (hx : x ∈ K) :
    C((Kᶜ : Set E), ({x}ᶜ : Set E)) :=
  ⟨fun y => ⟨y.val, fun h => y.property (h ▸ hx)⟩,
    continuous_subtype_val.subtype_mk _⟩
def nwx
    (K : Set E) (hK : Qf K) (hconv : Convex Real K)
    (x : E) (hx : x ∈ K) : (Kᶜ : Set E) ≃ₕ ({x}ᶜ : Set E) := by
  let R := (hK.isBounded.subset_ball_lt 0 x).choose
  have hKR : K ⊆ ball x R := (hK.isBounded.subset_ball_lt 0 x).choose_spec.2
  let P : Set E := {x}ᶜ
  let O : Set E := Kᶜ
  have hn (y : P) : ‖y.val - x‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr y.property)
  have hnpos (y : P) : 0 < ‖y.val - x‖ := lt_of_le_of_ne (norm_nonneg _) (hn y).symm
  let alpha : C(P, Real) :=
    ⟨fun y => max 1 (R / ‖y.val - x‖),
      continuous_const.max
        (continuous_const.div (continuous_subtype_val.sub continuous_const).norm hn)⟩
  have ha (y : P) : 1 ≤ alpha y := le_max_left _ _
  have hj (y : P) : x + alpha y • (y.val - x) ∈ O := by
    intro hy
    have hnorm : ‖x + alpha y • (y.val - x) - x‖ < R := by
      simpa only [mem_ball, dist_eq_norm] using hKR hy
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (zero_le_one.trans (ha y))]
      at hnorm
    have hle : R ≤ alpha y * ‖y.val - x‖ :=
      (div_le_iff₀ (hnpos y)).mp (le_max_right 1 _)
    exact (not_lt_of_ge hle) hnorm
  let j : C(P, O) :=
    ⟨fun y => ⟨x + alpha y • (y.val - x), hj y⟩,
      (continuous_const.add (alpha.continuous.smul
        (continuous_subtype_val.sub continuous_const))).subtype_mk hj⟩
  let i : C(O, P) := r02 K x hx
  let beta (z : unitInterval × P) : Real :=
    AffineMap.lineMap (alpha z.2) 1 (z.1 : Real)
  have aam : Qd beta := by
    dsimp [beta]
    simp only [AffineMap.lineMap_apply_ring]
    fun_prop
  have hb (z : unitInterval × P) : 1 ≤ beta z :=
    (convex_Ici (1 : Real)).lineMap_mem (ha z.2)
      (show (1 : Real) ∈ Ici 1 from by simp) z.1.property
  let H : C(unitInterval × P, E) :=
    ⟨fun z => x + beta z • (z.2.val - x),
      continuous_const.add (aam.smul
        ((continuous_subtype_val.comp continuous_snd).sub continuous_const))⟩
  have hHP (z : unitInterval × P) : H z ∈ P := by
    intro h
    have hzero : beta z • (z.2.val - x) = 0 := by
      have he : x + beta z • (z.2.val - x) = x := h
      exact add_left_cancel (he.trans (add_zero x).symm)
    have hb0 : beta z ≠ 0 := (zero_lt_one.trans_le (hb z)).ne'
    exact (sub_ne_zero.mpr z.2.property) ((smul_eq_zero.mp hzero).resolve_left hb0)
  have hHO (t : unitInterval) (y : O) : H (t, i y) ∈ O :=
    rOw K hconv x hx y.val y.property (beta (t, i y)) (hb _)
  have hH0 (y : P) : H (0, y) = (j y).val := by
    change x + AffineMap.lineMap (alpha y) 1 0 • (y.val - x) =
      x + alpha y • (y.val - x)
    rw [AffineMap.lineMap_apply_zero]
  have hH1 (y : P) : H (1, y) = y.val := by
    change x + AffineMap.lineMap (alpha y) 1 1 • (y.val - x) = y.val
    rw [AffineMap.lineMap_apply_one, one_smul, add_sub_cancel]
  let HO : (j.comp i).Homotopy (ContinuousMap.id O) :=
    { toFun := fun z => ⟨H (z.1, i z.2), hHO z.1 z.2⟩
      continuous_toFun :=
        (H.continuous.comp (continuous_fst.prodMk
          (i.continuous.comp continuous_snd))).subtype_mk _
      map_zero_left y := Subtype.ext (hH0 (i y))
      map_one_left y := Subtype.ext (hH1 (i y)) }
  let HP : (i.comp j).Homotopy (ContinuousMap.id P) :=
    { toFun := fun z => ⟨H z, hHP z⟩
      continuous_toFun := H.continuous.subtype_mk hHP
      map_zero_left y := Subtype.ext (hH0 y)
      map_one_left y := Subtype.ext (hH1 y) }
  exact ⟨i, j, ⟨HO⟩, ⟨HP⟩⟩
end Poincare.Topology
end
end
section
set_option autoImplicit true
open Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace Poincare.b9C
variable {M : Type*} [Qi M]
theorem lgi
    {γ : ℝ → M} (hc : Qc γ (Icc 0 1))
    (hv : BoundedVariationOn γ (Icc 0 1)) :
    ∃ η : ℝ → M, η 0 = γ 0 ∧ η 1 = γ 1 ∧
      η '' Icc 0 1 = γ '' Icc 0 1 ∧
      Qm (eVariationOn γ (Icc 0 1)).toNNReal η (Icc 0 1) := by
  obtain ⟨η, h0, h1, himage, _, hlip⟩ :=
    lgl (by norm_num : (0 : ℝ) ≤ 1) hc hv
  let L := (eVariationOn γ (Icc 0 1)).toReal
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  have hmul : MapsTo (fun t : ℝ => L * t) (Icc 0 1) (Icc 0 L) := by
    intro t ht
    exact ⟨mul_nonneg hL ht.1, by nlinarith [ht.2]⟩
  have adHy : (fun t : ℝ => L * t) '' Icc 0 1 = Icc 0 L := by
    simpa using (continuous_const.mul continuous_id).continuousOn.image_Icc_of_monotoneOn
      (by norm_num : (0 : ℝ) ≤ 1)
      (show MonotoneOn (fun t : ℝ => L * t) (Icc 0 1) from
        fun _ _ _ _ h => mul_le_mul_of_nonneg_left h hL)
  refine ⟨fun t => η (L * t), by simpa using h0, by simpa using h1, ?_, ?_⟩
  · change (η ∘ fun t => L * t) '' Icc 0 1 = _
    rw [image_comp, adHy]
    exact himage
  · apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    have h := hlip.dist_le_mul (L * s) (hmul hs) (L * t) (hmul ht)
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul,
      abs_of_nonneg hL, ENNReal.coe_toNNReal_eq_toReal] using h
theorem oHl
    {σ : ℕ → ℝ → M} {γ : ℝ → M} {d : ℝ≥0∞} {l : ℕ → ℝ≥0∞}
    (hconv : TendstoUniformlyOn σ γ atTop (Icc 0 1))
    (hbound : ∀ n, eVariationOn (σ n) (Icc 0 1) ≤ l n)
    (uj : Tendsto l atTop (𝓝 d)) : eVariationOn γ (Icc 0 1) ≤ d := by
  apply le_of_forall_lt_imp_le_of_dense
  intro v hv
  exact ge_of_tendsto uj
    ((eVariationOn.lowerSemicontinuous_aux (fun _ ht => hconv.tendsto_at ht) hv).mono
      fun n hn => hn.le.trans (hbound n))
theorem jxC
    {γ : ℝ → M} {C : ℝ≥0} (h : Qm C γ (Icc 0 1)) :
    eVariationOn γ (Icc 0 1) ≤ C := by
  have hcomp := h.comp_eVariationOn_le (mapsTo_id (Icc (0 : ℝ) 1))
  have hid : eVariationOn (id : ℝ → ℝ) (Icc 0 1) ≤ 1 := by
    simpa using (monotoneOn_id (s := Icc (0 : ℝ) 1)).eVariationOn_le
      (by norm_num : (0 : ℝ) ∈ Icc 0 1) (by norm_num : (1 : ℝ) ∈ Icc 0 1)
  simpa only [Function.comp_id, mul_one] using hcomp.trans (mul_le_mul_right hid C)
theorem adHz
    {z y : M} {K : Set M} (hK : Qf K)
    {σ : ℕ → ℝ → M} {l : ℕ → ℝ≥0∞}
    (hc : ∀ n, Qc (σ n) (Icc 0 1))
    (hstart : ∀ n, σ n 0 = z) (ax8 : ∀ n, σ n 1 = y)
    (abP : ∀ n, MapsTo (σ n) (Icc 0 1) K)
    (hbound : ∀ n, eVariationOn (σ n) (Icc 0 1) ≤ l n)
    (uj : Tendsto l atTop (𝓝 (edist z y))) :
    ∃ η : ℝ → M,
      η 0 = z ∧ η (dist z y) = y ∧ MapsTo η (Icc 0 (dist z y)) K ∧
      HasUnitSpeedOn η (Icc 0 (dist z y)) ∧
      (∀ s ∈ Icc 0 (dist z y), ∀ t ∈ Icc 0 (dist z y),
        dist (η s) (η t) = |s - t|) := by
  have hd : edist z y ≠ ⊤ := edist_ne_top z y
  let B : ℝ≥0 := (edist z y).toNNReal + 1
  have hdB : edist z y < (B : ℝ≥0∞) := by
    rw [← ENNReal.coe_toNNReal hd]
    exact_mod_cast (lt_add_one (edist z y).toNNReal)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (uj.eventually_lt_const hdB)
  have hfinite : ∀ n, l (N + n) ≠ ⊤ := fun n =>
    ne_top_of_lt (hN (N + n) (Nat.le_add_right N n))
  have hv : ∀ n, BoundedVariationOn (σ (N + n)) (Icc 0 1) := fun n =>
    ne_top_of_le_ne_top (hfinite n) (hbound (N + n))
  choose τ hτ0 hτ1 iVI r09 using
    (fun n => lgi (hc (N + n)) (hv n))
  have dQr : ∀ n, MapsTo (τ n) (Icc 0 1) K := by
    intro n t ht
    rcases (iVI n).subset (mem_image_of_mem (τ n) ht) with ⟨s, hs, heq⟩
    exact heq ▸ abP (N + n) hs
  have agh : ∀ n, Qm B (τ n) (Icc 0 1) := by
    intro n
    apply (r09 n).weaken
    have h := ENNReal.toNNReal_mono ENNReal.coe_ne_top
      ((hbound (N + n)).trans (hN (N + n) (Nat.le_add_right N n)).le)
    simpa using h
  obtain ⟨φ, γ, hφ, hconv, eNZ, hγ0, hγ1, hγK⟩ :=
    oHk hK agh
      (fun n => (hτ0 n).trans (hstart (N + n)))
      (fun n => (hτ1 n).trans (ax8 (N + n))) dQr
  have hshift : StrictMono (fun n : ℕ => N + n) := fun _ _ h => Nat.add_lt_add_left h N
  have aRK : eVariationOn γ (Icc 0 1) ≤ edist z y :=
    oHl hconv
      (fun n => (jxC (r09 (φ n))).trans
        (ENNReal.coe_toNNReal_le_self.trans (hbound (N + φ n))))
      (uj.comp (hshift.comp hφ).tendsto_atTop)
  have hmin : eVariationOn γ (Icc 0 1) = edist (γ 0) (γ 1) := by
    apply le_antisymm
    · simpa only [hγ0, hγ1] using aRK
    · exact eVariationOn.edist_le γ (by norm_num) (by norm_num)
  obtain ⟨η, hη0, hη1, ffs, hunit, hdist⟩ :=
    adHA (by norm_num : (0 : ℝ) ≤ 1)
      eNZ.continuousOn hmin
  simp only [hγ0, hγ1] at hη0 hη1 ffs hunit hdist
  refine ⟨η, hη0, hη1, ?_, hunit, hdist⟩
  intro t ht
  rcases ffs.subset (mem_image_of_mem η ht) with ⟨s, hs, heq⟩
  exact heq ▸ hγK hs
theorem n9k
    {z y : M} {K : Set M} (hK : Qf K)
    {σ : ℕ → ℝ → M} {l : ℕ → ℝ≥0∞}
    (hc : ∀ n, Qc (σ n) (Icc 0 1))
    (hstart : ∀ n, σ n 0 = z) (ax8 : ∀ n, σ n 1 = y)
    (abP : ∀ n, MapsTo (σ n) (Icc 0 1) K)
    (hbound : ∀ n, eVariationOn (σ n) (Icc 0 1) ≤ l n)
    (uj : Tendsto l atTop (𝓝 (edist z y))) :
    ∃ η : ℝ → M,
      η 0 = z ∧ η 1 = y ∧ MapsTo η (Icc 0 1) K ∧
      (∀ s ∈ Icc 0 1, ∀ t ∈ Icc 0 1,
        dist (η s) (η t) = |s - t| * dist z y) := by
  obtain ⟨γ, h0, h1, hKγ, _, hdist⟩ :=
    adHz hK hc hstart ax8 abP hbound uj
  let L := dist z y
  refine ⟨fun t => γ (L * t), by simpa [h0], by simpa [h1], ?_, ?_⟩
  · intro t ht
    apply hKγ
    exact ⟨mul_nonneg dist_nonneg ht.1,
      by simpa [L] using mul_le_mul_of_nonneg_left ht.2 dist_nonneg⟩
  · intro s hs t ht
    have h := hdist (L * s) (by exact ⟨mul_nonneg dist_nonneg hs.1,
      by simpa [L] using mul_le_mul_of_nonneg_left hs.2 dist_nonneg⟩)
      (L * t) (by exact ⟨mul_nonneg dist_nonneg ht.1,
        by simpa [L] using mul_le_mul_of_nonneg_left ht.2 dist_nonneg⟩)
    rw [show |L * s - L * t| = L * |s - t| by
      rw [← mul_sub, abs_mul, abs_of_nonneg dist_nonneg]] at h
    simpa only [mul_comm] using h
end Poincare.b9C
end
end
section
set_option autoImplicit true
open Set Filter Topology
open scoped Topology
namespace Poincare.GromovHausdorff
universe u
private theorem r1d
    (X : Type u) [Qi X] [CompactSpace X] [Nonempty X] :
    Nonempty (X ≃ᵢ (_root_.GromovHausdorff.toGHSpace X).Rep) := by
  apply (_root_.GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv).mp
  exact (_root_.GromovHausdorff.GHSpace.toGHSpace_rep
    (_root_.GromovHausdorff.toGHSpace X)).symm
private noncomputable def g2j
    (X : Type u) [Qi X] [CompactSpace X] [Nonempty X] :
    X ≃ᵢ (_root_.GromovHausdorff.toGHSpace X).Rep :=
  (r1d X).some
private theorem adHK
    (X : Type u) [Qi X] [CompactSpace X] [Nonempty X] :
    Metric.diam (Set.univ : Set (_root_.GromovHausdorff.toGHSpace X).Rep) =
      Metric.diam (Set.univ : Set X) := by
  obtain ⟨e⟩ := r1d X
  exact e.diam_univ.symm
private theorem adHL
    (X : Type u) [Qi X] [CompactSpace X] [Nonempty X]
    {s : Set X} {r : ℝ}
    (hcover : (Set.univ : Set X) ⊆ ⋃ x ∈ s, Metric.ball x r) :
    (Set.univ : Set (_root_.GromovHausdorff.toGHSpace X).Rep) ⊆
      ⋃ x ∈ (g2j X) '' s,
        Metric.ball x r := by
  let e := g2j X
  intro y hy
  obtain ⟨x, hx⟩ := e.surjective y
  obtain ⟨z, hz, hdist⟩ := Set.mem_iUnion₂.mp (hcover (Set.mem_univ x))
  refine Set.mem_iUnion₂.mpr ⟨e z, ⟨z, hz, rfl⟩, ?_⟩
  rw [Metric.mem_ball] at hdist ⊢
  rw [← hx, e.isometry.dist_eq]
  exact hdist
private theorem adHM
    (X : Type u) [Qi X] [CompactSpace X] [Nonempty X]
    (s : Set X) (N : ℕ) (hs : s.Finite) (hN : s.ncard ≤ N) :
    Cardinal.mk (g2j X '' s) ≤ N := by
  have hsi : (g2j X '' s).Finite := hs.image _
  rw [← Set.cast_ncard hsi, Set.ncard_image_of_injective s
    (g2j X).injective]
  exact_mod_cast hN
theorem adHN
    (X : ℕ → Type u) [∀ n, Qi (X n)] [∀ n, CompactSpace (X n)]
    [∀ n, Nonempty (X n)]
    {C : ℝ} {u : ℕ → ℝ} {K : ℕ → ℕ}
    (hu : Tendsto u atTop (𝓝 0))
    (hdiam : ∀ n, Metric.diam (Set.univ : Set (X n)) ≤ C)
    (hcover : ∀ n m, ∃ s : Set (X n), Cardinal.mk s ≤ K m ∧
      (Set.univ : Set (X n)) ⊆ ⋃ x ∈ s, Metric.ball x (u m)) :
    Qf (closure (Set.range (fun n => _root_.GromovHausdorff.toGHSpace (X n)))) := by
  let t : Set _root_.GromovHausdorff.GHSpace :=
    Set.range (fun n => _root_.GromovHausdorff.toGHSpace (X n))
  have ht : TotallyBounded t := by
    apply _root_.GromovHausdorff.totallyBounded (t := t) hu
    · intro p hp
      rcases hp with ⟨n, rfl⟩
      simpa [adHK] using hdiam n
    · intro p hp m
      rcases hp with ⟨n, rfl⟩
      obtain ⟨s, hs_card, adHO⟩ := hcover n m
      have hs_fin : s.Finite := by
        apply Cardinal.mk_lt_aleph0_iff.mp
        exact hs_card.trans_lt Cardinal.natCast_lt_aleph0
      have adHP : s.ncard ≤ K m := by
        have hc : (s.ncard : Cardinal) ≤ (K m : Cardinal) := by
          rw [Set.cast_ncard hs_fin]
          exact hs_card
        exact_mod_cast hc
      refine ⟨g2j (X n) '' s, ?_, ?_⟩
      · exact adHM (X n) s (K m) hs_fin adHP
      · exact adHL (X n) adHO
  exact ht.closure.isCompact_of_isClosed isClosed_closure
noncomputable def r1e
    (X : axe.{u}) [CompleteSpace X.carrier]
    (R : ℝ) (hR : 0 ≤ R)
    (azd : ∀ (δ S : ℝ), 0 < δ → ∃ N : ℕ,
      ∀ n, n ∈ b0p X.base δ S → n ≤ N) :
    cdS := by
  have hcompact : Qf (Metric.closedBall X.base R) :=
    (adHQ X.base hR azd)
      |>.isCompact_of_isClosed Metric.isClosed_closedBall
  exact
    { carrier := Metric.closedBall X.base R
      metric := inferInstance
      compact := isCompact_iff_compactSpace.mp hcompact
      nonempty := ⟨⟨X.base, Metric.mem_closedBall_self hR⟩⟩
      base := ⟨X.base, Metric.mem_closedBall_self hR⟩ }
theorem r1f
    (X : axe.{u}) [CompleteSpace X.carrier]
    (R : ℝ) (hR : 0 ≤ R)
    (azd : ∀ (δ S : ℝ), 0 < δ → ∃ N : ℕ,
      ∀ n, n ∈ b0p X.base δ S → n ≤ N) :
    Metric.diam
      (Set.univ : Set (r1e X R hR azd).carrier) ≤
        2 * R := by
  change Metric.diam (Set.univ : Set (Metric.closedBall X.base R)) ≤ 2 * R
  apply Metric.diam_le_of_forall_dist_le_of_nonempty
    ⟨⟨X.base, Metric.mem_closedBall_self hR⟩, Set.mem_univ _⟩
  intro a ha b hb
  rw [Subtype.dist_eq]
  calc
    dist (a : X.carrier) (b : X.carrier) ≤
        dist (a : X.carrier) X.base + dist X.base (b : X.carrier) :=
      dist_triangle _ _ _
    _ ≤ R + R := by
      apply add_le_add
      · exact Metric.mem_closedBall.mp a.property
      · simpa [dist_comm] using Metric.mem_closedBall.mp b.property
    _ = 2 * R := by ring
theorem nwE
    (X : ℕ → axe.{u})
    (azd : ∀ δ S, 0 < δ → ∃ N : ℕ, ∀ k n,
      n ∈ b0p (X k).base δ S → n ≤ N)
    (k : ℕ) :
    ∀ δ S, 0 < δ → ∃ N : ℕ,
      ∀ n, n ∈ b0p (X k).base δ S → n ≤ N := by
  intro δ S hδ
  obtain ⟨N, hN⟩ := azd δ S hδ
  exact ⟨N, hN k⟩
noncomputable def bok
    (X : ℕ → axe.{u})
    [∀ k, CompleteSpace (X k).carrier]
    (azd : ∀ δ S, 0 < δ → ∃ N : ℕ, ∀ k n,
      n ∈ b0p (X k).base δ S → n ≤ N)
    (k i : ℕ) : cdS :=
  r1e (X k) (i : ℝ) (Nat.cast_nonneg i)
    (nwE X azd k)
theorem adHR
    {X : Type u} [Qh X] [FirstCountableTopology X]
    (f : ℕ → ℕ → X)
    (hcompact : ∀ i, Qf (closure (Set.range (fun n => f n i)))) :
    ∃ a : ℕ → X, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧
      (∀ i, Tendsto (fun n => f (φ n) i) atTop (𝓝 (a i))) := by
  let S : Set (ℕ → X) :=
    Set.univ.pi (fun i => closure (Set.range (fun n => f n i)))
  have hS : Qf S := isCompact_univ_pi (fun i => hcompact i)
  let g : ℕ → (ℕ → X) := fun n i => f n i
  have hg : ∀ n, g n ∈ S := by
    intro n i hi
    exact subset_closure (Set.mem_range_self n)
  obtain ⟨a, ha, φ, hφ, hconv⟩ := hS.tendsto_subseq hg
  refine ⟨a, φ, hφ, ?_⟩
  intro i
  have bdo : Tendsto (fun q : (ℕ → X) => q i) (𝓝 a) (𝓝 (a i)) :=
    (continuous_apply i).tendsto a
  have jU := bdo.comp hconv
  simpa [g, Function.comp_def] using jU
theorem adHS
    (X : ℕ → axe.{u})
    [∀ k, CompleteSpace (X k).carrier]
    (azd : ∀ δ S, 0 < δ → ∃ N : ℕ, ∀ k n,
      n ∈ b0p (X k).base δ S → n ≤ N) :
    ∃ p : ℕ → _root_.GromovHausdorff.GHSpace, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧
      ∀ i, Tendsto
        (fun n => _root_.GromovHausdorff.toGHSpace
          (bok X azd (φ n) i).carrier)
        atTop (𝓝 (p i)) := by
  let v : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  have hv : Tendsto v atTop (𝓝 0) := by
    simpa [v] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hv_pos : ∀ m, 0 < v m := by
    intro m
    dsimp [v]
    positivity
  have hcompact : ∀ i, Qf
      (closure (Set.range (fun n => _root_.GromovHausdorff.toGHSpace
        (bok X azd n i).carrier))) := by
    intro i
    choose K hK using fun m =>
      azd (v m / 2) ((i : ℝ) + 1 + v m / 2) (by
        have := hv_pos m
        linarith)
    apply adHN
      (X := fun n => (bok X azd n i).carrier)
      (C := 2 * (i : ℝ)) (u := v) (K := K) hv
    · intro n
      exact r1f
        (X n) (i : ℝ) (Nat.cast_nonneg i)
          (nwE X azd n)
    · intro n m
      change ∃ s : Set (Metric.closedBall (X n).base (i : ℝ)),
        Cardinal.mk s ≤ K m ∧
          (Set.univ : Set (Metric.closedBall (X n).base (i : ℝ))) ⊆
            ⋃ x ∈ s, Metric.ball x (v m)
      obtain ⟨L, eDt, nwF, b7P⟩ :=
        adHT
          (X n).base (R := (i : ℝ)) (η := v m) (Nat.cast_nonneg i)
            (hv_pos m) (hK m n)
      refine ⟨L, ?_, b7P⟩
      rw [← Set.cast_ncard eDt]
      exact_mod_cast nwF
  exact adHR
    (fun n i => _root_.GromovHausdorff.toGHSpace
      (bok X azd n i).carrier) hcompact
end Poincare.GromovHausdorff
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
namespace Poincare.GromovHausdorff
universe u
def beS.comp
    {X : ℕ → axe.{u}} {Y : axe.{u}}
    (S : beS X Y) (φ : ℕ → ℕ)
    (hφ : Tendsto φ atTop atTop) :
    beS (X ∘ φ) Y where
  ambient := S.ambient ∘ φ
  left := fun j => S.left (φ j)
  right := fun j => S.right (φ j)
  bgE := fun j => S.bgE (φ j)
  beU := fun j => S.beU (φ j)
  dL5 := fun j => S.dL5 (φ j)
  e6X := S.e6X.comp hφ
theorem beS.bj2.comp
    {X : ℕ → axe.{u}} {Y : axe.{u}}
    {S : beS X Y} {p : ∀ j, (X j).carrier} {q : Y.carrier}
    (h : S.bj2 p q) (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) :
    (S.comp φ hφ).bj2 (fun j => p (φ j)) q := Filter.Tendsto.comp h hφ
theorem beS.dMl
    {X : ℕ → axe.{u}} {Y : axe.{u}}
    (S : beS X Y)
    {p q : ∀ j, (X j).carrier} {x y : Y.carrier}
    (hp : S.bj2 p x) (hq : S.bj2 q y) :
    Tendsto (fun j => dist (p j) (q j)) atTop (𝓝 (dist x y)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun _ => dist_nonneg) (fun j => ?_)
    (show Tendsto (fun j => dist (S.left j (p j)) (S.right j x) +
      dist (S.left j (q j)) (S.right j y)) atTop (𝓝 0) by
      simpa only [add_zero] using hp.add hq)
  rw [← (S.bgE j).dist_eq, ← (S.beU j).dist_eq]
  exact dist_dist_dist_le _ _ _ _
theorem e8I
    {X : ℕ → aIy.{u}}
    {Y : aIy.{u}}
    (S : beS
      (fun j => (X j).toaxe) Y.toaxe)
    {ρ σ : ℝ} (hρσ : ρ < σ) (hcompact : Qf (Metric.closedBall Y.base σ))
    (x : ∀ j, (X j).carrier) (hx : ∀ j, dist (X j).base (x j) ≤ ρ) :
    ∃ f : ∀ j, Y.carrier → (X j).carrier,
      (∀ q : Y.carrier, S.bj2 (fun j => f j q) q) ∧
      ∃ y : Y.carrier, dist Y.base y ≤ ρ ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun j => dist (S.left (φ j) (x (φ j))) (S.right (φ j) y))
          atTop (𝓝 0) := by
  classical
  let R : ∀ j, bpS (X j) Y := fun j =>
    { ambient :=
        { carrier := (S.ambient j).carrier
          metric := (S.ambient j).metric
          base := S.left j (X j).base }
      left := S.left j
      right := S.right j
      bgE := S.bgE j
      beU := S.beU j
      b4l := rfl
      b4m := (S.dL5 j).symm }
  let e : ℕ → ℝ := fun j => bnZ (R j) + 1 / ((j : ℝ) + 1)
  have hR (j : ℕ) : bnZ (R j) < e j := by
    dsimp only [e]
    exact lt_add_of_pos_right _ (by positivity)
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [e, R, bnZ, add_zero] using
      S.e6X.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  choose f hf using fun j q =>
    e87 (R j) (hR j) q
  have dL2 (q : Y.carrier) : S.bj2 (fun j => f j q) q := by
    exact squeeze_zero (fun _ => dist_nonneg) (fun j => (hf j q).le) he
  choose near iJ using fun j =>
    ght (R j) (hR j) (x j)
  have hrad (j : ℕ) : dist Y.base (near j) ≤ ρ + e j := by
    have h := d2F (R j) (x j) (near j)
      (iJ j)
    have jG := (abs_lt.mp h).1
    linarith [hx j]
  have hmem : ∀ᶠ j in atTop, near j ∈ Metric.closedBall Y.base σ := by
    filter_upwards [he.eventually_lt_const (sub_pos.mpr hρσ)] with j hj
    rw [Metric.mem_closedBall, dist_comm]
    linarith [hrad j]
  obtain ⟨y, _, φ, hφ, hy⟩ := hcompact.tendsto_subseq' hmem.frequently
  have mvq : Tendsto
      (fun j => dist (S.left (φ j) (x (φ j))) (S.right (φ j) (near (φ j))))
      atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun j => (iJ (φ j)).le)
      (he.comp hφ.tendsto_atTop)
  have adI3 : Tendsto (fun j => dist (near (φ j)) y) atTop (𝓝 0) := by
    simpa only [Function.comp_def] using tendsto_iff_dist_tendsto_zero.mp hy
  have hpoint : Tendsto
      (fun j => dist (S.left (φ j) (x (φ j))) (S.right (φ j) y)) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => dist_nonneg) (fun j => ?_)
      (show Tendsto (fun j =>
        dist (S.left (φ j) (x (φ j))) (S.right (φ j) (near (φ j))) +
          dist (near (φ j)) y) atTop (𝓝 0) by
        simpa only [add_zero] using mvq.add adI3)
    calc
      dist (S.left (φ j) (x (φ j))) (S.right (φ j) y) ≤
          dist (S.left (φ j) (x (φ j))) (S.right (φ j) (near (φ j))) +
            dist (S.right (φ j) (near (φ j))) (S.right (φ j) y) := dist_triangle _ _ _
      _ = _ := by rw [(S.beU (φ j)).dist_eq]
  have lTC : dist Y.base y ≤ ρ := by
    apply le_of_tendsto_of_tendsto
      (show Tendsto (fun j => dist Y.base (near (φ j))) atTop (𝓝 (dist Y.base y)) from
        tendsto_const_nhds.dist hy)
      (show Tendsto (fun j => ρ + e (φ j)) atTop (𝓝 ρ) by
        simpa only [add_zero, Function.comp_def] using
          (he.comp hφ.tendsto_atTop).const_add ρ)
    exact Eventually.of_forall (fun j => hrad (φ j))
  exact ⟨f, dL2, y, lTC, φ, hφ, hpoint⟩
end Poincare.GromovHausdorff
end
end
section
set_option autoImplicit true
open Set TopologicalSpace Metric Function KuratowskiEmbedding Filter
open scoped Topology NNReal ENNReal lp
noncomputable section
namespace Poincare.GromovHausdorff
universe u v w
def g2n
    {Z : Type v} [Qi Z] [SeparableSpace Z]
    (z0 : Z) : Z -> lp (fun _ : ℕ => ℝ) ∞ :=
  fun z => kuratowskiEmbedding Z z - kuratowskiEmbedding Z z0
theorem r1C
    {Z : Type v} [Qi Z] [SeparableSpace Z]
    (z0 : Z) :
    Isometry (g2n z0) := by
  apply Isometry.of_dist_eq
  intro x y
  simp [g2n, (kuratowskiEmbedding.isometry Z).dist_eq]
@[simp]
theorem r1D
    {Z : Type v} [Qi Z] [SeparableSpace Z]
    (z0 : Z) :
    g2n z0 z0 = 0 := by
  simp [g2n]
theorem r1E
    {E : Type v} [Qg E]
    (a b c d : E) :
    dist (a - b) (c - d) <= dist a c + dist b d := by
  calc
    dist (a - b) (c - d) <=
        dist (a - b) (a - d) + dist (a - d) (c - d) :=
      dist_triangle _ _ _
    _ = dist b d + dist a c := by
      rw [dist_sub_left, dist_sub_right]
    _ = dist a c + dist b d := add_comm _ _
noncomputable def adIY
    {X Y : aIy.{0}}
    {Z : Type} [Qi Z] [SeparableSpace Z]
    (f : X.carrier -> Z) (g : Y.carrier -> Z)
    (hf : Isometry f) (hg : Isometry g) :
    bpS X Y :=
  { ambient :=
      { carrier := lp (fun _ : ℕ => ℝ) ∞
        metric := inferInstance
        base := 0 }
    left := g2n (f X.base) ∘ f
    right := g2n (g Y.base) ∘ g
    bgE := (r1C (f X.base)).comp hf
    beU := (r1C (g Y.base)).comp hg
    b4l := by simp [Function.comp_apply, r1D]
    b4m := by simp [Function.comp_apply, r1D] }
def c5U
    {E : Type u} [Qg E]
    {X : Type v} (f : X -> E) (x0 : X) : X -> E :=
  fun x => f x - f x0
@[simp]
theorem afEP
    {E : Type u} [Qg E]
    {X : Type v} (f : X -> E) (x0 : X) :
    c5U f x0 x0 = 0 := by
  simp [c5U]
theorem adIZ
    {E : Type u} [Qg E]
    {s t : Set E} (c : E)
    (hfin : Metric.hausdorffEDist s t ≠ ⊤) :
    Metric.hausdorffDist ((fun x : E => c +ᵥ x) '' s) t <=
      Metric.hausdorffDist s t + ‖c‖ := by
  let T : E -> E := fun x => c +ᵥ x
  have hT : Isometry T := isometry_vadd E c
  have adI0 : Metric.hausdorffEDist (T '' s) (T '' t) ≠ ⊤ := by
    simpa only [Metric.hausdorffEDist_image hT] using hfin
  have hshift : Metric.hausdorffDist (T '' t) t <= ‖c‖ := by
    apply Metric.hausdorffDist_le_of_mem_dist (norm_nonneg c)
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨x, hx, ?_⟩
      simpa [T] using (dist_vadd_left c x)
    · rintro x hx
      refine ⟨T x, ⟨x, hx, rfl⟩, ?_⟩
      simpa [T] using (dist_vadd_right c x)
  calc
    Metric.hausdorffDist (T '' s) t <=
        Metric.hausdorffDist (T '' s) (T '' t) +
          Metric.hausdorffDist (T '' t) t :=
      Metric.hausdorffDist_triangle adI0
    _ = Metric.hausdorffDist s t + Metric.hausdorffDist (T '' t) t := by
      rw [Metric.hausdorffDist_image hT]
    _ <= Metric.hausdorffDist s t + ‖c‖ := by
      simpa [add_comm] using
        (add_le_add_left hshift (Metric.hausdorffDist s t))
theorem adH9
    {X : Type u} {Y : Type v} {E : Type w}
    [Qi X] [CompactSpace X] [Nonempty X]
    [Qi Y] [CompactSpace Y] [Nonempty Y]
    [Qg E]
    (f : X -> E) (g : Y -> E)
    (hf : Isometry f) (hg : Isometry g)
    (xb : X) (yb : Y) :
    Metric.hausdorffDist
        (Set.range f)
        (Set.range (fun y => (f xb - g yb) +ᵥ g y)) <=
      Metric.hausdorffDist (Set.range f) (Set.range g) +
        dist (f xb) (g yb) := by
  have hfin : Metric.hausdorffEDist (Set.range f) (Set.range g) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      (Set.range_nonempty f) (Set.range_nonempty g)
      (isCompact_range hf.continuous).isBounded
      (isCompact_range hg.continuous).isBounded
  have hc : ‖f xb - g yb‖ = dist (f xb) (g yb) := by
    rw [dist_eq_norm]
  have mMb : Metric.hausdorffEDist (Set.range g) (Set.range f) ≠ ⊤ := by
    simpa only [Metric.hausdorffEDist_comm] using hfin
  have h := adIZ
    (s := Set.range g) (t := Set.range f) (f xb - g yb) mMb
  rw [hc] at h
  simpa only [Metric.hausdorffDist_comm, ← Set.range_comp, Function.comp_def] using h
end Poincare.GromovHausdorff
end
end
section
open Set
open scoped ContDiff Topology
namespace Poincare.Topology.Plane.Curves
theorem adEK
    {g : ℝ → ℝ} (hg : Qk ℝ ∞ g) {a b : ℝ} (hab : a ≤ b)
    (hpos : ∀ t ∈ Icc a b, 0 < deriv g t) :
    ∃ (l u : ℝ) (G : Qe ℝ ℝ),
      l < a ∧ b < u ∧ G.source = Ioo l u ∧ (∀ t, G t = g t) ∧
      (∀ t ∈ G.source, 0 < deriv g t) ∧ StrictMonoOn g G.source ∧
      Qj ℝ ∞ G G.source ∧ Qj ℝ ∞ G.symm G.target ∧
      g '' Icc a b = Icc (g a) (g b) ∧ Icc (g a) (g b) ⊆ G.target := by
  let P : Set ℝ := {t | 0 < deriv g t}
  have b0D : IsOpen P :=
    isOpen_lt continuous_const (contDiff_infty_iff_deriv.mp hg).2.continuous
  obtain ⟨l, r, ha, hlr⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (b0D.mem_nhds (hpos a (left_mem_Icc.mpr hab)))
  obtain ⟨s, u, hb, hsu⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (b0D.mem_nhds (hpos b (right_mem_Icc.mpr hab)))
  let W := Ioo l u
  have bx1 : ∀ t ∈ W, 0 < deriv g t := by
    intro t ht
    by_cases hta : t < a
    · exact hlr ⟨ht.1, hta.trans ha.2⟩
    by_cases hbt : b < t
    · exact hsu ⟨hb.1.trans hbt, ht.2⟩
    exact hpos t ⟨le_of_not_gt hta, le_of_not_gt hbt⟩
  have ia5 : StrictMonoOn g W :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _) hg.continuous.continuousOn
      (fun t ht => bx1 t (interior_subset ht))
  have hWsub : Icc a b ⊆ W :=
    fun _ ht => ⟨ha.1.trans_le ht.1, ht.2.trans_lt hb.2⟩
  have e6S : IsOpenMap (W.domRestrict g) := by
    apply isOpenMap_iff_nhds_le.mpr
    intro t
    have hd := (hg.hasStrictDerivAt (x := (t : ℝ)) (by simp)).hasStrictFDerivAt_equiv
      (ne_of_gt (bx1 t t.property))
    change 𝓝 (g t) ≤ Filter.map (g ∘ Subtype.val) (𝓝 t)
    rw [← Filter.map_map, isOpen_Ioo.isOpenEmbedding_subtypeVal.map_nhds_eq,
      hd.map_nhds_eq_of_equiv]
  let G := OpenPartialHomeomorph.ofContinuousOpenRestrict
    (ia5.injOn.toPartialEquiv g W) hg.continuous.continuousOn e6S isOpen_Ioo
  have a15 : g '' Icc a b = Icc (g a) (g b) :=
    hg.continuous.continuousOn.image_Icc_of_monotoneOn hab (ia5.monotoneOn.mono hWsub)
  refine ⟨l, u, G, ha.1, hb.2, rfl, fun _ => rfl, bx1, ia5,
    hg.contDiffOn, ?_, a15, ?_⟩
  · intro x hx
    have hd := (hg.hasStrictDerivAt (x := G.symm x) (by simp)).hasStrictFDerivAt_equiv
      (ne_of_gt (bx1 (G.symm x) (G.map_target hx)))
    exact (G.contDiffAt_symm hx hd.hasFDerivAt hg.contDiffAt).contDiffWithinAt
  · rw [← a15]
    rintro _ ⟨t, ht, rfl⟩
    exact G.map_source (hWsub ht)
theorem adEL
    {v : Qa ℝ (Fin 2)} (hv : v ≠ 0) :
    ∃ L : Qa ℝ (Fin 2) ≃L[ℝ] (ℝ × ℝ),
      ∀ z, L z = (inner ℝ v z, inner ℝ (ajJ v) z) := by
  have ha : innerSL ℝ v ≠ 0 := by
    intro h
    have hzero := congrArg (fun A : Qa ℝ (Fin 2) →L[ℝ] ℝ => A v) h
    exact (real_inner_self_pos.mpr hv).ne' hzero
  have hJv : ajJ v ≠ 0 := by
    intro h
    exact hv (ajJ.injective (by simpa using h))
  exact kzh (a := innerSL ℝ v)
    (b := innerSL ℝ (ajJ v)) ha (cZ9 v)
    (real_inner_self_pos.mpr hJv).ne'
theorem feU
    {f : ℝ → Qa ℝ (Fin 2)} (hf : Qk ℝ ∞ f)
    {a b : ℝ} (hab : a ≤ b) {v : Qa ℝ (Fin 2)}
    (hpos : ∀ t ∈ Icc a b, 0 < inner ℝ v (deriv f t)) :
    ∃ (l u : ℝ) (G : Qe ℝ ℝ)
      (L : Qa ℝ (Fin 2) ≃L[ℝ] (ℝ × ℝ)) (h : ℝ → ℝ),
      l < a ∧ b < u ∧ G.source = Ioo l u ∧
      (∀ t, G t = inner ℝ v (f t)) ∧
      (∀ z, L z = (inner ℝ v z, inner ℝ (ajJ v) z)) ∧
      StrictMonoOn (fun t => inner ℝ v (f t)) G.source ∧
      Qj ℝ ∞ G G.source ∧ Qj ℝ ∞ G.symm G.target ∧
      (∀ x, h x = inner ℝ (ajJ v) (f (G.symm x))) ∧
      Qj ℝ ∞ h G.target ∧
      (∀ t ∈ G.source, L (f t) = (G t, h (G t))) ∧
      G '' Icc a b = Icc (G a) (G b) ∧ Icc (G a) (G b) ⊆ G.target ∧
      L '' (f '' Icc a b) = (fun x => (x, h x)) '' Icc (G a) (G b) := by
  let g : ℝ → ℝ := fun t => inner ℝ v (f t)
  have hg : Qk ℝ ∞ g := contDiff_const.inner ℝ hf
  have gDB (t : ℝ) : deriv g t = inner ℝ v (deriv f t) := by
    simpa [g] using ((hasDerivAt_const t v).inner ℝ
      ((hf.differentiable (by simp)) t).hasDerivAt).deriv
  have cRw : ∀ t ∈ Icc a b, 0 < deriv g t := by
    intro t ht
    rw [gDB]
    exact hpos t ht
  obtain ⟨l, u, G, hla, hbu, hsource, hG, _, hmono, c70, apS, a15, htarget⟩ :=
    adEK hg hab cRw
  have hv : v ≠ 0 := by
    intro hv
    have h := hpos a (left_mem_Icc.mpr hab)
    simp [hv] at h
  obtain ⟨L, hL⟩ := adEL hv
  let h : ℝ → ℝ := fun x => inner ℝ (ajJ v) (f (G.symm x))
  have r7 (t : ℝ) (ht : t ∈ G.source) : L (f t) = (G t, h (G t)) := by
    rw [hL, hG]
    change (g t, inner ℝ (ajJ v) (f t)) =
      (g t, inner ℝ (ajJ v) (f (G.symm (g t))))
    rw [← hG t, G.left_inv ht]
  have himage : G '' Icc a b = Icc (G a) (G b) := by simpa only [hG] using a15
  have g2a : Icc a b ⊆ G.source := by
    rw [hsource]
    exact fun _ ht => ⟨hla.trans_le ht.1, ht.2.trans_lt hbu⟩
  refine ⟨l, u, G, L, h, hla, hbu, hsource, hG, hL, hmono, c70, apS,
    fun _ => rfl, ?_, r7, himage, ?_, ?_⟩
  · exact contDiffOn_const.inner ℝ (hf.comp_contDiffOn apS)
  · simpa only [hG] using htarget
  · rw [← himage, image_image, image_image]
    apply image_congr
    intro t ht
    exact r7 t (g2a ht)
end Poincare.Topology.Plane.Curves
end
section
set_option autoImplicit true
namespace Poincare.Topology.Plane.Jordan
open Metric Set Function Bornology
abbrev Plane := Qa ℝ (Fin 2)
def diR : Prop :=
  ∀ s : Set Plane, Convex ℝ s → Qf s → s.Nonempty →
    ∀ f : C(s, s), ∃ x, f x = x
theorem crossing (hbr : diR) {a b c d : ℝ} (_hab : a ≤ b) (_hcd : c ≤ d)
    (h v : ℝ → Plane)
    (hh : Qc h (Icc (-1) 1)) (hv : Qc v (Icc (-1) 1))
    (hhE : ∀ t ∈ Icc (-1:ℝ) 1, h t 0 ∈ Icc a b ∧ h t 1 ∈ Icc c d)
    (hvE : ∀ t ∈ Icc (-1:ℝ) 1, v t 0 ∈ Icc a b ∧ v t 1 ∈ Icc c d)
    (hh1 : h (-1) 0 = a) (hh2 : h 1 0 = b)
    (hv1 : v (-1) 1 = c) (hv2 : v 1 1 = d) :
    ∃ s ∈ Icc (-1:ℝ) 1, ∃ t ∈ Icc (-1:ℝ) 1, h s = v t := by
  by_contra hcon
  push Not at hcon
  set Q : Set Plane := {p | p 0 ∈ Icc (-1:ℝ) 1 ∧ p 1 ∈ Icc (-1:ℝ) 1} with nup
  have hQ0 : ∀ p ∈ Q, p 0 ∈ Icc (-1:ℝ) 1 := fun p hp => hp.1
  have hQ1 : ∀ p ∈ Q, p 1 ∈ Icc (-1:ℝ) 1 := fun p hp => hp.2
  have hconv : Convex ℝ Q := by
    have c0 : Convex ℝ {p : Plane | p 0 ∈ Icc (-1:ℝ) 1} := by
      exact (convex_Icc (-1:ℝ) 1).is_linear_preimage (EuclideanSpace.proj (0:Fin 2)).isLinear
    have c1 : Convex ℝ {p : Plane | p 1 ∈ Icc (-1:ℝ) 1} := by
      exact (convex_Icc (-1:ℝ) 1).is_linear_preimage (EuclideanSpace.proj (1:Fin 2)).isLinear
    exact c0.inter c1
  have hcomp : Qf Q := by
    apply Metric.isCompact_of_isClosed_isBounded
    · have d0 : IsClosed {p : Plane | p 0 ∈ Icc (-1:ℝ) 1} :=
        isClosed_Icc.preimage (EuclideanSpace.proj (0:Fin 2)).continuous
      have d1 : IsClosed {p : Plane | p 1 ∈ Icc (-1:ℝ) 1} :=
        isClosed_Icc.preimage (EuclideanSpace.proj (1:Fin 2)).continuous
      exact d0.inter d1
    · apply (Metric.isBounded_closedBall (x := (0:Plane)) (r := 2)).subset
      intro p hp
      simp only [mem_closedBall, dist_zero_right]
      have h0 : |p 0| ≤ 1 := abs_le.2 ⟨hp.1.1, hp.1.2⟩
      have h1 : |p 1| ≤ 1 := abs_le.2 ⟨hp.2.1, hp.2.2⟩
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
        show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2 ^ 2 by ring, Real.sqrt_sq]; norm_num]
      apply Real.sqrt_le_sqrt
      nlinarith [abs_nonneg (p 0), abs_nonneg (p 1)]
  have cGU : Q.Nonempty := by
    refine ⟨0, ?_, ?_⟩ <;>
      · simp only [mem_Icc, show (0:Plane) 0 = 0 from rfl, show (0:Plane) 1 = 0 from rfl]
        norm_num
  let N : Plane → ℝ := fun p => max |h (p 0) 0 - v (p 1) 0| |h (p 0) 1 - v (p 1) 1|
  let n0 : Plane → ℝ := fun p => (v (p 1) 0 - h (p 0) 0) / N p
  let n1 : Plane → ℝ := fun p => (h (p 0) 1 - v (p 1) 1) / N p
  let F : Plane → Plane := fun p => !₂[n0 p, n1 p]
  have hNnn : ∀ p, 0 ≤ N p := fun p => le_trans (abs_nonneg _) (le_max_left _ _)
  have aF8 : ∀ p ∈ Q, 0 < N p := by
    intro p hp
    rcases (hNnn p).lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      have hNz : N p = 0 := heq.symm
      have hA0 : |h (p 0) 0 - v (p 1) 0| ≤ N p := le_max_left _ _
      have hB0 : |h (p 0) 1 - v (p 1) 1| ≤ N p := le_max_right _ _
      rw [hNz] at hA0 hB0
      have eA : h (p 0) 0 = v (p 1) 0 := by
        have := le_antisymm hA0 (abs_nonneg _); rwa [abs_eq_zero, sub_eq_zero] at this
      have eB : h (p 0) 1 = v (p 1) 1 := by
        have := le_antisymm hB0 (abs_nonneg _); rwa [abs_eq_zero, sub_eq_zero] at this
      refine hcon (p 0) (hQ0 p hp) (p 1) (hQ1 p hp) ?_
      ext i; fin_cases i
      · exact eA
      · exact eB
  have hc0 : Continuous (fun p : Plane => p 0) := by fun_prop
  have hc1 : Continuous (fun p : Plane => p 1) := by fun_prop
  have mt0 : MapsTo (fun p : Plane => p 0) Q (Icc (-1:ℝ) 1) := fun p hp => hQ0 p hp
  have mt1 : MapsTo (fun p : Plane => p 1) Q (Icc (-1:ℝ) 1) := fun p hp => hQ1 p hp
  have rYi : Qc (fun p : Plane => h (p 0) 0) Q :=
    (hc0.comp_continuousOn hh).comp hc0.continuousOn mt0
  have rYj : Qc (fun p : Plane => h (p 0) 1) Q :=
    (hc1.comp_continuousOn hh).comp hc0.continuousOn mt0
  have rYk : Qc (fun p : Plane => v (p 1) 0) Q :=
    (hc0.comp_continuousOn hv).comp hc1.continuousOn mt1
  have rYl : Qc (fun p : Plane => v (p 1) 1) Q :=
    (hc1.comp_continuousOn hv).comp hc1.continuousOn mt1
  have rYm : Qc N Q :=
    ContinuousOn.sup ((rYi.sub rYk).abs) ((rYj.sub rYl).abs)
  have hn0c : Qc n0 Q :=
    (rYk.sub rYi).div rYm (fun p hp => (aF8 p hp).ne')
  have hn1c : Qc n1 Q :=
    (rYj.sub rYl).div rYm (fun p hp => (aF8 p hp).ne')
  have bzN : Qc F Q := by
    have hG : Qc (fun p : Plane => (![n0 p, n1 p] : Fin 2 → ℝ)) Q := by
      rw [continuousOn_pi]
      intro i; fin_cases i
      · simpa using hn0c
      · simpa using hn1c
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp_continuousOn hG
  have hbound : ∀ p ∈ Q, |n0 p| ≤ 1 ∧ |n1 p| ≤ 1 := by
    intro p hp
    have hN := aF8 p hp
    refine ⟨?_, ?_⟩
    · show |(v (p 1) 0 - h (p 0) 0) / N p| ≤ 1
      rw [abs_div, abs_of_pos hN, div_le_one hN]
      calc |v (p 1) 0 - h (p 0) 0| = |h (p 0) 0 - v (p 1) 0| := abs_sub_comm _ _
        _ ≤ N p := le_max_left _ _
    · show |(h (p 0) 1 - v (p 1) 1) / N p| ≤ 1
      rw [abs_div, abs_of_pos hN, div_le_one hN]
      exact le_max_right _ _
  have hmaps : MapsTo F Q Q := by
    intro p hp
    obtain ⟨hb0, hb1⟩ := hbound p hp
    exact ⟨mem_Icc.2 (abs_le.1 hb0), mem_Icc.2 (abs_le.1 hb1)⟩
  let f : C(Q, Q) := ⟨fun p => ⟨F p.1, hmaps p.2⟩, by
    apply Continuous.subtype_mk; exact bzN.restrict⟩
  obtain ⟨x, hx⟩ := hbr Q hconv hcomp cGU f
  set p₀ : Plane := (x : Plane) with afDK
  have i7X : p₀ ∈ Q := x.2
  have hN := aF8 p₀ i7X
  have hfix : F p₀ = p₀ := congrArg Subtype.val hx
  have nuq : p₀ 0 = (v (p₀ 1) 0 - h (p₀ 0) 0) / N p₀ := by
    have e : (F p₀) 0 = (v (p₀ 1) 0 - h (p₀ 0) 0) / N p₀ := rfl
    rw [← e, hfix]
  have nur : p₀ 1 = (h (p₀ 0) 1 - v (p₀ 1) 1) / N p₀ := by
    have e : (F p₀) 1 = (h (p₀ 0) 1 - v (p₀ 1) 1) / N p₀ := rfl
    rw [← e, hfix]
  have a0 : |p₀ 0| = |h (p₀ 0) 0 - v (p₀ 1) 0| / N p₀ := by
    conv_lhs => rw [nuq]
    rw [abs_div, abs_of_pos hN, abs_sub_comm]
  have a1 : |p₀ 1| = |h (p₀ 0) 1 - v (p₀ 1) 1| / N p₀ := by
    conv_lhs => rw [nur]
    rw [abs_div, abs_of_pos hN]
  have eKQ : |p₀ 0| = 1 ∨ |p₀ 1| = 1 := by
    rcases le_total |h (p₀ 0) 1 - v (p₀ 1) 1| |h (p₀ 0) 0 - v (p₀ 1) 0| with hle | hle
    · left
      have hNA : N p₀ = |h (p₀ 0) 0 - v (p₀ 1) 0| := max_eq_left hle
      rw [a0, hNA]; exact div_self (by rw [← hNA]; exact hN.ne')
    · right
      have hNB : N p₀ = |h (p₀ 0) 1 - v (p₀ 1) 1| := max_eq_right hle
      rw [a1, hNB]; exact div_self (by rw [← hNB]; exact hN.ne')
  rcases eKQ with hb | hb
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).1 hb with hpos | hneg
    ·
      have hh0b : h (p₀ 0) 0 = b := by rw [hpos]; exact hh2
      have dyV : v (p₀ 1) 0 ≤ b := (hvE (p₀ 1) (hQ1 p₀ i7X)).1.2
      have : p₀ 0 ≤ 0 := by
        rw [nuq]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hN.le
      linarith
    ·
      have hh0a : h (p₀ 0) 0 = a := by rw [hneg]; exact hh1
      have hvge : a ≤ v (p₀ 1) 0 := (hvE (p₀ 1) (hQ1 p₀ i7X)).1.1
      have : 0 ≤ p₀ 0 := by rw [nuq]; exact div_nonneg (by linarith) hN.le
      linarith
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).1 hb with hpos | hneg
    ·
      have hv1d : v (p₀ 1) 1 = d := by rw [hpos]; exact hv2
      have rYn : h (p₀ 0) 1 ≤ d := (hhE (p₀ 0) (hQ0 p₀ i7X)).2.2
      have : p₀ 1 ≤ 0 := by
        rw [nur]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hN.le
      linarith
    ·
      have grH : v (p₀ 1) 1 = c := by rw [hneg]; exact hv1
      have hhge : c ≤ h (p₀ 0) 1 := (hhE (p₀ 0) (hQ0 p₀ i7X)).2.1
      have : 0 ≤ p₀ 1 := by rw [nur]; exact div_nonneg (by linarith) hN.le
      linarith
theorem rYo : 1 < Module.rank ℝ Plane := by
  have h : Module.rank ℝ Plane = 2 := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  rw [h]; norm_num
theorem j88 {R : ℝ} (hR : 0 ≤ R) :
    IsConnected {x : Plane | R < ‖x‖} := by
  have hconn : IsConnected ((sphere (0 : Plane) 1) ×ˢ (Ioi R)) :=
    (isConnected_sphere rYo 0 zero_le_one).prod isConnected_Ioi
  have himg := hconn.image (fun p : Plane × ℝ => p.2 • p.1)
    (continuous_snd.smul continuous_fst).continuousOn
  have hset : {x : Plane | R < ‖x‖}
      = (fun p : Plane × ℝ => p.2 • p.1) '' ((sphere (0 : Plane) 1) ×ˢ (Ioi R)) := by
    ext x
    simp only [mem_setOf_eq, mem_image, mem_prod, mem_Ioi, Prod.exists]
    constructor
    · intro hx
      have hxpos : 0 < ‖x‖ := lt_of_le_of_lt hR hx
      refine ⟨‖x‖⁻¹ • x, ‖x‖, ⟨?_, hx⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ (ne_of_gt hxpos)]
      · rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hxpos), one_smul]
    · rintro ⟨s, t, ⟨hs, ht⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hs
      rw [norm_smul, hs, mul_one, Real.norm_eq_abs, abs_of_pos (lt_of_le_of_lt hR ht)]
      exact ht
  rw [hset]; exact himg
section adzw
variable (r : sphere (0 : Plane) 1 → Plane)
theorem i7Y (hcont : Qd r) : Qf (range r) :=
  isCompact_range hcont
theorem rYp (hcont : Qd r) : IsClosed (range r) :=
  (i7Y r hcont).isClosed
theorem adzx (hcont : Qd r) : IsOpen (range r)ᶜ :=
  (rYp r hcont).isOpen_compl
theorem adzy (hcont : Qd r) (hinj : Injective r) :
    Topology.IsClosedEmbedding r :=
  hcont.isClosedEmbedding hinj
theorem adzz (hcont : Qd r) (hinj : Injective r) :
    Topology.IsEmbedding r :=
  (adzy r hcont hinj).isEmbedding
noncomputable def adzA (hcont : Qd r) (hinj : Injective r) :
    sphere (0 : Plane) 1 ≃ₜ (range r) :=
  (adzz r hcont hinj).toHomeomorph
private theorem rYq (hcont : Qd r) :
    ∃ R : ℝ, 0 ≤ R ∧ range r ⊆ closedBall (0 : Plane) R := by
  obtain ⟨R, hR⟩ := (i7Y r hcont).isBounded.subset_closedBall 0
  exact ⟨max R 0, le_max_right R 0,
    hR.trans (closedBall_subset_closedBall (le_max_left R 0))⟩
theorem adzo (hcont : Qd r) :
    ∃ x ∈ (range r)ᶜ, ¬ IsBounded (connectedComponentIn (range r)ᶜ x) := by
  obtain ⟨R, hR0, hsub⟩ := rYq r hcont
  have diJ : IsConnected {z : Plane | R < ‖z‖} := j88 hR0
  have bai : {z : Plane | R < ‖z‖} ⊆ (range r)ᶜ := by
    intro z hz hzr
    have := hsub hzr
    rw [mem_closedBall_zero_iff] at this
    exact absurd this (not_le.2 hz)
  have hEnb : ¬ IsBounded {z : Plane | R < ‖z‖} := by
    intro hb
    obtain ⟨M, hM⟩ := hb.subset_closedBall 0
    obtain ⟨z, hz⟩ := NormedSpace.exists_lt_norm ℝ Plane (max M R)
    have hzE : z ∈ {z : Plane | R < ‖z‖} := lt_of_le_of_lt (le_max_right M R) hz
    have hzM := hM hzE
    rw [mem_closedBall_zero_iff] at hzM
    exact absurd (le_max_left M R) (not_le.2 (lt_of_lt_of_le hz hzM))
  obtain ⟨x, hxE⟩ := diJ.nonempty
  refine ⟨x, bai hxE, ?_⟩
  have dPM : {z : Plane | R < ‖z‖} ⊆ connectedComponentIn (range r)ᶜ x :=
    diJ.isPreconnected.subset_connectedComponentIn hxE bai
  exact fun hbdd => hEnb (hbdd.subset dPM)
theorem adzq (hcont : Qd r) {x y : Plane}
    (hxu : ¬ IsBounded (connectedComponentIn (range r)ᶜ x))
    (hyu : ¬ IsBounded (connectedComponentIn (range r)ᶜ y)) :
    connectedComponentIn (range r)ᶜ x = connectedComponentIn (range r)ᶜ y := by
  obtain ⟨R, hR0, hsub⟩ := rYq r hcont
  set E : Set Plane := {z : Plane | R < ‖z‖} with hE
  have diJ : IsConnected E := j88 hR0
  have bai : E ⊆ (range r)ᶜ := by
    intro z hz hzr
    have := hsub hzr
    rw [mem_closedBall_zero_iff] at this
    exact absurd this (not_le.2 hz)
  have kyR : ∀ z : Plane,
      ¬ IsBounded (connectedComponentIn (range r)ᶜ z) →
      ∃ w ∈ E, w ∈ connectedComponentIn (range r)ᶜ z := by
    intro z hz
    by_contra hcon
    push Not at hcon
    apply hz
    have nus : connectedComponentIn (range r)ᶜ z ⊆ closedBall (0 : Plane) R := by
      intro w hw
      rw [mem_closedBall_zero_iff]
      by_contra hwn
      exact hcon w (not_le.1 hwn) hw
    exact isBounded_closedBall.subset nus
  obtain ⟨p, hpE⟩ := diJ.nonempty
  have dPM : E ⊆ connectedComponentIn (range r)ᶜ p :=
    diJ.isPreconnected.subset_connectedComponentIn hpE bai
  obtain ⟨wx, hwxE, hwxc⟩ := kyR x hxu
  obtain ⟨wy, hwyE, hwyc⟩ := kyR y hyu
  have hx : connectedComponentIn (range r)ᶜ x = connectedComponentIn (range r)ᶜ p := by
    rw [connectedComponentIn_eq hwxc, ← connectedComponentIn_eq (dPM hwxE)]
  have hy : connectedComponentIn (range r)ᶜ y = connectedComponentIn (range r)ᶜ p := by
    rw [connectedComponentIn_eq hwyc, ← connectedComponentIn_eq (dPM hwyE)]
  rw [hx, hy]
theorem i7W (hcont : Qd r) (x : Plane) :
    IsOpen (connectedComponentIn (range r)ᶜ x) :=
  (adzx r hcont).connectedComponentIn
theorem kyQ (hcont : Qd r) {x : Plane}
    (hx : x ∈ (range r)ᶜ) :
    Qb (connectedComponentIn (range r)ᶜ x) :=
  ((i7W r hcont x).isConnected_iff_isPathConnected).mp
    (isConnected_connectedComponentIn_iff.mpr hx)
end adzw
theorem adzG (hbr : diR) {A : Set Plane}
    (φ : A ≃ₜ unitInterval) : IsConnected Aᶜ := by
  classical
  haveI : CompactSpace ↥unitInterval := inferInstance
  haveI hcsA : CompactSpace ↥A := φ.symm.compactSpace
  have rYr : Qf A := isCompact_iff_compactSpace.mpr hcsA
  have feR : IsClosed A := rYr.isClosed
  have rYs : IsBounded A := rYr.isBounded
  have hAopen : IsOpen Aᶜ := feR.isOpen_compl
  haveI : TietzeExtension ↥A := TietzeExtension.of_homeo φ
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq feR (ContinuousMap.id ↥A)
  set ρ : Plane → Plane := fun x => (g x : Plane) with jnY
  have iKh : Qd ρ := continuous_subtype_val.comp g.continuous
  have nut : ∀ x, ρ x ∈ A := fun x => (g x).2
  have hρid : ∀ a ∈ A, ρ a = a := by
    intro a ha
    have h1 := DFunLike.congr_fun hg ⟨a, ha⟩
    simp only [ContinuousMap.restrict_apply, ContinuousMap.id_apply] at h1
    show (g a : Plane) = a
    exact congrArg Subtype.val h1
  obtain ⟨R0, hR0, bj6⟩ : ∃ R0 : ℝ, 0 ≤ R0 ∧ A ⊆ closedBall (0 : Plane) R0 := by
    obtain ⟨R, hR⟩ := rYs.subset_closedBall (0 : Plane)
    exact ⟨max R 0, le_max_right R 0,
      hR.trans (closedBall_subset_closedBall (le_max_left R 0))⟩
  set E : Set Plane := {z : Plane | R0 < ‖z‖} with i7Z
  have diJ : IsConnected E := j88 hR0
  have bai : E ⊆ Aᶜ := by
    intro z hz hzA
    have := bj6 hzA
    rw [mem_closedBall_zero_iff] at this
    exact absurd this (not_le.2 hz)
  obtain ⟨p, hpE⟩ := diJ.nonempty
  have rYt : p ∈ Aᶜ := bai hpE
  have dPM : E ⊆ connectedComponentIn Aᶜ p :=
    diJ.isPreconnected.subset_connectedComponentIn hpE bai
  have kyR : ∀ z, z ∈ Aᶜ → ¬ IsBounded (connectedComponentIn Aᶜ z) →
      ∃ w ∈ E, w ∈ connectedComponentIn Aᶜ z := by
    intro z _ hzu
    by_contra hcon
    push Not at hcon
    apply hzu
    have nus : connectedComponentIn Aᶜ z ⊆ closedBall (0 : Plane) R0 := by
      intro w hw
      rw [mem_closedBall_zero_iff]
      by_contra hwn
      exact hcon w (not_le.1 hwn) hw
    exact isBounded_closedBall.subset nus
  refine ⟨⟨p, rYt⟩, ?_⟩
  by_cases hbdd : ∃ o ∈ Aᶜ, IsBounded (connectedComponentIn Aᶜ o)
  ·
    exfalso
    obtain ⟨o, rYu, hKbd⟩ := hbdd
    set K : Set Plane := connectedComponentIn Aᶜ o with it4
    have hoK : o ∈ K := mem_connectedComponentIn rYu
    have hKopen : IsOpen K := hAopen.connectedComponentIn
    have hoA : o ∉ A := rYu
    have afW : frontier K ⊆ A := by
      intro x hx
      by_contra hxA
      have i5B : x ∈ Aᶜ := hxA
      have an3 : x ∈ closure K := frontier_subset_closure hx
      have hxnK : x ∉ K := by
        intro hxK
        have : x ∈ K ∩ frontier K := ⟨hxK, hx⟩
        rw [hKopen.inter_frontier_eq] at this
        exact absurd this (Set.notMem_empty x)
      have adzM : IsOpen (connectedComponentIn Aᶜ x) := hAopen.connectedComponentIn
      have kyS : x ∈ connectedComponentIn Aᶜ x := mem_connectedComponentIn i5B
      rw [_root_.mem_closure_iff] at an3
      obtain ⟨w, hwCx, hwK⟩ := an3 _ adzM kyS
      have e1 : connectedComponentIn Aᶜ x = connectedComponentIn Aᶜ w :=
        connectedComponentIn_eq hwCx
      rw [it4] at hwK
      have e2 : connectedComponentIn Aᶜ o = connectedComponentIn Aᶜ w :=
        connectedComponentIn_eq hwK
      rw [e1, ← e2] at kyS
      rw [← it4] at kyS
      exact hxnK kyS
    obtain ⟨R, aja, hAR, hKR⟩ :
        ∃ R : ℝ, 0 < R ∧ A ⊆ ball o R ∧ K ⊆ ball o R := by
      obtain ⟨rA, hrA⟩ := rYs.subset_closedBall o
      obtain ⟨rK, hrK⟩ := hKbd.subset_closedBall o
      refine ⟨max (max rA rK) 0 + 1, by positivity, ?_, ?_⟩
      · exact hrA.trans (closedBall_subset_ball
          (lt_of_le_of_lt ((le_max_left rA rK).trans (le_max_left _ 0)) (lt_add_one _)))
      · exact hrK.trans (closedBall_subset_ball
          (lt_of_le_of_lt ((le_max_right rA rK).trans (le_max_left _ 0)) (lt_add_one _)))
    set Q : Plane → Plane := K.piecewise ρ id with nup
    have dOW : Qd Q := by
      refine Continuous.piecewise ?_ iKh continuous_id
      intro a ha
      show ρ a = id a
      simpa using hρid a (afW ha)
    have hQA : ∀ z ∈ K, Q z = ρ z := fun z hz => by
      rw [nup]; exact Set.piecewise_eq_of_mem _ _ _ hz
    have g0g : ∀ z, z ∉ K → Q z = z := fun z hz => by
      rw [nup]; exact Set.piecewise_eq_of_notMem _ _ _ hz
    have bb6 : ∀ z, Q z ≠ o := by
      intro z
      by_cases hz : z ∈ K
      · rw [hQA z hz]; intro h; exact hoA (h ▸ nut z)
      · rw [g0g z hz]; intro h; apply hz; rw [h]; exact hoK
    set Φ : Plane → Plane := fun z => o - R • (‖Q z - o‖⁻¹ • (Q z - o)) with rYv
    have dOO : Qd Φ := by
      have h1 : Qd (fun z => Q z - o) := dOW.sub continuous_const
      have h2 : Qd (fun z => (‖Q z - o‖)⁻¹) :=
        h1.norm.inv₀ (fun z => by
          simp only [ne_eq, norm_eq_zero, sub_eq_zero]; exact bb6 z)
      have bFH : Qd (fun _ : Plane => R) := continuous_const
      exact continuous_const.sub (bFH.smul (h2.smul h1))
    have rYw : ∀ z, ‖Φ z - o‖ = R := by
      intro z
      have hne : Q z - o ≠ 0 := sub_ne_zero.mpr (bb6 z)
      have hw1 : ‖‖Q z - o‖⁻¹ • (Q z - o)‖ = 1 := norm_smul_inv_norm hne
      have he : Φ z - o = -(R • (‖Q z - o‖⁻¹ • (Q z - o))) := by
        simp only [rYv]; abel
      rw [he, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg aja.le, hw1,
        mul_one]
    set D : Set Plane := closedBall o R with iYL
    have hΦD : ∀ z ∈ D, Φ z ∈ D := by
      intro z _
      rw [iYL, mem_closedBall]
      exact le_of_eq (by rw [dist_eq_norm]; exact rYw z)
    have dzV : Convex ℝ D := convex_closedBall o R
    have dlG : Qf D := isCompact_closedBall o R
    have a90 : D.Nonempty := ⟨o, by rw [iYL]; exact mem_closedBall_self aja.le⟩
    let F : C(↥D, ↥D) :=
      ⟨fun z => ⟨Φ z.1, hΦD z.1 z.2⟩,
        Continuous.subtype_mk (dOO.comp continuous_subtype_val) _⟩
    obtain ⟨x, hx⟩ := hbr D dzV dlG a90 F
    set x0 : Plane := (x : Plane) with hx0
    have hfix : Φ x0 = x0 := congrArg Subtype.val hx
    have d09 : ‖x0 - o‖ = R := by rw [← hfix]; exact rYw x0
    have adzP : x0 ∉ K := by
      intro hk
      have hin := hKR hk
      rw [mem_ball, dist_eq_norm, d09] at hin
      exact lt_irrefl R hin
    have hQx0 : Q x0 = x0 := g0g x0 adzP
    have adzR : Φ x0 = o - (x0 - o) := by
      simp only [rYv]
      rw [hQx0, d09, smul_smul, mul_inv_cancel₀ aja.ne', one_smul]
    rw [adzR] at hfix
    have hz : x0 - o = 0 := by
      have e : (2 : ℝ) • (x0 - o) = x0 - (o - (x0 - o)) := by rw [two_smul]; abel
      have h20 : (2 : ℝ) • (x0 - o) = 0 := by rw [e, hfix]; abel
      exact (smul_eq_zero.mp h20).resolve_left (by norm_num)
    rw [hz, norm_zero] at d09
    exact absurd d09.symm aja.ne'
  ·
    push Not at hbdd
    have aH8 : Aᶜ ⊆ connectedComponentIn Aᶜ p := by
      intro x hx
      obtain ⟨w, hwE, hwx⟩ := kyR x hx (hbdd x hx)
      have e1 : connectedComponentIn Aᶜ x = connectedComponentIn Aᶜ w :=
        connectedComponentIn_eq hwx
      have e2 : connectedComponentIn Aᶜ p = connectedComponentIn Aᶜ w :=
        connectedComponentIn_eq (dPM hwE)
      have hxc : x ∈ connectedComponentIn Aᶜ x := mem_connectedComponentIn hx
      rw [e1, ← e2] at hxc
      exact hxc
    have hsup : connectedComponentIn Aᶜ p ⊆ Aᶜ := connectedComponentIn_subset Aᶜ p
    rw [Set.Subset.antisymm aH8 hsup]
    exact (isConnected_connectedComponentIn_iff.mpr rYt).isPreconnected
theorem nuo (hbr : diR)
    {r : sphere (0 : Plane) 1 → Plane} (hcont : Qd r) (hinj : Injective r)
    {x : Plane} (hx : x ∈ (range r)ᶜ)
    (_hy : ∃ y ∈ (range r)ᶜ,
      connectedComponentIn (range r)ᶜ y ≠ connectedComponentIn (range r)ᶜ x) :
    frontier (connectedComponentIn (range r)ᶜ x) = range r := by
  classical
  set U := connectedComponentIn (range r)ᶜ x with kyT
  have hUopen : IsOpen U := i7W r hcont x
  have hxU : x ∈ U := mem_connectedComponentIn hx
  have hsub : frontier U ⊆ range r := by
    intro w hw
    by_contra hwr
    have hwc : w ∈ (range r)ᶜ := hwr
    have i70 : w ∈ closure U := frontier_subset_closure hw
    have amu : IsOpen (connectedComponentIn (range r)ᶜ w) :=
      i7W r hcont w
    have hwW : w ∈ connectedComponentIn (range r)ᶜ w := mem_connectedComponentIn hwc
    rw [_root_.mem_closure_iff] at i70
    obtain ⟨v, hvW, hvU⟩ := i70 _ amu hwW
    have e1 : connectedComponentIn (range r)ᶜ w = connectedComponentIn (range r)ᶜ v :=
      connectedComponentIn_eq hvW
    have e2 : U = connectedComponentIn (range r)ᶜ v := connectedComponentIn_eq hvU
    have hwU : w ∈ U := by rw [e2, ← e1]; exact hwW
    have : w ∈ U ∩ frontier U := ⟨hwU, hw⟩
    rw [hUopen.inter_frontier_eq] at this
    exact absurd this (Set.notMem_empty w)
  by_contra hne
  have rVZ : frontier U ⊂ range r := hsub.ssubset_of_ne hne
  set C : Set (sphere (0 : Plane) 1) := r ⁻¹' frontier U with afDO
  have bSD : IsClosed C := isClosed_frontier.preimage hcont
  have aYC : C ≠ univ := by
    intro h
    apply hne
    refine Set.Subset.antisymm hsub ?_
    intro w hw
    obtain ⟨s, rfl⟩ := hw
    have hsC : s ∈ C := h.symm ▸ mem_univ s
    exact hsC
  obtain ⟨A₀, hCA0, adzT, adzU, ⟨e0⟩⟩ :=
    Poincare.Topology.Plane.Jordan.d6K.adzV bSD aYC
  set A : Set Plane := r '' A₀ with nuu
  haveI afDP : CompactSpace (sphere (0 : Plane) 1) :=
    Poincare.Topology.Plane.Jordan.d6K.fz4.compactSpace
  haveI afDQ : CompactSpace ↥A₀ := isCompact_iff_compactSpace.mp adzU.isCompact
  have eImg : (↥A₀) ≃ₜ (↥A) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.Set.image r A₀ hinj)
      (continuous_induced_rng.2 (hcont.comp continuous_subtype_val))
  have eA : A ≃ₜ unitInterval := eImg.symm.trans e0
  have hAr : A ⊆ range r := by
    rw [nuu]; rintro _ ⟨s, _, rfl⟩; exact ⟨s, rfl⟩
  have rYx : frontier U ⊆ A := by
    rw [nuu]
    intro w hw
    obtain ⟨s, rfl⟩ := hsub hw
    exact ⟨s, hCA0 hw, rfl⟩
  obtain ⟨s₀, hs₀⟩ := (Set.ne_univ_iff_exists_notMem A₀).1 adzT
  have hq'r : r s₀ ∈ range r := ⟨s₀, rfl⟩
  have rYy : r s₀ ∉ A := by
    rw [nuu]
    rintro ⟨s, hsA, hss⟩
    exact hs₀ (hinj hss ▸ hsA)
  have ds9 : IsConnected Aᶜ := adzG hbr eA
  have hUsub : U ⊆ (range r)ᶜ := connectedComponentIn_subset (range r)ᶜ x
  have hUAc : U ⊆ Aᶜ := hUsub.trans (compl_subset_compl.mpr hAr)
  have i5B : x ∈ Aᶜ := hUAc hxU
  have hVopen : IsOpen (closure U)ᶜ := isClosed_closure.isOpen_compl
  have hcover : Aᶜ ⊆ U ∪ (closure U)ᶜ := by
    intro w noh
    by_cases i70 : w ∈ closure U
    · left
      by_contra hwU
      have hfr : w ∈ frontier U := by
        refine ⟨i70, ?_⟩
        rw [hUopen.interior_eq]; exact hwU
      exact noh (rYx hfr)
    · right; exact i70
  have hqV : r s₀ ∈ (closure U)ᶜ := by
    intro hcl
    have hnU : r s₀ ∉ U := fun h => (hUsub h) hq'r
    have hfr : r s₀ ∈ frontier U := by
      refine ⟨hcl, ?_⟩
      rw [hUopen.interior_eq]; exact hnU
    exact rYy (rYx hfr)
  obtain ⟨w, _, hwU, hwV⟩ :=
    ds9.isPreconnected U (closure U)ᶜ hUopen hVopen hcover
      ⟨x, i5B, hxU⟩ ⟨r s₀, rYy, hqV⟩
  exact hwV (subset_closure hwU)
private lemma adzZ : d6K.dvV (1 : ℂ) = !₂[(1:ℝ), 0] := by
  have h := Complex.isometryOfOrthonormal_apply (EuclideanSpace.basisFun (Fin 2) ℝ) (1 : ℂ)
  rw [show d6K.dvV
        = Complex.isometryOfOrthonormal (EuclideanSpace.basisFun (Fin 2) ℝ) from rfl, h]
  simp only [Complex.one_re, Complex.one_im, one_smul, zero_smul, add_zero,
    EuclideanSpace.basisFun_apply]
  ext i; fin_cases i <;>
    simp
private lemma adz0 : d6K.dvV (-1 : ℂ) = !₂[(-1:ℝ), 0] := by
  have h := Complex.isometryOfOrthonormal_apply (EuclideanSpace.basisFun (Fin 2) ℝ) (-1 : ℂ)
  rw [show d6K.dvV
        = Complex.isometryOfOrthonormal (EuclideanSpace.basisFun (Fin 2) ℝ) from rfl, h]
  simp only [Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im, neg_zero,
    zero_smul, add_zero, EuclideanSpace.basisFun_apply]
  ext i; fin_cases i <;>
    simp
theorem rYz {r : sphere (0 : Plane) 1 → Plane}
    (hcont : Qd r) (hinj : Injective r) :
    ∃ a ∈ range r, ∃ b ∈ range r,
      (∀ z ∈ range r, ∀ w ∈ range r, dist z w ≤ dist a b) ∧ a ≠ b := by
  have bxj : Qf (range r) := i7Y r hcont
  have hs1 : (!₂[(1:ℝ), 0] : Plane) ∈ sphere (0 : Plane) 1 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp
  have hs2 : (!₂[(-1:ℝ), 0] : Plane) ∈ sphere (0 : Plane) 1 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp
  set s1 : sphere (0 : Plane) 1 := ⟨!₂[(1:ℝ), 0], hs1⟩ with adz1
  set s2 : sphere (0 : Plane) 1 := ⟨!₂[(-1:ℝ), 0], hs2⟩ with adz2
  have goC : s1 ≠ s2 := by
    intro h
    rw [adz1, adz2, Subtype.mk_eq_mk] at h
    have hh : (!₂[(1:ℝ), 0] : Plane) 0 = (!₂[(-1:ℝ), 0] : Plane) 0 := by rw [h]
    norm_num [PiLp.toLp_apply] at hh
  have hne : (range r).Nonempty := ⟨r s1, mem_range_self _⟩
  have hprod : Qf ((range r) ×ˢ (range r)) := bxj.prod bxj
  have hpne : ((range r) ×ˢ (range r)).Nonempty := hne.prod hne
  obtain ⟨⟨a, b⟩, hmem, hmax⟩ :=
    hprod.exists_isMaxOn hpne
      (continuous_dist.continuousOn (s := (range r) ×ˢ (range r)))
  rw [mem_prod] at hmem
  refine ⟨a, hmem.1, b, hmem.2, ?_, ?_⟩
  · intro z hz w hw
    exact isMaxOn_iff.mp hmax (z, w) (mem_prod.mpr ⟨hz, hw⟩)
  · intro hEq
    have hd0 : dist a b = 0 := by rw [hEq, dist_self]
    have hle : dist (r s1) (r s2) ≤ dist a b :=
      isMaxOn_iff.mp hmax (r s1, r s2) (mem_prod.mpr ⟨mem_range_self _, mem_range_self _⟩)
    rw [hd0] at hle
    exact goC (hinj (eq_of_dist_eq_zero (le_antisymm hle dist_nonneg)))
theorem rYA {a b : Plane} (hab : a ≠ b) :
    ∃ T : Plane ≃ₜ Plane,
      (∀ z w, dist (T z) (T w) = (2 / dist a b) * dist z w) ∧
        T a = !₂[(-1:ℝ), 0] ∧ T b = !₂[(1:ℝ), 0] := by
  set L := d6K.dvV with hL
  set A : ℂ := L.symm a with hA
  set B : ℂ := L.symm b with hB
  have adz3 : B ≠ A := by
    intro h; exact hab (L.symm.injective h).symm
  have adz4 : B - A ≠ 0 := sub_ne_zero.mpr adz3
  set α : ℂ := 2 / (B - A) with hα
  have hαne : α ≠ 0 := by rw [hα]; exact div_ne_zero two_ne_zero adz4
  set β : ℂ := -(A + B) / (B - A) with hβ
  set e : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ α hαne).trans (Homeomorph.addRight β) with he
  have jY4 : ∀ w : ℂ, e w = α * w + β := by
    intro w
    rw [he]
    simp only [Homeomorph.trans_apply, Homeomorph.coe_mulLeft₀, Homeomorph.coe_addRight]
  set T : Plane ≃ₜ Plane := (L.symm.toHomeomorph).trans (e.trans L.toHomeomorph) with hT
  have kyU : ∀ w : Plane, T w = L (α * L.symm w + β) := by
    intro w
    rw [hT]
    simp only [Homeomorph.trans_apply, LinearIsometryEquiv.coe_toHomeomorph, jY4]
  refine ⟨T, ?_, ?_, ?_⟩
  ·
    intro z w
    rw [kyU, kyU, L.dist_map, dist_eq_norm,
      show (α * L.symm z + β) - (α * L.symm w + β) = α * (L.symm z - L.symm w) by ring,
      norm_mul, ← dist_eq_norm, L.symm.dist_map]
    have adz6 : ‖α‖ = 2 / dist a b := by
      rw [hα, norm_div]
      rw [show ‖(2:ℂ)‖ = 2 by norm_num]
      congr 1
      rw [hB, hA, ← dist_eq_norm, L.symm.dist_map, dist_comm]
    rw [adz6]
  ·
    have hval : α * A + β = -1 := by rw [hα, hβ]; field_simp; ring
    rw [kyU, ← hA, hval, hL]; exact adz0
  ·
    have hval : α * B + β = 1 := by rw [hα, hβ]; field_simp; ring
    rw [kyU, ← hB, hval, hL]; exact adzZ
theorem nuv {T : Plane → Plane} {c : ℝ} (hc : 0 < c)
    (jg : ∀ z w, dist (T z) (T w) = c * dist z w) (K : Set Plane) :
    IsBounded (T '' K) ↔ IsBounded K := by
  simp only [Metric.isBounded_iff]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C / c, fun x hx y hy => ?_⟩
    have h := hC (mem_image_of_mem T hx) (mem_image_of_mem T hy)
    rw [jg] at h
    rw [le_div_iff₀ hc, mul_comm]; exact h
  · rintro ⟨C, hC⟩
    refine ⟨c * C, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [jg]
    exact mul_le_mul_of_nonneg_left (hC hx hy) hc.le
private lemma nuw (z w : Plane) :
    dist z w ^ 2 = (z 0 - w 0) ^ 2 + (z 1 - w 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]
theorem g1Z
    {r : sphere (0 : Plane) 1 → Plane}
    (hm : (!₂[(-1:ℝ), 0] : Plane) ∈ range r) (hp : (!₂[(1:ℝ), 0] : Plane) ∈ range r)
    (acH : ∀ z ∈ range r, ∀ w ∈ range r, dist z w ≤ 2) :
    range r ⊆ {p : Plane | p 0 ∈ Icc (-1:ℝ) 1 ∧ p 1 ∈ Icc (-2:ℝ) 2} := by
  intro z hz
  have hza : dist z (!₂[(-1:ℝ), 0]) ≤ 2 := acH z hz _ hm
  have hzb : dist z (!₂[(1:ℝ), 0]) ≤ 2 := acH z hz _ hp
  have rYB : dist z (!₂[(-1:ℝ), 0]) ^ 2 ≤ 4 := by
    nlinarith [dist_nonneg (x := z) (y := (!₂[(-1:ℝ), 0] : Plane))]
  have rYC : dist z (!₂[(1:ℝ), 0]) ^ 2 ≤ 4 := by
    nlinarith [dist_nonneg (x := z) (y := (!₂[(1:ℝ), 0] : Plane))]
  rw [nuw] at rYB rYC
  have ea0 : (!₂[(-1:ℝ), 0] : Plane) 0 = -1 := by simp
  have ea1 : (!₂[(-1:ℝ), 0] : Plane) 1 = 0 := by simp
  have eb0 : (!₂[(1:ℝ), 0] : Plane) 0 = 1 := by simp
  have eb1 : (!₂[(1:ℝ), 0] : Plane) 1 = 0 := by simp
  rw [ea0, ea1] at rYB
  rw [eb0, eb1] at rYC
  simp only [mem_setOf_eq, mem_Icc]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · nlinarith [sq_nonneg (z 1)]
  · nlinarith [sq_nonneg (z 1)]
  · nlinarith [sq_nonneg (z 0), sq_nonneg (z 1 - 2), sq_nonneg (z 1 + 2)]
  · nlinarith [sq_nonneg (z 0), sq_nonneg (z 1 - 2), sq_nonneg (z 1 + 2)]
theorem eFv {S : Set Plane} {a b : Plane} (hj : Ql S a b) :
    ∃ h : ℝ → Plane, Qc h (Icc (-1:ℝ) 1) ∧ h (-1) = a ∧ h 1 = b ∧
      ∀ t ∈ Icc (-1:ℝ) 1, h t ∈ S := by
  refine ⟨fun t => hj.somePath (Set.projIcc 0 1 (by norm_num) ((t + 1) / 2)),
    ?_, ?_, ?_, ?_⟩
  · exact (hj.somePath.continuous.comp
      (continuous_projIcc.comp (by fun_prop))).continuousOn
  · show hj.somePath _ = a
    rw [show Set.projIcc (0:ℝ) 1 (by norm_num) (((-1:ℝ) + 1) / 2) = 0 from
      Subtype.ext (by rw [Set.coe_projIcc]; norm_num)]
    exact hj.somePath.source
  · show hj.somePath _ = b
    rw [show Set.projIcc (0:ℝ) 1 (by norm_num) (((1:ℝ) + 1) / 2) = 1 from
      Subtype.ext (by rw [Set.coe_projIcc]; norm_num)]
    exact hj.somePath.target
  · intro t _; exact hj.somePath_mem _
theorem adAb (hbr : diR)
    {r : sphere (0 : Plane) 1 → Plane} (hcont : Qd r) (_hinj : Injective r)
    (hm : (!₂[(-1:ℝ), 0] : Plane) ∈ range r) (hp : (!₂[(1:ℝ), 0] : Plane) ∈ range r)
    (acH : ∀ z ∈ range r, ∀ w ∈ range r, dist z w ≤ 2) :
    ∃ p ∈ range r, p 0 = 0 ∧ p 1 ∈ Icc (-2:ℝ) 2 := by
  have hsp : Qb (sphere (0:Plane) 1) :=
    isPathConnected_sphere rYo 0 (by norm_num)
  haveI : PathConnectedSpace ↥(sphere (0:Plane) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp hsp
  have h1 : Qb (univ : Set ↥(sphere (0:Plane) 1)) :=
    pathConnectedSpace_iff_univ.mp ‹_›
  have hpc : Qb (range r) := by
    have := h1.image hcont; rwa [image_univ] at this
  have hjoin : Ql (range r) (!₂[(-1:ℝ), 0]) (!₂[(1:ℝ), 0]) :=
    hpc.joinedIn _ hm _ hp
  obtain ⟨h, nux, hh1, hh2, i71⟩ := eFv hjoin
  have afm := g1Z hm hp acH
  set v : ℝ → Plane := fun t => !₂[(0:ℝ), 2 * t] with nuy
  have bHN : Qc v (Icc (-1:ℝ) 1) := by
    apply Continuous.continuousOn
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    refine continuous_pi (fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  have hv0 : ∀ t : ℝ, v t 0 = 0 := by intro t; simp [nuy]
  have hv1 : ∀ t : ℝ, v t 1 = 2 * t := by intro t; simp [nuy]
  have hhE : ∀ t ∈ Icc (-1:ℝ) 1, h t 0 ∈ Icc (-1:ℝ) 1 ∧ h t 1 ∈ Icc (-2:ℝ) 2 :=
    fun t ht => afm (i71 t ht)
  have hvE : ∀ t ∈ Icc (-1:ℝ) 1, v t 0 ∈ Icc (-1:ℝ) 1 ∧ v t 1 ∈ Icc (-2:ℝ) 2 := by
    intro t ht
    rw [mem_Icc] at ht
    refine ⟨?_, ?_⟩
    · rw [hv0]; simp
    · rw [hv1, mem_Icc]; constructor <;> nlinarith [ht.1, ht.2]
  have nuz : h (-1) 0 = -1 := by rw [hh1]; simp
  have nuB : h 1 0 = 1 := by rw [hh2]; simp
  have hv1e : v (-1) 1 = -2 := by rw [hv1]; norm_num
  have hv2e : v 1 1 = 2 := by rw [hv1]; norm_num
  obtain ⟨s, hs, t, ht, heq⟩ := crossing hbr (by norm_num : (-1:ℝ) ≤ 1)
    (by norm_num : (-2:ℝ) ≤ 2) h v nux bHN hhE hvE nuz nuB hv1e hv2e
  refine ⟨h s, i71 s hs, ?_, ?_⟩
  · rw [heq, hv0]
  · rw [heq]; exact (hvE t ht).2
theorem adAe (hbr : diR)
    {r : sphere (0 : Plane) 1 → Plane} (hcont : Qd r) (hinj : Injective r)
    (hm : (!₂[(-1:ℝ), 0] : Plane) ∈ range r) (hp : (!₂[(1:ℝ), 0] : Plane) ∈ range r)
    (acH : ∀ z ∈ range r, ∀ w ∈ range r, dist z w ≤ 2) :
    ∃ l ∈ range r, l 0 = 0 ∧ ∀ p ∈ range r, p 0 = 0 → p 1 ≤ l 1 := by
  set Jax : Set Plane := {p ∈ range r | p 0 = 0} with hJax
  have hsub : Jax ⊆ range r := fun p hp => hp.1
  have adAf : IsClosed Jax :=
    (rYp r hcont).inter (isClosed_eq (by fun_prop) continuous_const)
  have adAg : Qf Jax :=
    (i7Y r hcont).of_isClosed_subset adAf hsub
  have hne : Jax.Nonempty := by
    obtain ⟨p, hpr, hp0, _⟩ := adAb hbr hcont hinj hm hp acH
    exact ⟨p, hpr, hp0⟩
  have hcy : Continuous (fun p : Plane => p 1) := by fun_prop
  obtain ⟨l, rYD, hlmax⟩ :=
    adAg.exists_isMaxOn hne (f := fun p : Plane => p 1) hcy.continuousOn
  refine ⟨l, rYD.1, rYD.2, ?_⟩
  intro p hpr hp0
  exact hlmax (show p ∈ Jax from ⟨hpr, hp0⟩)
private lemma rYE {K : Set Plane} {A : Set ↥K}
    (e : A ≃ₜ unitInterval) : Nonempty (((↑) '' A : Set Plane) ≃ₜ unitInterval) := by
  haveI : CompactSpace ↥A := e.symm.compactSpace
  let k : ↥A → Plane := fun a => ((a : ↥K) : Plane)
  have hkc : Qd k := continuous_subtype_val.comp continuous_subtype_val
  have hki : Injective k := Subtype.coe_injective.comp Subtype.coe_injective
  have hemb : Topology.IsEmbedding k := (hkc.isClosedEmbedding hki).isEmbedding
  have hrange : Set.range k = ((↑) '' A : Set Plane) := by
    ext y
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨a.1, a.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  exact ⟨((Homeomorph.setCongr hrange).symm.trans hemb.toHomeomorph.symm).trans e⟩
theorem adAh (hbr : diR)
    {r : sphere (0 : Plane) 1 → Plane} (hcont : Qd r) (hinj : Injective r)
    (hm : (!₂[(-1:ℝ), 0] : Plane) ∈ range r) (hp : (!₂[(1:ℝ), 0] : Plane) ∈ range r)
    (acH : ∀ z ∈ range r, ∀ w ∈ range r, dist z w ≤ 2) :
    ∃ J_n J_s : Set Plane,
      IsClosed J_n ∧ IsClosed J_s ∧
      J_n ∪ J_s = range r ∧
      J_n ∩ J_s = {!₂[(-1:ℝ), 0], !₂[(1:ℝ), 0]} ∧
      Nonempty (J_n ≃ₜ unitInterval) ∧ Nonempty (J_s ≃ₜ unitInterval) ∧
      Qb (J_n \ {!₂[(-1:ℝ), 0], !₂[(1:ℝ), 0]}) ∧
      Qb (J_s \ {!₂[(-1:ℝ), 0], !₂[(1:ℝ), 0]}) ∧
      ∃ l ∈ range r, l 0 = 0 ∧ (∀ p ∈ range r, p 0 = 0 → p 1 ≤ l 1) ∧ l ∈ J_n := by
  obtain ⟨l, hlr, hl0, hlmax⟩ := adAe hbr hcont hinj hm hp acH
  set J := adzA r hcont hinj with kVa
  have hab : (!₂[(-1:ℝ), 0] : Plane) ≠ !₂[(1:ℝ), 0] := by
    intro h
    have h0 : (!₂[(-1:ℝ), 0] : Plane) 0 = (!₂[(1:ℝ), 0] : Plane) 0 := by rw [h]
    rw [show (!₂[(-1:ℝ), 0] : Plane) 0 = -1 from by simp,
        show (!₂[(1:ℝ), 0] : Plane) 0 = 1 from by simp] at h0
    norm_num at h0
  set x : sphere (0 : Plane) 1 := J.symm ⟨_, hm⟩ with afDS
  set y : sphere (0 : Plane) 1 := J.symm ⟨_, hp⟩ with afDT
  have hxy : x ≠ y := by
    intro h
    exact hab (Subtype.ext_iff.mp (J.symm.injective h))
  obtain ⟨A₁, A₂, hc1, hc2, hu, hi, ⟨e1⟩, ⟨e2⟩, adAi, adAj⟩ := d6K.adAk J hxy
  have hJx : J x = ⟨_, hm⟩ := J.apply_symm_apply _
  have hJy : J y = ⟨_, hp⟩ := J.apply_symm_apply _
  set B₁ : Set Plane := (↑) '' A₁ with hB1
  set B₂ : Set Plane := (↑) '' A₂ with hB2
  have hBu : B₁ ∪ B₂ = range r := by
    rw [hB1, hB2, ← Set.image_union, hu, Set.image_univ, Subtype.range_coe]
  have hBi : B₁ ∩ B₂ = {!₂[(-1:ℝ), 0], !₂[(1:ℝ), 0]} := by
    rw [hB1, hB2, ← Set.image_inter Subtype.coe_injective, hi, hJx, hJy,
      Set.image_pair]
  have hn1 : Nonempty (B₁ ≃ₜ unitInterval) := rYE e1
  have hn2 : Nonempty (B₂ ≃ₜ unitInterval) := rYE e2
  have eNb : IsClosed B₁ :=
    (isCompact_iff_compactSpace.mpr hn1.some.symm.compactSpace).isClosed
  have rYF : IsClosed B₂ :=
    (isCompact_iff_compactSpace.mpr hn2.some.symm.compactSpace).isClosed
  have rYG : Qb (B₁ \ {!₂[(-1:ℝ), 0], !₂[(1:ℝ), 0]}) := by
    have h := adAi.image (continuous_subtype_val (p := fun z => z ∈ range r))
    rwa [Set.image_sdiff Subtype.coe_injective, Set.image_insert_eq, Set.image_singleton,
      hJx, hJy] at h
  have rYH : Qb (B₂ \ {!₂[(-1:ℝ), 0], !₂[(1:ℝ), 0]}) := by
    have h := adAj.image (continuous_subtype_val (p := fun z => z ∈ range r))
    rwa [Set.image_sdiff Subtype.coe_injective, Set.image_insert_eq, Set.image_singleton,
      hJx, hJy] at h
  have hlB : l ∈ B₁ ∪ B₂ := by rw [hBu]; exact hlr
  rcases hlB with hl | hl
  · exact ⟨B₁, B₂, eNb, rYF, hBu, hBi, hn1, hn2, rYG, rYH, l, hlr, hl0, hlmax, hl⟩
  · refine ⟨B₂, B₁, rYF, eNb, ?_, ?_, hn2, hn1, rYH, rYG, l, hlr, hl0, hlmax, hl⟩
    · rw [Set.union_comm]; exact hBu
    · rw [Set.inter_comm]; exact hBi
theorem adAl {J : Set Plane} (e : ↥J ≃ₜ unitInterval) :
    Qb J := by
  haveI : PathConnectedSpace unitInterval :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Icc (0:ℝ) 1).isPathConnected (Set.nonempty_Icc.mpr (by norm_num)))
  have h1 : Qb (univ : Set unitInterval) := isPathConnected_univ
  have h2 := h1.image
    (show Continuous (fun x : unitInterval => ((e.symm x : ↥J) : Plane)) from
      continuous_subtype_val.comp e.symm.continuous)
  rw [Set.image_univ] at h2
  have hrange : (Set.range fun x : unitInterval => ((e.symm x : ↥J) : Plane)) = J := by
    ext p
    simp only [Set.mem_range]
    constructor
    · rintro ⟨x, rfl⟩; exact (e.symm x).2
    · intro hp; exact ⟨e ⟨p, hp⟩, by simp⟩
  rwa [hrange] at h2
theorem nuD {J : Set Plane} (e : ↥J ≃ₜ unitInterval)
    {a b : Plane} (ha : a ∈ J) (hb : b ∈ J) : Ql J a b :=
  (adAl e).joinedIn a ha b hb
theorem nuF (hbr : diR) {J : Set Plane}
    (hJsub : J ⊆ {p : Plane | p 0 ∈ Icc (-1:ℝ) 1 ∧ p 1 ∈ Icc (-2:ℝ) 2})
    (adAm : Ql J (!₂[(-1:ℝ), 0]) (!₂[(1:ℝ), 0]))
    {v : ℝ → Plane} (bHN : Qc v (Icc (-1:ℝ) 1))
    (hvE : ∀ t ∈ Icc (-1:ℝ) 1, v t 0 ∈ Icc (-1:ℝ) 1 ∧ v t 1 ∈ Icc (-2:ℝ) 2)
    (hv1 : v (-1) 1 = -2) (hv2 : v 1 1 = 2) :
    ∃ t ∈ Icc (-1:ℝ) 1, v t ∈ J := by
  obtain ⟨h, nux, hh1, hh2, i71⟩ := eFv adAm
  have hhE : ∀ t ∈ Icc (-1:ℝ) 1, h t 0 ∈ Icc (-1:ℝ) 1 ∧ h t 1 ∈ Icc (-2:ℝ) 2 :=
    fun t ht => hJsub (i71 t ht)
  have nuz : h (-1) 0 = -1 := by rw [hh1]; simp
  have nuB : h 1 0 = 1 := by rw [hh2]; simp
  obtain ⟨s, hs, t, ht, heq⟩ := crossing hbr (by norm_num : (-1:ℝ) ≤ 1)
    (by norm_num : (-2:ℝ) ≤ 2) h v nux bHN hhE hvE nuz nuB hv1 hv2
  exact ⟨t, ht, heq ▸ i71 s hs⟩
private noncomputable def i73 {f : ℝ → Plane}
    (hf : Qc f (Icc (-1:ℝ) 1)) : Path (f (-1)) (f 1) :=
  Path.mk ⟨fun s : unitInterval => f (2 * (s : ℝ) - 1), by
      refine hf.comp_continuous (by fun_prop) (fun s => ?_)
      have hs := s.2; rw [Set.mem_Icc] at hs ⊢
      constructor <;> [linarith [hs.1]; linarith [hs.2]]⟩
    (by norm_num [Set.Icc.coe_zero]) (by norm_num [Set.Icc.coe_one])
private lemma rYI {f : ℝ → Plane}
    (hf : Qc f (Icc (-1:ℝ) 1)) :
    Set.range (i73 hf) = f '' Icc (-1:ℝ) 1 := by
  ext p
  simp only [Set.mem_range, Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨s, rfl⟩
    have hs := s.2; rw [Set.mem_Icc] at hs
    exact ⟨2 * (s : ℝ) - 1, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
  · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
    refine ⟨⟨(y + 1) / 2, by rw [Set.mem_Icc]; constructor <;> linarith⟩, ?_⟩
    show f (2 * ((y + 1) / 2) - 1) = f y
    congr 1; ring
theorem kyV {f g : ℝ → Plane}
    (hf : Qc f (Icc (-1:ℝ) 1)) (hg : Qc g (Icc (-1:ℝ) 1))
    (hchain : f 1 = g (-1)) :
    ∃ c : ℝ → Plane, Qc c (Icc (-1:ℝ) 1) ∧ c (-1) = f (-1) ∧ c 1 = g 1 ∧
      ∀ t ∈ Icc (-1:ℝ) 1, c t ∈ f '' Icc (-1:ℝ) 1 ∪ g '' Icc (-1:ℝ) 1 := by
  set P : Path (f (-1)) (g 1) :=
    (i73 hf).trans ((i73 hg).cast hchain rfl) with hP
  refine ⟨fun t => P (Set.projIcc 0 1 (by norm_num) ((t + 1) / 2)), ?_, ?_, ?_, ?_⟩
  · exact (P.continuous.comp (continuous_projIcc.comp (by fun_prop))).continuousOn
  · show P _ = f (-1)
    rw [show Set.projIcc (0:ℝ) 1 (by norm_num) (((-1:ℝ) + 1) / 2) = 0 from
      Subtype.ext (by rw [Set.coe_projIcc]; norm_num)]
    exact P.source
  · show P _ = g 1
    rw [show Set.projIcc (0:ℝ) 1 (by norm_num) (((1:ℝ) + 1) / 2) = 1 from
      Subtype.ext (by rw [Set.coe_projIcc]; norm_num)]
    exact P.target
  · intro t _
    have hmem : P (Set.projIcc 0 1 (by norm_num) ((t + 1) / 2)) ∈ Set.range P := ⟨_, rfl⟩
    rw [hP, Path.trans_range] at hmem
    have hr1 : Set.range (i73 hf) = f '' Icc (-1:ℝ) 1 := rYI hf
    have hr2 : Set.range ((i73 hg).cast hchain rfl) = g '' Icc (-1:ℝ) 1 := by
      simp only [Path.cast_coe]; exact rYI hg
    rw [hr1, hr2] at hmem
    exact hmem
theorem nuH {f g h : ℝ → Plane}
    (hf : Qc f (Icc (-1:ℝ) 1)) (hg : Qc g (Icc (-1:ℝ) 1))
    (hh : Qc h (Icc (-1:ℝ) 1))
    (hfg : f 1 = g (-1)) (hgh : g 1 = h (-1)) :
    ∃ c : ℝ → Plane, Qc c (Icc (-1:ℝ) 1) ∧ c (-1) = f (-1) ∧ c 1 = h 1 ∧
      ∀ t ∈ Icc (-1:ℝ) 1,
        c t ∈ f '' Icc (-1:ℝ) 1 ∪ g '' Icc (-1:ℝ) 1 ∪ h '' Icc (-1:ℝ) 1 := by
  obtain ⟨c2, adAn, hc2a, hc2b, adAq⟩ := kyV hf hg hfg
  obtain ⟨c3, adAr, hc3a, hc3b, adAu⟩ :=
    kyV adAn hh (by rw [hc2b]; exact hgh)
  refine ⟨c3, adAr, by rw [hc3a, hc2a], hc3b, fun t ht => ?_⟩
  rcases adAu t ht with hin | hin
  · obtain ⟨u, hu, huc⟩ := hin
    exact Set.mem_union_left _ (huc ▸ adAq u hu)
  · exact Set.mem_union_right _ hin
theorem nuI {f1 f2 f3 f4 f5 : ℝ → Plane}
    (h1 : Qc f1 (Icc (-1:ℝ) 1)) (h2 : Qc f2 (Icc (-1:ℝ) 1))
    (h3 : Qc f3 (Icc (-1:ℝ) 1)) (h4 : Qc f4 (Icc (-1:ℝ) 1))
    (h5 : Qc f5 (Icc (-1:ℝ) 1))
    (c12 : f1 1 = f2 (-1)) (c23 : f2 1 = f3 (-1)) (c34 : f3 1 = f4 (-1))
    (c45 : f4 1 = f5 (-1)) :
    ∃ c : ℝ → Plane, Qc c (Icc (-1:ℝ) 1) ∧ c (-1) = f1 (-1) ∧ c 1 = f5 1 ∧
      ∀ t ∈ Icc (-1:ℝ) 1,
        c t ∈ ((((f1 '' Icc (-1:ℝ) 1 ∪ f2 '' Icc (-1:ℝ) 1) ∪ f3 '' Icc (-1:ℝ) 1)
          ∪ f4 '' Icc (-1:ℝ) 1) ∪ f5 '' Icc (-1:ℝ) 1) := by
  obtain ⟨c123, adAy, adAz, adAA, adAB⟩ := nuH h1 h2 h3 c12 c23
  obtain ⟨c45, adAC, adAD, adAE, adAF⟩ := kyV h4 h5 c45
  obtain ⟨c, bH6, hca, hcb, dwT⟩ :=
    kyV adAy adAC (by rw [adAA, adAD]; exact c34)
  refine ⟨c, bH6, by rw [hca, adAz], by rw [hcb, adAE], fun t ht => ?_⟩
  rcases dwT t ht with hin | hin
  · obtain ⟨u, hu, hue⟩ := hin
    have hmem := adAB u hu
    rw [hue] at hmem
    exact Or.inl (Or.inl hmem)
  · obtain ⟨u, hu, hue⟩ := hin
    have hmem := adAF u hu
    rw [hue] at hmem
    rcases hmem with h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
theorem adAG {J_n : Set Plane} (kyW : IsClosed J_n)
    (bxj : Qf J_n) {l : Plane} (cNp : l ∈ J_n) (hl0 : l 0 = 0) :
    ∃ m ∈ J_n, m 0 = 0 ∧ ∀ p ∈ J_n, p 0 = 0 → m 1 ≤ p 1 := by
  set Jm : Set Plane := {p ∈ J_n | p 0 = 0} with hJm
  have hsub : Jm ⊆ J_n := fun p hp => hp.1
  have hcl : IsClosed Jm :=
    kyW.inter (isClosed_eq (by fun_prop) continuous_const)
  have adAH : Qf Jm := bxj.of_isClosed_subset hcl hsub
  have hne : Jm.Nonempty := ⟨l, cNp, hl0⟩
  have hcy : Continuous (fun p : Plane => p 1) := by fun_prop
  obtain ⟨m, rYK, cuH⟩ :=
    adAH.exists_isMinOn hne (f := fun p : Plane => p 1) hcy.continuousOn
  exact ⟨m, rYK.1, rYK.2, fun p hpJn hp0 => cuH (show p ∈ Jm from ⟨hpJn, hp0⟩)⟩
theorem adAJ (hbr : diR)
    {r : sphere (0 : Plane) 1 → Plane} (_hcont : Qd r) (_hinj : Injective r)
    (hmr : (!₂[(-1:ℝ), 0] : Plane) ∈ range r) (hpr : (!₂[(1:ℝ), 0] : Plane) ∈ range r)
    (acH : ∀ z ∈ range r, ∀ w ∈ range r, dist z w ≤ 2)
    {J_n J_s : Set Plane}
    (hUnion : J_n ∪ J_s = range r)
    (aDG : J_n ∩ J_s = {!₂[(-1:ℝ), 0], !₂[(1:ℝ), 0]})
    (eJs : ↥J_s ≃ₜ unitInterval)
    (eFw : Qb (J_n \ {!₂[(-1:ℝ), 0], !₂[(1:ℝ), 0]}))
    {l : Plane} (cNp : l ∈ J_n) (hl0 : l 0 = 0)
    (hlmax : ∀ q ∈ range r, q 0 = 0 → q 1 ≤ l 1)
    {m : Plane} (cxC : m ∈ J_n) (hm0 : m 0 = 0) :
    ∃ w ∈ J_s, w 0 = 0 ∧ w 1 ≤ m 1 := by
  set a : Plane := !₂[(-1:ℝ), 0] with ha_def
  set b : Plane := !₂[(1:ℝ), 0] with rYL
  obtain ⟨s, hs0, hs1⟩ : ∃ s : Plane, s 0 = 0 ∧ s 1 = -2 :=
    ⟨!₂[(0:ℝ), -2], by simp, by simp⟩
  obtain ⟨nn, hn0, hn1⟩ : ∃ nn : Plane, nn 0 = 0 ∧ nn 1 = 2 :=
    ⟨!₂[(0:ℝ), 2], by simp, by simp⟩
  have ha0 : a 0 = -1 := by simp [ha_def]
  have hb0 : b 0 = 1 := by simp [rYL]
  have b8q : J_n ⊆ range r := by rw [← hUnion]; exact subset_union_left
  have cdQ : J_s ⊆ range r := by rw [← hUnion]; exact subset_union_right
  have afm := g1Z hmr hpr acH
  have cou : m ∈ range r := b8q cxC
  have rYM : l ∈ range r := b8q cNp
  have rYN : (-2 : ℝ) ≤ m 1 := (afm cou).2.1
  have adAK : m 1 ≤ 2 := (afm cou).2.2
  have rYO : (-2 : ℝ) ≤ l 1 := (afm rYM).2.1
  have rYP : l 1 ≤ 2 := (afm rYM).2.2
  have nuJ : a ∈ J_s := by
    have : a ∈ J_n ∩ J_s := by rw [aDG]; exact Set.mem_insert _ _
    exact this.2
  have nuK : b ∈ J_s := by
    have : b ∈ J_n ∩ J_s := by rw [aDG]; exact Set.mem_insert_of_mem _ rfl
    exact this.2
  have fz5 : Ql J_s a b := nuD eJs nuJ nuK
  have nuL : J_s ⊆ {p : Plane | p 0 ∈ Icc (-1:ℝ) 1 ∧ p 1 ∈ Icc (-2:ℝ) 2} :=
    cdQ.trans afm
  have cjv : m ∉ ({a, b} : Set Plane) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h | h) <;>
      (have hc := congrArg (fun p : Plane => p 0) h;
       simp only [hm0, ha0, hb0] at hc; norm_num at hc)
  have cxW : l ∉ ({a, b} : Set Plane) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h | h) <;>
      (have hc := congrArg (fun p : Plane => p 0) h;
       simp only [hl0, ha0, hb0] at hc; norm_num at hc)
  by_contra hcon
  push Not at hcon
  set f1 : ℝ → Plane := fun t => s + ((t + 1) / 2) • (m - s) with i75
  set f3 : ℝ → Plane := fun t => l + ((t + 1) / 2) • (nn - l) with i76
  obtain ⟨f2, adAL, hf2m, hf2l, nuM⟩ :=
    eFv (eFw.joinedIn m ⟨cxC, cjv⟩ l ⟨cNp, cxW⟩)
  have hYg : ContinuousOn f1 (Icc (-1:ℝ) 1) := (by fun_prop : Continuous f1).continuousOn
  have adAN : ContinuousOn f3 (Icc (-1:ℝ) 1) := (by fun_prop : Continuous f3).continuousOn
  have adAO : f1 1 = m := by simp [i75]
  have adAP : f1 (-1) = s := by simp [i75]
  have adAQ : f3 1 = nn := by simp [i76]
  have adAR : f3 (-1) = l := by simp [i76]
  have adAS : f1 1 = f2 (-1) := by rw [adAO, hf2m]
  have adAT : f2 1 = f3 (-1) := by rw [hf2l, adAR]
  obtain ⟨c, bH6, hcs, hcn, dwT⟩ := nuH hYg adAL adAN adAS adAT
  have hcm1 : c (-1) 1 = -2 := by rw [hcs, adAP]; exact hs1
  have hcn1 : c 1 1 = 2 := by rw [hcn, adAQ]; exact hn1
  have rYQ : ∀ t, f1 t 0 = 0 := fun t => by simp [i75, hs0, hm0]
  have rYR : ∀ t, f3 t 0 = 0 := fun t => by simp [i76, hl0, hn0]
  have rYS : ∀ t ∈ Icc (-1:ℝ) 1, f1 t 1 ≤ m 1 := by
    intro t ht; rw [mem_Icc] at ht
    simp only [i75, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hs1]
    nlinarith [ht.1, ht.2, rYN]
  have adAW : ∀ t ∈ Icc (-1:ℝ) 1, (-2:ℝ) ≤ f1 t 1 := by
    intro t ht; rw [mem_Icc] at ht
    simp only [i75, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hs1]
    nlinarith [ht.1, ht.2, rYN]
  have rYT : ∀ t ∈ Icc (-1:ℝ) 1, l 1 ≤ f3 t 1 := by
    intro t ht; rw [mem_Icc] at ht
    simp only [i76, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hn1]
    nlinarith [ht.1, ht.2, rYP]
  have adAX : ∀ t ∈ Icc (-1:ℝ) 1, f3 t 1 ≤ 2 := by
    intro t ht; rw [mem_Icc] at ht
    simp only [i76, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hn1]
    nlinarith [ht.1, ht.2, rYO, rYP]
  have hbound : ∀ z ∈ (f1 '' Icc (-1:ℝ) 1 ∪ f2 '' Icc (-1:ℝ) 1) ∪ f3 '' Icc (-1:ℝ) 1,
      z 0 ∈ Icc (-1:ℝ) 1 ∧ z 1 ∈ Icc (-2:ℝ) 2 := by
    rintro z ((⟨t1, ht1, rfl⟩ | ⟨t2, ht2, rfl⟩) | ⟨t3, ht3, rfl⟩)
    · exact ⟨by rw [rYQ]; norm_num,
        mem_Icc.2 ⟨adAW t1 ht1, le_trans (rYS t1 ht1) adAK⟩⟩
    · exact afm (b8q (nuM t2 ht2).1)
    · exact ⟨by rw [rYR]; norm_num,
        mem_Icc.2 ⟨le_trans rYO (rYT t3 ht3), adAX t3 ht3⟩⟩
  have hcE : ∀ t ∈ Icc (-1:ℝ) 1, c t 0 ∈ Icc (-1:ℝ) 1 ∧ c t 1 ∈ Icc (-2:ℝ) 2 :=
    fun t ht => hbound (c t) (dwT t ht)
  obtain ⟨t, ht, kyY⟩ :=
    nuF hbr nuL fz5 bH6 hcE hcm1 hcn1
  rcases dwT t ht with (⟨t1, ht1, rYU⟩ | ⟨t2, ht2, rYV⟩) | ⟨t3, ht3, rYW⟩
  ·
    have kyZ : c t 0 = 0 := by rw [← rYU]; exact rYQ t1
    have nuN : c t 1 ≤ m 1 := by rw [← rYU]; exact rYS t1 ht1
    exact absurd (hcon (c t) kyY kyZ) (not_lt.2 nuN)
  ·
    have adAY : c t ∈ J_n := rYV ▸ (nuM t2 ht2).1
    have adAZ : c t ∉ ({a, b} : Set Plane) := rYV ▸ (nuM t2 ht2).2
    have : c t ∈ J_n ∩ J_s := ⟨adAY, kyY⟩
    rw [aDG] at this
    exact adAZ this
  ·
    have kyZ : c t 0 = 0 := by rw [← rYW]; exact rYR t3
    have adA0 : l 1 ≤ c t 1 := by rw [← rYW]; exact rYT t3 ht3
    have adA1 : c t 1 ≤ l 1 := hlmax (c t) (cdQ kyY) kyZ
    have nuN : c t 1 = l 1 := le_antisymm adA1 adA0
    have hctl : c t = l := by ext i; fin_cases i <;> simp [kyZ, hl0, nuN]
    have adA3 : l ∉ J_s := by
      intro h
      have : l ∈ J_n ∩ J_s := ⟨cNp, h⟩
      rw [aDG] at this; exact cxW this
    exact adA3 (hctl ▸ kyY)
theorem rYX (hbr : diR)
    {r : sphere (0 : Plane) 1 → Plane} (hcont : Qd r) (hinj : Injective r)
    (hm : (!₂[(-1:ℝ), 0] : Plane) ∈ range r) (hp : (!₂[(1:ℝ), 0] : Plane) ∈ range r)
    (acH : ∀ z ∈ range r, ∀ w ∈ range r, dist z w ≤ 2) :
    ∃ (J_n J_s : Set Plane) (l m p q z₀ : Plane),
      J_n ∪ J_s = range r ∧
      J_n ∩ J_s = {!₂[(-1:ℝ), 0], !₂[(1:ℝ), 0]} ∧
      Qb (J_n \ {!₂[(-1:ℝ), 0], !₂[(1:ℝ), 0]}) ∧
      (l ∈ J_n ∧ l 0 = 0 ∧ ∀ w ∈ range r, w 0 = 0 → w 1 ≤ l 1) ∧
      (m ∈ J_n ∧ m 0 = 0 ∧ ∀ w ∈ J_n, w 0 = 0 → m 1 ≤ w 1) ∧
      (p ∈ J_s ∧ p 0 = 0 ∧ p 1 ≤ m 1 ∧ ∀ w ∈ J_s, w 0 = 0 → w 1 ≤ m 1 → w 1 ≤ p 1) ∧
      (q ∈ J_s ∧ q 0 = 0 ∧ ∀ w ∈ J_s, w 0 = 0 → q 1 ≤ w 1) ∧
      z₀ = !₂[(0:ℝ), (m 1 + p 1) / 2] ∧
      m 1 ≤ l 1 ∧ q 1 ≤ p 1 ∧ p 1 ≤ z₀ 1 ∧ z₀ 1 ≤ m 1 ∧
      Qb (J_s \ {!₂[(-1:ℝ), 0], !₂[(1:ℝ), 0]}) ∧
      Ql J_n (!₂[(-1:ℝ), 0]) (!₂[(1:ℝ), 0]) ∧
      Ql J_s (!₂[(-1:ℝ), 0]) (!₂[(1:ℝ), 0]) := by
  obtain ⟨J_n, J_s, kyW, nuO, hUnion, aDG, ⟨eJn⟩, ⟨eJs⟩, eFw, gg5,
    l, hlr, hl0, hlmax, cNp⟩ := adAh hbr hcont hinj hm hp acH
  have rYY : Qf (range r) := i7Y r hcont
  have b8q : J_n ⊆ range r := by rw [← hUnion]; exact subset_union_left
  have cdQ : J_s ⊆ range r := by rw [← hUnion]; exact subset_union_right
  have adA5 : Qf J_n := rYY.of_isClosed_subset kyW b8q
  have rYZ : Qf J_s := rYY.of_isClosed_subset nuO cdQ
  obtain ⟨m, cxC, hm0, cuH⟩ := adAG kyW adA5 cNp hl0
  obtain ⟨w₀, rY0, rY1, hw₀m⟩ :=
    adAJ hbr hcont hinj hm hp acH hUnion aDG eJs eFw cNp hl0 hlmax cxC hm0
  set Sp : Set Plane := {w ∈ J_s | w 0 = 0 ∧ w 1 ≤ m 1} with afDV
  have eFg : IsClosed Sp := by
    have hEq : Sp = (J_s ∩ {w : Plane | w 0 = 0}) ∩ {w : Plane | w 1 ≤ m 1} := by
      ext w
      constructor
      · rintro ⟨hJ, h0, hle⟩; exact ⟨⟨hJ, h0⟩, hle⟩
      · rintro ⟨⟨hJ, h0⟩, hle⟩; exact ⟨hJ, h0, hle⟩
    rw [hEq]
    exact (nuO.inter (isClosed_eq (by fun_prop) continuous_const)).inter
      (isClosed_le (by fun_prop) continuous_const)
  have adA7 : Qf Sp := rYZ.of_isClosed_subset eFg (fun w hw => hw.1)
  obtain ⟨p, i77, diI⟩ := adA7.exists_isMaxOn ⟨w₀, rY0, rY1, hw₀m⟩
    (f := fun w : Plane => w 1) (by fun_prop : Continuous (fun w : Plane => w 1)).continuousOn
  set Sq : Set Plane := {w ∈ J_s | w 0 = 0} with afDW
  have adA8 : IsClosed Sq :=
    nuO.inter (isClosed_eq (by fun_prop) continuous_const)
  have adA9 : Qf Sq := rYZ.of_isClosed_subset adA8 (fun w hw => hw.1)
  obtain ⟨q, rY2, aKC⟩ := adA9.exists_isMinOn ⟨w₀, rY0, rY1⟩
    (f := fun w : Plane => w 1) (by fun_prop : Continuous (fun w : Plane => w 1)).continuousOn
  have hpm : p 1 ≤ m 1 := i77.2.2
  have hml : m 1 ≤ l 1 := hlmax m (b8q cxC) hm0
  have hqp : q 1 ≤ p 1 := aKC ⟨i77.1, i77.2.1⟩
  have haJn : (!₂[(-1:ℝ), 0] : Plane) ∈ J_n := by
    have : (!₂[(-1:ℝ), 0] : Plane) ∈ J_n ∩ J_s := by rw [aDG]; exact mem_insert _ _
    exact this.1
  have hbJn : (!₂[(1:ℝ), 0] : Plane) ∈ J_n := by
    have : (!₂[(1:ℝ), 0] : Plane) ∈ J_n ∩ J_s := by rw [aDG]; exact mem_insert_of_mem _ rfl
    exact this.1
  have nuJ : (!₂[(-1:ℝ), 0] : Plane) ∈ J_s := by
    have : (!₂[(-1:ℝ), 0] : Plane) ∈ J_n ∩ J_s := by rw [aDG]; exact mem_insert _ _
    exact this.2
  have nuK : (!₂[(1:ℝ), 0] : Plane) ∈ J_s := by
    have : (!₂[(1:ℝ), 0] : Plane) ∈ J_n ∩ J_s := by rw [aDG]; exact mem_insert_of_mem _ rfl
    exact this.2
  have g10 : Ql J_n (!₂[(-1:ℝ), 0]) (!₂[(1:ℝ), 0]) := nuD eJn haJn hbJn
  have fz5 : Ql J_s (!₂[(-1:ℝ), 0]) (!₂[(1:ℝ), 0]) := nuD eJs nuJ nuK
  refine ⟨J_n, J_s, l, m, p, q, !₂[(0:ℝ), (m 1 + p 1) / 2], hUnion, aDG, eFw,
    ⟨cNp, hl0, hlmax⟩, ⟨cxC, hm0, cuH⟩,
    ⟨i77.1, i77.2.1, hpm, fun w nuP hw0 hwm => diI ⟨nuP, hw0, hwm⟩⟩,
    ⟨rY2.1, rY2.2, fun w nuP hw0 => aKC ⟨nuP, hw0⟩⟩, rfl, hml, hqp, ?_, ?_,
    gg5, g10, fz5⟩
  · rw [show (!₂[(0:ℝ), (m 1 + p 1) / 2] : Plane) 1 = (m 1 + p 1) / 2 from by simp]
    linarith [hpm]
  · rw [show (!₂[(0:ℝ), (m 1 + p 1) / 2] : Plane) 1 = (m 1 + p 1) / 2 from by simp]
    linarith [hpm]
theorem adBc {α : ℝ → Plane} {O C : Set Plane}
    (hO : IsOpen O) (hC : IsClosed C) (hOC : O ⊆ C)
    (hcont : Qc α (Icc (0:ℝ) 1))
    (h0 : α 0 ∈ O) (h1 : α 1 ∉ C) :
    ∃ tw ∈ Ioc (0:ℝ) 1, α tw ∈ C ∧ α tw ∉ O ∧ ∀ u ∈ Ico (0:ℝ) tw, α u ∈ O := by
  set S : Set ℝ := {t ∈ Icc (0:ℝ) 1 | α t ∉ O} with adBd
  have hScl : IsClosed S := by
    have hEq : S = Icc (0:ℝ) 1 ∩ α ⁻¹' Oᶜ := by
      ext t; simp only [adBd, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_compl_iff]
    rw [hEq]; exact hcont.preimage_isClosed_of_isClosed isClosed_Icc hO.isClosed_compl
  have hSne : S.Nonempty :=
    ⟨1, ⟨by norm_num, fun h => h1 (hOC h)⟩⟩
  have bqa : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  set tw := sInf S with htw
  have nuQ : tw ∈ S := hScl.csInf_mem hSne bqa
  have ky0 : tw ∈ Icc (0:ℝ) 1 := nuQ.1
  have htwO : α tw ∉ O := nuQ.2
  have h0S : (0:ℝ) ∉ S := fun h => h.2 h0
  have nuS : 0 < tw := lt_of_le_of_ne ky0.1 (fun h => h0S (h ▸ nuQ))
  have hbelow : ∀ u ∈ Ico (0:ℝ) tw, α u ∈ O := by
    intro u hu
    by_contra hnot
    have huS : u ∈ S := ⟨⟨hu.1, le_trans hu.2.le ky0.2⟩, hnot⟩
    exact absurd (csInf_le bqa huS) (not_le.2 hu.2)
  have htwC : α tw ∈ C := by
    have hT : IsClosed (Icc (0:ℝ) 1 ∩ α ⁻¹' C) :=
      hcont.preimage_isClosed_of_isClosed isClosed_Icc hC
    have hsub : Ico (0:ℝ) tw ⊆ Icc (0:ℝ) 1 ∩ α ⁻¹' C := by
      intro u hu
      exact ⟨⟨hu.1, le_trans hu.2.le ky0.2⟩, hOC (hbelow u hu)⟩
    have : tw ∈ Icc (0:ℝ) 1 ∩ α ⁻¹' C := by
      apply hT.closure_subset_iff.mpr hsub
      rw [closure_Ico (ne_of_lt nuS)]
      exact ⟨nuS.le, le_refl tw⟩
    exact this.2
  exact ⟨tw, ⟨nuS, ky0.2⟩, htwC, htwO, hbelow⟩
theorem gg6 (c : ℝ) {T : Set ℝ} (hT : Qb T) :
    Qb {p : Plane | p 0 = c ∧ p 1 ∈ T} := by
  have hfcont : Qd (fun y : ℝ => (!₂[c, y] : Plane)) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    refine continuous_pi (fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  have himg := hT.image hfcont
  have hEq : (fun y : ℝ => (!₂[c, y] : Plane)) '' T = {p : Plane | p 0 = c ∧ p 1 ∈ T} := by
    ext p
    simp only [mem_image, mem_setOf_eq]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨by simp, by simpa using hy⟩
    · rintro ⟨h0, h1⟩
      exact ⟨p 1, h1, by ext i; fin_cases i <;> simp [h0]⟩
  rwa [hEq] at himg
theorem rY3 (c : ℝ) {T : Set ℝ} (hT : Qb T) :
    Qb {p : Plane | p 1 = c ∧ p 0 ∈ T} := by
  have hfcont : Qd (fun x : ℝ => (!₂[x, c] : Plane)) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    refine continuous_pi (fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  have himg := hT.image hfcont
  have hEq : (fun x : ℝ => (!₂[x, c] : Plane)) '' T = {p : Plane | p 1 = c ∧ p 0 ∈ T} := by
    ext p
    simp only [mem_image, mem_setOf_eq]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨by simp, by simpa using hy⟩
    · rintro ⟨h0, h1⟩
      exact ⟨p 0, h1, by ext i; fin_cases i <;> simp [h0]⟩
  rwa [hEq] at himg
theorem g11
    {r : sphere (0 : Plane) 1 → Plane}
    (hm : (!₂[(-1:ℝ), 0] : Plane) ∈ range r) (hp : (!₂[(1:ℝ), 0] : Plane) ∈ range r)
    (acH : ∀ z ∈ range r, ∀ w ∈ range r, dist z w ≤ 2) :
    ∀ p ∈ range r, (p 0 = -1 ∨ p 0 = 1 ∨ p 1 = -2 ∨ p 1 = 2) → p 1 = 0 := by
  intro p hp' eKQ
  have hza : dist p (!₂[(-1:ℝ), 0]) ^ 2 ≤ 4 := by
    have := acH p hp' _ hm; nlinarith [dist_nonneg (x := p) (y := (!₂[(-1:ℝ),0] : Plane))]
  have hzb : dist p (!₂[(1:ℝ), 0]) ^ 2 ≤ 4 := by
    have := acH p hp' _ hp; nlinarith [dist_nonneg (x := p) (y := (!₂[(1:ℝ),0] : Plane))]
  rw [nuw] at hza hzb
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hza hzb
  rcases eKQ with h | h | h | h
  · have h2 : (p 1)^2 = 0 := le_antisymm (by nlinarith [hzb]) (sq_nonneg _)
    exact pow_eq_zero_iff (by norm_num) |>.mp h2
  · have h2 : (p 1)^2 = 0 := le_antisymm (by nlinarith [hza]) (sq_nonneg _)
    exact pow_eq_zero_iff (by norm_num) |>.mp h2
  · exfalso; nlinarith [hza, hzb, sq_nonneg (p 0 + 1), sq_nonneg (p 0 - 1), h, sq_nonneg (p 1 + 2)]
  · exfalso; nlinarith [hza, hzb, sq_nonneg (p 0 + 1), sq_nonneg (p 0 - 1), h, sq_nonneg (p 1 - 2)]
theorem adBg
    {r : sphere (0 : Plane) 1 → Plane}
    (hm : (!₂[(-1:ℝ), 0] : Plane) ∈ range r) (hp : (!₂[(1:ℝ), 0] : Plane) ∈ range r)
    (acH : ∀ z ∈ range r, ∀ w ∈ range r, dist z w ≤ 2) :
    ∃ G : Set Plane,
      Qb G ∧
      (!₂[(0:ℝ), -2] : Plane) ∈ G ∧
      G ⊆ {p : Plane | p 0 ∈ Icc (-1:ℝ) 1 ∧ p 1 ∈ Icc (-2:ℝ) 2} ∧
      (∀ p ∈ G, p ∉ range r) ∧
      (∀ p : Plane, p 0 ∈ Icc (-1:ℝ) 1 → p 1 ∈ Icc (-2:ℝ) 2 →
        ¬(p 0 ∈ Ioo (-1:ℝ) 1 ∧ p 1 ∈ Ioo (-2:ℝ) 2) → p 1 < 0 → p ∈ G) := by
  set L : Set Plane := {p : Plane | p 0 = -1 ∧ p 1 ∈ Ico (-2:ℝ) 0} with adBh
  set Rt : Set Plane := {p : Plane | p 0 = 1 ∧ p 1 ∈ Ico (-2:ℝ) 0} with llv
  set Bot : Set Plane := {p : Plane | p 1 = -2 ∧ p 0 ∈ Icc (-1:ℝ) 1} with hBdef
  have nuT : Qb L :=
    gg6 (-1) ((convex_Ico _ _).isPathConnected (nonempty_Ico.mpr (by norm_num)))
  have nuU : Qb Rt :=
    gg6 1 ((convex_Ico _ _).isPathConnected (nonempty_Ico.mpr (by norm_num)))
  have hBpc : Qb Bot :=
    rY3 (-2) ((convex_Icc _ _).isPathConnected (nonempty_Icc.mpr (by norm_num)))
  have nuV : (!₂[(-1:ℝ), -2] : Plane) ∈ L := ⟨by simp, by rw [mem_Ico]; exact ⟨by simp, by norm_num⟩⟩
  have adBj : (!₂[(-1:ℝ), -2] : Plane) ∈ Bot := ⟨by simp, by rw [mem_Icc]; exact ⟨by norm_num, by norm_num⟩⟩
  have adBk : (!₂[(1:ℝ), -2] : Plane) ∈ Bot := ⟨by simp, by rw [mem_Icc]; exact ⟨by norm_num, by norm_num⟩⟩
  have nuW : (!₂[(1:ℝ), -2] : Plane) ∈ Rt := ⟨by simp, by rw [mem_Ico]; exact ⟨by simp, by norm_num⟩⟩
  have hLB : Qb (L ∪ Bot) := nuT.union hBpc ⟨_, nuV, adBj⟩
  have hG : Qb ((L ∪ Bot) ∪ Rt) := hLB.union nuU ⟨_, Or.inr adBk, nuW⟩
  refine ⟨(L ∪ Bot) ∪ Rt, hG,
    Or.inl (Or.inr ⟨by simp, by rw [mem_Icc]; exact ⟨by norm_num, by norm_num⟩⟩), ?_, ?_, ?_⟩
  · rintro p ((hpp | hpp) | hpp)
    · obtain ⟨h0, h1⟩ := hpp; rw [mem_Ico] at h1
      exact ⟨by rw [mem_Icc, h0]; norm_num, by rw [mem_Icc]; exact ⟨h1.1, by linarith [h1.2]⟩⟩
    · obtain ⟨h1, h0⟩ := hpp
      exact ⟨h0, by rw [mem_Icc, h1]; norm_num⟩
    · obtain ⟨h0, h1⟩ := hpp; rw [mem_Ico] at h1
      exact ⟨by rw [mem_Icc, h0]; norm_num, by rw [mem_Icc]; exact ⟨h1.1, by linarith [h1.2]⟩⟩
  · rintro p ((hpp | hpp) | hpp) hpr
    · have := g11 hm hp acH p hpr (Or.inl hpp.1); linarith [hpp.2.2]
    · have := g11 hm hp acH p hpr (Or.inr (Or.inr (Or.inl hpp.1))); linarith [hpp.1]
    · have := g11 hm hp acH p hpr (Or.inr (Or.inl hpp.1)); linarith [hpp.2.2]
  · intro p hp0 hp1 d4A eBZ
    rcases not_and_or.mp d4A with hn0 | hn1
    · rw [mem_Ioo, not_and_or] at hn0
      rcases hn0 with h | h
      · exact Or.inl (Or.inl ⟨le_antisymm (not_lt.mp h) hp0.1, mem_Ico.mpr ⟨hp1.1, eBZ⟩⟩)
      · exact Or.inr ⟨le_antisymm hp0.2 (not_lt.mp h), mem_Ico.mpr ⟨hp1.1, eBZ⟩⟩
    · rw [mem_Ioo, not_and_or] at hn1
      rcases hn1 with h | h
      · exact Or.inl (Or.inr ⟨le_antisymm (not_lt.mp h) hp1.1, hp0⟩)
      · exfalso; linarith [not_lt.mp h]
theorem adBl
    {r : sphere (0 : Plane) 1 → Plane}
    (hm : (!₂[(-1:ℝ), 0] : Plane) ∈ range r) (hp : (!₂[(1:ℝ), 0] : Plane) ∈ range r)
    (acH : ∀ z ∈ range r, ∀ w ∈ range r, dist z w ≤ 2) :
    ∃ G : Set Plane,
      Qb G ∧
      (!₂[(0:ℝ), 2] : Plane) ∈ G ∧
      G ⊆ {p : Plane | p 0 ∈ Icc (-1:ℝ) 1 ∧ p 1 ∈ Icc (-2:ℝ) 2} ∧
      (∀ p ∈ G, p ∉ range r) ∧
      (∀ p : Plane, p 0 ∈ Icc (-1:ℝ) 1 → p 1 ∈ Icc (-2:ℝ) 2 →
        ¬(p 0 ∈ Ioo (-1:ℝ) 1 ∧ p 1 ∈ Ioo (-2:ℝ) 2) → 0 < p 1 → p ∈ G) := by
  set L : Set Plane := {p : Plane | p 0 = -1 ∧ p 1 ∈ Ioc (0:ℝ) 2} with adBh
  set Rt : Set Plane := {p : Plane | p 0 = 1 ∧ p 1 ∈ Ioc (0:ℝ) 2} with llv
  set Top : Set Plane := {p : Plane | p 1 = 2 ∧ p 0 ∈ Icc (-1:ℝ) 1} with afDX
  have nuT : Qb L :=
    gg6 (-1) ((convex_Ioc _ _).isPathConnected (nonempty_Ioc.mpr (by norm_num)))
  have nuU : Qb Rt :=
    gg6 1 ((convex_Ioc _ _).isPathConnected (nonempty_Ioc.mpr (by norm_num)))
  have hTpc : Qb Top :=
    rY3 2 ((convex_Icc _ _).isPathConnected (nonempty_Icc.mpr (by norm_num)))
  have nuV : (!₂[(-1:ℝ), 2] : Plane) ∈ L := ⟨by simp, by rw [mem_Ioc]; exact ⟨by norm_num, by simp⟩⟩
  have adBn : (!₂[(-1:ℝ), 2] : Plane) ∈ Top := ⟨by simp, by rw [mem_Icc]; exact ⟨by norm_num, by norm_num⟩⟩
  have adBo : (!₂[(1:ℝ), 2] : Plane) ∈ Top := ⟨by simp, by rw [mem_Icc]; exact ⟨by norm_num, by norm_num⟩⟩
  have nuW : (!₂[(1:ℝ), 2] : Plane) ∈ Rt := ⟨by simp, by rw [mem_Ioc]; exact ⟨by norm_num, by simp⟩⟩
  have hLT : Qb (L ∪ Top) := nuT.union hTpc ⟨_, nuV, adBn⟩
  have hG : Qb ((L ∪ Top) ∪ Rt) := hLT.union nuU ⟨_, Or.inr adBo, nuW⟩
  refine ⟨(L ∪ Top) ∪ Rt, hG,
    Or.inl (Or.inr ⟨by simp, by rw [mem_Icc]; exact ⟨by norm_num, by norm_num⟩⟩), ?_, ?_, ?_⟩
  · rintro p ((hpp | hpp) | hpp)
    · obtain ⟨h0, h1⟩ := hpp; rw [mem_Ioc] at h1
      exact ⟨by rw [mem_Icc, h0]; norm_num, by rw [mem_Icc]; exact ⟨by linarith [h1.1], h1.2⟩⟩
    · obtain ⟨h1, h0⟩ := hpp
      exact ⟨h0, by rw [mem_Icc, h1]; norm_num⟩
    · obtain ⟨h0, h1⟩ := hpp; rw [mem_Ioc] at h1
      exact ⟨by rw [mem_Icc, h0]; norm_num, by rw [mem_Icc]; exact ⟨by linarith [h1.1], h1.2⟩⟩
  · rintro p ((hpp | hpp) | hpp) hpr
    · have := g11 hm hp acH p hpr (Or.inl hpp.1); linarith [hpp.2.1]
    · have := g11 hm hp acH p hpr (Or.inr (Or.inr (Or.inr hpp.1))); linarith [hpp.1]
    · have := g11 hm hp acH p hpr (Or.inr (Or.inl hpp.1)); linarith [hpp.2.1]
  · intro p hp0 hp1 d4A hppos
    rcases not_and_or.mp d4A with hn0 | hn1
    · rw [mem_Ioo, not_and_or] at hn0
      rcases hn0 with h | h
      · exact Or.inl (Or.inl ⟨le_antisymm (not_lt.mp h) hp0.1, mem_Ioc.mpr ⟨hppos, hp1.2⟩⟩)
      · exact Or.inr ⟨le_antisymm hp0.2 (not_lt.mp h), mem_Ioc.mpr ⟨hppos, hp1.2⟩⟩
    · rw [mem_Ioo, not_and_or] at hn1
      rcases hn1 with h | h
      · exfalso; linarith [not_lt.mp h]
      · exact Or.inl (Or.inr ⟨le_antisymm hp1.2 (not_lt.mp h), hp0⟩)
private lemma ky1 {x : Plane} (hx : x 0 = 0) :
    x ∉ ({!₂[(-1:ℝ), 0], !₂[(1:ℝ), 0]} : Set Plane) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro (h | h) <;>
    (have hc := congrArg (fun w : Plane => w 0) h; simp only [hx] at hc; norm_num at hc)
private lemma rY4 {tw u : ℝ} (htw : 0 ≤ tw) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    tw * u ∈ Icc (0:ℝ) tw := by
  rw [mem_Icc]
  refine ⟨mul_nonneg htw h0, ?_⟩
  calc tw * u ≤ tw * 1 := mul_le_mul_of_nonneg_left h1 htw
    _ = tw := mul_one tw
private lemma ky2 {x y : Plane} (hx0 : x 0 = 0) (hy0 : y 0 = 0) (hxy : x 1 ≤ y 1) :
    ∃ g : ℝ → Plane, Qc g (Icc (-1:ℝ) 1) ∧ g (-1) = x ∧ g 1 = y ∧
      (∀ t, g t 0 = 0) ∧ ∀ t ∈ Icc (-1:ℝ) 1, g t 1 ∈ Icc (x 1) (y 1) := by
  refine ⟨fun t => x + ((t + 1) / 2) • (y - x),
    (by fun_prop : Continuous fun t : ℝ => x + ((t + 1) / 2) • (y - x)).continuousOn,
    by show x + (((-1:ℝ) + 1) / 2) • (y - x) = x; module,
    by show x + (((1:ℝ) + 1) / 2) • (y - x) = y; module,
    fun t => by simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, hx0, hy0], ?_⟩
  intro t ht; rw [mem_Icc] at ht ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  have h0 : (0:ℝ) ≤ (t + 1) / 2 := by linarith [ht.1]
  have h1 : (t + 1) / 2 ≤ 1 := by linarith [ht.2]
  have hd : (0:ℝ) ≤ y 1 - x 1 := by linarith
  constructor
  · linarith [mul_nonneg h0 hd]
  · linarith [mul_le_mul_of_nonneg_right h1 hd]
private lemma adBp :
    IsBounded {w : Plane | w 0 ∈ Icc (-1:ℝ) 1 ∧ w 1 ∈ Icc (-2:ℝ) 2} := by
  apply (Metric.isBounded_closedBall (x := (0:Plane)) (r := 3)).subset
  intro z hz
  rw [Metric.mem_closedBall]
  have hz1 := hz.1; have hz2 := hz.2; rw [mem_Icc] at hz1 hz2
  have hsq : dist z (0:Plane) ^ 2 ≤ 9 := by
    rw [nuw, show (0:Plane) 0 = 0 from by simp, show (0:Plane) 1 = 0 from by simp]
    nlinarith [hz1.1, hz1.2, hz2.1, hz2.2]
  nlinarith [dist_nonneg (x := z) (y := (0:Plane)), hsq]
private lemma adBq :
    IsOpen {w : Plane | w 0 ∈ Ioo (-1:ℝ) 1 ∧ w 1 ∈ Ioo (-2:ℝ) 2} := by
  have hEq : {w : Plane | w 0 ∈ Ioo (-1:ℝ) 1 ∧ w 1 ∈ Ioo (-2:ℝ) 2}
      = (fun w : Plane => w 0) ⁻¹' Ioo (-1:ℝ) 1 ∩ (fun w : Plane => w 1) ⁻¹' Ioo (-2:ℝ) 2 := by
    ext w; simp only [mem_setOf_eq, mem_inter_iff, mem_preimage]
  rw [hEq]
  exact (isOpen_Ioo.preimage (by fun_prop)).inter (isOpen_Ioo.preimage (by fun_prop))
private lemma adBr :
    IsClosed {w : Plane | w 0 ∈ Icc (-1:ℝ) 1 ∧ w 1 ∈ Icc (-2:ℝ) 2} := by
  have hEq : {w : Plane | w 0 ∈ Icc (-1:ℝ) 1 ∧ w 1 ∈ Icc (-2:ℝ) 2}
      = (fun w : Plane => w 0) ⁻¹' Icc (-1:ℝ) 1 ∩ (fun w : Plane => w 1) ⁻¹' Icc (-2:ℝ) 2 := by
    ext w; simp only [mem_setOf_eq, mem_inter_iff, mem_preimage]
  rw [hEq]
  exact (isClosed_Icc.preimage (by fun_prop)).inter (isClosed_Icc.preimage (by fun_prop))
private lemma adBs {r : sphere (0 : Plane) 1 → Plane}
    (hm : (!₂[(-1:ℝ), 0] : Plane) ∈ range r) (hp : (!₂[(1:ℝ), 0] : Plane) ∈ range r)
    {x : Plane} (rY5 : x 0 ∈ Icc (-1:ℝ) 1)
    (xQ : ¬(x 0 ∈ Ioo (-1:ℝ) 1 ∧ x 1 ∈ Ioo (-2:ℝ) 2))
    (hx1 : x 1 = 0) : x ∈ range r := by
  have rY6 : x 0 ∉ Ioo (-1:ℝ) 1 := fun hIoo =>
    xQ ⟨hIoo, by rw [hx1, mem_Ioo]; constructor <;> norm_num⟩
  rw [mem_Ioo, not_and_or] at rY6
  rcases rY6 with h | h
  · have hx : x 0 = -1 := le_antisymm (not_lt.mp h) rY5.1
    rw [show x = !₂[(-1:ℝ), 0] from by ext i; fin_cases i <;> simp [hx, hx1]]; exact hm
  · have hx : x 0 = 1 := le_antisymm rY5.2 (not_lt.mp h)
    rw [show x = !₂[(1:ℝ), 0] from by ext i; fin_cases i <;> simp [hx, hx1]]; exact hp
private lemma adBt (hbr : diR)
    {r : sphere (0 : Plane) 1 → Plane}
    (hm : (!₂[(-1:ℝ), 0] : Plane) ∈ range r) (hp : (!₂[(1:ℝ), 0] : Plane) ∈ range r)
    (acH : ∀ z ∈ range r, ∀ w ∈ range r, dist z w ≤ 2)
    {J_n J_s : Set Plane} (b8q : J_n ⊆ range r) (cdQ : J_s ⊆ range r)
    (aDG : J_n ∩ J_s = ({!₂[(-1:ℝ), 0], !₂[(1:ℝ), 0]} : Set Plane))
    (eFw : Qb (J_n \ ({!₂[(-1:ℝ), 0], !₂[(1:ℝ), 0]} : Set Plane)))
    (fz5 : Ql J_s (!₂[(-1:ℝ), 0]) (!₂[(1:ℝ), 0]))
    {l m p z₀ : Plane}
    (cNp : l ∈ J_n) (hl0 : l 0 = 0) (hlmax : ∀ w ∈ range r, w 0 = 0 → w 1 ≤ l 1)
    (cxC : m ∈ J_n) (hm0 : m 0 = 0)
    (dK2 : p ∈ J_s) (diI : ∀ w ∈ J_s, w 0 = 0 → w 1 ≤ m 1 → w 1 ≤ p 1)
    (dK3 : z₀ 0 = 0) (ek3 : p 1 < z₀ 1) (dK4 : z₀ 1 < m 1)
    {α : ℝ → Plane} {tw : ℝ}
    (gg7 : Qd α) (hα0 : α 0 = z₀) (nuX : 0 ≤ tw)
    (hαE : ∀ u ∈ Icc (0:ℝ) tw, α u 0 ∈ Icc (-1:ℝ) 1 ∧ α u 1 ∈ Icc (-2:ℝ) 2)
    (nuY : ∀ u : ℝ, α u ∉ range r)
    (nuZ : α tw 0 ∈ Icc (-1:ℝ) 1) (nu1 : α tw 1 ∈ Icc (-2:ℝ) 2)
    (hwO : ¬(α tw 0 ∈ Ioo (-1:ℝ) 1 ∧ α tw 1 ∈ Ioo (-2:ℝ) 2))
    (dbE : α tw 1 < 0) : False := by
  have cjM := g1Z hm hp acH
  have cjv := ky1 hm0
  have cxW := ky1 hl0
  have i78 : l 1 ∈ Icc (-2:ℝ) 2 := (cjM (b8q cNp)).2
  have fz6 : m 1 ∈ Icc (-2:ℝ) 2 := (cjM (b8q cxC)).2
  have fz7 : p 1 ∈ Icc (-2:ℝ) 2 := (cjM (cdQ dK2)).2
  have rY7 : (-2:ℝ) ≤ z₀ 1 := le_of_lt (lt_of_le_of_lt fz7.1 ek3)
  have hs1 : (!₂[(0:ℝ), -2] : Plane) 1 = -2 := by simp
  have hn1 : (!₂[(0:ℝ), 2] : Plane) 1 = 2 := by simp
  obtain ⟨Glo, adBv, adBw, adBx, adBy, adBz⟩ :=
    adBg hm hp acH
  have adBA : α tw ∈ Glo := adBz (α tw) nuZ nu1 hwO dbE
  obtain ⟨g1, nu2, nu3, nu4, rY8⟩ :=
    eFv (adBv.joinedIn (!₂[(0:ℝ), -2]) adBw (α tw) adBA)
  set g2 : ℝ → Plane := fun t => α (tw * (1 - t) / 2) with afDY
  have nu5 : Qc g2 (Icc (-1:ℝ) 1) :=
    (gg7.comp (by fun_prop : Continuous fun t : ℝ => tw * (1 - t) / 2)).continuousOn
  have nu6 : g2 (-1) = α tw := by show α (tw * (1 - (-1)) / 2) = α tw; congr 1; ring
  have nu7 : g2 1 = z₀ := by
    show α (tw * (1 - 1) / 2) = z₀; rw [show tw * (1 - 1) / 2 = (0:ℝ) from by ring, hα0]
  have adBB : ∀ t ∈ Icc (-1:ℝ) 1, tw * (1 - t) / 2 ∈ Icc (0:ℝ) tw := by
    intro t ht; rw [mem_Icc] at ht
    rw [mul_div_assoc]
    exact rY4 nuX (by linarith [ht.2]) (by linarith [ht.1])
  obtain ⟨g3, nu8, nu9, nva, i79, i8a⟩ := ky2 dK3 hm0 dK4.le
  have adBC : ∀ t ∈ Icc (-1:ℝ) 1, g3 t ∉ J_s := by
    intro t ht hJs
    have hy := i8a t ht; rw [mem_Icc] at hy
    have := diI (g3 t) hJs (i79 t) hy.2
    linarith [hy.1, ek3]
  obtain ⟨g4, nvb, nvc, nvd, rY9⟩ :=
    eFv (eFw.joinedIn m ⟨cxC, cjv⟩ l ⟨cNp, cxW⟩)
  have adBD : ∀ t ∈ Icc (-1:ℝ) 1, g4 t ∉ J_s := by
    intro t ht hJs
    have hg4 := rY9 t ht
    have hmem : g4 t ∈ J_n ∩ J_s := ⟨hg4.1, hJs⟩
    rw [aDG] at hmem; exact hg4.2 hmem
  obtain ⟨g5, nve, nvf, nvg, nvh, rZa⟩ :=
    ky2 hl0 (show (!₂[(0:ℝ), 2] : Plane) 0 = 0 from by simp) (by rw [hn1]; exact i78.2)
  have adBE : ∀ t ∈ Icc (-1:ℝ) 1, g5 t ∉ J_s := by
    intro t ht hJs
    have hy := rZa t ht; rw [mem_Icc] at hy
    have hle := hlmax (g5 t) (cdQ hJs) (nvh t)
    have heq : g5 t 1 = l 1 := le_antisymm hle hy.1
    have hgl : g5 t = l := by ext i; fin_cases i <;> simp [nvh t, hl0, heq]
    rw [hgl] at hJs
    have hmem : l ∈ J_n ∩ J_s := ⟨cNp, hJs⟩
    rw [aDG] at hmem; exact cxW hmem
  obtain ⟨V, cZq, hVa, hVb, hVmem⟩ :=
    nuI nu2 nu5 nu8 nvb nve
      (by rw [nu4, nu6]) (by rw [nu7, nu9]) (by rw [nva, nvc]) (by rw [nvd, nvf])
  have nvi : V (-1) 1 = -2 := by rw [hVa, nu3]; exact hs1
  have nvj : V 1 1 = 2 := by rw [hVb, nvg]; exact hn1
  have hVE : ∀ t ∈ Icc (-1:ℝ) 1, V t 0 ∈ Icc (-1:ℝ) 1 ∧ V t 1 ∈ Icc (-2:ℝ) 2 := by
    intro t ht
    rcases hVmem t ht with ((((h | h) | h) | h) | h)
    · obtain ⟨u, hu, hue⟩ := h; rw [← hue]; exact adBx (rY8 u hu)
    · obtain ⟨u, hu, hue⟩ := h; rw [← hue]; exact hαE _ (adBB u hu)
    · obtain ⟨u, hu, hue⟩ := h; rw [← hue]
      have hy := i8a u hu; rw [mem_Icc] at hy
      exact ⟨by rw [i79 u, mem_Icc]; constructor <;> norm_num,
        mem_Icc.2 ⟨le_trans rY7 hy.1, le_trans hy.2 fz6.2⟩⟩
    · obtain ⟨u, hu, hue⟩ := h; rw [← hue]; exact cjM (b8q (rY9 u hu).1)
    · obtain ⟨u, hu, hue⟩ := h; rw [← hue]
      have hy := rZa u hu; rw [mem_Icc] at hy
      exact ⟨by rw [nvh u, mem_Icc]; constructor <;> norm_num,
        mem_Icc.2 ⟨le_trans i78.1 hy.1, hy.2⟩⟩
  have nvk : ∀ t ∈ Icc (-1:ℝ) 1, V t ∉ J_s := by
    intro t ht hJs
    rcases hVmem t ht with ((((h | h) | h) | h) | h)
    · obtain ⟨u, hu, hue⟩ := h; rw [← hue] at hJs
      exact adBy (g1 u) (rY8 u hu) (cdQ hJs)
    · obtain ⟨u, hu, hue⟩ := h; rw [← hue] at hJs
      exact nuY (tw * (1 - u) / 2) (cdQ hJs)
    · obtain ⟨u, hu, hue⟩ := h; rw [← hue] at hJs; exact adBC u hu hJs
    · obtain ⟨u, hu, hue⟩ := h; rw [← hue] at hJs; exact adBD u hu hJs
    · obtain ⟨u, hu, hue⟩ := h; rw [← hue] at hJs; exact adBE u hu hJs
  have nuL : J_s ⊆ {w : Plane | w 0 ∈ Icc (-1:ℝ) 1 ∧ w 1 ∈ Icc (-2:ℝ) 2} :=
    fun w hw => cjM (cdQ hw)
  obtain ⟨t, ht, htJs⟩ := nuF hbr nuL fz5 cZq hVE nvi nvj
  exact nvk t ht htJs
private lemma adBG (hbr : diR)
    {r : sphere (0 : Plane) 1 → Plane}
    (hm : (!₂[(-1:ℝ), 0] : Plane) ∈ range r) (hp : (!₂[(1:ℝ), 0] : Plane) ∈ range r)
    (acH : ∀ z ∈ range r, ∀ w ∈ range r, dist z w ≤ 2)
    {J_n J_s : Set Plane} (b8q : J_n ⊆ range r) (cdQ : J_s ⊆ range r)
    (aDG : J_n ∩ J_s = ({!₂[(-1:ℝ), 0], !₂[(1:ℝ), 0]} : Set Plane))
    (gg5 : Qb (J_s \ ({!₂[(-1:ℝ), 0], !₂[(1:ℝ), 0]} : Set Plane)))
    (g10 : Ql J_n (!₂[(-1:ℝ), 0]) (!₂[(1:ℝ), 0]))
    {m p q z₀ : Plane}
    (cxC : m ∈ J_n) (_hm0 : m 0 = 0) (cuH : ∀ w ∈ J_n, w 0 = 0 → m 1 ≤ w 1)
    (dK2 : p ∈ J_s) (hp0 : p 0 = 0)
    (gg8 : q ∈ J_s) (hq0 : q 0 = 0) (hqm : q 1 < m 1)
    (dK3 : z₀ 0 = 0) (ek3 : p 1 < z₀ 1) (dK4 : z₀ 1 < m 1)
    {α : ℝ → Plane} {tw : ℝ}
    (gg7 : Qd α) (hα0 : α 0 = z₀) (nuX : 0 ≤ tw)
    (hαE : ∀ u ∈ Icc (0:ℝ) tw, α u 0 ∈ Icc (-1:ℝ) 1 ∧ α u 1 ∈ Icc (-2:ℝ) 2)
    (nuY : ∀ u : ℝ, α u ∉ range r)
    (nuZ : α tw 0 ∈ Icc (-1:ℝ) 1) (nu1 : α tw 1 ∈ Icc (-2:ℝ) 2)
    (hwO : ¬(α tw 0 ∈ Ioo (-1:ℝ) 1 ∧ α tw 1 ∈ Ioo (-2:ℝ) 2))
    (ar3 : 0 < α tw 1) : False := by
  have cjM := g1Z hm hp acH
  have nvl := ky1 hq0
  have hpab := ky1 hp0
  have i8b : q 1 ∈ Icc (-2:ℝ) 2 := (cjM (cdQ gg8)).2
  have fz7 : p 1 ∈ Icc (-2:ℝ) 2 := (cjM (cdQ dK2)).2
  have fz6 : m 1 ∈ Icc (-2:ℝ) 2 := (cjM (b8q cxC)).2
  have rZb : z₀ 1 ≤ 2 := le_of_lt (lt_of_lt_of_le dK4 fz6.2)
  have hs1 : (!₂[(0:ℝ), -2] : Plane) 1 = -2 := by simp
  have hn1 : (!₂[(0:ℝ), 2] : Plane) 1 = 2 := by simp
  obtain ⟨Gup, adBI, adBJ, adBK, adBL, adBM⟩ :=
    adBl hm hp acH
  have adBN : α tw ∈ Gup := adBM (α tw) nuZ nu1 hwO ar3
  obtain ⟨g1, nu2, nu3, nu4, rZc, rZd⟩ :=
    ky2 (show (!₂[(0:ℝ), -2] : Plane) 0 = 0 from by simp) hq0 (by rw [hs1]; exact i8b.1)
  have adBO : ∀ t ∈ Icc (-1:ℝ) 1, g1 t ∉ J_n := by
    intro t ht hJn
    have hy := rZd t ht; rw [mem_Icc] at hy
    have := cuH (g1 t) hJn (rZc t)
    linarith [hy.2, hqm]
  obtain ⟨g2, nu5, nu6, nu7, rZe⟩ :=
    eFv (gg5.joinedIn q ⟨gg8, nvl⟩ p ⟨dK2, hpab⟩)
  have adBP : ∀ t ∈ Icc (-1:ℝ) 1, g2 t ∉ J_n := by
    intro t ht hJn
    have hg2' := rZe t ht
    have hmem : g2 t ∈ J_n ∩ J_s := ⟨hJn, hg2'.1⟩
    rw [aDG] at hmem; exact hg2'.2 hmem
  obtain ⟨g3, nu8, nu9, nva, i79, i8a⟩ := ky2 hp0 dK3 ek3.le
  have adBQ : ∀ t ∈ Icc (-1:ℝ) 1, g3 t ∉ J_n := by
    intro t ht hJn
    have hy := i8a t ht; rw [mem_Icc] at hy
    have := cuH (g3 t) hJn (i79 t)
    linarith [hy.2, dK4]
  set g4 : ℝ → Plane := fun t => α (tw * (t + 1) / 2) with afDZ
  have nvb : Qc g4 (Icc (-1:ℝ) 1) :=
    (gg7.comp (by fun_prop : Continuous fun t : ℝ => tw * (t + 1) / 2)).continuousOn
  have nvc : g4 (-1) = z₀ := by
    show α (tw * ((-1) + 1) / 2) = z₀; rw [show tw * ((-1) + 1) / 2 = (0:ℝ) from by ring, hα0]
  have nvd : g4 1 = α tw := by show α (tw * (1 + 1) / 2) = α tw; congr 1; ring
  have adBR : ∀ t ∈ Icc (-1:ℝ) 1, tw * (t + 1) / 2 ∈ Icc (0:ℝ) tw := by
    intro t ht; rw [mem_Icc] at ht
    rw [mul_div_assoc]
    exact rY4 nuX (by linarith [ht.1]) (by linarith [ht.2])
  obtain ⟨g5, nve, nvf, nvg, rZf⟩ :=
    eFv (adBI.joinedIn (α tw) adBN (!₂[(0:ℝ), 2]) adBJ)
  have adBS : ∀ t ∈ Icc (-1:ℝ) 1, g5 t ∉ J_n := by
    intro t ht hJn; exact adBL (g5 t) (rZf t ht) (b8q hJn)
  obtain ⟨V, cZq, hVa, hVb, hVmem⟩ :=
    nuI nu2 nu5 nu8 nvb nve
      (by rw [nu4, nu6]) (by rw [nu7, nu9]) (by rw [nva, nvc]) (by rw [nvd, nvf])
  have nvi : V (-1) 1 = -2 := by rw [hVa, nu3]; exact hs1
  have nvj : V 1 1 = 2 := by rw [hVb, nvg]; exact hn1
  have hVE : ∀ t ∈ Icc (-1:ℝ) 1, V t 0 ∈ Icc (-1:ℝ) 1 ∧ V t 1 ∈ Icc (-2:ℝ) 2 := by
    intro t ht
    rcases hVmem t ht with ((((h | h) | h) | h) | h)
    · obtain ⟨u, hu, hue⟩ := h; rw [← hue]
      have hy := rZd u hu; rw [mem_Icc] at hy
      exact ⟨by rw [rZc u, mem_Icc]; constructor <;> norm_num,
        mem_Icc.2 ⟨hy.1, le_trans hy.2 i8b.2⟩⟩
    · obtain ⟨u, hu, hue⟩ := h; rw [← hue]; exact cjM (cdQ (rZe u hu).1)
    · obtain ⟨u, hu, hue⟩ := h; rw [← hue]
      have hy := i8a u hu; rw [mem_Icc] at hy
      exact ⟨by rw [i79 u, mem_Icc]; constructor <;> norm_num,
        mem_Icc.2 ⟨le_trans fz7.1 hy.1, le_trans hy.2 rZb⟩⟩
    · obtain ⟨u, hu, hue⟩ := h; rw [← hue]; exact hαE _ (adBR u hu)
    · obtain ⟨u, hu, hue⟩ := h; rw [← hue]; exact adBK (rZf u hu)
  have nvk : ∀ t ∈ Icc (-1:ℝ) 1, V t ∉ J_n := by
    intro t ht hJn
    rcases hVmem t ht with ((((h | h) | h) | h) | h)
    · obtain ⟨u, hu, hue⟩ := h; rw [← hue] at hJn; exact adBO u hu hJn
    · obtain ⟨u, hu, hue⟩ := h; rw [← hue] at hJn; exact adBP u hu hJn
    · obtain ⟨u, hu, hue⟩ := h; rw [← hue] at hJn; exact adBQ u hu hJn
    · obtain ⟨u, hu, hue⟩ := h; rw [← hue] at hJn
      exact nuY (tw * (u + 1) / 2) (b8q hJn)
    · obtain ⟨u, hu, hue⟩ := h; rw [← hue] at hJn; exact adBS u hu hJn
  have adBT : J_n ⊆ {w : Plane | w 0 ∈ Icc (-1:ℝ) 1 ∧ w 1 ∈ Icc (-2:ℝ) 2} :=
    fun w hw => cjM (b8q hw)
  obtain ⟨t, ht, htJn⟩ := nuF hbr adBT g10 cZq hVE nvi nvj
  exact nvk t ht htJn
theorem adBV (hbr : diR)
    {r : sphere (0 : Plane) 1 → Plane} (hcont : Qd r) (hinj : Injective r)
    (hm : (!₂[(-1:ℝ), 0] : Plane) ∈ range r) (hp : (!₂[(1:ℝ), 0] : Plane) ∈ range r)
    (acH : ∀ z ∈ range r, ∀ w ∈ range r, dist z w ≤ 2) :
    ∃ x ∈ (range r)ᶜ, IsBounded (connectedComponentIn (range r)ᶜ x) := by
  classical
  obtain ⟨J_n, J_s, l, m, p, q, z₀, hUnion, aDG, eFw,
    ⟨cNp, hl0, hlmax⟩, ⟨cxC, hm0, cuH⟩, ⟨dK2, hp0, hpm, diI⟩,
    ⟨gg8, hq0, aKC⟩, i8c, hml, hqp, hpz₀, hz₀m,
    gg5, g10, fz5⟩ := rYX hbr hcont hinj hm hp acH
  have b8q : J_n ⊆ range r := hUnion ▸ subset_union_left
  have cdQ : J_s ⊆ range r := hUnion ▸ subset_union_right
  have cjM := g1Z hm hp acH
  have dK3 : z₀ 0 = 0 := by rw [i8c]; simp
  have gg9 : z₀ 1 = (m 1 + p 1) / 2 := by rw [i8c]; simp
  have fz6 : m 1 ∈ Icc (-2:ℝ) 2 := (cjM (b8q cxC)).2
  have fz7 : p 1 ∈ Icc (-2:ℝ) 2 := (cjM (cdQ dK2)).2
  have eFx : p 1 < m 1 := by
    rcases lt_or_eq_of_le hpm with h | h
    · exact h
    · exfalso
      have nvm : p = m := by ext i; fin_cases i <;> simp [hp0, hm0, h]
      have hmem : m ∈ J_n ∩ J_s := ⟨cxC, nvm ▸ dK2⟩
      rw [aDG] at hmem
      rcases hmem with h' | h' <;>
        (have hc := congrArg (fun x : Plane => x 0) h'; simp only [hm0] at hc; norm_num at hc)
  have hqm : q 1 < m 1 := lt_of_le_of_lt hqp eFx
  have ek3 : p 1 < z₀ 1 := by rw [gg9]; linarith
  have dK4 : z₀ 1 < m 1 := by rw [gg9]; linarith
  have g13 : z₀ ∈ (range r)ᶜ := by
    intro i8d
    rw [← hUnion] at i8d
    rcases i8d with hJn | hJs
    · exact absurd (cuH z₀ hJn dK3) (not_le.2 dK4)
    · exact absurd (diI z₀ hJs dK3 dK4.le) (not_le.2 ek3)
  refine ⟨z₀, g13, ?_⟩
  set E : Set Plane := {p : Plane | p 0 ∈ Icc (-1:ℝ) 1 ∧ p 1 ∈ Icc (-2:ℝ) 2} with i7Z
  set O : Set Plane := {p : Plane | p 0 ∈ Ioo (-1:ℝ) 1 ∧ p 1 ∈ Ioo (-2:ℝ) 2} with adBY
  have adBZ : IsBounded E := by rw [i7Z]; exact adBp
  have bvf : IsOpen O := by rw [adBY]; exact adBq
  have dG5 : IsClosed E := by rw [i7Z]; exact adBr
  have hOE : O ⊆ E := fun w hw => ⟨Ioo_subset_Icc_self hw.1, Ioo_subset_Icc_self hw.2⟩
  have hz₀O : z₀ ∈ O := by
    refine ⟨?_, ?_⟩
    · rw [mem_Ioo, dK3]; constructor <;> norm_num
    · rw [mem_Ioo, gg9]; exact ⟨by linarith [fz7.1, eFx], by linarith [fz6.2, eFx]⟩
  by_contra adB1
  set U : Set Plane := connectedComponentIn (range r)ᶜ z₀ with hUeq
  have hUsub : U ⊆ (range r)ᶜ := connectedComponentIn_subset _ _
  have rZg : z₀ ∈ U := mem_connectedComponentIn g13
  have iVO : Qb U := kyQ r hcont g13
  have adB2 : ¬ U ⊆ E := fun h => adB1 (adBZ.subset h)
  obtain ⟨y, hyU, hyE⟩ := Set.not_subset.mp adB2
  have gha : Ql U z₀ y := iVO.joinedIn z₀ rZg y hyU
  set α : ℝ → Plane := fun t => gha.somePath (Set.projIcc (0:ℝ) 1 (by norm_num) t) with afD0
  have gg7 : Qd α := gha.somePath.continuous.comp continuous_projIcc
  have hα0 : α 0 = z₀ := by
    show gha.somePath _ = z₀
    rw [show Set.projIcc (0:ℝ) 1 (by norm_num) 0 = 0 from Subtype.ext (by rw [Set.coe_projIcc]; norm_num)]
    exact gha.somePath.source
  have hα1 : α 1 = y := by
    show gha.somePath _ = y
    rw [show Set.projIcc (0:ℝ) 1 (by norm_num) 1 = 1 from Subtype.ext (by rw [Set.coe_projIcc]; norm_num)]
    exact gha.somePath.target
  have hαU : ∀ t : ℝ, α t ∈ U := fun t => gha.somePath_mem _
  obtain ⟨tw, htw, hwC, hwO, hbelow⟩ :=
    adBc bvf dG5 hOE gg7.continuousOn (by rw [hα0]; exact hz₀O)
      (by rw [hα1]; exact hyE)
  have hαE : ∀ u ∈ Icc (0:ℝ) tw, α u ∈ E := by
    intro u hu
    rcases eq_or_lt_of_le hu.2 with h | h
    · rw [h]; exact hwC
    · exact hOE (hbelow u ⟨hu.1, h⟩)
  have hwnr : α tw ∉ range r := hUsub (hαU tw)
  have adB4 : α tw 1 ≠ 0 := fun hzero =>
    hwnr (adBs hm hp hwC.1 hwO hzero)
  rcases lt_or_gt_of_ne adB4 with dbE | ar3
  · exact adBt hbr hm hp acH b8q cdQ aDG eFw fz5
      cNp hl0 hlmax cxC hm0 dK2 diI dK3 ek3 dK4
      gg7 hα0 htw.1.le (fun u hu => hαE u hu) (fun u => hUsub (hαU u))
      hwC.1 hwC.2 hwO dbE
  · exact adBG hbr hm hp acH b8q cdQ aDG gg5 g10
      cxC hm0 cuH dK2 hp0 gg8 hq0 hqm dK3 ek3 dK4
      gg7 hα0 htw.1.le (fun u hu => hαE u hu) (fun u => hUsub (hαU u))
      hwC.1 hwC.2 hwO ar3
theorem adzn (hbr : diR)
    {r : sphere (0 : Plane) 1 → Plane} (hcont : Qd r) (hinj : Injective r) :
    ∃ x ∈ (range r)ᶜ, IsBounded (connectedComponentIn (range r)ᶜ x) := by
  obtain ⟨a, ha, b, hb, acH, hab⟩ := rYz hcont hinj
  obtain ⟨T, jg, hTa, hTb⟩ := rYA hab
  have akF : 0 < dist a b := dist_pos.mpr hab
  have hcpos : (0:ℝ) < 2 / dist a b := by positivity
  set r' : sphere (0 : Plane) 1 → Plane := fun p => T (r p) with hr'
  have nvn : Qd r' := T.continuous.comp hcont
  have nvo : Injective r' := T.injective.comp hinj
  have hrange : range r' = T '' range r := by
    rw [hr', show (fun p => T (r p)) = (T : Plane → Plane) ∘ r from rfl, Set.range_comp]
  have hm' : (!₂[(-1:ℝ), 0] : Plane) ∈ range r' := by
    rw [hrange, ← hTa]; exact mem_image_of_mem _ ha
  have hp' : (!₂[(1:ℝ), 0] : Plane) ∈ range r' := by
    rw [hrange, ← hTb]; exact mem_image_of_mem _ hb
  have dL3 : ∀ z ∈ range r', ∀ w ∈ range r', dist z w ≤ 2 := by
    rw [hrange]
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
    rw [jg]
    calc 2 / dist a b * dist z w
        ≤ 2 / dist a b * dist a b := by
          exact mul_le_mul_of_nonneg_left (acH z hz w hw) hcpos.le
      _ = 2 := by field_simp
  obtain ⟨x, hx, hxb⟩ := adBV hbr nvn nvo hm' hp' dL3
  rw [hrange] at hx hxb
  have himg : (T '' range r)ᶜ = T '' (range r)ᶜ :=
    (Set.image_compl_eq (f := (T : Plane → Plane)) T.bijective).symm
  rw [himg] at hx hxb
  obtain ⟨x₀, hx₀, rfl⟩ := hx
  refine ⟨x₀, hx₀, ?_⟩
  have hcc : connectedComponentIn ((T : Plane → Plane) '' (range r)ᶜ) (T x₀)
      = T '' connectedComponentIn (range r)ᶜ x₀ :=
    (T.image_connectedComponentIn hx₀).symm
  rw [hcc] at hxb
  exact (nuv hcpos jg _).mp hxb
private lemma rZh (y : ℝ) : ‖(!₂[(0:ℝ), y] : Plane)‖ = |y| := by
  have e0 : (!₂[(0:ℝ), y] : Plane) 0 = 0 := by simp
  have e1 : (!₂[(0:ℝ), y] : Plane) 1 = y := by simp
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, e0, e1]
  simp [Real.sqrt_sq_eq_abs]
private lemma rZi (c : ℝ) :
    ¬ IsBounded {p : Plane | p 0 = 0 ∧ p 1 ∈ Ioi c} := by
  intro hb
  obtain ⟨M, hM⟩ := hb.subset_closedBall (0 : Plane)
  have hy1 : (!₂[(0:ℝ), |c| + |M| + 1] : Plane) 1 = |c| + |M| + 1 := by simp
  have hmem : (!₂[(0:ℝ), |c| + |M| + 1] : Plane) ∈ {p : Plane | p 0 = 0 ∧ p 1 ∈ Ioi c} := by
    refine ⟨by simp, ?_⟩
    rw [mem_Ioi, hy1]; linarith [le_abs_self c, abs_nonneg M]
  have hin := hM hmem
  rw [mem_closedBall_zero_iff, rZh, abs_of_nonneg (by positivity : (0:ℝ) ≤ |c| + |M| + 1)] at hin
  linarith [le_abs_self M, abs_nonneg c]
private lemma adB5 (c : ℝ) :
    ¬ IsBounded {p : Plane | p 0 = 0 ∧ p 1 ∈ Iio c} := by
  intro hb
  obtain ⟨M, hM⟩ := hb.subset_closedBall (0 : Plane)
  have hy1 : (!₂[(0:ℝ), -(|c| + |M| + 1)] : Plane) 1 = -(|c| + |M| + 1) := by simp
  have hmem : (!₂[(0:ℝ), -(|c| + |M| + 1)] : Plane) ∈ {p : Plane | p 0 = 0 ∧ p 1 ∈ Iio c} := by
    refine ⟨by simp, ?_⟩
    rw [mem_Iio, hy1]; linarith [neg_abs_le c, abs_nonneg M]
  have hin := hM hmem
  rw [mem_closedBall_zero_iff, rZh, abs_neg,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ |c| + |M| + 1)] at hin
  linarith [le_abs_self M, abs_nonneg c]
private lemma adB6 :
    IsPreconnected {v : Plane | ¬(v 0 ∈ Icc (-1:ℝ) 1 ∧ v 1 ∈ Icc (-2:ℝ) 2)} := by
  have cA : Convex ℝ {v : Plane | v 0 ∈ Iio (-1:ℝ)} :=
    (convex_Iio _).is_linear_preimage (EuclideanSpace.proj (0:Fin 2)).isLinear
  have cB : Convex ℝ {v : Plane | v 0 ∈ Ioi (1:ℝ)} :=
    (convex_Ioi _).is_linear_preimage (EuclideanSpace.proj (0:Fin 2)).isLinear
  have cC : Convex ℝ {v : Plane | v 1 ∈ Iio (-2:ℝ)} :=
    (convex_Iio _).is_linear_preimage (EuclideanSpace.proj (1:Fin 2)).isLinear
  have cD : Convex ℝ {v : Plane | v 1 ∈ Ioi (2:ℝ)} :=
    (convex_Ioi _).is_linear_preimage (EuclideanSpace.proj (1:Fin 2)).isLinear
  have adB7 : (!₂[(-2:ℝ), 3] : Plane) ∈ {v : Plane | v 0 ∈ Iio (-1:ℝ)} := by
    simp only [Set.mem_setOf_eq, mem_Iio]; norm_num
  have adB8 : (!₂[(-2:ℝ), 3] : Plane) ∈ {v : Plane | v 1 ∈ Ioi (2:ℝ)} := by
    simp only [Set.mem_setOf_eq, mem_Ioi]; norm_num
  have mB_D : (!₂[(2:ℝ), 3] : Plane) ∈ {v : Plane | v 1 ∈ Ioi (2:ℝ)} := by
    simp only [Set.mem_setOf_eq, mem_Ioi]; norm_num
  have mB_B : (!₂[(2:ℝ), 3] : Plane) ∈ {v : Plane | v 0 ∈ Ioi (1:ℝ)} := by
    simp only [Set.mem_setOf_eq, mem_Ioi]; norm_num
  have mC_B : (!₂[(2:ℝ), -3] : Plane) ∈ {v : Plane | v 0 ∈ Ioi (1:ℝ)} := by
    simp only [Set.mem_setOf_eq, mem_Ioi]; norm_num
  have mC_C : (!₂[(2:ℝ), -3] : Plane) ∈ {v : Plane | v 1 ∈ Iio (-2:ℝ)} := by
    simp only [Set.mem_setOf_eq, mem_Iio]; norm_num
  have hAD : IsPreconnected ({v : Plane | v 0 ∈ Iio (-1:ℝ)} ∪ {v : Plane | v 1 ∈ Ioi (2:ℝ)}) :=
    cA.isPreconnected.union _ adB7 adB8 cD.isPreconnected
  have hADB : IsPreconnected (({v : Plane | v 0 ∈ Iio (-1:ℝ)} ∪ {v : Plane | v 1 ∈ Ioi (2:ℝ)})
      ∪ {v : Plane | v 0 ∈ Ioi (1:ℝ)}) :=
    hAD.union _ (Or.inr mB_D) mB_B cB.isPreconnected
  have adCe : IsPreconnected ((({v : Plane | v 0 ∈ Iio (-1:ℝ)} ∪ {v : Plane | v 1 ∈ Ioi (2:ℝ)})
      ∪ {v : Plane | v 0 ∈ Ioi (1:ℝ)}) ∪ {v : Plane | v 1 ∈ Iio (-2:ℝ)}) :=
    hADB.union _ (Or.inr mC_B) mC_C cC.isPreconnected
  have hEq : {v : Plane | ¬(v 0 ∈ Icc (-1:ℝ) 1 ∧ v 1 ∈ Icc (-2:ℝ) 2)}
      = ((({v : Plane | v 0 ∈ Iio (-1:ℝ)} ∪ {v : Plane | v 1 ∈ Ioi (2:ℝ)})
      ∪ {v : Plane | v 0 ∈ Ioi (1:ℝ)}) ∪ {v : Plane | v 1 ∈ Iio (-2:ℝ)}) := by
    ext v
    simp only [mem_setOf_eq, mem_union, mem_Icc, mem_Iio, mem_Ioi, not_and_or, not_le]
    tauto
  rw [hEq]; exact adCe
private noncomputable def b8r (P Q : Plane) : ℝ → Plane := fun t => P + ((t + 1) / 2) • (Q - P)
private lemma i8e (P Q : Plane) : Continuous (b8r P Q) := by unfold b8r; fun_prop
private lemma i8f (P Q : Plane) : b8r P Q (-1) = P := by simp [b8r]
private lemma i8g (P Q : Plane) : b8r P Q 1 = Q := by simp [b8r]
private lemma dvW (P Q : Plane) (t : ℝ) (i : Fin 2) :
    b8r P Q t i = P i + ((t + 1) / 2) * (Q i - P i) := by
  simp only [b8r, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
private lemma adCf (P Q : Plane) {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) :
    dist (b8r P Q t) P ≤ dist Q P := by
  have hs : |(t + 1) / 2| ≤ 1 := by
    rw [mem_Icc] at ht; rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  have heq : dist (b8r P Q t) P = |(t + 1) / 2| * dist Q P := by
    rw [b8r, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
  rw [heq]
  calc |(t + 1) / 2| * dist Q P ≤ 1 * dist Q P :=
        mul_le_mul_of_nonneg_right hs dist_nonneg
    _ = dist Q P := one_mul _
private lemma adCg (P Q : Plane) {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) :
    dist (b8r P Q t) Q ≤ dist P Q := by
  have hs : |1 - (t + 1) / 2| ≤ 1 := by
    rw [mem_Icc] at ht; rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  have heq : dist (b8r P Q t) Q = |1 - (t + 1) / 2| * dist P Q := by
    rw [b8r, dist_eq_norm,
      show P + ((t + 1) / 2) • (Q - P) - Q = (1 - (t + 1) / 2) • (P - Q) from by module,
      norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
  rw [heq]
  calc |1 - (t + 1) / 2| * dist P Q ≤ 1 * dist P Q :=
        mul_le_mul_of_nonneg_right hs dist_nonneg
    _ = dist P Q := one_mul _
private lemma eFy {P Q : Plane} (i : Fin 2) {lo hi : ℝ}
    (hP : P i ∈ Icc lo hi) (hQ : Q i ∈ Icc lo hi) {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) :
    b8r P Q t i ∈ Icc lo hi := by
  rw [mem_Icc] at hP hQ ht
  rw [dvW, mem_Icc]
  have hs0 : (0:ℝ) ≤ (t + 1) / 2 := by linarith [ht.1]
  have hs1 : (t + 1) / 2 ≤ 1 := by linarith [ht.2]
  constructor
  · nlinarith [mul_nonneg hs0 (by linarith [hQ.1] : (0:ℝ) ≤ Q i - lo),
      mul_nonneg (by linarith [hs1] : (0:ℝ) ≤ 1 - (t + 1) / 2) (by linarith [hP.1] : (0:ℝ) ≤ P i - lo)]
  · nlinarith [mul_nonneg hs0 (by linarith [hQ.2] : (0:ℝ) ≤ hi - Q i),
      mul_nonneg (by linarith [hs1] : (0:ℝ) ≤ 1 - (t + 1) / 2) (by linarith [hP.2] : (0:ℝ) ≤ hi - P i)]
theorem adCh (hbr : diR)
    {r : sphere (0 : Plane) 1 → Plane} (hcont : Qd r) (hinj : Injective r)
    (hm : (!₂[(-1:ℝ), 0] : Plane) ∈ range r) (hp : (!₂[(1:ℝ), 0] : Plane) ∈ range r)
    (acH : ∀ z ∈ range r, ∀ w ∈ range r, dist z w ≤ 2) :
    ∀ x ∈ (range r)ᶜ, ∀ y ∈ (range r)ᶜ,
      IsBounded (connectedComponentIn (range r)ᶜ x) →
      IsBounded (connectedComponentIn (range r)ᶜ y) →
      connectedComponentIn (range r)ᶜ x = connectedComponentIn (range r)ᶜ y := by
  classical
  obtain ⟨J_n, J_s, l, m, p, q, z₀, hUnion, aDG, eFw,
    ⟨cNp, hl0, hlmax⟩, ⟨cxC, hm0, cuH⟩, ⟨dK2, hp0, hpm, diI⟩,
    ⟨gg8, hq0, aKC⟩, i8c, hml, hqp, hpz₀, hz₀m,
    gg5, g10, fz5⟩ := rYX hbr hcont hinj hm hp acH
  have b8q : J_n ⊆ range r := hUnion ▸ subset_union_left
  have cdQ : J_s ⊆ range r := hUnion ▸ subset_union_right
  have cjM := g1Z hm hp acH
  have ha0 : (!₂[(-1:ℝ), 0] : Plane) 0 = -1 := by simp
  have ha1 : (!₂[(-1:ℝ), 0] : Plane) 1 = 0 := by simp
  have hb0 : (!₂[(1:ℝ), 0] : Plane) 0 = 1 := by simp
  have hb1 : (!₂[(1:ℝ), 0] : Plane) 1 = 0 := by simp
  have hs0 : (!₂[(0:ℝ), -2] : Plane) 0 = 0 := by simp
  have hs1 : (!₂[(0:ℝ), -2] : Plane) 1 = -2 := by simp
  have hn0 : (!₂[(0:ℝ), 2] : Plane) 0 = 0 := by simp
  have hn1 : (!₂[(0:ℝ), 2] : Plane) 1 = 2 := by simp
  have dK3 : z₀ 0 = 0 := by rw [i8c]; simp
  have gg9 : z₀ 1 = (m 1 + p 1) / 2 := by rw [i8c]; simp
  have hmr : m ∈ range r := b8q cxC
  have hlr : l ∈ range r := b8q cNp
  have hpr : p ∈ range r := cdQ dK2
  have hqr : q ∈ range r := cdQ gg8
  have fz6 : m 1 ∈ Icc (-2:ℝ) 2 := (cjM hmr).2
  have i78 : l 1 ∈ Icc (-2:ℝ) 2 := (cjM hlr).2
  have fz7 : p 1 ∈ Icc (-2:ℝ) 2 := (cjM hpr).2
  have i8b : q 1 ∈ Icc (-2:ℝ) 2 := (cjM hqr).2
  have eFx : p 1 < m 1 := by
    rcases lt_or_eq_of_le hpm with h | h
    · exact h
    · exfalso
      have nvm : p = m := by ext i; fin_cases i <;> simp [hp0, hm0, h]
      have hmem : m ∈ J_n ∩ J_s := ⟨cxC, nvm ▸ dK2⟩
      rw [aDG] at hmem
      rcases hmem with h' | h' <;>
        (have hc := congrArg (fun x : Plane => x 0) h'; simp only [hm0] at hc; norm_num at hc)
  have hqm : q 1 < m 1 := lt_of_le_of_lt hqp eFx
  have ek3 : p 1 < z₀ 1 := by rw [gg9]; linarith
  have dK4 : z₀ 1 < m 1 := by rw [gg9]; linarith
  have rY7 : (-2:ℝ) ≤ z₀ 1 := le_of_lt (lt_of_le_of_lt fz7.1 ek3)
  have rZb : z₀ 1 ≤ 2 := le_of_lt (lt_of_lt_of_le dK4 fz6.2)
  have cjv : m ∉ ({!₂[(-1:ℝ), 0], !₂[(1:ℝ), 0]} : Set Plane) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h | h) <;>
      (have hc := congrArg (fun x : Plane => x 0) h; simp only [hm0] at hc; norm_num at hc)
  have cxW : l ∉ ({!₂[(-1:ℝ), 0], !₂[(1:ℝ), 0]} : Set Plane) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h | h) <;>
      (have hc := congrArg (fun x : Plane => x 0) h; simp only [hl0] at hc; norm_num at hc)
  have nvl : q ∉ ({!₂[(-1:ℝ), 0], !₂[(1:ℝ), 0]} : Set Plane) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h | h) <;>
      (have hc := congrArg (fun x : Plane => x 0) h; simp only [hq0] at hc; norm_num at hc)
  have hpab : p ∉ ({!₂[(-1:ℝ), 0], !₂[(1:ℝ), 0]} : Set Plane) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h | h) <;>
      (have hc := congrArg (fun x : Plane => x 0) h; simp only [hp0] at hc; norm_num at hc)
  have g13 : z₀ ∈ (range r)ᶜ := by
    intro i8d
    rw [← hUnion] at i8d
    rcases i8d with hJn | hJs
    · exact absurd (cuH z₀ hJn dK3) (not_le.2 dK4)
    · exact absurd (diI z₀ hJs dK3 dK4.le) (not_le.2 ek3)
  have g14 : (0:ℝ) ∈ Icc (-1:ℝ) 1 := by rw [mem_Icc]; norm_num
  have rZj : (0:ℝ) ∈ Icc (-2:ℝ) 2 := by rw [mem_Icc]; norm_num
  have adCi : (2:ℝ) ∈ Icc (-2:ℝ) 2 := by rw [mem_Icc]; norm_num
  have adCj : (-2:ℝ) ∈ Icc (-2:ℝ) 2 := by rw [mem_Icc]; norm_num
  have adCk : (-1:ℝ) ∈ Icc (-1:ℝ) 1 := by rw [mem_Icc]; norm_num
  have adCl : (1:ℝ) ∈ Icc (-1:ℝ) 1 := by rw [mem_Icc]; norm_num
  set U : Set Plane := connectedComponentIn (range r)ᶜ z₀ with kyT
  have hUsub : U ⊆ (range r)ᶜ := connectedComponentIn_subset _ _
  have rZg : z₀ ∈ U := mem_connectedComponentIn g13
  set E : Set Plane := {p : Plane | p 0 ∈ Icc (-1:ℝ) 1 ∧ p 1 ∈ Icc (-2:ℝ) 2} with i7Z
  set Mid : Set Plane := {v : Plane | v 0 = 0 ∧ v 1 ∈ Ioo (p 1) (m 1)} with afD1
  have adCm : Qb Mid :=
    gg6 0 ((convex_Ioo (p 1) (m 1)).isPathConnected (Set.nonempty_Ioo.mpr eFx))
  have adCn : Mid ⊆ (range r)ᶜ := by
    rintro v ⟨hv0, hv1⟩ hvr
    rw [← hUnion] at hvr
    rcases hvr with h | h
    · exact absurd (cuH v h hv0) (not_le.2 hv1.2)
    · exact absurd (diI v h hv0 hv1.2.le) (not_le.2 hv1.1)
  have adCo : z₀ ∈ Mid :=
    ⟨dK3, by rw [gg9]; exact ⟨by linarith [eFx], by linarith [eFx]⟩⟩
  have adCp : Mid ⊆ U :=
    adCm.isConnected.isPreconnected.subset_connectedComponentIn adCo adCn
  set nvp : Set Plane := {v : Plane | v 0 = 0 ∧ v 1 ∈ Ioi (l 1)} with afD2
  have adCq : Qb nvp :=
    gg6 0 ((convex_Ioi (l 1)).isPathConnected Set.nonempty_Ioi)
  have adCr : nvp ⊆ (range r)ᶜ := by
    rintro v ⟨hv0, hv1⟩ hvr; exact absurd (hlmax v hvr hv0) (not_le.2 hv1)
  set nvq : Set Plane := {v : Plane | v 0 = 0 ∧ v 1 ∈ Iio (q 1)} with afD3
  have adCs : Qb nvq :=
    gg6 0 ((convex_Iio (q 1)).isPathConnected Set.nonempty_Iio)
  have adCt : nvq ⊆ (range r)ᶜ := by
    rintro v ⟨hv0, hv1⟩ hvr
    rw [← hUnion] at hvr
    rcases hvr with h | h
    · exact absurd (le_trans (le_trans hqp hpm) (cuH v h hv0)) (not_le.2 hv1)
    · exact absurd (aKC v h hv0) (not_le.2 hv1)
  have KEY : ∀ w ∈ (range r)ᶜ, IsBounded (connectedComponentIn (range r)ᶜ w) →
      connectedComponentIn (range r)ᶜ w = U := by
    intro w hw hwb
    by_contra bxy
    set W : Set Plane := connectedComponentIn (range r)ᶜ w with eO8
    have hWsub : W ⊆ (range r)ᶜ := connectedComponentIn_subset _ _
    have hwW : w ∈ W := mem_connectedComponentIn hw
    have hWpc : Qb W := kyQ r hcont hw
    have adCv : Disjoint W U := by
      rw [Set.disjoint_left]
      intro v hvW hvU
      apply bxy
      rw [eO8, connectedComponentIn_eq (eO8 ▸ hvW), kyT]
      exact (connectedComponentIn_eq (kyT ▸ hvU)).symm
    have nvr : ∀ {v : Plane}, v ∈ W → connectedComponentIn (range r)ᶜ v = W := by
      intro v hvW; rw [eO8]; exact (connectedComponentIn_eq (eO8 ▸ hvW)).symm
    have adCw : ∀ v : Plane, v 0 = 0 → l 1 ≤ v 1 → v ∉ W := by
      intro v hv0 hvl hvW
      rcases eq_or_lt_of_le hvl with h | h
      · have biB : v = l := by ext i; fin_cases i <;> simp [hv0, hl0, h]
        exact hWsub hvW (by rw [biB]; exact hlr)
      · have h1 := adCq.isConnected.isPreconnected.subset_connectedComponentIn
          (show v ∈ nvp from ⟨hv0, h⟩) adCr
        exact rZi (l 1) (hwb.subset (nvr hvW ▸ h1))
    have adCx : ∀ v : Plane, v 0 = 0 → v 1 ≤ q 1 → v ∉ W := by
      intro v hv0 hvq hvW
      rcases eq_or_lt_of_le hvq with h | h
      · have biB : v = q := by ext i; fin_cases i <;> simp [hv0, hq0, h]
        exact hWsub hvW (by rw [biB]; exact hqr)
      · have h1 := adCs.isConnected.isPreconnected.subset_connectedComponentIn
          (show v ∈ nvq from ⟨hv0, h⟩) adCt
        exact adB5 (q 1) (hwb.subset (nvr hvW ▸ h1))
    have adCy : ∀ v : Plane, v 0 = 0 → p 1 ≤ v 1 → v 1 ≤ m 1 → v ∉ W := by
      intro v hv0 hvp hvm hvW
      rcases eq_or_lt_of_le hvp with h | h
      · have biB : v = p := by ext i; fin_cases i <;> simp [hv0, hp0, h]
        exact hWsub hvW (by rw [biB]; exact hpr)
      · rcases eq_or_lt_of_le hvm with h' | h'
        · have biB : v = m := by ext i; fin_cases i <;> simp [hv0, hm0, h']
          exact hWsub hvW (by rw [biB]; exact hmr)
        · exact (Set.disjoint_left.mp adCv hvW) (adCp ⟨hv0, ⟨h, h'⟩⟩)
    have hWE : W ⊆ E := by
      intro v hvW
      by_contra hvE
      rw [i7Z, Set.mem_setOf_eq] at hvE
      have hvEc : v ∈ {u : Plane | ¬(u 0 ∈ Icc (-1:ℝ) 1 ∧ u 1 ∈ Icc (-2:ℝ) 2)} := hvE
      have hEcc : {u : Plane | ¬(u 0 ∈ Icc (-1:ℝ) 1 ∧ u 1 ∈ Icc (-2:ℝ) 2)} ⊆ (range r)ᶜ :=
        fun u hu hur => hu (cjM hur)
      have h1 := adB6.subset_connectedComponentIn hvEc hEcc
      have hup : {p : Plane | p 0 = 0 ∧ p 1 ∈ Ioi (2:ℝ)}
          ⊆ {u : Plane | ¬(u 0 ∈ Icc (-1:ℝ) 1 ∧ u 1 ∈ Icc (-2:ℝ) 2)} := by
        rintro u ⟨_, hu1⟩ ⟨_, hu2⟩
        rw [mem_Icc] at hu2; rw [mem_Ioi] at hu1; linarith [hu2.2]
      exact rZi 2 (hwb.subset (subset_trans hup (nvr hvW ▸ h1)))
    have adCB : Qc (b8r (!₂[(0:ℝ), 2]) l) (Icc (-1:ℝ) 1) := (i8e _ _).continuousOn
    obtain ⟨lm, adCC, adCD, adCE, ky3⟩ :=
      eFv (eFw.joinedIn l ⟨cNp, cxW⟩ m ⟨cxC, cjv⟩)
    have adCF : Qc (b8r m p) (Icc (-1:ℝ) 1) := (i8e _ _).continuousOn
    obtain ⟨pq, adCG, adCH, adCI, ky4⟩ :=
      eFv (gg5.joinedIn p ⟨dK2, hpab⟩ q ⟨gg8, nvl⟩)
    have adCJ : Qc (b8r q (!₂[(0:ℝ), -2])) (Icc (-1:ℝ) 1) := (i8e _ _).continuousOn
    obtain ⟨β, jMl, hβa, hβb, gqA⟩ :=
      nuI adCB adCC adCF adCG adCJ
        (by rw [i8g, adCD]) (by rw [adCE, i8f]) (by rw [i8g, adCH])
        (by rw [adCI, i8f])
    have hβE : ∀ t ∈ Icc (-1:ℝ) 1, β t 0 ∈ Icc (-1:ℝ) 1 ∧ β t 1 ∈ Icc (-2:ℝ) 2 := by
      intro t ht
      rcases gqA t ht with ((((h | h) | h) | h) | h)
      · obtain ⟨u, hu, hue⟩ := h; rw [← hue]
        exact ⟨eFy 0 (by rw [hn0]; exact g14) (by rw [hl0]; exact g14) hu,
          eFy 1 (by rw [hn1]; exact adCi) i78 hu⟩
      · obtain ⟨u, hu, hue⟩ := h; rw [← hue]; exact cjM (b8q (ky3 u hu).1)
      · obtain ⟨u, hu, hue⟩ := h; rw [← hue]
        exact ⟨eFy 0 (by rw [hm0]; exact g14) (by rw [hp0]; exact g14) hu,
          eFy 1 fz6 fz7 hu⟩
      · obtain ⟨u, hu, hue⟩ := h; rw [← hue]; exact cjM (cdQ (ky4 u hu).1)
      · obtain ⟨u, hu, hue⟩ := h; rw [← hue]
        exact ⟨eFy 0 (by rw [hq0]; exact g14) (by rw [hs0]; exact g14) hu,
          eFy 1 i8b (by rw [hs1]; exact adCj) hu⟩
    have adCL : ∀ t ∈ Icc (-1:ℝ) 1, β t ∉ W := by
      intro t ht
      rcases gqA t ht with ((((h | h) | h) | h) | h)
      · obtain ⟨u, hu, hue⟩ := h; rw [← hue]
        refine adCw _ ?_ ?_
        · rw [dvW, hn0, hl0]; ring
        · rw [dvW, hn1]; rw [mem_Icc] at hu; nlinarith [hu.1, hu.2, i78.2]
      · obtain ⟨u, hu, hue⟩ := h; rw [← hue]
        exact fun hW => hWsub hW (b8q (ky3 u hu).1)
      · obtain ⟨u, hu, hue⟩ := h; rw [← hue]
        refine adCy _ ?_ ?_ ?_
        · rw [dvW, hm0, hp0]; ring
        · rw [dvW]; rw [mem_Icc] at hu; nlinarith [hu.1, hu.2, eFx.le]
        · rw [dvW]; rw [mem_Icc] at hu; nlinarith [hu.1, hu.2, eFx.le]
      · obtain ⟨u, hu, hue⟩ := h; rw [← hue]
        exact fun hW => hWsub hW (cdQ (ky4 u hu).1)
      · obtain ⟨u, hu, hue⟩ := h; rw [← hue]
        refine adCx _ ?_ ?_
        · rw [dvW, hq0, hs0]; ring
        · rw [dvW, hs1]; rw [mem_Icc] at hu; nlinarith [hu.1, hu.2, i8b.1]
    have rZl : frontier W = range r := by
      have hexists : ∃ y ∈ (range r)ᶜ,
          connectedComponentIn (range r)ᶜ y ≠ connectedComponentIn (range r)ᶜ w := by
        refine ⟨z₀, g13, ?_⟩
        rw [← kyT, ← eO8]; exact fun h => bxy h.symm
      have hcbe := nuo hbr hcont hinj hw hexists
      rwa [← eO8] at hcbe
    have adCN : (!₂[(-1:ℝ), 0] : Plane) ∈ frontier W := by rw [rZl]; exact hm
    have adCO : (!₂[(1:ℝ), 0] : Plane) ∈ frontier W := by rw [rZl]; exact hp
    have rZm : (!₂[(-1:ℝ), 0] : Plane) ∈ closure W := frontier_subset_closure adCN
    have rZn : (!₂[(1:ℝ), 0] : Plane) ∈ closure W := frontier_subset_closure adCO
    set ky5 : Set Plane := β '' Icc (-1:ℝ) 1 with afD4
    have rZo : IsClosed ky5 := (isCompact_Icc.image_of_continuousOn jMl).isClosed
    have adCP : (!₂[(-1:ℝ), 0] : Plane) ∉ ky5 := by
      rintro ⟨t, ht, hta⟩
      rcases gqA t ht with ((((h | h) | h) | h) | h)
      · obtain ⟨u, hu, hue⟩ := h
        have hcz : (!₂[(-1:ℝ), 0] : Plane) 0 = 0 := by rw [← hta, ← hue, dvW, hn0, hl0]; ring
        rw [ha0] at hcz; norm_num at hcz
      · obtain ⟨u, hu, hue⟩ := h
        exact (ky3 u hu).2 (by rw [hue, hta]; exact Set.mem_insert _ _)
      · obtain ⟨u, hu, hue⟩ := h
        have hcz : (!₂[(-1:ℝ), 0] : Plane) 0 = 0 := by rw [← hta, ← hue, dvW, hm0, hp0]; ring
        rw [ha0] at hcz; norm_num at hcz
      · obtain ⟨u, hu, hue⟩ := h
        exact (ky4 u hu).2 (by rw [hue, hta]; exact Set.mem_insert _ _)
      · obtain ⟨u, hu, hue⟩ := h
        have hcz : (!₂[(-1:ℝ), 0] : Plane) 0 = 0 := by rw [← hta, ← hue, dvW, hq0, hs0]; ring
        rw [ha0] at hcz; norm_num at hcz
    have adCQ : (!₂[(1:ℝ), 0] : Plane) ∉ ky5 := by
      rintro ⟨t, ht, htb⟩
      rcases gqA t ht with ((((h | h) | h) | h) | h)
      · obtain ⟨u, hu, hue⟩ := h
        have hcz : (!₂[(1:ℝ), 0] : Plane) 0 = 0 := by rw [← htb, ← hue, dvW, hn0, hl0]; ring
        rw [hb0] at hcz; norm_num at hcz
      · obtain ⟨u, hu, hue⟩ := h
        exact (ky3 u hu).2 (by rw [hue, htb]; exact Set.mem_insert_of_mem _ rfl)
      · obtain ⟨u, hu, hue⟩ := h
        have hcz : (!₂[(1:ℝ), 0] : Plane) 0 = 0 := by rw [← htb, ← hue, dvW, hm0, hp0]; ring
        rw [hb0] at hcz; norm_num at hcz
      · obtain ⟨u, hu, hue⟩ := h
        exact (ky4 u hu).2 (by rw [hue, htb]; exact Set.mem_insert_of_mem _ rfl)
      · obtain ⟨u, hu, hue⟩ := h
        have hcz : (!₂[(1:ℝ), 0] : Plane) 0 = 0 := by rw [← htb, ← hue, dvW, hq0, hs0]; ring
        rw [hb0] at hcz; norm_num at hcz
    obtain ⟨εa, hεa, adCR⟩ := Metric.isOpen_iff.mp rZo.isOpen_compl _ adCP
    obtain ⟨εb, hεb, adCS⟩ := Metric.isOpen_iff.mp rZo.isOpen_compl _ adCQ
    rw [Metric.mem_closure_iff] at rZm rZn
    obtain ⟨a₁, rZp, ha₁d⟩ := rZm εa hεa
    obtain ⟨b₁, rZq, hb₁d⟩ := rZn εb hεb
    have rZr : a₁ 0 ∈ Icc (-1:ℝ) 1 ∧ a₁ 1 ∈ Icc (-2:ℝ) 2 := hWE rZp
    have rZs : b₁ 0 ∈ Icc (-1:ℝ) 1 ∧ b₁ 1 ∈ Icc (-2:ℝ) 2 := hWE rZq
    have adCU : Qc (b8r (!₂[(-1:ℝ), 0]) a₁) (Icc (-1:ℝ) 1) := (i8e _ _).continuousOn
    obtain ⟨Harc, adCV, adCW, adCX, rZt⟩ :=
      eFv (hWpc.joinedIn a₁ rZp b₁ rZq)
    have adCY : Qc (b8r b₁ (!₂[(1:ℝ), 0])) (Icc (-1:ℝ) 1) := (i8e _ _).continuousOn
    obtain ⟨H, biK, hHa, hHb, bfl⟩ :=
      nuH adCU adCV adCY
        (by rw [i8g, adCW]) (by rw [adCX, i8f])
    have hHa0 : H (-1) 0 = -1 := by rw [hHa, i8f, ha0]
    have hHb0 : H 1 0 = 1 := by rw [hHb, i8g, hb0]
    have hHE : ∀ t ∈ Icc (-1:ℝ) 1, H t 0 ∈ Icc (-1:ℝ) 1 ∧ H t 1 ∈ Icc (-2:ℝ) 2 := by
      intro t ht
      rcases bfl t ht with (h | h) | h
      · obtain ⟨u, hu, hue⟩ := h; rw [← hue]
        exact ⟨eFy 0 (by rw [ha0]; exact adCk) rZr.1 hu,
          eFy 1 (by rw [ha1]; exact rZj) rZr.2 hu⟩
      · obtain ⟨u, hu, hue⟩ := h; rw [← hue]; exact hWE (rZt u hu)
      · obtain ⟨u, hu, hue⟩ := h; rw [← hue]
        exact ⟨eFy 0 rZs.1 (by rw [hb0]; exact adCl) hu,
          eFy 1 rZs.2 (by rw [hb1]; exact rZj) hu⟩
    have adC1 : ∀ t ∈ Icc (-1:ℝ) 1, H t ∉ ky5 := by
      intro t ht
      rcases bfl t ht with (h | h) | h
      · obtain ⟨u, hu, hue⟩ := h; rw [← hue]; intro cFx
        have hin : b8r (!₂[(-1:ℝ), 0]) a₁ u ∈ Metric.ball (!₂[(-1:ℝ), 0] : Plane) εa := by
          rw [Metric.mem_ball]
          calc dist (b8r (!₂[(-1:ℝ), 0]) a₁ u) (!₂[(-1:ℝ), 0])
                ≤ dist a₁ (!₂[(-1:ℝ), 0]) := adCf _ _ hu
            _ < εa := by rw [dist_comm]; exact ha₁d
        exact adCR hin cFx
      · obtain ⟨u, hu, hue⟩ := h; rw [← hue]; intro cFx
        obtain ⟨t', ht', ht'e⟩ := cFx
        exact adCL t' ht' (by rw [ht'e]; exact rZt u hu)
      · obtain ⟨u, hu, hue⟩ := h; rw [← hue]; intro cFx
        have hin : b8r b₁ (!₂[(1:ℝ), 0]) u ∈ Metric.ball (!₂[(1:ℝ), 0] : Plane) εb := by
          rw [Metric.mem_ball]
          calc dist (b8r b₁ (!₂[(1:ℝ), 0]) u) (!₂[(1:ℝ), 0])
                ≤ dist b₁ (!₂[(1:ℝ), 0]) := adCg _ _ hu
            _ < εb := by rw [dist_comm]; exact hb₁d
        exact adCS hin cFx
    set v : ℝ → Plane := fun t => β (-t) with nuy
    have bHN : Qc v (Icc (-1:ℝ) 1) :=
      jMl.comp continuous_neg.continuousOn (fun t ht => by
        rw [mem_Icc] at ht ⊢; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    have hvE : ∀ t ∈ Icc (-1:ℝ) 1, v t 0 ∈ Icc (-1:ℝ) 1 ∧ v t 1 ∈ Icc (-2:ℝ) 2 := by
      intro t ht; rw [mem_Icc] at ht
      exact hβE (-t) (by rw [mem_Icc]; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    have hv1 : v (-1) 1 = -2 := by show β (-(-1)) 1 = -2; rw [neg_neg, hβb, i8g, hs1]
    have hv2 : v 1 1 = 2 := by show β (-1) 1 = 2; rw [hβa, i8f, hn1]
    obtain ⟨s, hs, t, ht, heq⟩ := crossing hbr (by norm_num : (-1:ℝ) ≤ 1) (by norm_num : (-2:ℝ) ≤ 2)
      H v biK bHN hHE hvE hHa0 hHb0 hv1 hv2
    apply adC1 s hs
    rw [heq]
    exact Set.mem_image_of_mem β (show (-t) ∈ Icc (-1:ℝ) 1 by
      rw [mem_Icc] at ht ⊢; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  intro x hx y hy hxb hyb
  rw [KEY x hx hxb, KEY y hy hyb]
theorem adzp (hbr : diR)
    {r : sphere (0 : Plane) 1 → Plane} (hcont : Qd r) (hinj : Injective r) :
    ∀ x ∈ (range r)ᶜ, ∀ y ∈ (range r)ᶜ,
      IsBounded (connectedComponentIn (range r)ᶜ x) →
      IsBounded (connectedComponentIn (range r)ᶜ y) →
      connectedComponentIn (range r)ᶜ x = connectedComponentIn (range r)ᶜ y := by
  intro x hx y hy hxb hyb
  obtain ⟨a, ha, b, hb, mR8, hab⟩ := rYz hcont hinj
  obtain ⟨T, jg, hTa, hTb⟩ := rYA hab
  have akF : 0 < dist a b := dist_pos.mpr hab
  have hcpos : (0:ℝ) < 2 / dist a b := by positivity
  set r' : sphere (0 : Plane) 1 → Plane := fun p => T (r p) with hr'
  have nvn : Qd r' := T.continuous.comp hcont
  have nvo : Injective r' := T.injective.comp hinj
  have hrange : range r' = T '' range r := by
    rw [hr', show (fun p => T (r p)) = (T : Plane → Plane) ∘ r from rfl, Set.range_comp]
  have himg : (T '' range r)ᶜ = T '' (range r)ᶜ :=
    (Set.image_compl_eq (f := (T : Plane → Plane)) T.bijective).symm
  have hrc : (range r')ᶜ = (T : Plane → Plane) '' (range r)ᶜ := by rw [hrange, himg]
  have hm' : (!₂[(-1:ℝ), 0] : Plane) ∈ range r' := by
    rw [hrange, ← hTa]; exact mem_image_of_mem _ ha
  have hp' : (!₂[(1:ℝ), 0] : Plane) ∈ range r' := by
    rw [hrange, ← hTb]; exact mem_image_of_mem _ hb
  have dL3 : ∀ z ∈ range r', ∀ w ∈ range r', dist z w ≤ 2 := by
    rw [hrange]
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
    rw [jg]
    calc 2 / dist a b * dist z w
        ≤ 2 / dist a b * dist a b :=
          mul_le_mul_of_nonneg_left (mR8 z hz w hw) hcpos.le
      _ = 2 := by field_simp
  have hTx : T x ∈ (range r')ᶜ := by rw [hrc]; exact mem_image_of_mem _ hx
  have hTy : T y ∈ (range r')ᶜ := by rw [hrc]; exact mem_image_of_mem _ hy
  have rZu : connectedComponentIn (range r')ᶜ (T x)
      = T '' connectedComponentIn (range r)ᶜ x := by
    rw [hrc]; exact (T.image_connectedComponentIn hx).symm
  have rZv : connectedComponentIn (range r')ᶜ (T y)
      = T '' connectedComponentIn (range r)ᶜ y := by
    rw [hrc]; exact (T.image_connectedComponentIn hy).symm
  have hTxb : IsBounded (connectedComponentIn (range r')ᶜ (T x)) := by
    rw [rZu]; exact (nuv hcpos jg _).mpr hxb
  have hTyb : IsBounded (connectedComponentIn (range r')ᶜ (T y)) := by
    rw [rZv]; exact (nuv hcpos jg _).mpr hyb
  have hEq := adCh hbr nvn nvo hm' hp' dL3
    (T x) hTx (T y) hTy hTxb hTyb
  rw [rZu, rZv] at hEq
  exact Set.image_injective.mpr T.injective hEq
end Poincare.Topology.Plane.Jordan
end
section
open Set
namespace Poincare.Topology.Plane.anf
theorem r0l
    (b : AffineBasis (Fin 3) ℝ Plane) (l : Plane →ᵃ[ℝ] ℝ)
    (hsurj : Function.Surjective l) (hpos : ∀ i, 0 ≤ l (b i)) :
    ∃ i : Fin 3, convexHull ℝ (range b) ∩ {z | l z = 0} ⊆
      affineSegment ℝ (b (i.succAbove 0)) (b (i.succAbove 1)) := by
  classical
  have hnonzero : ∃ i, l (b i) ≠ 0 := by
    by_contra! hzero
    have heq : l = 0 := AffineMap.ext_on b.tot (by
      rintro p ⟨i, rfl⟩
      exact hzero i)
    obtain ⟨p, hp⟩ := hsurj 1
    simp [heq] at hp
  obtain ⟨i, hi⟩ := hnonzero
  refine ⟨i, ?_⟩
  rw [fLW (range b) l
    (by rintro p ⟨j, rfl⟩; exact hpos j), affineSegment_eq_segment, ← convexHull_pair]
  apply convexHull_mono
  rintro p ⟨⟨j, rfl⟩, hj⟩
  have hji : j ≠ i := fun h => hi (h ▸ hj)
  fin_cases i <;> fin_cases j <;> simp_all [Fin.succAbove, Fin.lt_def, Fin.ext_iff]
theorem lfO
    (b : AffineBasis (Fin 3) ℝ Plane) (l : Plane →ᵃ[ℝ] ℝ)
    (hsurj : Function.Surjective l)
    (kH : (∀ i, 0 ≤ l (b i)) ∨ (∀ i, l (b i) ≤ 0)) :
    ∃ i : Fin 3, convexHull ℝ (range b) ∩ {z | l z = 0} ⊆
      affineSegment ℝ (b (i.succAbove 0)) (b (i.succAbove 1)) := by
  rcases kH with hpos | hneg
  · exact r0l b l hsurj hpos
  · have adFn : Function.Surjective (-l) := by
      intro t
      obtain ⟨p, hp⟩ := hsurj (-t)
      exact ⟨p, by simpa using congrArg Neg.neg hp⟩
    have hzero : {z | (-l) z = 0} = {z | l z = 0} := by
      ext z
      change -l z = 0 ↔ l z = 0
      exact neg_eq_zero
    simpa only [hzero] using
      r0l b (-l) adFn
        (fun i => by simpa using neg_nonneg.mpr (hneg i))
end Poincare.Topology.Plane.anf
end
section
open Set Metric Filter
open scoped ContDiff Topology Matrix
namespace Poincare.Topology.Plane.Triangles
private theorem adDP
    (H : Qe (ℝ × ℝ) (Qa ℝ (Fin 2)))
    (h0 : (0 : ℝ × ℝ) ∈ H.source)
    (hH : Qj ℝ ∞ H H.source) (hI : Qj ℝ ∞ H.symm H.target) :
    ∃ L : (ℝ × ℝ) ≃L[ℝ] Qa ℝ (Fin 2),
      Qn H L.toContinuousLinearMap 0 ∧
      Qn H.symm L.symm.toContinuousLinearMap (H 0) := by
  let A := fderiv ℝ H 0
  let B := fderiv ℝ H.symm (H 0)
  have hdH : Qn H A 0 :=
    ((hH 0 h0).contDiffAt (H.open_source.mem_nhds h0)).differentiableAt
      (by simp) |>.hasFDerivAt
  have hdI : Qn H.symm B (H 0) :=
    ((hI (H 0) (H.map_source h0)).contDiffAt
      (H.open_target.mem_nhds (H.map_source h0))).differentiableAt
      (by simp) |>.hasFDerivAt
  have hBA : B.comp A = ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
    (hdI.comp 0 hdH).unique ((hasFDerivAt_id (0 : ℝ × ℝ)).congr_of_eventuallyEq
      (H.eventually_left_inverse h0))
  have hdH' : Qn H A (H.symm (H 0)) := by
    simpa only [H.left_inv h0] using hdH
  have hAB : A.comp B = ContinuousLinearMap.id ℝ (Qa ℝ (Fin 2)) :=
    (hdH'.comp (H 0) hdI).unique ((hasFDerivAt_id (H 0)).congr_of_eventuallyEq
      (H.eventually_right_inverse (H.map_source h0)))
  exact ⟨ContinuousLinearEquiv.equivOfInverse' A B hAB hBA, hdH, hdI⟩
theorem oE9
    (H : Qe (ℝ × ℝ) (Qa ℝ (Fin 2)))
    (h0 : (0 : ℝ × ℝ) ∈ H.source)
    (hH : Qj ℝ ∞ H H.source) (hI : Qj ℝ ∞ H.symm H.target) :
    ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε < δ →
      ∃ F : Qe (ℝ × ℝ) (Qa ℝ (Fin 2)),
        {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ ε} ⊆ F.source ∧
        F.target ⊆ H.target ∧
        Qj ℝ ∞ F F.source ∧ Qj ℝ ∞ F.symm F.target ∧
        (∀ s : ℝ, |s| < δ → F (s, 0) = H (s, 0)) ∧
        (∀ t : ℝ, |t| < δ → F (0, t) = H (0, t)) ∧
        (∀ t : ℝ, F (t * ε, (1 - t) * ε) =
          (1 - t) • H (0, ε) + t • H (ε, 0)) ∧
        (∀ s t : ℝ, |s| < δ → |t| < δ →
          ((0 < (H.symm (F (s, t))).1 ↔ 0 < s) ∧
            ((H.symm (F (s, t))).1 = 0 ↔ s = 0) ∧
            (0 ≤ (H.symm (F (s, t))).1 ↔ 0 ≤ s)) ∧
          ((0 < (H.symm (F (s, t))).2 ↔ 0 < t) ∧
            ((H.symm (F (s, t))).2 = 0 ↔ t = 0) ∧
            (0 ≤ (H.symm (F (s, t))).2 ↔ 0 ≤ t))) ∧
        F '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ ε} ⊆
          H '' (H.source ∩ {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}) ∧
        ∃ V : Set (Qa ℝ (Fin 2)), IsOpen V ∧ H 0 ∈ V ∧ V ⊆ H.target ∧
          V ∩ H '' (H.source ∩ {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}) ⊆
            F '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ ε} := by
  let A : Set ℝ := (fun s : ℝ => (s, (0 : ℝ))) ⁻¹' H.source
  let B : Set ℝ := (fun t : ℝ => ((0 : ℝ), t)) ⁻¹' H.source
  have hA : IsOpen A := H.open_source.preimage (continuous_id.prodMk continuous_const)
  have hB : IsOpen B := H.open_source.preimage (continuous_const.prodMk continuous_id)
  have hA0 : 0 ∈ A := h0
  have hB0 : 0 ∈ B := h0
  obtain ⟨f, hf, hfeq⟩ := Poincare.Analysis.rZO hA
    (hH.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hs => hs)) hA0
  obtain ⟨g, hg, hgeq⟩ := Poincare.Analysis.rZO hB
    (hH.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ ht => ht)) hB0
  have hbase : g 0 = f 0 := hgeq.eq_of_nhds.trans hfeq.eq_of_nhds.symm
  obtain ⟨L, hdH, hdI⟩ := adDP H h0 hH hI
  have adDR : HasDerivAt (fun s : ℝ => (s, (0 : ℝ))) (1, 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have adDS : HasDerivAt (fun t : ℝ => ((0 : ℝ), t)) (0, 1) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ))
  have hdf : deriv f 0 = L (1, 0) :=
    hfeq.deriv_eq.trans (hdH.comp_hasDerivAt (f := fun s : ℝ => (s, 0)) 0 adDR).deriv
  have hdg : deriv g 0 = L (0, 1) :=
    hgeq.deriv_eq.trans (hdH.comp_hasDerivAt (f := fun t : ℝ => (0, t)) 0 adDS).deriv
  have hind : LinearIndependent ℝ
      (![deriv f 0, deriv g 0] : Fin 2 → Qa ℝ (Fin 2)) := by
    rw [hdf, hdg, linearIndependent_fin2]
    constructor
    · simp
    · intro a ha
      have he : L (a • (0, 1)) = L (1, 0) := by rw [map_smul]; exact ha
      have := congrArg Prod.fst (L.injective he)
      simp at this
  have hL (q : ℝ × ℝ) : L q = q.1 • deriv f 0 + q.2 • deriv g 0 := by
    rw [hdf, hdg, ← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  have mJ : ∀ᶠ u in 𝓝 (0 : ℝ),
      f u = H (u, 0) ∧ g u = H (0, u) ∧ (u, 0) ∈ H.source ∧ (0, u) ∈ H.source := by
    filter_upwards [hfeq, hgeq, hA.eventually_mem hA0, hB.eventually_mem hB0]
      with u hf' hg' hA' hB'
    exact ⟨hf', hg', hA', hB'⟩
  obtain ⟨η, hη, h9J⟩ := Metric.mem_nhds_iff.mp mJ
  have aEv {u : ℝ} (hu : |u| < η) :=
    h9J (show u ∈ ball (0 : ℝ) η by simpa [mem_ball, Real.dist_eq] using hu)
  let C (p : ℝ × (ℝ × ℝ)) := dvX f g p.1 p.2
  have hC : Qk ℝ ∞ C := rZG hf hg
  have hC0 : C (0, (0, 0)) = H 0 :=
    (kzd f g hbase 0 0).trans hfeq.eq_of_nhds
  have hdC : Qn C
      (L.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
      (0, (0, 0)) := (rZH hf hg L hL).hasFDerivAt
  let K (p : ℝ × (ℝ × ℝ)) := H.symm (C p)
  have jHQ : ContDiffAt ℝ ∞ H.symm (C (0, (0, 0))) := by
    rw [hC0]
    exact (hI (H 0) (H.map_source h0)).contDiffAt
      (H.open_target.mem_nhds (H.map_source h0))
  have adDT : ContDiffAt ℝ 1 K (0, (0, 0)) :=
    (jHQ.comp (0, (0, 0)) hC.contDiffAt).of_le (by simp)
  have kYO : Qn H.symm L.symm.toContinuousLinearMap (C (0, (0, 0))) := by
    simpa only [hC0] using hdI
  have hdK : Qn K (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) (0, (0, 0)) := by
    apply (kYO.comp (0, (0, 0)) hdC).congr_fderiv
    apply ContinuousLinearMap.ext
    intro p
    change L.symm (L p.2) = p.2
    exact L.symm_apply_apply p.2
  have adDU : ∀ᶠ p in 𝓝 (0, (0, 0)),
      (p.2.1 = 0 → (K p).1 = 0) ∧ (p.2.2 = 0 → (K p).2 = 0) := by
    have hsT : ContinuousAt (fun p : ℝ × (ℝ × ℝ) => p.2.1) (0, (0, 0)) :=
      (continuous_fst.comp continuous_snd).continuousAt
    have htT : ContinuousAt (fun p : ℝ × (ℝ × ℝ) => p.2.2) (0, (0, 0)) :=
      (continuous_snd.comp continuous_snd).continuousAt
    filter_upwards [hsT.eventually mJ, htT.eventually mJ] with p hs ht
    rcases p with ⟨ε, s, t⟩
    constructor
    · intro hs0
      change s = 0 at hs0
      subst s
      change (H.symm (dvX f g ε (0, t))).1 = 0
      rw [rZD, ht.2.1, H.left_inv ht.2.2.2]
    · intro ht0
      change t = 0 at ht0
      subst t
      change (H.symm (dvX f g ε (s, 0))).2 = 0
      rw [kzd f g hbase, hs.1, H.left_inv hs.2.2.1]
  obtain ⟨r, hr, hsign⟩ :=
    Poincare.Analysis.kQ3 adDT hdK adDU
  obtain ⟨ρ, hρ, hcap⟩ := adDI hf hg hbase hind
    H.open_target (hfeq.eq_of_nhds.symm ▸ H.map_source h0)
  let δ := min ρ (min r η)
  have hδ : 0 < δ := lt_min hρ (lt_min hr hη)
  have hδρ : δ ≤ ρ := min_le_left _ _
  have hδr : δ ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hδη : δ ≤ η := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, hδ, ?_⟩
  intro ε hε hεδ
  obtain ⟨F, hF, hsource, htarget, bbI, auc, f6p, adDV, ahd⟩ :=
    hcap ε hε (hεδ.trans_le hδρ)
  have nvJ : |ε| < δ := by rwa [abs_of_pos hε]
  have g17 : ∀ s t : ℝ, |s| < δ → |t| < δ →
      ((0 < (H.symm (F (s, t))).1 ↔ 0 < s) ∧
        ((H.symm (F (s, t))).1 = 0 ↔ s = 0) ∧
        (0 ≤ (H.symm (F (s, t))).1 ↔ 0 ≤ s)) ∧
      ((0 < (H.symm (F (s, t))).2 ↔ 0 < t) ∧
        ((H.symm (F (s, t))).2 = 0 ↔ t = 0) ∧
        (0 ≤ (H.symm (F (s, t))).2 ↔ 0 ≤ t)) := by
    intro s t hs ht
    simpa only [hF, K, C] using hsign ε s t (nvJ.trans_le hδr)
      (hs.trans_le hδr) (ht.trans_le hδr)
  refine ⟨F, hsource, htarget, bbI, auc,
    (fun s hs => (f6p s).trans (aEv (hs.trans_le hδη)).1),
    (fun t ht => (adDV t).trans (aEv (ht.trans_le hδη)).2.1), ?_, g17, ?_, ?_⟩
  · intro t
    rw [ahd, (aEv (nvJ.trans_le hδη)).1, (aEv (nvJ.trans_le hδη)).2.1]
  · rintro z ⟨q, hq, rfl⟩
    have hs : |q.1| < δ := by
      rw [abs_of_nonneg hq.1]
      exact (by linarith [hq.2.1, hq.2.2] : q.1 ≤ ε).trans_lt hεδ
    have ht : |q.2| < δ := by
      rw [abs_of_nonneg hq.2.1]
      exact (by linarith [hq.1, hq.2.2] : q.2 ≤ ε).trans_lt hεδ
    have hz : F q ∈ H.target := htarget (F.map_source (hsource hq))
    exact ⟨H.symm (F q), ⟨H.map_target hz,
      (g17 q.1 q.2 hs ht).1.2.2.mpr hq.1,
      (g17 q.1 q.2 hs ht).2.2.2.mpr hq.2.1⟩, H.right_inv hz⟩
  · let W : Set (ℝ × ℝ) := {q | |q.1| < δ ∧ |q.2| < δ ∧ q.1 + q.2 < ε}
    have hW : IsOpen W := (isOpen_lt continuous_fst.abs continuous_const).inter
      ((isOpen_lt continuous_snd.abs continuous_const).inter
        (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
    refine ⟨F '' (F.source ∩ W), F.isOpen_image_source_inter hW, ?_, ?_, ?_⟩
    · refine ⟨0, ⟨hsource ?_, ?_⟩, ?_⟩
      · exact ⟨le_rfl, le_rfl, by simpa using hε.le⟩
      · simpa [W] using And.intro hδ (And.intro hδ hε)
      · exact (f6p 0).trans hfeq.eq_of_nhds
    · rintro z ⟨q, hq, rfl⟩
      exact htarget (F.map_source hq.1)
    · rintro z ⟨⟨q, ⟨aWh, hqW⟩, rfl⟩, ⟨v, ⟨dNP, hv⟩, biB⟩⟩
      have hv' : H.symm (F q) = v := by rw [← biB, H.left_inv dNP]
      have hs := g17 q.1 q.2 hqW.1 hqW.2.1
      refine ⟨q, ⟨hs.1.2.2.mp ?_, hs.2.2.2.mp ?_, hqW.2.2.le⟩, rfl⟩
      · simpa only [hv'] using hv.1
      · simpa only [hv'] using hv.2
end Poincare.Topology.Plane.Triangles
end
section
open Set
open scoped ContDiff Topology
namespace PoincareMT.Topology.Surface
universe u
variable {M : Type u} [Qh M]
theorem r2o
    (c : Qe M (Qa ℝ (Fin 2)))
    {p : M} {W B : Set (Qa ℝ (Fin 2))} {A s : Set M}
    (hp : p ∈ c.source) (hW : IsOpen W) (hpW : c p ∈ W)
    (htarget : W ⊆ c.target)
    (hlocal : ∀ z ∈ W, c.symm z ∈ A ↔ z ∈ B)
    (hsub : W ⊆ c.symm ⁻¹' s)
    (hfinite : Finite (ConnectedComponents ((W \ B) : Set (Qa ℝ (Fin 2))))) :
    IsOpen (c.symm '' W) ∧ p ∈ c.symm '' W ∧ c.symm '' W ⊆ s ∧
      Finite (ConnectedComponents (((c.symm '' W) \ A) : Set M)) := by
  have hdiff : c.symm '' (W \ B) = (c.symm '' W) \ A := by
    ext x
    constructor
    · rintro ⟨z, ⟨hzW, hzB⟩, rfl⟩
      exact ⟨⟨z, hzW, rfl⟩, fun h => hzB ((hlocal z hzW).mp h)⟩
    · rintro ⟨⟨z, hzW, rfl⟩, hzA⟩
      exact ⟨z, ⟨hzW, fun h => hzA ((hlocal z hzW).mpr h)⟩, rfl⟩
  refine ⟨c.isOpen_image_symm_of_subset_target hW htarget,
    ⟨c p, hpW, c.left_inv hp⟩, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hsub hz
  · have := hfinite
    rw [← hdiff]
    exact Poincare.Topology.adKW
      (c.continuousOn_symm.mono (sdiff_subset.trans htarget))
theorem adKX
    (c : Qe M (Qa ℝ (Fin 2)))
    {p : M} (hp : p ∈ c.source)
    {f : Qa ℝ (Fin 2) → ℝ}
    (hf : ContDiffAt ℝ ∞ f (c p)) (hdf : fderiv ℝ f (c p) ≠ 0)
    {A s : Set M} {N : Set (Qa ℝ (Fin 2))}
    (hN : N ∈ 𝓝 (c p))
    (hlocal : ∀ z ∈ N, c.symm z ∈ A ↔ f z = f (c p))
    (hs : s ∈ 𝓝 p) :
    ∃ Z : Set M, IsOpen Z ∧ p ∈ Z ∧ Z ⊆ s ∧
      Finite (ConnectedComponents ((Z \ A) : Set M)) := by
  have htarget := c.map_source hp
  have biR : N ∩ (c.target ∩ c.symm ⁻¹' s) ∈ 𝓝 (c p) := by
    refine Filter.inter_mem hN (Filter.inter_mem (c.open_target.mem_nhds htarget) ?_)
    apply (c.continuousAt_symm htarget).preimage_mem_nhds
    simpa only [c.left_inv hp] using hs
  obtain ⟨W, hW, hpW, hsub, hfinite⟩ :=
    Poincare.Topology.Plane.Curves.adEd hf hdf biR
  refine ⟨c.symm '' W, r2o c hp hW hpW
    (fun z hz => (hsub hz).2.1) ?_ (fun z hz => (hsub hz).2.2) hfinite⟩
  intro z hz
  exact hlocal z (hsub hz).1
theorem adKY
    (c : Qe M (Qa ℝ (Fin 2)))
    {p : M} (hp : p ∈ c.source)
    {f g : Qa ℝ (Fin 2) → ℝ} {v : Qa ℝ (Fin 2)}
    (hf : ContDiffAt ℝ ∞ f (c p)) (hg : ContDiffAt ℝ ∞ g (c p))
    (hdf : fderiv ℝ f (c p) ≠ 0)
    (hvf : fderiv ℝ f (c p) v = 0) (hvg : fderiv ℝ g (c p) v ≠ 0)
    {A s : Set M} {N : Set (Qa ℝ (Fin 2))}
    (hN : N ∈ 𝓝 (c p))
    (hlocal : ∀ z ∈ N, c.symm z ∈ A ↔ f z = f (c p) ∨ g z = g (c p))
    (hs : s ∈ 𝓝 p) :
    ∃ Z : Set M, IsOpen Z ∧ p ∈ Z ∧ Z ⊆ s ∧
      Finite (ConnectedComponents ((Z \ A) : Set M)) := by
  have htarget := c.map_source hp
  have biR : N ∩ (c.target ∩ c.symm ⁻¹' s) ∈ 𝓝 (c p) := by
    refine Filter.inter_mem hN (Filter.inter_mem (c.open_target.mem_nhds htarget) ?_)
    apply (c.continuousAt_symm htarget).preimage_mem_nhds
    simpa only [c.left_inv hp] using hs
  obtain ⟨W, hW, hpW, hsub, hfinite⟩ :=
    Poincare.Topology.Plane.Curves.adEa
      hf hg hdf hvf hvg biR
  refine ⟨c.symm '' W, r2o c hp hW hpW
    (fun z hz => (hsub hz).2.1) ?_ (fun z hz => (hsub hz).2.2) hfinite⟩
  intro z hz
  exact hlocal z (hsub hz).1
end PoincareMT.Topology.Surface
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.Topology.Surface
universe u
variable {M : Type u} [Qh M]
  [Qo (Qa ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M]
def adz (a b : Qa ℝ (Fin 2)) : ℝ → Qa ℝ (Fin 2) :=
  fun t => a + t • (b - a)
end PoincareMT.Topology.Surface
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.Topology.Surface
universe u
variable {M : Type u} [Qh M]
  [Qo (Qa ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
theorem aVx.r2m (e : aVx M)
    {A : Set M} (hA : IsClosed A) :
    e.map '' Icc (0 : ℝ) 1 ⊆ A ↔ e.map '' Ioo (0 : ℝ) 1 ⊆ A := by
  refine ⟨fun h => (image_mono Ioo_subset_Icc_self).trans h, ?_⟩
  intro h
  have hm : MapsTo e.map (Ioo (0 : ℝ) 1) A := fun t ht => h ⟨t, ht, rfl⟩
  have hc := hm.closure_of_continuousOn (show ContinuousOn e.map (closure (Ioo (0 : ℝ) 1)) by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact e.smooth.continuousOn)
  rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1), hA.closure_eq] at hc
  exact hc.image_subset
end PoincareMT.Topology.Surface
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.Topology.Surface
universe u v
variable {M : Type u} [Qh M]
  [Qo (Qa ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
  {I : Type v}
def nxf (face : I → auq M) : Setoid (I × Fin 3) :=
  Setoid.ker (fun p => ((face p.1).boundary p.2).map '' Icc (0 : ℝ) 1)
def aSA (face : I → auq M) := Quotient (nxf face)
instance [Finite I] (face : I → auq M) : Finite (aSA face) :=
  inferInstanceAs (Finite (Quotient (nxf face)))
def au9 (face : I → auq M) (i : I) (k : Fin 3) :
    aSA face := Quotient.mk _ (i, k)
noncomputable def btd (face : I → auq M) (e : aSA face) :
    aVx M := (face e.out.1).boundary e.out.2
theorem dkW (face : I → auq M) (i j : I) (k l : Fin 3) :
    au9 face i k = au9 face j l ↔
      ((face i).boundary k).map '' Icc (0 : ℝ) 1 =
        ((face j).boundary l).map '' Icc (0 : ℝ) 1 := by
  constructor
  · exact Quotient.exact
  · intro h
    exact Quotient.sound (s := nxf face) h
theorem jw3 (face : I → auq M) (i : I) (k : Fin 3) :
    (btd face (au9 face i k)).map '' Icc (0 : ℝ) 1 =
      ((face i).boundary k).map '' Icc (0 : ℝ) 1 :=
  Setoid.ker_apply_mk_out
    (f := fun p : I × Fin 3 => ((face p.1).boundary p.2).map '' Icc (0 : ℝ) 1) (i, k)
noncomputable def i8z (face : I → auq M) (i : I) : auq M where
  map := (face i).map
  source := (face i).source
  hw7 := (face i).hw7
  nw4 := (face i).nw4
  smooth := (face i).smooth
  carrier := (face i).carrier
  bOw := (face i).bOw
  chart := (face i).chart
  cGO := (face i).cGO
  boundary k := btd face (au9 face i k)
  bLg := by
    simp only [jw3]
    exact (face i).bLg
@[simp] theorem afEZ (face : I → auq M) (i : I) :
    (i8z face i).map = (face i).map := rfl
@[simp] theorem afE0 (face : I → auq M) (i : I) :
    (i8z face i).source = (face i).source := rfl
@[simp] theorem afE1 (face : I → auq M) (i : I) :
    (i8z face i).carrier = (face i).carrier := rfl
theorem adKs (face : I → auq M) (i : I) (k : Fin 3) :
    (i8z face i).boundary k =
      btd face (au9 face i k) := rfl
end PoincareMT.Topology.Surface
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.Topology.Surface.auq
universe u
variable {M : Type u} [Qh M]
  [Qo (Qa ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
theorem gvA (f : auq M) : Qf f.carrier := by
  rw [f.bOw]
  exact f.hw7.image_of_continuousOn f.smooth.continuousOn
theorem aoL [T2Space M] (f : auq M) : IsClosed f.carrier :=
  f.gvA.isClosed
theorem aPE (f : auq M) (k : Fin 3) :
    (f.boundary k).map '' Icc (0 : ℝ) 1 ⊆ frontier f.carrier := by
  rw [f.bLg]
  exact subset_iUnion (fun i => (f.boundary i).map '' Icc (0 : ℝ) 1) k
theorem jxE [T2Space M] (f : auq M) (k : Fin 3) :
    interior ((f.boundary k).map '' Icc (0 : ℝ) 1) = ∅ := by
  apply subset_empty_iff.mp
  rw [← interior_frontier f.aoL]
  exact interior_mono (f.aPE k)
theorem jxF (f g : auq M)
    (h : f.carrier ∩ g.carrier ⊆ frontier f.carrier) :
    Disjoint (interior f.carrier) (interior g.carrier) := by
  exact disjoint_left.mpr fun _ hf hg =>
    disjoint_left.mp disjoint_interior_frontier hf (h ⟨interior_subset hf, interior_subset hg⟩)
end PoincareMT.Topology.Surface.auq
end
section
open Set Metric
open scoped Manifold ContDiff Topology
namespace Poincare.Topology
theorem gbx
    {X : Type*} [Qh X] [LocallyConnectedSpace X]
    {K : Set X} (hK : IsClosed K) (x : X) :
    frontier (connectedComponentIn Kᶜ x) ⊆ K := by
  intro y hy
  by_contra hyK
  have hyV : y ∈ connectedComponentIn Kᶜ y := mem_connectedComponentIn hyK
  have hV : IsOpen (connectedComponentIn Kᶜ y) := hK.isOpen_compl.connectedComponentIn
  obtain ⟨z, hzV, hzU⟩ := mem_closure_iff.mp (frontier_subset_closure hy) _ hV hyV
  have heq : connectedComponentIn Kᶜ x = connectedComponentIn Kᶜ y :=
    (connectedComponentIn_eq hzU).trans (connectedComponentIn_eq hzV).symm
  have hyU : y ∈ connectedComponentIn Kᶜ x := heq.symm ▸ hyV
  have hU : IsOpen (connectedComponentIn Kᶜ x) := hK.isOpen_compl.connectedComponentIn
  have hmem : y ∈ connectedComponentIn Kᶜ x ∩ frontier (connectedComponentIn Kᶜ x) :=
    ⟨hyU, hy⟩
  rw [hU.inter_frontier_eq] at hmem
  exact hmem
end Poincare.Topology
namespace PoincareMT.Topology.Surface
universe u
variable {M : Type u} [Qh M] [T2Space M]
  [Qo (Qa ℝ (Fin 2)) M]
omit [T2Space M] in
theorem r3M (p : M) {U : Set M}
    (hcompact : Qf (closure U))
    (hsource : closure U ⊆ (chartAt (Qa ℝ (Fin 2)) p).source) :
    (chartAt (Qa ℝ (Fin 2)) p) '' frontier U =
      frontier ((chartAt (Qa ℝ (Fin 2)) p) '' U) := by
  let e := chartAt (Qa ℝ (Fin 2)) p
  change closure U ⊆ e.source at hsource
  have himage : e.IsImage U (e '' U) := by
    intro x hx
    constructor
    · rintro ⟨y, hy, hxy⟩
      exact (e.injOn (hsource (subset_closure hy)) hx hxy) ▸ hy
    · exact mem_image_of_mem e
  have hclosure : closure (e '' U) = e '' closure U :=
    (image_closure_of_isCompact hcompact (e.continuousOn.mono hsource)).symm
  have htarget : closure (e '' U) ⊆ e.target := by
    rw [hclosure]
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hsource hx)
  simpa only [inter_eq_right.mpr (frontier_subset_closure.trans hsource),
    inter_eq_right.mpr (frontier_subset_closure.trans htarget)] using himage.frontier.image_eq
omit [T2Space M] in
theorem adNM (p : M) {U : Set M}
    (hopen : IsOpen U) (hne : U.Nonempty) (hcompact : Qf (closure U))
    (hsource : closure U ⊆ (chartAt (Qa ℝ (Fin 2)) p).source) :
    (frontier U).Infinite := by
  let e := chartAt (Qa ℝ (Fin 2)) p
  have hbounded : Bornology.IsBounded (e '' U) :=
    (hcompact.image_of_continuousOn (e.continuousOn.mono hsource)).isBounded.subset
      (image_mono subset_closure)
  have hi := Poincare.Topology.Plane.adzm
    (e.isOpen_image_of_subset_source hopen (subset_closure.trans hsource))
    hbounded (hne.image e)
  intro hfinite
  apply hi
  rw [← r3M p hcompact hsource]
  exact hfinite.image e
omit [T2Space M] in
theorem d4p (s : Finset M) (r : M → ℝ) :
    IsClosed (acU s r) :=
  isClosed_biUnion_finset (fun _ _ => isClosed_frontier)
theorem adNj (s : Finset M) (r : M → ℝ)
    (htarget : ∀ p ∈ s,
      closedBall (chartAt (Qa ℝ (Fin 2)) p p) (r p) ⊆
        (chartAt (Qa ℝ (Fin 2)) p).target) :
    Qf (acU s r) := by
  apply s.isCompact_biUnion
  intro p hp
  have hcompact := e6u p (htarget p hp)
  exact hcompact.of_isClosed_subset isClosed_frontier hcompact.isClosed.frontier_subset
theorem r3N
    (s : Finset M) (r : M → ℝ) (hpos : ∀ p ∈ s, 0 < r p)
    (htarget : ∀ p ∈ s,
      closedBall (chartAt (Qa ℝ (Fin 2)) p p) (r p) ⊆
        (chartAt (Qa ℝ (Fin 2)) p).target)
    (hcover : (⋃ p ∈ s, (chartAt (Qa ℝ (Fin 2)) p).symm ''
      ball (chartAt (Qa ℝ (Fin 2)) p p) (r p)) = (univ : Set M))
    (x : M) (hx : x ∉ acU s r) {V : Set M} (hV : V.Finite) :
    ∃ y ∈ frontier (connectedComponentIn (acU s r)ᶜ x),
      y ∈ acU s r ∧ y ∉ V := by
  have : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (Qa ℝ (Fin 2)) M
  obtain ⟨p, _, _, _, hc, hs⟩ :=
    r2f s r hpos htarget hcover x hx
  have hclosed := d4p s r
  have hi := adNM p
    hclosed.isOpen_compl.connectedComponentIn ⟨x, mem_connectedComponentIn hx⟩ hc hs
  have eZp : ¬ frontier (connectedComponentIn (acU s r)ᶜ x) ⊆ V :=
    fun h => hi (hV.subset h)
  obtain ⟨y, hy, hyV⟩ := Set.not_subset.mp eZp
  exact ⟨y, hy, Poincare.Topology.gbx hclosed x hy, hyV⟩
theorem adNG
    {I : Type*} [Finite I] (s : Finset M) (r : M → ℝ)
    (hpos : ∀ p ∈ s, 0 < r p)
    (htarget : ∀ p ∈ s,
      closedBall (chartAt (Qa ℝ (Fin 2)) p p) (r p) ⊆
        (chartAt (Qa ℝ (Fin 2)) p).target)
    (hcover : (⋃ p ∈ s, (chartAt (Qa ℝ (Fin 2)) p).symm ''
      ball (chartAt (Qa ℝ (Fin 2)) p p) (r p)) = (univ : Set M))
    (edge : I → ℝ → M)
    (fq : (⋃ i, edge i '' Icc (0 : ℝ) 1) = acU s r)
    (x : M) (hx : x ∉ acU s r) :
    ∃ i t, t ∈ Ioo (0 : ℝ) 1 ∧
      edge i t ∈ frontier (connectedComponentIn (acU s r)ᶜ x) ∧
      ∀ j, edge i t ≠ edge j 0 ∧ edge i t ≠ edge j 1 := by
  let V : Set M := ⋃ i, {edge i 0, edge i 1}
  have hV : V.Finite := finite_iUnion (fun i => (finite_singleton (edge i 1)).insert _)
  obtain ⟨y, hy, hyK, hyV⟩ := r3N
    s r hpos htarget hcover x hx hV
  rw [← fq] at hyK
  obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.mp hyK
  have rP : ∀ j, edge i t ≠ edge j 0 ∧ edge i t ≠ edge j 1 := by
    intro j
    constructor
    · intro h
      exact hyV (mem_iUnion.mpr ⟨j, Or.inl h⟩)
    · intro h
      exact hyV (mem_iUnion.mpr ⟨j, Or.inr h⟩)
  have hzero : t ≠ 0 := fun h => (rP i).1 (congrArg (edge i) h)
  have hone : t ≠ 1 := fun h => (rP i).2 (congrArg (edge i) h)
  exact ⟨i, t, ⟨lt_of_le_of_ne ht.1 hzero.symm, lt_of_le_of_ne ht.2 hone⟩, hy, rP⟩
end PoincareMT.Topology.Surface
end
