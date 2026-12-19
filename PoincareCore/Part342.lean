/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Separation.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Topology.Connected.Clopen
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import PoincareCore.Part331
import PoincareCore.Part332
import PoincareCore.Part333
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TangentSpace
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => IsManifold
local notation:max "Qf" => AddCircle
local notation:max "Qg" => ContMDiffOn
local notation:max "Qh" => MeasurableSpace
local notation:max "Qi" => BorelSpace
local notation:max "Qj" => Continuous
local notation:max "Qk" => ContinuousOn
local notation:max "Ql" => ContMDiff
local notation:max "Qm" => IsCompact
local notation:max "Qn" => IntervalIntegrable
local notation:max "Qo" => ConnectedSpace
local notation:max "Qp" => NormedAddCommGroup
local notation:max "Qq" => HasDerivWithinAt
local notation:max "Qr" => ContDiffOn
local notation:max "Qs" => NormedSpace
local notation:max "Qt" => IsContinuousRiemannianBundle
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.u9
open oY
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
local notation "X" => C(AddCircle c9, W)
local notation "XR" => C(AddCircle c9, ℝ)
theorem tG4
    [T2Space M] (F : bY n M (Icc a b))
    {alpha tau T : ℝ} (haa : a ≤ alpha) (hat : alpha < tau)
    (htT : tau < T) (hTb : T ≤ b)
    {e : M → W} (he : Ql (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U)
    {ρ : W → M} (hρ : Qg 𝓘(ℝ, W) (𝓡 n) ∞ ρ U)
    (hρe : ∀ p, ρ (e p) = p)
    {c : ℝ → ℝ → M} (hc : akG F c (Ico alpha T))
    (r s h : C(Icc tau T, X)) (v g : C(Icc tau T, XR))
    (hrep : ∀ (t : Icc tau T), (t : ℝ) < T → ∀ x : ℝ,
      r t (x : Qf c9) = e (c x t) ∧
      s t (x : Qf c9) =
        (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t) (afv F c t x) : W) ∧
      h t (x : Qf c9) =
        (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t) (adK F c t x) : W) ∧
      v t (x : Qf c9) = oc F c t x ∧
      g t (x : Qf c9) = deriv (oc F c t) x)
    (hrange : ∀ (t : Icc tau T) z, r t z ∈ range e)
    (alA : ∀ (t : Icc tau T) z, 0 < v t z)
    (fO : ∀ (t : Icc tau T) (x : ℝ), HasDerivAt
      (fun y : ℝ => r t (y : Qf c9))
      (v t (x : Qf c9) • s t (x : Qf c9)) x)
    (kJ : ∀ (t : Icc tau T) (x : ℝ), HasDerivAt
      (fun y : ℝ => v t (y : Qf c9) • s t (y : Qf c9))
      (HAdd.hAdd (α := W) (β := W) (γ := W)
        (g t (x : Qf c9) • s t (x : Qf c9))
        (v t (x : Qf c9) ^ 2 •
          HAdd.hAdd (α := W) (β := W) (γ := W)
            (h t (x : Qf c9))
            (auE (F.connection t) e (ρ (r t (x : Qf c9)))
              (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (r t (x : Qf c9))
                (s t (x : Qf c9)))
              (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (r t (x : Qf c9))
                (s t (x : Qf c9)))))) x)
    (dNx : ∀ (t : Icc tau T) (x : ℝ), HasDerivAt
      (fun y : ℝ => v t (y : Qf c9)) (g t (x : Qf c9)) x) :
    ∃ d : ℝ → ℝ → M, akG F d (Icc tau T) ∧
      ∀ t, t ∈ Ico tau T → ∀ x, d x t = c x t := by
  classical
  let : Fact (0 < c9) := ⟨Real.two_pi_pos⟩
  let pi : ℝ → Icc tau T := projIcc tau T htT.le
  have hpi : Qj pi := continuous_projIcc
  have grE (t : ℝ) (ht : t ∈ Icc tau T) : pi t = ⟨t, ht⟩ :=
    projIcc_of_mem htT.le ht
  let R := fun t => r (pi t)
  let S := fun t => s (pi t)
  let H := fun t => h (pi t)
  let V := fun t => v (pi t)
  let G := fun t => g (pi t)
  let d := fun (x t : ℝ) => ρ (R t (x : Qf c9))
  have hR : Qj R := r.continuous.comp hpi
  have hS : Qj S := s.continuous.comp hpi
  have hH : Qj H := h.continuous.comp hpi
  have hV : Qj V := v.continuous.comp hpi
  have hpos (t : ℝ) (z : Qf c9) : 0 < V t z := alA (pi t) z
  have hRU (t : ℝ) (z : Qf c9) : R t z ∈ U := heU (hrange (pi t) z)
  have htime : Icc tau T ⊆ Icc a b := Icc_subset_Icc (haa.trans hat.le) hTb
  have hleft := (boq he hU heU hρ hρe).2.2
  have hfix (t x : ℝ) : e (d x t) = R t (x : Qf c9) := by
    obtain ⟨p, hp⟩ := hrange (pi t) (x : Qf c9)
    change e (ρ (r (pi t) (x : AddCircle c9))) = _
    rw [← hp, hρe]
  have hagree (t : ℝ) (ht : t ∈ Ico tau T) (x : ℝ) : d x t = c x t := by
    dsimp only [d, R]
    rw [grE t (Ico_subset_Icc_self ht), (hrep ⟨t, Ico_subset_Icc_self ht⟩ ht.2 x).1, hρe]
  have kYL (f : ℝ → X) (hf : Qj f) :
      Qj (fun z : ℝ × ℝ => f z.2 (z.1 : Qf c9)) :=
    (hf.comp continuous_snd).eval ((AddCircle.continuous_mk' c9).comp continuous_fst)
  have bH6 : Qk (fun z : ℝ × ℝ => d z.1 z.2) (univ ×ˢ Icc tau T) :=
    hρ.continuousOn.comp (kYL R hR).continuousOn (fun z _ => hRU z.2 _)
  let B : (ℝ × W) × (W × W) → W := fun z =>
    auE (F.connection z.1.1) e (ρ z.1.2)
      (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1.2 z.2.1)
      (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1.2 z.2.2)
  have hB : Qk B ((Icc a b ×ˢ U) ×ˢ univ) :=
    (epD F he hU hρ).continuousOn
  let p : ℝ → X := fun t =>
    ⟨fun z => V t z • S t z, (V t).continuous.smul (S t).continuous⟩
  have hp : Qj p := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact ((hV.comp continuous_fst).eval continuous_snd).smul
      ((hS.comp continuous_fst).eval continuous_snd)
  let Z : ℝ → Qf c9 → W := fun t z =>
    G t z • S t z + V t z ^ 2 • (H t z + B ((t, R t z), (S t z, S t z)))
  have hZ (t : ℝ) (ht : t ∈ Icc tau T) : Qj (Z t) := by
    let input : Qf c9 → (ℝ × W) × (W × W) :=
      fun z => ((t, R t z), (S t z, S t z))
    have hi : Qj input :=
      (continuous_const.prodMk (R t).continuous).prodMk
        ((S t).continuous.prodMk (S t).continuous)
    have hm (z : Qf c9) : input z ∈ ((Icc a b ×ˢ U) ×ˢ univ) :=
      ⟨⟨htime ht, hRU t z⟩, mem_univ _⟩
    exact ((G t).continuous.smul (S t).continuous).add
      (((V t).continuous.pow 2).smul ((H t).continuous.add
        (hB.comp_continuous (f := input) hi hm)))
  have b5c (t : ℝ) (ht : t ∈ Icc tau T) (x : ℝ) :
      HasDerivAt (fun y : ℝ => R t (y : Qf c9))
        (p t (x : Qf c9)) x := by
    simpa only [R, p, V, S, grE t ht, ContinuousMap.coe_mk] using fO ⟨t, ht⟩ x
  have grF (t : ℝ) (ht : t ∈ Icc tau T) (x : ℝ) :
      HasDerivAt (fun y : ℝ => p t (y : Qf c9))
        (Z t (x : Qf c9)) x := by
    have htv : (pi t : ℝ) = t := congrArg Subtype.val (grE t ht)
    have hb : B ((t, R t (x : Qf c9)),
        (S t (x : Qf c9), S t (x : Qf c9))) =
        B (((pi t : ℝ), R t (x : Qf c9)),
          (S t (x : Qf c9), S t (x : Qf c9))) :=
      congrArg (fun u : ℝ => B ((u, R t (x : Qf c9)),
        (S t (x : Qf c9), S t (x : Qf c9)))) htv.symm
    dsimp only [Z]
    rw [hb]
    simpa +instances only [p, B, R, V, S, H, G, ContinuousMap.coe_mk] using!
      kJ (pi t) x
  have czo (t : ℝ) (ht : t ∈ Icc tau T) :
      ContDiff ℝ 1 (fun x : ℝ => p t (x : Qf c9)) := by
    apply contDiff_one_iff_hasFDerivAt.mpr
    exact ⟨fun x => (1 : ℝ →L[ℝ] ℝ).smulRight (Z t (x : Qf c9)),
      (ContinuousLinearMap.smulRightL ℝ ℝ W 1).continuous.comp
        ((hZ t ht).comp (AddCircle.continuous_mk' c9)),
      fun x => (grF t ht x).hasFDerivAt⟩
  have tG5 (t : ℝ) (ht : t ∈ Icc tau T) :
      ContDiff ℝ 2 (fun x : ℝ => R t (x : Qf c9)) := by
    apply (contDiff_succ_iff_hasFDerivAt (n := 1)).mpr
    exact ⟨fun x => (1 : ℝ →L[ℝ] ℝ).smulRight (p t (x : Qf c9)),
      (ContinuousLinearMap.smulRightL ℝ ℝ W 1).contDiff.comp (czo t ht),
      fun x => (b5c t ht x).hasFDerivAt⟩
  have kYM (t : ℝ) (ht : t ∈ Icc tau T) :
      Ql 𝓘(ℝ, ℝ) (𝓡 n) 2 (fun x => d x t) :=
    (hρ.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).comp_contMDiff
      (tG5 t ht).contMDiff (fun x => hRU t (x : Qf c9))
  have d7 := (cG1 F hU hρ
    (f := fun _ => 0) contMDiff_const).1.continuousOn
  have hunit (t : ℝ) (ht : t ∈ Icc tau T) (x : ℝ) :
      (F.metric t).inner (d x t)
        (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (R t (x : Qf c9))
          (S t (x : Qf c9)))
        (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (R t (x : Qf c9))
          (S t (x : Qf c9))) = 1 := by
    let f : ℝ → ℝ := fun u => (F.metric u).inner (d x u)
      (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (R u (x : Qf c9))
        (S u (x : Qf c9)))
      (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (R u (x : Qf c9))
        (S u (x : Qf c9)))
    have hf : Qk f (Icc tau T) :=
      d7.comp ((continuous_id.prodMk ((continuous_eval_const
        (x : Qf c9)).comp hR)).prodMk
          ((continuous_eval_const (x : Qf c9)).comp hS)).continuousOn
        (fun u hu => ⟨⟨htime hu, hRU u _⟩, mem_univ _⟩)
    apply ((hf t ht).mono Ico_subset_Icc_self).eq_const_of_mem_closure
      (by rw [closure_Ico htT.ne]; exact ht)
    intro u hu
    obtain ⟨hru, hsu, _hhu, hvu, _hgu⟩ :=
      hrep ⟨u, Ico_subset_Icc_self hu⟩ hu.2 x
    have tG6 : oc F c u x ≠ 0 := by
      rw [← hvu]
      exact (alA ⟨u, Ico_subset_Icc_self hu⟩ _).ne'
    have huc : (F.metric u).inner (c x u) (afv F c u x)
        (afv F c u x) = 1 := by
      simp only [afv, map_smul, smul_apply, smul_eq_mul]
      rw [← cr6 F c u x]
      field_simp [tG6]
    let og4 : W × W → ℝ := fun z => (F.metric u).inner (ρ z.1)
      (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1 z.2) (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1 z.2)
    have grG : R u (x : Qf c9) = e (c x u) := by
      dsimp only [R]
      rw [grE u (Ico_subset_Icc_self hu)]
      exact hru
    have fIf : S u (x : Qf c9) =
        (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x u) (afv F c u x) : W) := by
      dsimp only [S]
      rw [grE u (Ico_subset_Icc_self hu)]
      exact hsu
    change og4 (R u (x : AddCircle c9), S u (x : AddCircle c9)) = 1
    rw [grG, fIf]
    dsimp only [og4]
    erw [hleft, hρe]
    exact huc
  have abx (t : ℝ) (ht : t ∈ Icc tau T) (x : ℝ) :
      jV (fun y => d y t) x = V t (x : Qf c9) •
        mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (R t (x : Qf c9))
          (S t (x : Qf c9)) := by
    have hchain := mfderiv_comp x
      ((hρ.contMDiffAt (hU.mem_nhds (hRU t _))).mdifferentiableAt (by simp))
      (b5c t ht x).differentiableAt.mdifferentiableAt
    have hv := congrArg (fun L : ℝ →L[ℝ] Qb (𝓡 n) (d x t) => L 1) hchain
    rw [mfderiv_eq_fderiv, (b5c t ht x).hasFDerivAt.fderiv] at hv
    change jV (fun y => d y t) x =
      mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (R t (x : Qf c9))
        ((1 : ℝ) • p t (x : Qf c9)) at hv
    simpa only [one_smul, p, ContinuousMap.coe_mk, map_smul] using! hv
  have ajq (t : ℝ) (ht : t ∈ Icc tau T) (x : ℝ) :
      (jV (fun y => d y t) x : Qb (𝓡 n) (d x t)) ≠ 0 := by
    have hv := abx t ht x
    rw [hv]
    apply smul_ne_zero (hpos t _).ne'
    intro hz
    simpa [hz] using hunit t ht x
  have oM (t : ℝ) (ht : t ∈ Icc tau T) (x : ℝ) :
      oc F d t x = V t (x : Qf c9) := by
    change Real.sqrt ((F.metric t).inner (d x t)
      (jV (fun y => d y t) x) (jV (fun y => d y t) x)) = _
    rw [abx t ht x]
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [hunit t ht x]
    simp only [mul_one]
    rw [← pow_two, Real.sqrt_sq (hpos t _).le]
  have oR (t : ℝ) (ht : t ∈ Icc tau T) (x : ℝ) :
      deriv (oc F d t) x = G t (x : Qf c9) := by
    rw [show oc F d t = (fun y : ℝ => V t (y : AddCircle c9)) from
      funext (oM t ht)]
    simpa only [V, G, grE t ht] using (dNx ⟨t, ht⟩ x).deriv
  have hpush (t : ℝ) (ht : t ∈ Icc tau T) (x : ℝ) :
      (mfderiv (𝓡 n) 𝓘(ℝ, W) e (d x t)
        (jV (fun y => d y t) x) : W) = p t (x : Qf c9) := by
    have hdc : Ql 𝓘(ℝ, ℝ) (𝓡 n) 1 (fun y => d y t) :=
      (kYM t ht).of_le (by norm_num)
    have hd := (((he.of_le (by norm_num)).comp hdc).contDiff.differentiable
      (by norm_num) x).hasDerivAt
    have hchain := mfderiv_comp x (he.mdifferentiable (by simp)).mdifferentiableAt
      ((hdc x).mdifferentiableAt (by norm_num))
    rw [mfderiv_eq_fderiv] at hchain
    have hde := hd.congr_deriv (congrArg (fun L : ℝ →L[ℝ] W => L 1) hchain)
    exact (hde.congr_of_eventuallyEq
      (Eventually.of_forall (fun y => (hfix t y).symm))).unique (b5c t ht x)
  have kq (t : ℝ) (ht : t ∈ Icc tau T) (x : ℝ) :
      (mfderiv (𝓡 n) 𝓘(ℝ, W) e (d x t)
        (adK F d t x) : W) = H t (x : Qf c9) := by
    let v0 := V t (x : Qf c9)
    let S0 : Qb (𝓡 n) (d x t) :=
      mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (R t (x : Qf c9))
        (S t (x : Qf c9))
    have hv0 : v0 ≠ 0 := (hpos t _).ne'
    have jg : auE (F.connection t) e (d x t) (v0 • S0) (v0 • S0) =
        v0 ^ 2 • auE (F.connection t) e (d x t) S0 S0 := by
      ext i
      have hei : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun q => e q i) :=
        (EuclideanSpace.proj i).contDiff.contMDiff.comp he
      obtain ⟨L, hL⟩ := (M04.cG3 (F.connection t) hei).1 (d x t)
      have h0 (Y Q : Qb (𝓡 n) (d x t)) :
          Function.update ![S0, Q] 0 Y = ![Y, Q] := by
        ext k
        fin_cases k <;> simp [Function.update]
      have h1 (Y : Qb (𝓡 n) (d x t)) :
          Function.update ![S0, S0] 1 Y = ![S0, Y] := by
        ext k
        fin_cases k <;> simp [Function.update]
      have hfst : (F.connection t).k8 (fun q => e q i) (d x t) (v0 • S0) (v0 • S0) =
          v0 * (F.connection t).k8 (fun q => e q i) (d x t) S0 (v0 • S0) := by
        simpa only [h0, ← hL, smul_eq_mul] using! L.map_update_smul ![S0, v0 • S0] 0 v0 S0
      have hsnd : (F.connection t).k8 (fun q => e q i) (d x t) S0 (v0 • S0) =
          v0 * (F.connection t).k8 (fun q => e q i) (d x t) S0 S0 := by
        simpa only [h1, ← hL, smul_eq_mul] using! L.map_update_smul ![S0, S0] 1 v0 S0
      change (F.connection t).k8 (fun q => e q i) (d x t) (v0 • S0) (v0 • S0) =
        v0 ^ 2 * (F.connection t).k8 (fun q => e q i) (d x t) S0 S0
      rw [hfst, hsnd]
      ring
    have hacc := fHL F he d
      (kYM t ht) (ajq t ht) x
    have heq : (fun y => e (d y t)) = (fun y : ℝ => R t (y : Qf c9)) :=
      funext (hfix t)
    have hder : deriv (fun y : ℝ => R t (y : Qf c9)) =
        (fun y : ℝ => p t (y : Qf c9)) :=
      funext (fun y => (b5c t ht y).deriv)
    rw [abx t ht x, jg, heq, hder, (grF t ht x).deriv,
      oM t ht x, oR t ht x] at hacc
    apply PiLp.ext
    intro i
    have hi := congrArg (fun z : W => z i) hacc
    simp only [Z, p, ContinuousMap.coe_mk, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul] at hi
    change _ = (v0 ^ 2)⁻¹ *
      (G t (x : Qf c9) * (S t (x : Qf c9)).ofLp i +
        v0 ^ 2 * ((H t (x : Qf c9)).ofLp i +
          (auE (F.connection t) e (d x t) S0 S0).ofLp i) -
        v0 ^ 2 * (auE (F.connection t) e (d x t) S0 S0).ofLp i) -
      (G t (x : Qf c9) / v0 ^ 3) *
        (v0 * (S t (x : Qf c9)).ofLp i) at hi
    field_simp [hv0] at hi
    apply mul_right_cancel₀ (pow_ne_zero 2 hv0)
    nlinarith only [hi]
  have aox : Qg 𝓘(ℝ, ℝ × ℝ) (𝓡 n) 1
      (fun z : ℝ × ℝ => d z.1 z.2) (univ ×ˢ Ioo tau T) := by
    apply (hc.bE3.mono ?_).congr (fun z hz => hagree z.2
      (Ioo_subset_Ico_self hz.2) z.1)
    rw [interior_Ico]
    exact fun z hz => ⟨mem_univ _, hat.trans hz.2.1, hz.2.2⟩
  refine ⟨d, ?_, hagree⟩
  refine ⟨htime, ?_, kYM, ?_, ajq, bH6, ?_, ?_, ?_⟩
  · intro t _ x
    simp only [d, AddCircle.coe_add_period]
  · simpa only [interior_Icc] using aox
  · apply d5g he hU heU hρ hρe
      (fun z : ℝ × ℝ => d z.1 z.2)
      (fun z => jV (fun y => d y z.2) z.1) bH6
    exact (kYL p hp).continuousOn.congr (fun z hz => hpush z.2 hz.2 z.1)
  · apply d5g he hU heU hρ hρe
      (fun z : ℝ × ℝ => d z.1 z.2) (fun z => adK F d z.2 z.1) bH6
    exact (kYL H hH).continuousOn.congr (fun z hz => kq z.2 hz.2 z.1)
  · intro t ht x
    rw [interior_Icc] at ht
    have heq : (fun u => d x u) =ᶠ[𝓝 t] (fun u => c x u) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
      exact hagree u (Ioo_subset_Ico_self hu) x
    have aev : jV (n := n) (fun u => d x u) t =
        jV (n := n) (fun u => c x u) t := by
      unfold jV
      rw [heq.mfderiv_eq]
      rfl
    have sO : (fun y => d y t) = (fun y => c y t) :=
      funext (hagree t (Ioo_subset_Ico_self ht))
    have acn : adK F d t x = adK F c t x :=
      congrArg (fun q : ℝ → M => adK F (fun y _ => q y) t x) sO
    rw [aev, acn]
    exact hc.equation t (by rw [interior_Ico]; exact ⟨hat.trans ht.1, ht.2⟩) x
end PoincareMT.u9
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.oz
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M] [Qh M] [Qi M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qo M]
theorem p2Y (jo : kD.{u})
    (K : oz n M) (t : ℝ) (ht : t ≤ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : M,
      (K.flow.connection t).bEA C x := by
  obtain ⟨C, hC, hbound⟩ := K.a72 t ht
  refine ⟨(n : ℝ) ^ 2 * C, by positivity, ?_⟩
  intro x U hU
  have hop := ((K.flow.connection t).eay
    (jo.acO n M _ _) x (K.au2 t ht x)).2 U hU
  apply hop.trans
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact (le_abs_self _).trans (((K.flow.connection t).bkD x).trans
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hbound x)) (sq_nonneg _)))
theorem ahx (jo : kD.{u})
    (cvr : b6A.{u}) (K : oz n M)
    (t : ℝ) (ht : t ≤ 0) (x : M) :
    0 < (K.flow.connection t).aF x := by
  have ht' : t - 1 ≤ 0 := by linarith
  obtain ⟨p, hp⟩ := K.a6N (t - 1) ht'
  have hnorm : 0 ≤ (K.flow.connection (t - 1)).iQ p := Real.sqrt_nonneg _
  have fes : 0 < (K.flow.connection (t - 1)).iQ p :=
    lt_of_le_of_ne hnorm hp.symm
  have hscalar : 0 < (K.flow.connection (t - 1)).aF p := by
    have hb := (K.flow.connection (t - 1)).b1X
      (jo.acO n M _ _) p (K.au2 _ ht' p)
    exact (mul_pos_iff.mp (fes.trans_le hb)).resolve_right
      (fun h => (not_lt_of_ge (sq_nonneg (n : ℝ))) h.1) |>.2
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(K.flow.metric t).toRiemannianMetric⟩
  have hfinite : Manifold.riemannianEDist (𝓡 n) p x < ⊤ :=
    lt_top_iff_ne_top.mpr ((K.flow.metric t).edist_ne_top p x)
  obtain ⟨γ, hγa, hγb, hγ, _⟩ :=
    Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hfinite
      (by linarith : t - 1 < t)
  have hi := cvr.lGN n M K.flow K.complete
    K.au2 (K.p2Y jo) K.a6N
    (t - 1) t (by linarith) ht γ hγ.contMDiffOn p x hγa hγb
  exact (mul_pos hscalar (Real.exp_pos _)).trans_le hi
theorem eWz (jo : kD.{u})
    (cvr : b6A.{u}) (K : oz n M)
    (t : ℝ) (ht : t ≤ 0) (x : M) :
    ∃ dR : ℝ, Qq (fun s => (K.flow.connection s).aF x)
      dR (Iic 0) t ∧ 0 ≤ dR := by
  obtain ⟨dR, hdR, hineq⟩ := cvr.fkB n M K.flow K.complete
    K.au2 (K.p2Y jo) K.a6N t ht x 0
  refine ⟨dR, hdR, ?_⟩
  have hzero : (K.flow.connection t).e4 x 0 0 = 0 := by
    rw [(K.flow.connection t).emT x 0 0]
    simp
  simpa only [hzero, map_zero, mul_zero, add_zero] using hineq
theorem cS9 (jo : kD.{u})
    (cvr : b6A.{u}) (K : oz n M)
    (s t : ℝ) (hst : s ≤ t) (ht : t ≤ 0) (x : M) :
    (K.flow.connection s).aF x ≤ (K.flow.connection t).aF x := by
  classical
  have hm : MonotoneOn (fun t => (K.flow.connection t).aF x) (Iic 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic 0)
      (fun t ht => (K.eWz jo cvr t ht x).choose_spec.1.continuousWithinAt)
      (f' := fun t => if ht : t ≤ 0 then
        (K.eWz jo cvr t ht x).choose else 0)
    · intro t ht
      have ht' : t ∈ Iic (0 : ℝ) := interior_subset ht
      simpa only [dif_pos (show t ≤ 0 from ht')] using
        (K.eWz jo cvr t ht' x).choose_spec.1.mono
          (show interior (Iic (0 : ℝ)) ⊆ Iic 0 from interior_subset)
    · intro t ht
      have ht' : t ∈ Iic (0 : ℝ) := interior_subset ht
      simpa only [dif_pos (show t ≤ 0 from ht')] using
        (K.eWz jo cvr t ht' x).choose_spec.2
  exact hm (hst.trans ht) ht hst
theorem mbY (jo : kD.{u})
    (K : oz n M) (t : ℝ) (ht : t ≤ 0) (x : M)
    (v : Qb (𝓡 n) x) :
    0 ≤ (K.flow.connection t).e4 x v v ∧
      (K.flow.connection t).e4 x v v ≤
        (K.flow.connection t).aF x * (K.flow.metric t).inner x v v :=
  (K.flow.connection t).aH9
    (jo.acO n M _ _) x (K.au2 t ht x) v
theorem gKR (jo : kD.{u})
    (K : oz n M) (s t : ℝ) (hst : s ≤ t) (ht : t ≤ 0)
    (x : M) (v : Qb (𝓡 n) x) :
    (K.flow.metric t).inner x v v ≤ (K.flow.metric s).inner x v v := by
  have hm : AntitoneOn (fun t => (K.flow.metric t).inner x v v) (Iic 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic 0)
      (fun t ht => (K.flow.equation t ht x v v).continuousWithinAt)
      (f' := fun t => -2 * (K.flow.connection t).e4 x v v)
    · intro t ht
      exact (K.flow.equation t (interior_subset ht) x v v).mono interior_subset
    · intro t ht
      exact mul_nonpos_of_nonpos_of_nonneg (by norm_num)
        (K.mbY jo t (show t ∈ Iic (0 : ℝ) from interior_subset ht) x v).1
  exact hm (hst.trans ht) ht hst
theorem fph (jo : kD.{u})
    (K : oz n M) (s t : ℝ) (hst : s ≤ t) (ht : t ≤ 0) (x y : M) :
    (K.flow.metric t).edist x y ≤ (K.flow.metric s).edist x y := by
  have h := RiemannianMetric.bSm
    (K.flow.metric s) (K.flow.metric t) (F := id) contMDiff_id
    (C := 1) zero_lt_one (fun z v => by
      simpa using K.gKR jo s t hst ht z v) x y
  simpa using h
end PoincareMT.oz
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.oz
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M] [Qh M] [Qi M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qo M]
theorem p27 (K : oz n M)
    (t : ℝ) (ht : t ≤ 0)
    (aDO : (K.flow.connection t).adt) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : M,
      (K.flow.connection t).bEA C x := by
  obtain ⟨C, hC, hbound⟩ := K.a72 t ht
  refine ⟨(n : ℝ) ^ 2 * C, by positivity, ?_⟩
  intro x U hU
  have hop := ((K.flow.connection t).eay
    aDO x (K.au2 t ht x)).2 U hU
  apply hop.trans
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact (le_abs_self _).trans
    (((K.flow.connection t).bkD x).trans
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hbound x)) (sq_nonneg _)))
theorem p26 (K : oz n M)
    (eQ6 : ∀ t ≤ 0, ∀ x : M, ∀ v : Qb (𝓡 n) x,
      ∃ dR : ℝ,
        Qq (fun s => (K.flow.connection s).aF x) dR
          (Iic 0) t ∧
        dR + 2 * (mvfderiv (𝓡 n)
          (fun y => (K.flow.connection t).aF y) x) v +
          2 * (K.flow.connection t).e4 x v v ≥ 0)
    (s t : ℝ) (hst : s ≤ t) (ht : t ≤ 0) (x : M) :
    (K.flow.connection s).aF x ≤
      (K.flow.connection t).aF x := by
  classical
  have hderiv (a : ℝ) (ha : a ≤ 0) :
      ∃ dR : ℝ,
        Qq (fun b => (K.flow.connection b).aF x) dR
          (Iic 0) a ∧ 0 ≤ dR := by
    obtain ⟨dR, hdR, hi⟩ := eQ6 a ha x 0
    refine ⟨dR, hdR, ?_⟩
    have hz : (K.flow.connection a).e4 x 0 0 = 0 := by
      rw [(K.flow.connection a).emT x 0 0]
      simp
    simpa only [hz, map_zero, mul_zero, add_zero] using hi
  have hm : MonotoneOn (fun a => (K.flow.connection a).aF x) (Iic 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic 0)
      (fun a ha => (hderiv a ha).choose_spec.1.continuousWithinAt)
      (f' := fun a => if ha : a ≤ 0 then (hderiv a ha).choose else 0)
    · intro a ha
      have ha' : a ∈ Iic (0 : ℝ) := interior_subset ha
      simpa only [dif_pos (show a ≤ 0 from ha')] using
        (hderiv a ha').choose_spec.1.mono
          (show interior (Iic (0 : ℝ)) ⊆ Iic 0 from interior_subset)
    · intro a ha
      have ha' : a ∈ Iic (0 : ℝ) := interior_subset ha
      simpa only [dif_pos (show a ≤ 0 from ha')] using (hderiv a ha').choose_spec.2
  exact hm (hst.trans ht) ht hst
theorem yzH (K : oz n M)
    (t : ℝ) (ht : t ≤ 0)
    (aDO : (K.flow.connection t).adt) :
    ∃ x : M, 0 < (K.flow.connection t).aF x := by
  obtain ⟨x, hx⟩ := K.a6N t ht
  refine ⟨x, ?_⟩
  have hpos : 0 < (K.flow.connection t).iQ x :=
    lt_of_le_of_ne (Real.sqrt_nonneg _) hx.symm
  exact hpos.trans_le
    ((K.flow.connection t).cq0 aDO x
      (K.au2 t ht x))
theorem p28 (K : oz n M)
    (aDO : ∀ t ≤ 0, (K.flow.connection t).adt)
    (dpv : ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ x : M,
      (K.flow.connection s).aF x ≤
        (K.flow.connection t).aF x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≤ 0, ∀ x : M,
      (K.flow.connection t).iQ x ≤ C := by
  obtain ⟨C, hC, hbound⟩ := K.a72 0 le_rfl
  refine ⟨(n : ℝ) * C, by positivity, ?_⟩
  intro t ht x
  calc
    _ ≤ (K.flow.connection t).aF x :=
      (K.flow.connection t).cq0
        (aDO t ht) x (K.au2 t ht x)
    _ ≤ (K.flow.connection 0).aF x := dpv t 0 ht le_rfl x
    _ ≤ (n : ℝ) * (K.flow.connection 0).iQ x :=
      (K.flow.connection 0).b82 x
    _ ≤ (n : ℝ) * C :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hbound x)) (Nat.cast_nonneg n)
end PoincareMT.oz
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.M30
private theorem p8L {r : ℝ} (hr : 4 < r) :
    r ^ (-1 / 2 : ℝ) < 1 / 2 := by
  calc
    _ < (4 : ℝ) ^ (-1 / 2 : ℝ) :=
      Real.rpow_lt_rpow_of_neg (by norm_num) hr (by norm_num)
    _ = _ := by norm_num [neg_div, Real.rpow_neg, ← Real.sqrt_eq_rpow]
theorem yOJ
    {M : Type u} [Qc M] [T2Space M] [T3Space M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    [Qh M] [Qi M]
    {g : RiemannianMetric 3 M} (D : aO g)
    {epsilon C : ℝ} {x : M} (hx : 4 < D.aF x)
    (hshape :
      (∃ N : d9 g,
        N.epsilon = 2 * epsilon ∧ N.connection = D ∧ N.center = x) ∨
      (∃ N : d9 g, ∃ W : Set M,
        N.epsilon = 2 * epsilon ∧ N.connection = D ∧
        IsOpen W ∧ Qm (closure W) ∧ x ∈ W ∧ x ∉ N.carrier ∧
        frontier W = N.lK ∧
        W ∩ N.carrier = N.region (-N.epsilon⁻¹) 0 ∧
        closure W ⊆ g.ball x
          (8 * max 1 C * D.aF x ^ (-1 / 2 : ℝ)) ∧
        (4 * max 1 C * D.aF x)⁻¹ ≤ N.scale ^ 2 ∧
        N.scale ^ 2 ≤ 4 * max 1 C / D.aF x)) :
    ∃ N : d9 g,
      N.epsilon = 2 * epsilon ∧ N.connection = D ∧
      D.aF x ≤ 4 * max 1 C * D.aF N.center ∧
      N.carrier ⊆ g.ball x
        (4 * max 1 C + (2 * Real.pi + 2 * (2 * epsilon)⁻¹) * max 1 C + 1) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let d := max 1 C
  have hd : 1 ≤ d := le_max_left _ _
  have akF : 0 < d := zero_lt_one.trans_le hd
  have hxpos : 0 < D.aF x := by linarith
  have ach : ∃ N : d9 g,
      N.epsilon = 2 * epsilon ∧ N.connection = D ∧
      D.aF x ≤ 4 * d * D.aF N.center ∧
      N.scale ≤ d ∧ g.edist x N.center ≤ ENNReal.ofReal (4 * d) := by
    rcases hshape with ⟨N, bFc, cb2, baI⟩ |
      ⟨N, W, bFc, cb2, _hW, _hWcompact, _hxW, _hxN,
        afW, _hregion, hball, _hlower, j4⟩
    · have jg : N.scale < 1 / 2 := by
        rw [N.aye, cb2, baI]
        exact p8L hx
      refine ⟨N, bFc, cb2, ?_, by linarith, ?_⟩
      · rw [baI]
        nlinarith
      · rw [baI]
        simp only [RiemannianMetric.edist, Manifold.riemannianEDist_self]
        exact bot_le
    · have mgu : 0 < D.aF N.center := by
        rw [← cb2]
        exact N.aiy
      have aek : N.scale ^ 2 = (D.aF N.center)⁻¹ := by
        rw [N.aye, cb2,
          ← Real.rpow_mul_natCast mgu.le (-1 / 2) 2]
        norm_num [Real.rpow_neg_one]
      have hunit : D.aF N.center * N.scale ^ 2 = 1 := by
        rw [aek, mul_inv_cancel₀ mgu.ne']
      have bp0 : N.scale ^ 2 * D.aF x ≤ 4 * d :=
        (le_div_iff₀ hxpos).mp j4
      have hratio : D.aF x ≤ 4 * d * D.aF N.center := by
        calc
          _ = D.aF N.center * (N.scale ^ 2 * D.aF x) := by
            rw [← mul_assoc, hunit, one_mul]
          _ ≤ D.aF N.center * (4 * d) :=
            mul_le_mul_of_nonneg_left bp0 mgu.le
          _ = _ := mul_comm _ _
      have cQ : N.scale ^ 2 < d := by
        have hquot : 4 * d / D.aF x < d :=
          (div_lt_iff₀ hxpos).mpr (by nlinarith)
        exact j4.trans_lt hquot
      have jg : N.scale ≤ d := by nlinarith [N.iO]
      have hcenter : N.center ∈ closure W := by
        apply frontier_subset_closure
        rw [afW]
        exact N.aay
      have hdist : g.edist x N.center ≤ ENNReal.ofReal (4 * d) := by
        apply (hball hcenter).le.trans
        apply ENNReal.ofReal_le_ofReal
        have hh := mul_lt_mul_of_pos_left (p8L hx)
          (show (0 : ℝ) < 8 * d by positivity)
        linarith
      exact ⟨N, bFc, cb2, hratio, jg, hdist⟩
  obtain ⟨N, bFc, cb2, hratio, jg, hcenter⟩ := ach
  refine ⟨N, bFc, cb2, hratio, ?_⟩
  intro z hz
  have aB6 : 0 < 2 * Real.pi + 2 * (2 * epsilon)⁻¹ := by
    rw [← bFc]
    exact add_pos (mul_pos (by norm_num) Real.pi_pos)
      (mul_pos (by norm_num) (inv_pos.mpr N.epsilon_pos))
  have hdiam := N.eSf hz
  rw [bFc] at hdiam
  change g.edist x z < ENNReal.ofReal
    (4 * d + (2 * Real.pi + 2 * (2 * epsilon)⁻¹) * d + 1)
  calc
    _ ≤ g.edist x N.center + g.edist N.center z :=
      Manifold.riemannianEDist_triangle
    _ ≤ ENNReal.ofReal (4 * d) +
        ENNReal.ofReal ((2 * Real.pi + 2 * (2 * epsilon)⁻¹) * d) :=
      add_le_add hcenter (hdiam.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left jg aB6.le)))
    _ = ENNReal.ofReal (4 * d + (2 * Real.pi + 2 * (2 * epsilon)⁻¹) * d) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    _ < _ := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.M30
theorem p89
    {n : ℕ} {M : Type u} [Qc M] [T2Space M]
    [T3Space M] [SecondCountableTopology M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (hC : kD.{u}) (hH : b6A.{u})
    {a b : ℝ} (hab : a < b) (F : bY n M (Ioc a b))
    (hcomplete : ∀ t ∈ Ioc a b, mC (F.metric t))
    (yZ : ∀ t ∈ Ioc a b, ∀ x,
      (F.connection t).aaO x)
    (hbounded : ∀ t ∈ Ioc a b, ∃ B : ℝ, 0 ≤ B ∧
      ∀ x, (F.connection t).iQ x ≤ B)
    (x : M) :
    MonotoneOn (fun t => (t - a) * (F.connection t).aF x) (Ioc a b) := by
  let G := Poincare.Geometry.bY.ad8.asr F
    Ioo_subset_Ioc_self ordConnected_Ioo
    (show (Ioo a b).Nontrivial from
      ⟨(2 * a + b) / 3, ⟨by linarith, by linarith⟩,
        (a + 2 * b) / 3, ⟨by linarith, by linarith⟩, by linarith⟩)
  have hbound (t : ℝ) (ht : t ∈ Ioo a b) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ y : M,
        aO.bEA (G.connection t) B y := by
    obtain ⟨B, hB, hb⟩ := hbounded t (Ioo_subset_Ioc_self ht)
    refine ⟨(n : ℝ) ^ 2 * B, mul_nonneg (sq_nonneg _) hB, ?_⟩
    intro y A hA
    have hscalar : (F.connection t).aF y ≤ (n : ℝ) ^ 2 * B :=
      (le_abs_self _).trans
        (((F.connection t).bkD y).trans
          (mul_le_mul_of_nonneg_left (hb y) (sq_nonneg _)))
    exact (((F.connection t).eay
      (hC.acO n M (F.metric t) (F.connection t)) y
      (yZ t (Ioo_subset_Ioc_self ht) y)).2 A hA).trans
        (mul_le_mul_of_nonneg_right hscalar (by positivity))
  have hB7 (t : ℝ) (ht : t ∈ Ioo a b) :
      0 ≤ (F.connection t).laplacian (F.connection t).aF x +
        2 * (F.connection t).z6 x +
        (F.connection t).aF x / (t - a) := by
    obtain ⟨dR, hdR, hineq⟩ := hH.phj n M a b hab G
      (fun s hs => hcomplete s (Ioo_subset_Ioc_self hs))
      (fun s hs => yZ s (Ioo_subset_Ioc_self hs)) hbound t ht x 0
    have ay2 := (hC.ay4 n M (Ioc a b) F t
      (Ioo_subset_Ioc_self ht) x).mono Ioo_subset_Ioc_self
    have heq := (hdR.hasDerivAt (isOpen_Ioo.mem_nhds ht)).unique
      (ay2.hasDerivAt (isOpen_Ioo.mem_nhds ht))
    have hzero : (F.connection t).e4 x 0 0 = 0 := by
      rw [aO.emT]
      simp only [map_zero, mul_zero, Finset.sum_const_zero]
    change 0 ≤ dR + (F.connection t).aF x / (t - a) +
      2 * mvfderiv (𝓡 n) (fun y => (F.connection t).aF y) x 0 +
      2 * (F.connection t).e4 x 0 0 at hineq
    simpa only [heq, map_zero, hzero, mul_zero, add_zero] using hineq
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc a b)
    ((continuousOn_id.sub continuousOn_const).mul
      (Poincare.Geometry.bY.ad8.evs
        hC (Ioc a b) F x))
    (f' := fun t => (F.connection t).aF x + (t - a) *
      ((F.connection t).laplacian (F.connection t).aF x +
        2 * (F.connection t).z6 x))
  · intro t ht
    rw [interior_Ioc] at ht ⊢
    have hd := (hC.ay4 n M (Ioc a b) F t
      (Ioo_subset_Ioc_self ht) x).mono Ioo_subset_Ioc_self
    simpa only [one_mul, id_eq, Pi.mul_def, Pi.sub_def] using
      ((hasDerivWithinAt_id t (Ioo a b)).sub_const a).mul hd
  · intro t ht
    rw [interior_Ioc] at ht
    have hpos : 0 < t - a := sub_pos.mpr ht.1
    have h := mul_nonneg hpos.le (hB7 t ht)
    rw [mul_add, mul_div_cancel₀ _ hpos.ne'] at h
    linarith
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space d5.t3Space d5.abd
theorem yPq
    (hC : kD.{u}) (hH : b6A.{u})
    {T : ℝ} (L : akC.{u} (Ioc (-T) 0)) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ t ∈ Ioc (-T) 0,
      ∀ x : L.carrier.carrier,
        (L.flow.connection t).aF x ≤ Q * T / (t + T) := by
  have hT : 0 < T := by linarith [L.zero_mem.1]
  have hbounded (t : ℝ) (ht : t ∈ Ioc (-T) 0) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ x : L.carrier.carrier,
        (L.flow.connection t).iQ x ≤ B := by
    obtain ⟨B, hB, hb⟩ := L.c2X {t}
      isCompact_singleton (singleton_subset_iff.mpr ht)
    exact ⟨B, hB, fun x => (le_abs_self _).trans (hb t (mem_singleton t) x)⟩
  obtain ⟨B, _hB, hb⟩ := hbounded 0 L.zero_mem
  refine ⟨max 1 (9 * B), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro t ht x
  have yP : (L.flow.connection 0).aF x ≤ max 1 (9 * B) := by
    have h := (le_abs_self _).trans
      (((L.flow.connection 0).bkD x).trans
        (mul_le_mul_of_nonneg_left (hb x) (sq_nonneg (3 : ℝ))))
    norm_num only [Nat.cast_ofNat, sq] at h
    exact h.trans (le_max_right _ _)
  have hmono := p89 hC hH
    (show -T < 0 by linarith) L.flow L.complete
    L.au2 hbounded x ht L.zero_mem ht.2
  have aiL := mul_le_mul_of_nonneg_left yP hT.le
  apply (le_div_iff₀ (show 0 < t + T by linarith [ht.1])).mpr
  simp only [sub_neg_eq_add, zero_add] at hmono
  nlinarith
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qc M] [T2Space M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
theorem u9M
    (N : d9 g) (D : aO g)
    (U : TopologicalSpace.Opens M) (hNU : N.carrier ⊆ (U : Set M))
    (hfinite : ∀ p q : U, adk g (U : Set M) (p : M) (q : M) ≠ ⊤) :
    letI := aD6 g U hfinite
    ∀ E : UniformSpace.Completion U,
      E ∉ range ((↑) : U → UniformSpace.Completion U) →
      ∀ x : U, N.center = (x : M) →
        (1 / 16 : ℝ) < D.aF x *
          dist (x : UniformSpace.Completion U) E ^ 2 := by
  let := aD6 g U hfinite
  intro E abY x hcenter
  have hx : (x : M) ∈ N.lK := hcenter ▸ N.aay
  have hr := (oPT N U hNU hfinite E abY x hx).2
  have hnormal := iG.c0X N D
  rw [hcenter] at hnormal
  have hQ : 0 < D.aF x := by
    have aek := sq_pos_of_pos N.iO
    nlinarith only [hnormal, aek]
  have aao : 0 < dist (x : UniformSpace.Completion U) E :=
    (div_pos N.iO (by norm_num : (0 : ℝ) < 4)).trans hr
  have hsq : (N.scale / 4) ^ 2 < dist (x : UniformSpace.Completion U) E ^ 2 := by
    have jg := N.iO
    nlinarith only [hr, jg, aao]
  have hmul := mul_lt_mul_of_pos_left hsq hQ
  nlinarith only [hmul, hnormal]
omit [Qc M] [T2Space M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M] in
theorem u9N :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ (1 / 200 : ℝ) ∧
      ∀ (M : Type u) [TopologicalSpace M] [T2Space M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
        [IsManifold (𝓡 3) ∞ M]
        (g : RiemannianMetric 3 M) (D : aO g) (X : Set M)
        (T : auu g X) (A : ae2 T.carrier)
        (U : TopologicalSpace.Opens M),
        (U : Set M) = A.tail true (1 / 2) → IsCompact (frontier (U : Set M)) →
        ∀ K : axp g, (U : Set M) ⊆ K.X → K.epsilon ≤ oB →
        (∀ B : ℝ, ∃ d : ℝ, 1 / 2 < d ∧ d < 1 ∧
          ∀ x ∈ T.carrier, d < (A.inverse x).2 → B < D.aF x) →
        ∀ hfinite : ∀ p q : U,
          adk g (U : Set M) (p : M) (q : M) ≠ ⊤,
        letI := aD6 g U hfinite
        ∀ E : UniformSpace.Completion U,
          E ∉ range ((↑) : U → UniformSpace.Completion U) →
          ∃ eta : ℝ, 0 < eta ∧ ∀ x : U,
            (3 / 4 : ℝ) ≤ (A.inverse x).2 →
            dist (x : UniformSpace.Completion U) E < eta →
              (1 / 16 : ℝ) < D.aF x *
                dist (x : UniformSpace.Completion U) E ^ 2 := by
  obtain ⟨oB, hpos, cQ, bfI⟩ := u9O.{u}
  refine ⟨oB, hpos, cQ, ?_⟩
  intro M _ _ _ _ g D X T A U hU cW K hUK hK bjc hfinite
  let := aD6 g U hfinite
  intro E abY
  have hUV : (U : Set M) ⊆ T.carrier := by
    rw [hU]
    exact A.c0Y true (by norm_num) (by norm_num)
  obtain ⟨B, hB⟩ := bfI M g D (U : Set M) U.isOpen cW
  obtain ⟨d, _hdhalf, hd1, tW⟩ := bjc B
  obtain ⟨eta, jh, ju⟩ :=
    ll9 T A U hU hfinite E abY d hd1
  refine ⟨eta, jh, ?_⟩
  intro x jG aao
  have fgF := tW x (hUV x.property) (ju x jG aao)
  obtain ⟨N, hN, hcenter⟩ := K.bCK x (hUK x.property)
  have aY0 : N.epsilon ≤ oB := (K.aR8 N hN).trans_le hK
  have hNU : N.carrier ⊆ (U : Set M) :=
    hB N aY0 (hcenter.symm ▸ x.property) (hcenter.symm ▸ fgF)
  exact u9M N D U hNU hfinite E abY x hcenter
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qc M] [T2Space M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qh M] [Qi M] [T3Space M]
  {g : RiemannianMetric 3 M} {X : Set M}
theorem u93
    (T : auu g X) (A : ae2 T.carrier)
    (U : TopologicalSpace.Opens M) (hU : (U : Set M) = A.tail true (1 / 2))
    (hA : at2 T.carrier A.asu T.cylinder.asu)
    (R : M → ℝ) (hR : ContinuousOn R T.carrier)
    (hratio : ∀ i ∈ T.chain.shape.active,
      ∀ y ∈ (T.chain.b9 i).carrier, ∀ z ∈ (T.chain.b9 i).carrier,
        R y ≤ 2 * R z)
    (bjc : ∀ B : ℝ, ∃ d : ℝ, 1 / 2 < d ∧ d < 1 ∧
      ∀ x ∈ T.carrier, d < (A.inverse x).2 → B < R x)
    (f : M → ℝ)
    (hfinite : ∀ p q : U, adk g (U : Set M) (p : M) (q : M) ≠ ⊤) :
    letI := aD6 g U hfinite
    ∀ (E : UniformSpace.Completion U) (alpha : ℝ),
      E ∉ range ((↑) : U → UniformSpace.Completion U) → 0 < alpha →
      (∀ eta : ℝ, 0 < eta → ∃ c : ℝ, 1 / 2 < c ∧ c < 1 ∧
        ∀ x : U, c < (A.inverse x).2 →
          dist (x : UniformSpace.Completion U) E < eta) →
      (∀ x : U, dist (x : UniformSpace.Completion U) E < alpha → 0 < f x) →
      (∀ p q : U, 0 < f p → 0 < f q →
        ∃ mu : ℝ → U, mu 0 = p ∧ mu 1 = q ∧ Continuous mu ∧
          (∀ t : ℝ, (3 / 4 : ℝ) ≤ (A.inverse (mu t)).2) ∧
          ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
            (ag0 g U).edist (mu s) (mu t) =
              ENNReal.ofReal |s - t| * (ag0 g U).edist p q) →
      ∀ m : PseudoMetricSpace (au1 E alpha),
        letI := m
        (∀ P Q : au1 E alpha, Tendsto
          (fun p : ℝ × ℝ => bhn (fun s t => dist (P.point s) (Q.point t)) p.1 p.2)
          ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ))) (𝓝 (dist P Q ^ 2))) →
        TotallyBounded (univ : Set (au1 E alpha)) := by
  classical
  let := aD6 g U hfinite
  intro E alpha abY aal htail avZ aDQ m
  let := m
  intro abE
  have hUV : (U : Set M) ⊆ T.carrier := by
    rw [hU]
    exact A.c0Y true (by norm_num) (by norm_num)
  have ju : ∀ x : U, dist (x : UniformSpace.Completion U) E < alpha →
      (3 / 4 : ℝ) ≤ (A.inverse x).2 :=
    oP2 T A U f hfinite
      E alpha avZ aDQ
  obtain ⟨c, index, hc, jBx, aaD, oL⟩ :=
    u95 T A R hR hratio bjc
  apply Metric.u96
  intro d0 hd0
  let eta : ℝ := d0 / 8
  have jh : 0 < eta := div_pos hd0 (by norm_num)
  obtain ⟨K, _hKpos, djE⟩ := u97.{u} jh
  refine ⟨K, ?_⟩
  intro P
  by_contra! eHA
  have abo : ∀ᶠ p : ℝ × ℝ in ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ))),
      ∀ i j : Fin (K + 1), i ≠ j →
        3 * d0 ^ 2 / 4 <
          bhn (fun s t => dist ((P i).point s) ((P j).point t)) p.1 p.2 := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _p hne => (hne hij).elim
    · have hsq : d0 ^ 2 ≤ dist (P i) (P j) ^ 2 :=
        (sq_le_sq₀ hd0.le dist_nonneg).mpr (eHA i j hij)
      have aby : 3 * d0 ^ 2 / 4 < dist (P i) (P j) ^ 2 := by
        nlinarith only [hsq, sq_pos_of_pos hd0]
      exact ((abE (P i) (P j)).eventually (lt_mem_nhds aby)).mono
        fun _p hp _hne => hp
  obtain ⟨S, hS, V, hV, hSV⟩ := Filter.mem_prod_iff.mp abo
  obtain ⟨a, ha, hIa⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp hS
  obtain ⟨b, hb, hIb⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp hV
  let tau : ℝ := min a b
  have kB : 0 < tau := lt_min ha hb
  have bOP (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) tau)
      (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) tau)
      (i j : Fin (K + 1)) (hij : i ≠ j) :
      3 * d0 ^ 2 / 4 <
        bhn (fun u v => dist ((P i).point u) ((P j).point v)) s t :=
    hSV (show (s, t) ∈ S ×ˢ V from
      ⟨hIa ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩,
        hIb ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩⟩) i j hij
  obtain ⟨d, _hdhalf, hd1, avF⟩ := htail tau kB
  have u98 : ∀ᶠ n in atTop, d < c n :=
    jBx.eventually (lt_mem_nhds hd1)
  have u99 : ∀ᶠ n in atTop, ∀ j : Fin (K + 1),
      (A.inverse ((P j).point (P j).length)).2 < c n := by
    apply Filter.eventually_all.mpr
    intro j
    exact jBx.eventually (lt_mem_nhds
      (A.auh ((P j).point (P j).length)
        (hUV ((P j).point (P j).length).property)).2.2)
  obtain ⟨n, hnD, vaa⟩ := (u98.and u99).exists
  let N := T.chain.b9 (index n)
  have hNU : N.carrier ⊆ (U : Set M) := by
    intro x hx
    have hh := (A.aIl true
      (lt_trans (by norm_num) (hc n).1) (hc n).2).mp (oL n hx)
    rw [hU]
    exact (A.aIl true (by norm_num) (by norm_num)).mpr
      ⟨hh.1, (hc n).1.trans hh.2⟩
  have mD (j : Fin (K + 1)) :
      ∃ v ∈ Ioo (0 : ℝ) (P j).length,
        ((P j).inward v : M) ∈ N.lK := by
    have afe : ContinuousOn (P j).inward (Ico (0 : ℝ) (P j).length) :=
      (P j).jBy.comp (continuous_const.sub continuous_id).continuousOn
        (fun t ht => ⟨sub_pos.mpr ht.2, sub_le_self _ ht.1⟩)
    have jG (t : ℝ) (ht : t ∈ Ico (0 : ℝ) (P j).length) :
        (3 / 4 : ℝ) ≤ (A.inverse ((P j).inward t)).2 := by
      apply ju
      rw [(P j).idZ t ht]
      have cQ := (P j).length_lt
      linarith only [cQ, ht.1, aal]
    apply oP3 T A U hU hA (index n)
      (aaD n) (hc n).1 (hc n).2 (oL n) hfinite E abY
      (P j).length (P j).length_pos (P j).inward afe jG
      (P j).idZ
    simpa only [au1.inward, sub_zero] using vaa j
  choose v hv a4l using mD
  let x : Fin (K + 1) → U := fun j => (P j).inward (v j)
  let s : Fin (K + 1) → ℝ := fun j => (P j).length - v j
  have agR (j : Fin (K + 1)) : 0 < s j := sub_pos.mpr (hv j).2
  have oP4 (j : Fin (K + 1)) :
      dist (x j : UniformSpace.Completion U) E = s j :=
    (P j).idZ (v j) ⟨(hv j).1.le, (hv j).2⟩
  have jBz (j : Fin (K + 1)) : s j < tau := by
    rw [← oP4 j]
    apply avF
    have h5D : (x j : M) ∈ N.carrier := N.abQ (a4l j)
    have hh := (A.aIl true
      (lt_trans (by norm_num) (hc n).1) (hc n).2).mp (oL n h5D)
    exact hnD.trans hh.2
  have b5Z (j : Fin (K + 1)) : N.scale / 4 ≤ s j := by
    have h := (oPT N U hNU hfinite E abY
      (x j) (a4l j)).2.le
    rwa [oP4 j] at h
  obtain ⟨i, j, hij, tO⟩ := djE M g N U
    (N.abQ.trans hNU) x a4l
  have hed : (ag0 g U).edist (x i) (x j) =
      ENNReal.ofReal (dist (x i) (x j)) := by
    change edist (x i) (x j) = _
    exact edist_dist _ _
  rw [hed] at tO
  have hdist : dist (x i) (x j) < eta * N.scale :=
    (ENNReal.ofReal_lt_ofReal_iff (mul_pos jh N.iO)).mp tO
  have hsq : dist (x i) (x j) ^ 2 < (eta * N.scale) ^ 2 :=
    (sq_lt_sq₀ dist_nonneg (mul_pos jh N.iO).le).mpr hdist
  have ad7 : N.scale ^ 2 / 16 ≤ s i * s j := by
    have h := mul_le_mul (b5Z i) (b5Z j)
      (div_nonneg N.iO.le (by norm_num)) (agR i).le
    nlinarith only [h]
  have j4 : bhn (fun u w => dist ((P i).point u) ((P j).point w))
      (s i) (s j) < d0 ^ 2 / 4 := by
    change (dist (x i) (x j) ^ 2 - (s i - s j) ^ 2) / (s i * s j) < d0 ^ 2 / 4
    apply (div_lt_iff₀ (mul_pos (agR i) (agR j))).mpr
    have abK := mul_le_mul_of_nonneg_left ad7
      (div_nonneg (sq_nonneg d0) (by norm_num : (0 : ℝ) ≤ 4))
    dsimp only [eta] at hsq
    nlinarith only [hsq, abK, sq_nonneg (s i - s j)]
  have jG := bOP (s i) ⟨agR i, jBz i⟩
    (s j) ⟨agR j, jBz j⟩ i j hij
  nlinarith only [jG, j4, sq_pos_of_pos hd0]
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qc M] [T2Space M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qh M] [Qi M] [T3Space M]
  {g : RiemannianMetric 3 M} {X : Set M}
theorem vaf
    (T : auu g X) (A : ae2 T.carrier)
    (U : TopologicalSpace.Opens M) (hU : (U : Set M) = A.tail true (1 / 2))
    (hA : at2 T.carrier A.asu T.cylinder.asu)
    (D : aO g)
    (hratio : ∀ i ∈ T.chain.shape.active,
      ∀ y ∈ (T.chain.b9 i).carrier, ∀ z ∈ (T.chain.b9 i).carrier,
        D.aF y ≤ 2 * D.aF z)
    (bjc : ∀ B : ℝ, ∃ d : ℝ, 1 / 2 < d ∧ d < 1 ∧
      ∀ x ∈ T.carrier, d < (A.inverse x).2 → B < D.aF x)
    (mo : ∀ x : U, 0 < D.aF x)
    (hfinite : ∀ p q : U, adk g (U : Set M) (p : M) (q : M) ≠ ⊤) :
    letI := aD6 g U hfinite
    ∀ E : UniformSpace.Completion U,
      E ∉ range ((↑) : U → UniformSpace.Completion U) →
      ∀ (alpha : ℝ) (P Q : au1 E alpha) (K : ℝ), 0 < K →
      Tendsto (fun z : ℝ × ℝ =>
        bhn (fun s t => dist (P.point s) (Q.point t)) z.1 z.2)
        ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ))) (𝓝 K) →
      (∀ s ∈ Ioc (0 : ℝ) P.length, (3 / 4 : ℝ) ≤ (A.inverse (P.point s)).2) →
      (∀ t ∈ Ioc (0 : ℝ) Q.length, (3 / 4 : ℝ) ≤ (A.inverse (Q.point t)).2) →
      ∃ eta B : ℝ, 0 < eta ∧ eta ≤ P.length ∧ 0 < B ∧
        ∀ s ∈ Ioo (0 : ℝ) eta, D.aF (P.point s) * s ^ 2 ≤ B := by
  classical
  let := aD6 g U hfinite
  intro E abY alpha P Q K hK abE jBE lmb
  let kappa : ℝ := min (K / 2) 1
  have aaS : 0 < kappa := lt_min (half_pos hK) zero_lt_one
  have c9b : kappa ≤ 1 := min_le_right _ _
  have vay : kappa < K := (min_le_left _ _).trans_lt (half_lt_self hK)
  obtain ⟨oP6, dAm, lmc, oP7, aDz⟩ :=
    vaz abE vay
  let B0 : ℝ := min (Q.length / 2) (lmc / 2)
  have hB0 : 0 < B0 := lt_min (half_pos Q.length_pos) (half_pos oP7)
  have vaA : B0 < Q.length := (min_le_left _ _).trans_lt (half_lt_self Q.length_pos)
  have vaB : B0 < lmc := (min_le_right _ _).trans_lt (half_lt_self oP7)
  have hUV : (U : Set M) ⊆ T.carrier := by
    rw [hU]
    exact A.c0Y true (by norm_num) (by norm_num)
  have a4m : (A.inverse (Q.point B0)).2 < 1 :=
    (A.auh (Q.point B0) (hUV (Q.point B0).property)).2.2
  obtain ⟨c, oP8, hc1⟩ := exists_between
    (max_lt (by norm_num : (1 / 2 : ℝ) < 1) a4m)
  have hc : 1 / 2 < c := (le_max_left _ _).trans_lt oP8
  have hstart : (A.inverse (Q.point B0)).2 < c := (le_max_right _ _).trans_lt oP8
  obtain ⟨d, _hdhalf, hd1, oL⟩ :=
    lmd T A D.aF
      D.ayr.continuousOn hratio bjc hc hc1
  obtain ⟨adu, aqQ, ju⟩ :=
    ll9 T A U hU hfinite E abY d hd1
  let eta : ℝ := min (min oP6 adu) P.length
  have jh : 0 < eta := lt_min (lt_min dAm aqQ) P.length_pos
  have jBC : eta ≤ P.length := min_le_right _ _
  let C : ℝ := 2 * T.epsilon⁻¹ + 8 * aJe
  have hC : 0 < C := by
    have hepsilon := inv_pos.mpr T.epsilon_pos
    have hL := cgh
    dsimp only [C]
    positivity
  refine ⟨eta, 4 * C ^ 2 / kappa, jh, jBC, by positivity, ?_⟩
  intro s hs
  have hsP : s ∈ Ioc (0 : ℝ) P.length := ⟨hs.1, hs.2.le.trans jBC⟩
  have vaC : s < oP6 := hs.2.trans_le
    ((min_le_left _ _).trans (min_le_left _ _))
  have vaD : s < adu := hs.2.trans_le
    ((min_le_left _ _).trans (min_le_right _ _))
  have cQ : dist (P.point s : UniformSpace.Completion U) E < adu := by
    rw [P.radius s hsP]
    exact vaD
  have tW := ju (P.point s) (jBE s hsP) cQ
  obtain ⟨i, hpoint⟩ := mem_iUnion.mp (T.aCZ_chain_union ▸ hUV (P.point s).property)
  let N : d9 g := T.chain.b9 i.1
  have dny : N.carrier ⊆ A.tail true c := oL i.1 i.2 (P.point s) hpoint tW
  have hNU : N.carrier ⊆ (U : Set M) := by
    intro z hz
    have fgG := (A.aIl true (lt_trans (by norm_num) hc) hc1).mp (dny hz)
    rw [hU]
    exact (A.aIl true (by norm_num) (by norm_num)).mpr
      ⟨fgG.1, hc.trans fgG.2⟩
  let gamma : ℝ → U := fun v => Q.point (B0 - v)
  have apA (v : ℝ) (hv : v ∈ Ico (0 : ℝ) B0) :
      B0 - v ∈ Ioc (0 : ℝ) Q.length := by
    constructor <;> linarith only [hv.1, hv.2, vaA]
  have kN : ContinuousOn gamma (Ico (0 : ℝ) B0) :=
    Q.jBy.comp (continuous_const.sub continuous_id).continuousOn apA
  have fNZ (v : ℝ) (hv : v ∈ Ico (0 : ℝ) B0) :
      (3 / 4 : ℝ) ≤ (A.inverse (gamma v)).2 := lmb _ (apA v hv)
  have da9 (v : ℝ) (hv : v ∈ Ico (0 : ℝ) B0) :
      dist (gamma v : UniformSpace.Completion U) E = B0 - v :=
    Q.radius _ (apA v hv)
  obtain ⟨v, hv, mD⟩ := oP3
    T A U hU hA i.1 i.2 hc hc1 dny hfinite E abY B0 hB0 gamma
      kN fNZ da9 (by simpa only [gamma, sub_zero] using hstart)
  let t : ℝ := B0 - v
  have ht : 0 < t := sub_pos.mpr hv.2
  have vaE : t < B0 := sub_lt_self B0 hv.1
  have vaF : t < lmc := vaE.trans vaB
  have lme : (Q.point t : M) ∈ N.lK := mD
  have aUe := oP9 N U hNU hpoint lme
  have hed : (ag0 g U).edist (P.point s) (Q.point t) =
      ENNReal.ofReal (dist (P.point s) (Q.point t)) := by
    change edist (P.point s) (Q.point t) = _
    exact edist_dist _ _
  have byk : N.epsilon = T.epsilon := T.chain.aaX i.1 i.2
  rw [hed, byk] at aUe
  have azo : dist (P.point s) (Q.point t) ≤ C * N.scale :=
    (ENNReal.ofReal_le_ofReal_iff (mul_pos hC N.iO).le).mp aUe
  have hscalar := hratio i.1 i.2 (P.point s) hpoint N.center
    (N.abQ N.aay)
  have hnormal := iG.c0X N D
  have vaG := mul_le_mul_of_nonneg_right hscalar (sq_nonneg N.scale)
  have dBE : D.aF (P.point s) * N.scale ^ 2 ≤ 2 := by
    nlinarith only [vaG, hnormal]
  have oQa := aDz s ⟨hs.1, vaC⟩ t ⟨ht, vaF⟩
  change kappa < (dist (P.point s) (Q.point t) ^ 2 - (s - t) ^ 2) / (s * t)
    at oQa
  have vaH := (lt_div_iff₀ (mul_pos hs.1 ht)).mp oQa
  have ahd : (s - t) ^ 2 + kappa * s * t ≤ dist (P.point s) (Q.point t) ^ 2 := by
    nlinarith only [vaH]
  exact vaI aaS c9b dist_nonneg hC.le
    N.iO.le (mo (P.point s)).le ahd azo dBE
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT.nF
theorem vqV :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∀ (M : Type u) [Qc M]
        [Qd (Qa ℝ (Fin 3)) M]
        [Qe (𝓡 3) ∞ M] [T2Space M] [T3Space M]
        [Qh M] [Qi M]
        (g : RiemannianMetric 3 M) (D : aO g)
        (T : aKh g),
        T.iG.epsilon ≤ l8 →
        ∀ (C Q A : ℝ) (η : ℝ → M) (a b : ℝ),
          T.cap.aan ≤ C → 0 < Q → a ≤ b →
          Qg 𝓘(ℝ, ℝ) (𝓡 3) 1 η (Icc a b) →
          MapsTo η (Icc a b) T.carrier →
          η a ∈ T.iG.carrier → η b ∈ T.cap.carrier →
          g.pathELength η a b < ENNReal.ofReal (A * Q ^ (-1 / 2 : ℝ)) →
          D.aF (η a) = 8 * Q →
          32 * (max C 2) ^ 4 * Q < D.aF (η b) →
          ∃ i ∈ T.iG.chain.shape.active, ∃ c ∈ T.cap.core,
            ∃ γ : ℝ → M, γ 0 = (T.iG.chain.b9 i).center ∧ γ 1 = c ∧
              D.aF (γ 0) ≤ 8 * max C 2 * Q ∧
              32 * (max C 2) ^ 3 * Q < D.aF (γ 1) ∧
              D.aF (η b) ≤ max C 2 * D.aF (γ 1) ∧
              Qg 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc (0 : ℝ) 1) ∧
              MapsTo γ (Icc (0 : ℝ) 1) T.carrier ∧
              g.pathELength γ 0 1 = adk g T.carrier (γ 0) (γ 1) ∧
              g.pathELength γ 0 1 ≠ ⊤ ∧
              g.pathELength γ 0 1 <
                ENNReal.ofReal ((A + 2 * bhq T.iG.epsilon C) *
                  Q ^ (-1 / 2 : ℝ)) := by
  obtain ⟨aLY, aja, ePM, ePN⟩ :=
    jCT.{u}
  obtain ⟨avU, aAO, _, bCO⟩ :=
    jCU.{u}
  let l8 := min aLY (min avU bqP)
  refine ⟨l8, lt_min aja (lt_min aAO fgv),
    (min_le_left _ _).trans ePM, ?_⟩
  intro M _ _ _ _ _ _ _ g D T cQ C Q A η a b hcap hQ hab hη hηU hηa hηb hηL hz hy
  have cz0 : T.iG.epsilon ≤ aLY := cQ.trans (min_le_left _ _)
  have bu8 : T.iG.epsilon ≤ avU :=
    cQ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have tO : T.iG.epsilon ≤ bqP :=
    cQ.trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [T.iG.aCZ_chain_union] at hηa
  obtain ⟨i, hpi⟩ := mem_iUnion.mp hηa
  have hNi : (T.iG.chain.b9 i.val).carrier ⊆ T.iG.carrier := by
    rw [T.iG.aCZ_chain_union]
    exact subset_iUnion_of_subset i Subset.rfl
  have ets := T.iG.chain.aaX i.val i.property
  have hdisj := (bCO M g D C Q (η a) (η b) hQ hz hy).2.2.1
    (T.iG.chain.b9 i.val) T.cap (ets.trans_le bu8) hcap hpi hηb
  obtain ⟨_, _, _, _, nW, _, _, aEm⟩ :=
    ePN T.iG.epsilon C T.iG.epsilon_pos cz0 M g D
      (T.iG.chain.b9 i.val) Q (η a) hQ ets hpi (Or.inl hz)
  obtain ⟨α, hα0, hα1, hα, hαN, hαL⟩ := aEm
  obtain ⟨c, hc, _, _, ihH, _, tW, yI, _⟩ :=
    oTo T.cap D T.iG.epsilon_pos hcap hQ hηb (Or.inr hy)
  obtain ⟨β, hβ0, hβ1, hβ, vux, hβL⟩ := yI
  obtain ⟨σ, hσ0, hσ1, hσ, hσU, hσL⟩ :=
    jCV g T.iG.epsilon_pos hQ hab hη hηU hηL
      hα0 hα1 hα (fun t ht => T.iG_subset (hNi (hαN ht))) hαL
      hβ0 hβ1 hβ (fun t ht => T.dbn (vux ht)) hβL
  obtain ⟨γ, hγ0, hγ1, hγ, hγU, bgH, cl7, hγL⟩ :=
    T.vut (T.iG.chain.b9 i.val) hNi
      (T.iG.bTb i.val i.property) hdisj.symm
      (ets.trans_le tO) zero_le_one hσ hσU
      (hσ0 ▸ (T.iG.chain.b9 i.val).aay)
      (hσ1 ▸ T.cap.d8q hc) hσL
  refine ⟨i.val, i.property, c, hc, γ, hγ0.trans hσ0, hγ1.trans hσ1,
    ?_, ?_, ?_, hγ, hγU, ?_, cl7, hγL⟩
  · simpa only [hγ0, hσ0] using nW hz
  · simpa only [hγ1, hσ1] using tW hy
  · simpa only [hγ1, hσ1] using ihH.le
  · simpa only [hγ0, hγ1] using bgH
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT.nF
theorem vqT :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∀ (M : Type u) [Qc M]
        [Qd (Qa ℝ (Fin 3)) M]
        [Qe (𝓡 3) ∞ M] [T2Space M] [T3Space M]
        [Qh M] [Qi M]
        (g : RiemannianMetric 3 M) (D : aO g)
        (T : aKh g),
        T.iG.epsilon ≤ l8 →
        ∀ (C Q A : ℝ) (η : ℝ → M) (a b : ℝ),
          T.cap.aan ≤ C → 0 < Q → a ≤ b →
          Qg 𝓘(ℝ, ℝ) (𝓡 3) 1 η (Icc a b) →
          MapsTo η (Icc a b) T.carrier →
          η a ∈ T.cap.carrier → η b ∈ T.iG.carrier →
          g.pathELength η a b < ENNReal.ofReal (A * Q ^ (-1 / 2 : ℝ)) →
          D.aF (η a) = 8 * Q →
          32 * (max C 2) ^ 4 * Q < D.aF (η b) →
          ∃ c ∈ T.cap.core, ∃ j ∈ T.iG.chain.shape.active,
            ∃ γ : ℝ → M, γ 0 = c ∧
              γ 1 = (T.iG.chain.b9 j).center ∧
              D.aF (γ 0) ≤ 8 * max C 2 * Q ∧
              32 * (max C 2) ^ 3 * Q < D.aF (γ 1) ∧
              D.aF (η b) ≤ max C 2 * D.aF (γ 1) ∧
              Qg 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc (0 : ℝ) 1) ∧
              MapsTo γ (Icc (0 : ℝ) 1) T.carrier ∧
              g.pathELength γ 0 1 = adk g T.carrier (γ 0) (γ 1) ∧
              g.pathELength γ 0 1 ≠ ⊤ ∧
              g.pathELength γ 0 1 <
                ENNReal.ofReal ((A + 2 * bhq T.iG.epsilon C) *
                  Q ^ (-1 / 2 : ℝ)) := by
  obtain ⟨aLY, aja, ePM, ePN⟩ :=
    jCT.{u}
  obtain ⟨avU, aAO, _, bCO⟩ :=
    jCU.{u}
  let l8 := min aLY (min avU bqP)
  refine ⟨l8, lt_min aja (lt_min aAO fgv),
    (min_le_left _ _).trans ePM, ?_⟩
  intro M _ _ _ _ _ _ _ g D T cQ C Q A η a b hcap hQ hab hη hηU hηa hηb hηL hz hy
  have cz0 : T.iG.epsilon ≤ aLY := cQ.trans (min_le_left _ _)
  have bu8 : T.iG.epsilon ≤ avU :=
    cQ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have tO : T.iG.epsilon ≤ bqP :=
    cQ.trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [T.iG.aCZ_chain_union] at hηb
  obtain ⟨j, hpj⟩ := mem_iUnion.mp hηb
  have hNj : (T.iG.chain.b9 j.val).carrier ⊆ T.iG.carrier := by
    rw [T.iG.aCZ_chain_union]
    exact subset_iUnion_of_subset j Subset.rfl
  have ett := T.iG.chain.aaX j.val j.property
  have hdisj := (bCO M g D C Q (η a) (η b) hQ hz hy).2.1
    T.cap (T.iG.chain.b9 j.val) hcap (ett.trans_le bu8) hηa hpj
  obtain ⟨c, hc, _, _, _, nW, _, _, aEm⟩ :=
    oTo T.cap D T.iG.epsilon_pos hcap hQ hηa (Or.inl hz)
  obtain ⟨α, hα0, hα1, hα, vuG, hαL⟩ := aEm
  obtain ⟨_, _, ihH, _, _, tW, yI, _⟩ :=
    ePN T.iG.epsilon C T.iG.epsilon_pos cz0 M g D
      (T.iG.chain.b9 j.val) Q (η b) hQ ett hpj (Or.inr hy)
  obtain ⟨β, hβ0, hβ1, hβ, hβN, hβL⟩ := yI
  obtain ⟨σ, hσ0, hσ1, hσ, hσU, hσL⟩ :=
    jCV g T.iG.epsilon_pos hQ hab hη hηU hηL
      hα0 hα1 hα (fun t ht => T.dbn (vuG ht)) hαL
      hβ0 hβ1 hβ (fun t ht => T.iG_subset (hNj (hβN ht))) hβL
  obtain ⟨γ, hγ0, hγ1, hγ, hγU, bgH, cl7, hγL⟩ :=
    T.vun (T.iG.chain.b9 j.val) hNj
      (T.iG.bTb j.val j.property) hdisj
      (ett.trans_le tO) zero_le_one hσ hσU
      (hσ0 ▸ T.cap.d8q hc)
      (hσ1 ▸ (T.iG.chain.b9 j.val).aay) hσL
  refine ⟨c, hc, j.val, j.property, γ, hγ0.trans hσ0, hγ1.trans hσ1,
    ?_, ?_, ?_, hγ, hγU, ?_, cl7, hγL⟩
  · simpa only [hγ0, hσ0] using nW hz
  · simpa only [hγ1, hσ1] using tW hy
  · simpa only [hγ1, hσ1] using ihH
  · simpa only [hγ0, hγ1] using bgH
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.aKh
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qh M] [Qi M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem loU (T : aKh g)
    (i j : ℤ) (hi : i ∈ T.iG.chain.shape.active) (hj : j ∈ T.iG.chain.shape.active)
    (hdisj : Disjoint (T.iG.chain.b9 i).carrier (T.iG.chain.b9 j).carrier)
    (hcap : Disjoint T.cap.carrier (T.iG.chain.b9 i).carrier ∨
      Disjoint T.cap.carrier (T.iG.chain.b9 j).carrier) :
    let N : Bool → d9 g := fun b => T.iG.chain.b9 (if b then j else i)
    ∃ K : Set M, IsCompact K ∧ K ⊆ T.carrier ∧
      ∀ γ : ℝ → M, γ 0 = (N false).center → γ 1 = (N true).center →
        ContinuousOn γ (Icc (0 : ℝ) 1) → MapsTo γ (Icc (0 : ℝ) 1) T.carrier →
        ∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ K →
          ∃ (k : Bool) (c d : ℝ), 0 ≤ c ∧ c ≤ t ∧ t ≤ d ∧ d ≤ 1 ∧
            γ c ∈ (N k).lK ∧ γ d ∈ (N k).lK ∧
            γ t ∉ (N k).region (-((N k).epsilon⁻¹ / 2)) ((N k).epsilon⁻¹ / 2) := by
  obtain ⟨k, C, hC, _, hCU, aKi, b1p, _, cW⟩ :=
    T.vh1 i j hi hj hdisj hcap
  let N := T.iG.chain.b9 (if k then j else i)
  have hN : N.carrier ⊆ T.carrier := by
    apply Subset.trans _ T.iG_subset
    rw [T.iG.aCZ_chain_union]
    exact subset_iUnion_of_subset ⟨if k then j else i, by cases k <;> assumption⟩ Subset.rfl
  have hA : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  let D := N.cO '' (univ ×ˢ Icc (-(N.epsilon⁻¹ / 2)) (N.epsilon⁻¹ / 2))
  have hD : IsCompact D := N.cIn (by linarith) (by linarith)
  have hDN : D ⊆ N.carrier := N.ctQ (by linarith) (by linarith)
  have agG : N.region (-(N.epsilon⁻¹ / 2)) (N.epsilon⁻¹ / 2) ⊆ D := by
    intro x hx
    exact ⟨N.dD x, ⟨mem_univ _, hx.2.1.le, hx.2.2.le⟩,
      N.aif hx.1⟩
  let K := C ∪ D
  refine ⟨K, hC.union hD, union_subset hCU (hDN.trans hN), ?_⟩
  intro γ hγ₀ hγ₁ hγ _hγU t ht htK
  have htC : γ t ∉ C := fun hx => htK (Or.inl hx)
  have h₀C : γ 0 ∈ C := by
    rw [hγ₀]
    exact aKi
  have h₁C : γ 1 ∈ C := by
    rw [hγ₁]
    exact b1p
  obtain ⟨c, hc, hcf⟩ := (hγ.mono (Icc_subset_Icc le_rfl ht.2)).vds
    hC.isClosed ht.1 h₀C htC
  obtain ⟨d, hd, hdf⟩ := (hγ.mono (Icc_subset_Icc ht.1 le_rfl)).vdt
    hC.isClosed ht.2 htC h₁C
  refine ⟨k, c, d, hc.1, hc.2.le, hd.1.le, hd.2, cW hcf, cW hdf, ?_⟩
  exact fun hx => htK (Or.inr (agG hx))
end PoincareMT.aKh
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT.nF
theorem vhQ :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∀ (M : Type u) [Qc M]
        [Qd (Qa ℝ (Fin 3)) M]
        [Qe (𝓡 3) ∞ M] [T2Space M] [T3Space M]
        [Qh M] [Qi M]
        (g : RiemannianMetric 3 M) (D : aO g)
        (X : Set M) (T : auu g X),
        T.epsilon ≤ l8 →
        ∀ (C Q A : ℝ) (η : ℝ → M) (a b : ℝ), 0 < Q → a ≤ b →
          Qg 𝓘(ℝ, ℝ) (𝓡 3) 1 η (Icc a b) →
          MapsTo η (Icc a b) T.carrier →
          g.pathELength η a b < ENNReal.ofReal (A * Q ^ (-1 / 2 : ℝ)) →
          D.aF (η a) = 8 * Q →
          32 * (max C 2) ^ 4 * Q < D.aF (η b) →
          ∃ i ∈ T.chain.shape.active, ∃ j ∈ T.chain.shape.active,
            ∃ γ : ℝ → M, γ 0 = (T.chain.b9 i).center ∧
              γ 1 = (T.chain.b9 j).center ∧
              D.aF (γ 0) ≤ 8 * max C 2 * Q ∧
              32 * (max C 2) ^ 3 * Q < D.aF (γ 1) ∧
              D.aF (η b) ≤ max C 2 * D.aF (γ 1) ∧
              Qg 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc (0 : ℝ) 1) ∧
              MapsTo γ (Icc (0 : ℝ) 1) T.carrier ∧
              g.pathELength γ 0 1 = adk g T.carrier (γ 0) (γ 1) ∧
              g.pathELength γ 0 1 ≠ ⊤ ∧
              g.pathELength γ 0 1 <
                ENNReal.ofReal ((A + 2 * bhq T.epsilon C) *
                  Q ^ (-1 / 2 : ℝ)) := by
  obtain ⟨aLY, aja, ePM, ePN⟩ :=
    jCT.{u}
  obtain ⟨avU, aAO, _, bCO⟩ :=
    jCU.{u}
  let l8 := min aLY (min avU bqP)
  refine ⟨l8, lt_min aja (lt_min aAO fgv),
    (min_le_left _ _).trans ePM, ?_⟩
  intro M _ _ _ _ _ _ _ g D X T cQ C Q A η a b hQ hab hη hηU hηL hz hy
  have cz0 : T.epsilon ≤ aLY := cQ.trans (min_le_left _ _)
  have bu8 : T.epsilon ≤ avU :=
    cQ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have tO : T.epsilon ≤ bqP :=
    cQ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hpa := hηU (left_mem_Icc.mpr hab)
  have hpb := hηU (right_mem_Icc.mpr hab)
  rw [T.aCZ_chain_union] at hpa hpb
  obtain ⟨i, hpi⟩ := mem_iUnion.mp hpa
  obtain ⟨j, hpj⟩ := mem_iUnion.mp hpb
  have hNi : (T.chain.b9 i.val).carrier ⊆ T.carrier := by
    rw [T.aCZ_chain_union]
    exact subset_iUnion_of_subset i Subset.rfl
  have hNj : (T.chain.b9 j.val).carrier ⊆ T.carrier := by
    rw [T.aCZ_chain_union]
    exact subset_iUnion_of_subset j Subset.rfl
  have ets := T.chain.aaX i.val i.property
  have ett := T.chain.aaX j.val j.property
  have hdisj := (bCO M g D C Q (η a) (η b) hQ hz hy).1
    (T.chain.b9 i.val) (T.chain.b9 j.val)
    (ets.trans_le bu8) (ett.trans_le bu8) hpi hpj
  obtain ⟨_, _, _, _, nW, _, _, α, hα0, hα1, hα, hαN, hαL⟩ :=
    ePN T.epsilon C T.epsilon_pos cz0 M g D
      (T.chain.b9 i.val) Q (η a) hQ ets hpi (Or.inl hz)
  obtain ⟨_, _, mK, _, _, tW, yI, _⟩ :=
    ePN T.epsilon C T.epsilon_pos cz0 M g D
      (T.chain.b9 j.val) Q (η b) hQ ett hpj (Or.inr hy)
  obtain ⟨β, hβ0, hβ1, hβ, hβN, hβL⟩ := yI
  obtain ⟨σ, hσ0, hσ1, hσ, hσU, hσL⟩ :=
    jCV g T.epsilon_pos hQ hab hη hηU hηL
      hα0 hα1 hα (fun t ht => hNi (hαN ht)) hαL
      hβ0 hβ1 hβ (fun t ht => hNj (hβN ht)) hβL
  obtain ⟨γ, hγ0, hγ1, hγ, hγU, bgH, cl7, hγL⟩ :=
    T.loT i.val j.val i.property j.property hdisj tO
      zero_le_one hσ hσU (hσ0 ▸ (T.chain.b9 i.val).aay)
      (hσ1 ▸ (T.chain.b9 j.val).aay) hσL
  refine ⟨i.val, i.property, j.val, j.property, γ, hγ0.trans hσ0, hγ1.trans hσ1,
    ?_, ?_, ?_, hγ, hγU, ?_, cl7, hγL⟩
  · simpa only [hγ0, hσ0] using nW hz
  · simpa only [hγ1, hσ1] using tW hy
  · simpa only [hγ1, hσ1] using mK
  · simpa only [hγ0, hγ1] using bgH
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.nF
theorem vre
    (P : kD.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∀ (epsilon C A D₀ D : ℝ), 0 < epsilon → epsilon ≤ l8 →
        0 < C → 0 < D₀ → 32 * (max C 2) ^ 2 ≤ D →
        ∀ E : amR.{u} epsilon C A D₀ D,
          let Q := E.flow.scalar ⟨E.time, E.basepoint⟩
          ∃ S : igu E, ∃ c : ℝ,
            ∃ H : avV (E.flow.metric E.time),
              S.dB7 < c ∧ c < 1 ∧
              E.flow.scalar ⟨E.time, S.path c⟩ = 8 * Q ∧
              H.X = connectedComponentIn
                {p | 4 * Q < E.flow.scalar ⟨E.time, p⟩} (S.path c) ∧
              H.epsilon = epsilon ∧ H.aan = C ∧
              MapsTo S.path (Icc c 1) H.X ∧
              (E.flow.metric E.time).pathELength S.path c 1 <
                ENNReal.ofReal (A * Q ^ (-1 / 2 : ℝ)) ∧
              ∃ kF : epsilon < 1 / 2,
                ∀ N ∈ H.vP, ∃ J : zS E.flow E.time epsilon,
                  N = bPt J kF ∧ J.center ∈ H.X := by
  obtain ⟨l8, hpos, ap3, bfI⟩ :=
    jC7 P
  refine ⟨l8, hpos, ap3, ?_⟩
  intro epsilon C A D₀ D hepsilon cQ hC hD₀ hD E
  dsimp only
  let Q := E.flow.scalar ⟨E.time, E.basepoint⟩
  have hQ : 0 < Q := lt_of_lt_of_le hD₀ E.fNO
  have hB : 2 ≤ max C 2 := le_max_right C 2
  have lrd : 4 ≤ (max C 2) ^ 2 := by
    nlinarith only [hB, sq_nonneg (max C 2 - 2)]
  have hD8 : 8 ≤ D := by nlinarith only [hD, lrd]
  obtain ⟨S⟩ := vqO P E hD₀
    ((by norm_num : (4 : ℝ) ≤ 8).trans hD8)
  obtain ⟨c, aeP, hlast, oW, _, abf, uj, ae8⟩ :=
    igu.vqk P S hD₀ hD8
  let X := connectedComponentIn {p | 4 * Q < E.flow.scalar ⟨E.time, p⟩} (S.path c)
  have d8I : E.flow.scalar ⟨E.time, S.path c⟩ = 8 * Q := oW
  have hX : IsConnected X := by
    apply isConnected_connectedComponentIn_iff.mpr
    change 4 * Q < E.flow.scalar ⟨E.time, S.path c⟩
    linarith only [d8I, hQ]
  have hxX : S.path c ∈ X := abf (left_mem_Icc.mpr hlast.le)
  have j6 : 32 * (max C 2) ^ 2 * Q < E.flow.scalar ⟨E.time, S.path 1⟩ := by
    have hbound : 32 * (max C 2) ^ 2 * Q ≤ D * Q :=
      mul_le_mul_of_nonneg_right hD hQ.le
    exact hbound.trans_lt (by simpa only [Q, S.jDU] using E.fgy)
  obtain ⟨lrU, vrh⟩ :=
    bfI E.flow E.time epsilon C Q cQ hC hQ S.path c 1 hlast.le
      S.byp.continuous.continuousOn d8I.le j6
  have jD5 : S.path c ∈ S.path '' Icc c 1 :=
    mem_image_of_mem S.path (left_mem_Icc.mpr hlast.le)
  have xO (N : aBD (E.flow.metric E.time)
      (E.flow.connection E.time) C) : Disjoint X N.carrier := by
    apply disjoint_left.mpr
    intro x hx hxN
    have hsub : X ⊆ N.carrier :=
      N.oV2 hX.isPreconnected ⟨x, hx, hxN⟩
    exact disjoint_left.mp (lrU N) jD5 (hsub hxX)
  have aeV (N : amn (E.flow.metric E.time) epsilon) :
      Disjoint X N.carrier := by
    apply disjoint_left.mpr
    intro x hx hxN
    have hsub : X ⊆ N.carrier := by
      rw [N.arX] at hxN ⊢
      rw [connectedComponent_eq hxN]
      exact hX.isPreconnected.subset_connectedComponent hx
    exact disjoint_left.mp (vrh N) jD5 (hsub hxX)
  let H := lrh hepsilon cQ ap3 hC
    X hX ae8 xO aeV
  have kF : epsilon < 1 / 2 :=
    lt_of_le_of_lt (cQ.trans ap3) (by norm_num)
  refine ⟨S, c, H, aeP, hlast, oW, rfl, rfl, rfl, abf, uj, kF, ?_⟩
  intro N hN
  exact oVC hepsilon cQ ap3 hC
    X hX ae8 xO aeV N hN
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qc M] [T2Space M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] {g : RiemannianMetric 3 M} {X : Set M}
theorem vqQ
    [MeasurableSpace M] [BorelSpace M] [T3Space M]
    (T : auu g X)
    (A : ae2 T.carrier)
    (U : TopologicalSpace.Opens M)
    (hU : (U : Set M) = A.tail true (1 / 2))
    (gzh : at2 T.carrier
      A.asu T.cylinder.asu)
    (R : M → ℝ) (hR : ContinuousOn R T.carrier)
    (hratio : ∀ i ∈ T.chain.shape.active,
      ∀ y ∈ (T.chain.b9 i).carrier, ∀ z ∈ (T.chain.b9 i).carrier,
        R y ≤ 2 * R z)
    (bjc : ∀ C : ℝ, ∃ d : ℝ, 1 / 2 < d ∧ d < 1 ∧
      ∀ x ∈ T.carrier, d < (A.inverse x).2 → C < R x) :
    let V : TopologicalSpace.Opens M := ⟨T.carrier, T.rO⟩
    ∃ i ∈ T.chain.shape.active,
      ∃ (dCb : V ≃ₜ (aZ × Ioo (0 : ℝ) 1))
        (gzd c1f : ℝ),
        0 < gzd ∧ gzd < 1 / 2 ∧
        1 / 2 < c1f ∧ c1f < 1 ∧
        (∀ x ∈ V, bkP dCb x = 0 ↔
          x ∈ (T.chain.b9 i).lK) ∧
        (∀ x ∈ V, (A.inverse x).2 < gzd ∨
          c1f < (A.inverse x).2 →
          bkP dCb x =
            (A.inverse x).2 - 1 / 2) ∧
        (∀ x ∈ V, 0 ≤ bkP dCb x →
          (3 / 4 : ℝ) ≤ (A.inverse x).2) ∧
        (T.chain.b9 i).carrier ⊆ A.tail true (3 / 4) ∧
        ∀ {p q : M}, p ∈ V → q ∈ V →
          0 < bkP dCb p →
          0 < bkP dCb q →
          ∃ j ∈ T.chain.shape.active, ∃ c : ℝ,
            max (max c1f (A.inverse p).2) (A.inverse q).2 < c ∧ c < 1 ∧
            (T.chain.b9 j).carrier ⊆ A.tail true c ∧
            ∃ (d8J : V ≃ₜ (aZ × Ioo (0 : ℝ) 1))
              (gzf dCa : ℝ),
              0 < gzf ∧ gzf < 1 / 2 ∧
              1 / 2 < dCa ∧ dCa < 1 ∧
              (∀ x ∈ V, bkP d8J x = 0 ↔
                x ∈ (T.chain.b9 j).lK) ∧
              (∀ x ∈ V, (A.inverse x).2 < gzf ∨
                dCa < (A.inverse x).2 →
                bkP d8J x =
                  (A.inverse x).2 - 1 / 2) ∧
              (∀ x ∈ V, 0 ≤ bkP d8J x →
                c ≤ (A.inverse x).2) ∧
              ∃ (K : Set M) (B : ℝ), IsCompact K ∧ K ⊆ (U : Set M) ∧
                p ∈ K ∧ q ∈ K ∧
                (∀ x ∈ K, (3 / 4 : ℝ) ≤ (A.inverse x).2) ∧
                (3 / 4 : ℝ) < B ∧ B < 1 ∧
                K ⊆ A.bTj (3 / 4) B ∧
                ∀ γ : ℝ → M, γ 0 = p → γ 1 = q →
                  ContinuousOn γ (Icc (0 : ℝ) 1) →
                  MapsTo γ (Icc (0 : ℝ) 1) (U : Set M) →
                  ∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ K →
                    ∃ (k : Bool) (s e : ℝ), 0 ≤ s ∧ s ≤ t ∧
                      t ≤ e ∧ e ≤ 1 ∧
                      γ s ∈ (if k then T.chain.b9 j
                        else T.chain.b9 i).lK ∧
                      γ e ∈ (if k then T.chain.b9 j
                        else T.chain.b9 i).lK ∧
                      γ t ∉ (if k then T.chain.b9 j
                        else T.chain.b9 i).region
                          (-((if k then T.chain.b9 j
                            else T.chain.b9 i).epsilon⁻¹ / 2))
                          ((if k then T.chain.b9 j
                            else T.chain.b9 i).epsilon⁻¹ / 2) := by
  let V : TopologicalSpace.Opens M := ⟨T.carrier, T.rO⟩
  obtain ⟨i, hi, fPn⟩ :=
    lrP T A R hR hratio bjc
      (c := (3 / 4 : ℝ)) (by norm_num) (by norm_num)
  have vq4 : at2 (V : Set M)
      (T.chain.b9 i).lK A.asu :=
    (T.bTb i hi).trans gzh.symm
  obtain ⟨dCb, gzd, c1f, fPo, vq5,
      fPm, jD2, fPl, jD3, oVY⟩ :=
    jD4 (V := V)
      (lambda := (3 / 4 : ℝ)) A (T.chain.b9 i)
      (by norm_num) (by norm_num) fPn vq4
  have lrM : (T.chain.b9 i).carrier ⊆ (U : Set M) := by
    intro x hx
    have bL9 := (A.aIl true
      (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)).mp
        (fPn hx)
    rw [hU]
    exact (A.aIl true (by norm_num) (by norm_num)).mpr
      ⟨bL9.1, (by norm_num : (1 / 2 : ℝ) < 3 / 4).trans bL9.2⟩
  have lrG : ∀ x ∈ (T.chain.b9 i).cO ''
      (univ ×ˢ Icc (-((T.chain.b9 i).epsilon⁻¹ / 2))
        ((T.chain.b9 i).epsilon⁻¹ / 2)), (3 / 4 : ℝ) ≤
          (A.inverse x).2 := by
    intro x hx
    have hinv : 0 < (T.chain.b9 i).epsilon⁻¹ :=
      inv_pos.mpr (T.chain.b9 i).epsilon_pos
    have o7 : x ∈ (T.chain.b9 i).carrier :=
      (T.chain.b9 i).ctQ
        (by linarith only [hinv]) (by linarith only [hinv]) hx
    have bL9 := (A.aIl true
      (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)).mp
        (fPn o7)
    exact bL9.2.le
  refine ⟨i, hi, dCb, gzd, c1f, fPo, vq5,
    fPm, jD2, fPl, jD3, oVY,
    fPn, ?_⟩
  intro p q hp hq jDY jDZ
  have vq6 : (A.inverse p).2 < 1 := (A.auh p hp).2.2
  have vq7 : (A.inverse q).2 < 1 := (A.auh q hq).2.2
  have hmax : max (max c1f (A.inverse p).2) (A.inverse q).2 < 1 :=
    max_lt (max_lt jD2 vq6) vq7
  obtain ⟨c, aNQ, hc1⟩ := exists_between hmax
  have hcb : c1f < c :=
    ((le_max_left c1f (A.inverse p).2).trans
      (le_max_left (max c1f (A.inverse p).2) (A.inverse q).2)).trans_lt aNQ
  have hcp : (A.inverse p).2 < c :=
    ((le_max_right c1f (A.inverse p).2).trans
      (le_max_left (max c1f (A.inverse p).2) (A.inverse q).2)).trans_lt aNQ
  have hcq : (A.inverse q).2 < c :=
    (le_max_right (max c1f (A.inverse p).2) (A.inverse q).2).trans_lt aNQ
  have eQe : 1 / 2 < c := fPm.trans hcb
  have hc0 : 0 < c := (by norm_num : (0 : ℝ) < 1 / 2).trans eQe
  obtain ⟨j, hj, gze⟩ :=
    lrP T A R hR hratio bjc
      eQe hc1
  have vq8 : at2 (V : Set M)
      (T.chain.b9 j).lK A.asu :=
    (T.bTb j hj).trans gzh.symm
  obtain ⟨d8J, gzf, dCa, vq9, vra,
      lrQ, dby, igz, oVZ, lrR⟩ :=
    jD4 (V := V) (lambda := c)
      A (T.chain.b9 j) eQe hc1 gze vq8
  have vrb : (T.chain.b9 j).carrier ⊆ (U : Set M) := by
    intro x hx
    have bL9 := (A.aIl true hc0 hc1).mp (gze hx)
    rw [hU]
    exact (A.aIl true (by norm_num) (by norm_num)).mpr
      ⟨bL9.1, eQe.trans bL9.2⟩
  have jD0 : bkP d8J p < 0 := by
    apply lt_of_not_ge
    intro hnonneg
    exact (not_lt_of_ge (lrR p hp hnonneg)) hcp
  have jD1 : bkP d8J q < 0 := by
    apply lt_of_not_ge
    intro hnonneg
    exact (not_lt_of_ge (lrR q hq hnonneg)) hcq
  have lrI : ∀ x ∈ V, dCa < (A.inverse x).2 →
      0 < bkP d8J x := by
    intro x hx cfY
    rw [oVZ x hx (Or.inr cfY)]
    exact sub_pos.mpr (lrQ.trans cfY)
  have lrH : ∀ x ∈ (T.chain.b9 j).cO ''
      (univ ×ˢ Icc (-((T.chain.b9 j).epsilon⁻¹ / 2))
        ((T.chain.b9 j).epsilon⁻¹ / 2)),
      0 ≤ bkP dCb x := by
    intro x hx
    have hinv : 0 < (T.chain.b9 j).epsilon⁻¹ :=
      inv_pos.mpr (T.chain.b9 j).epsilon_pos
    have o7 : x ∈ (T.chain.b9 j).carrier :=
      (T.chain.b9 j).ctQ
        (by linarith only [hinv]) (by linarith only [hinv]) hx
    have bL9 := (A.aIl true hc0 hc1).mp (gze o7)
    have oV0 : c1f < (A.inverse x).2 := hcb.trans bL9.2
    rw [jD3 x bL9.1 (Or.inr oV0)]
    exact sub_nonneg.mpr (fPm.trans oV0).le
  let N : Bool → d9 g := fun k =>
    if k then T.chain.b9 j else T.chain.b9 i
  have hNU : ∀ k, (N k).carrier ⊆ (U : Set M) := by
    intro k
    cases k with
    | false => exact lrM
    | true => exact vrb
  obtain ⟨K, B, hK, hKU, hpK, hqK, fhH, vrc, hB1,
      lrJ, mD⟩ :=
    vqG
      (lambda := (3 / 4 : ℝ)) (dCa := dCa)
      g V U A hU N hNU
      (bkP dCb) (bkP d8J)
      (by norm_num) ⟨lrQ, dby⟩
      (etx dCb)
      (etx d8J)
      fPl igz oVY lrG lrH lrI
      hp hq jDY jDZ jD0 jD1
  refine ⟨j, hj, c, aNQ, hc1, gze, d8J, gzf, dCa,
    vq9, vra, lrQ, dby, igz, oVZ,
    lrR, K, B, hK, hKU, hpK, hqK, fhH, vrc, hB1,
    lrJ, ?_⟩
  intro γ hγ0 hγ1 hγ hγU t ht lrS
  simpa only [N] using mD γ hγ0 hγ1 hγ hγU t ht lrS
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qc M] [T2Space M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qh M] [Qi M] [T3Space M]
  {g : RiemannianMetric 3 M} {X : Set M}
theorem vsY
    (T : auu g X) (A : ae2 T.carrier)
    (U : TopologicalSpace.Opens M) (hU : (U : Set M) = A.tail true (1 / 2))
    (hA : at2 T.carrier A.asu T.cylinder.asu)
    (D : aO g) (hR : Qk D.aF T.carrier)
    (hratio : ∀ i ∈ T.chain.shape.active,
      ∀ y ∈ (T.chain.b9 i).carrier, ∀ z ∈ (T.chain.b9 i).carrier,
        D.aF y ≤ 2 * D.aF z)
    (bjc : ∀ B : ℝ, ∃ d : ℝ, 1 / 2 < d ∧ d < 1 ∧
      ∀ x ∈ T.carrier, d < (A.inverse x).2 → B < D.aF x)
    {B : ℝ} (hB : 0 < B) (hdiam : aog g (U : Set M) ≤ ENNReal.ofReal B)
    (p : U) :
    ∀ eta : ℝ, 0 < eta → ∃ a : ℝ, 1 / 2 < a ∧ a < 1 ∧
      ∀ q r : U, a < (A.inverse q).2 → a < (A.inverse r).2 →
        adk g (U : Set M) (q : M) (r : M) < ENNReal.ofReal eta := by
  classical
  have hpair (q r : U) :
      adk g (U : Set M) (q : M) (r : M) ≤ ENNReal.ofReal B := by
    have hle : adk g (U : Set M) (q : M) (r : M) ≤
        aog g (U : Set M) := le_sSup ⟨(q, r), rfl⟩
    exact hle.trans hdiam
  have hfinite (q r : U) : adk g (U : Set M) (q : M) (r : M) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hpair q r)
  let := aD6 g U hfinite
  let gU := ag0 g U
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : U → Type _) :=
    ⟨gU.toRiemannianMetric⟩
  have hed (q r : U) : gU.edist q r = ENNReal.ofReal (dist q r) := by
    change edist q r = _
    exact edist_dist q r
  have vs6 (q r : U) : dist q r ≤ B := by
    apply (ENNReal.ofReal_le_ofReal_iff hB.le).mp
    rw [← hed, a2Z]
    exact hpair q r
  have hUV : (U : Set M) ⊆ T.carrier := by
    rw [hU]
    exact A.c0Y true (by norm_num) (by norm_num)
  have lsz : 1 / 2 < (A.inverse p).2 :=
    ((A.aIl true (by norm_num) (by norm_num)).mp (hU ▸ p.property)).2
  have dn8 : (A.inverse p).2 < 1 := (A.auh p (hUV p.property)).2.2
  obtain ⟨c0, oWz, lsA⟩ := exists_between dn8
  have hc0 : 1 / 2 < c0 := lsz.trans oWz
  have vs7 : 0 < c0 := lt_trans (by norm_num) hc0
  intro eta jh
  let tau : ℝ := eta / 8
  have kB : 0 < tau := by dsimp [tau]; positivity
  let C : ℝ := 2 * T.epsilon⁻¹ + 8 * aJe
  have hC : 0 < C := by
    have oQ := inv_pos.mpr T.epsilon_pos
    have hL := cgh
    dsimp [C]
    positivity
  let sigma : ℝ := tau / C
  have oO : 0 < sigma := div_pos kB hC
  obtain ⟨d, hd, hd1, adX⟩ := vs8
    T A D hR hratio bjc hc0 lsA oO
  let I : Type := {i : ℤ // i ∈ T.chain.shape.active ∧
    (T.chain.b9 i).carrier ⊆ A.tail true c0 ∧ (T.chain.b9 i).scale < sigma}
  obtain ⟨y0, hy0⟩ := A.c07 true (lt_trans (by norm_num) hd) hd1
  have oWA := (A.aIl true (lt_trans (by norm_num) hd) hd1).mp hy0
  obtain ⟨i0, hi0⟩ := mem_iUnion.mp (T.aCZ_chain_union ▸ oWA.1)
  let j0 : I := ⟨i0.1, i0.2, adX i0.1 i0.2 y0 hi0 oWA.2⟩
  have hNU (i : I) : (T.chain.b9 i.1).carrier ⊆ (U : Set M) := by
    intro z hz
    rw [hU]
    have fgG := (A.aIl true vs7 lsA).mp (i.property.2.1 hz)
    exact (A.aIl true (by norm_num) (by norm_num)).mpr
      ⟨fgG.1, hc0.le.trans_lt fgG.2⟩
  let S (i : I) : Set U := (Subtype.val : U → M) ⁻¹' (T.chain.b9 i.1).lK
  let center (i : I) : U := ⟨(T.chain.b9 i.1).center,
    hNU i ((T.chain.b9 i.1).abQ
      (T.chain.b9 i.1).aay)⟩
  have hcenter (i : I) : center i ∈ S i := (T.chain.b9 i.1).aay
  have lsB (i : I) : (S i).Nonempty := ⟨center i, hcenter i⟩
  have hScompact (i : I) : Qm (S i) :=
    Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
      (T.chain.b9 i.1).ctY
      (fun z hz => ⟨⟨z, hNU i ((T.chain.b9 i.1).abQ hz)⟩, rfl⟩)
  have lsC (i : I) : 0 < C * (T.chain.b9 i.1).scale :=
    mul_pos hC (T.chain.b9 i.1).iO
  have oWB (i : I) : C * (T.chain.b9 i.1).scale < tau := by
    calc
      _ < C * sigma := mul_lt_mul_of_pos_left i.property.2.2 hC
      _ = tau := by dsimp [sigma]; field_simp [hC.ne']
  have oWC (i : I) {q z : U} (hq : (q : M) ∈ (T.chain.b9 i.1).carrier)
      (hz : z ∈ S i) : dist q z ≤ C * (T.chain.b9 i.1).scale := by
    apply (ENNReal.ofReal_le_ofReal_iff (lsC i).le).mp
    rw [← hed]
    have h := oP9
      (T.chain.b9 i.1) U (hNU i) hq hz
    simpa only [T.chain.aaX i.1 i.property.1] using h
  let delta (i : I) : ℝ := Metric.infDist p (S i)
  have vs9 (i : I) : 0 ≤ delta i := Metric.infDist_nonneg
  have hbounded : BddAbove (range delta) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact (Metric.infDist_le_dist_of_mem (hcenter i)).trans (vs6 p (center i))
  let ell : ℝ := sSup (range delta)
  have vta (i : I) : delta i ≤ ell := le_csSup hbounded (mem_range_self i)
  obtain ⟨v, hv, iJ⟩ := exists_lt_of_lt_csSup
    (show (range delta).Nonempty from ⟨delta j0, mem_range_self j0⟩)
    (show ell - tau < sSup (range delta) from sub_lt_self ell kB)
  obtain ⟨j, rfl⟩ := hv
  let V : TopologicalSpace.Opens M := ⟨T.carrier, T.rO⟩
  obtain ⟨phi, a0, b0, _ha0, _ha0half, lsy, hb01, hzero, yA, kH⟩ :=
    jD4 (V := V) A (T.chain.b9 j.1)
      hc0 lsA j.property.2.1 ((T.bTb j.1 j.property.1).trans hA.symm)
  let f : M → ℝ := bkP phi
  have hfp : f p < 0 := by
    apply lt_of_not_ge
    intro hp
    exact (not_le_of_gt oWz) (kH p (hUV p.property) hp)
  have vtb (q : U) (hq : b0 < (A.inverse q).2) : 0 < f q := by
    rw [show f q = (A.inverse q).2 - 1 / 2 from
      yA q (hUV q.property) (Or.inr hq)]
    exact sub_pos.mpr (lsy.trans hq)
  have j4 (q : U) (hq : d < (A.inverse q).2) : dist p q < ell + tau := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (T.aCZ_chain_union ▸ hUV q.property)
    let iq : I := ⟨i.1, i.2, adX i.1 i.2 q hi hq⟩
    obtain ⟨z, hz, hdelta⟩ := (hScompact iq).exists_infDist_eq_dist (lsB iq) p
    change delta iq = dist p z at hdelta
    have hqz : dist q z < tau := (oWC iq hi hz).trans_lt (oWB iq)
    calc
      dist p q ≤ dist p z + dist z q := dist_triangle p z q
      _ = delta iq + dist q z := by rw [← hdelta, dist_comm z q]
      _ < ell + tau := add_lt_add_of_le_of_lt (vta iq) hqz
  have ads (q : U) (hq : max d b0 < (A.inverse q).2) :
      dist q (center j) < 3 * tau := by
    have hqd : d < (A.inverse q).2 := (le_max_left _ _).trans_lt hq
    have hqb : b0 < (A.inverse q).2 := (le_max_right _ _).trans_lt hq
    have mD : ∀ gamma : ℝ → U, gamma 0 = q → gamma 1 = p →
        Qg 𝓘(ℝ, ℝ) (𝓡 3) 1 gamma (Icc (0 : ℝ) 1) →
          ∃ t ∈ Icc (0 : ℝ) 1, gamma t ∈ S j := by
      intro gamma h0 h1 kN
      have vtc : ∀ x ∈ (V : Set M), -f x = 0 ↔
          x ∈ (T.chain.b9 j.1).lK := by
        intro x hx
        rw [neg_eq_zero]
        exact hzero x hx
      obtain ⟨t, ht, hts⟩ := gyF
        ((etx phi).neg) vtc zero_le_one
        (continuous_subtype_val.comp_continuousOn kN.continuousOn)
        (fun t (_ : t ∈ Icc (0 : ℝ) 1) => hUV (gamma t).property)
        (by simpa only [Function.comp_apply, Pi.neg_apply, f, h0] using
          neg_neg_of_pos (vtb q hqb))
        (by simpa only [Function.comp_apply, Pi.neg_apply, f, h1] using neg_pos.mpr hfp)
      exact ⟨t, ⟨ht.1.le, ht.2.le⟩, hts⟩
    have alQ : ∀ y ∈ S j, ENNReal.ofReal (delta j) ≤ gU.edist y p := by
      intro y hy
      rw [hed, dist_comm y p]
      exact ENNReal.ofReal_le_ofReal (Metric.infDist_le_dist_of_mem hy)
    have tO : ∀ y ∈ S j, gU.edist y (center j) ≤
        ENNReal.ofReal (C * (T.chain.b9 j.1).scale) := by
      intro y hy
      rw [hed]
      exact ENNReal.ofReal_le_ofReal
        (oWC j ((T.chain.b9 j.1).abQ hy) (hcenter j))
    have ig7 := gU.vtd
      mD alQ tO
    rw [hed, hed, ← ENNReal.ofReal_add dist_nonneg (vs9 j),
      ← ENNReal.ofReal_add dist_nonneg (lsC j).le] at ig7
    have hreal := (ENNReal.ofReal_le_ofReal_iff
      (add_nonneg dist_nonneg (lsC j).le)).mp ig7
    have hup := j4 q hqd
    rw [dist_comm q p] at hreal
    linarith [oWB j]
  refine ⟨max d b0, lt_max_of_lt_left hd, max_lt hd1 hb01, ?_⟩
  intro q r hq hr
  have hdist : dist q r < eta := by
    have c7b := ads q hq
    have vte := ads r hr
    have adp := dist_triangle_right q r (center j)
    dsimp [tau] at c7b vte
    linarith
  rw [← fg9 g U hfinite q r, edist_dist]
  exact (ENNReal.ofReal_lt_ofReal_iff jh).mpr hdist
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF
private abbrev CI := (𝓡 2).prod 𝓘(ℝ, ℝ)
private abbrev SE := Qa ℝ (Fin 2)
private abbrev CE := Qa ℝ (Fin 3)
private def gzt (f : aZ → ℝ)
    (hf : Ql (𝓡 2) 𝓘(ℝ, ℝ) ∞ f) : e8 ≃ₜ e8 where
  toFun z := (z.1, z.2 - f z.1)
  invFun z := (z.1, z.2 + f z.1)
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := continuous_fst.prodMk
    (continuous_snd.sub (hf.continuous.comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk
    (continuous_snd.add (hf.continuous.comp continuous_fst))
private theorem oW8 (f : aZ → ℝ)
    (hf : Ql (𝓡 2) 𝓘(ℝ, ℝ) ∞ f) :
    Ql CI CI ∞ (gzt f hf) :=
  contMDiff_fst.prodMk (contMDiff_snd.sub (hf.comp contMDiff_fst))
private theorem vu0 (f : aZ → ℝ)
    (hf : Ql (𝓡 2) 𝓘(ℝ, ℝ) ∞ f) :
    Ql CI CI ∞ (gzt f hf).symm :=
  contMDiff_fst.prodMk (contMDiff_snd.add (hf.comp contMDiff_fst))
variable {M : Type u} [Qc M]
  [Qd CE M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
private def oW9 (N : d9 g) (f : aZ → ℝ)
    (hf : Ql (𝓡 2) 𝓘(ℝ, ℝ) ∞ f) (p : aZ) :
    OpenPartialHomeomorph M CE :=
  (((N.aMz.symm.trans
    (gzt f hf).toOpenPartialHomeomorph).trans
    ((chartAt SE p).prod (OpenPartialHomeomorph.refl ℝ))).trans
    (RiemannianMetric.alu 2).toHomeomorph.toOpenPartialHomeomorph)
private theorem vu1 (N : d9 g)
    (f : aZ → ℝ) (hf : Ql (𝓡 2) 𝓘(ℝ, ℝ) ∞ f)
    (p : aZ) :
    oW9 N f hf p ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · apply (RiemannianMetric.alu 2).contDiff.contMDiff.comp_contMDiffOn
    apply ContMDiffOn.prodMk_space
    · apply (contMDiffOn_chart (I := 𝓡 2) (x := p)).comp
      · exact contMDiff_fst.comp_contMDiffOn
          ((oW8 f hf).comp_contMDiffOn
            (N.afX.mono (fun x hx => hx.1.1.1)))
      · intro x hx
        exact hx.1.2.1
    · exact contMDiff_snd.comp_contMDiffOn
        ((oW8 f hf).comp_contMDiffOn
          (N.afX.mono (fun x hx => hx.1.1.1)))
  · apply N.acz.comp
    · apply (vu0 f hf).comp_contMDiffOn
      apply ContMDiffOn.prodMk
      · apply (contMDiffOn_chart_symm (I := 𝓡 2) (x := p)).comp
        · exact (contDiff_fst.comp
            (RiemannianMetric.alu 2).symm.contDiff).contMDiff.contMDiffOn
        · intro z hz
          exact hz.2.1.1
      · exact (contDiff_snd.comp
          (RiemannianMetric.alu 2).symm.contDiff).contMDiff.contMDiffOn
    · intro z hz
      exact hz.2.2.2
private theorem oXa (N : d9 g)
    (f : aZ → ℝ) (hf : Ql (𝓡 2) 𝓘(ℝ, ℝ) ∞ f)
    (hdom : ∀ p, f p ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    Ql (𝓡 2) (𝓡 3) ∞ (fun p : aZ => N.cO (p, f p)) :=
  N.acz.comp_contMDiff (contMDiff_id.prodMk hf)
    (fun p => ⟨mem_univ _, hdom p⟩)
private theorem vu2 (N : d9 g)
    (f : aZ → ℝ) (hf : Ql (𝓡 2) 𝓘(ℝ, ℝ) ∞ f)
    (hdom : ∀ p, f p ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    Manifold.IsImmersion (𝓡 2) (𝓡 3) ∞
      (fun p : aZ => N.cO (p, f p)) := by
  apply Manifold.IsImmersionOfComplement.isImmersion (F := ℝ)
  intro p
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt
    (oXa N f hf hdom).continuous.continuousAt
    (RiemannianMetric.alu 2)
    (chartAt SE p) (oW9 N f hf p)
    (mem_chart_source _ p) ?_ (IsManifold.chart_mem_maximalAtlas p)
    (vu1 N f hf p) ?_
  · change (((N.cO (p, f p) ∈ N.carrier ∧
      N.dD (N.cO (p, f p)) ∈ univ) ∧
      (gzt f hf) (N.dD (N.cO (p, f p))) ∈
        (chartAt SE p).source ×ˢ univ) ∧ _)
    refine ⟨⟨⟨N.acj ⟨mem_univ _, hdom p⟩, mem_univ _⟩,
      ?_⟩, mem_univ _⟩
    rw [N.aib ⟨mem_univ _, hdom p⟩]
    exact ⟨mem_chart_source _ p, mem_univ _⟩
  · intro y hy
    have hy' : y ∈ (chartAt SE p).target := hy.2
    change RiemannianMetric.alu 2
      (((chartAt SE p)
        ((gzt f hf) (N.dD (N.cO
          ((chartAt SE p).symm y, f ((chartAt SE p).symm y))))).1),
        ((gzt f hf) (N.dD (N.cO
          ((chartAt SE p).symm y, f ((chartAt SE p).symm y))))).2) = _
    rw [N.aib ⟨mem_univ _, hdom _⟩]
    change RiemannianMetric.alu 2
      ((chartAt SE p) ((chartAt SE p).symm y),
        f ((chartAt SE p).symm y) - f ((chartAt SE p).symm y)) =
      RiemannianMetric.alu 2 (y, 0)
    rw [(chartAt SE p).right_inv hy', sub_self]
theorem vu3 [T2Space M] (N : d9 g)
    (f : aZ → ℝ) (hf : Ql (𝓡 2) 𝓘(ℝ, ℝ) ∞ f)
    (hdom : ∀ p, f p ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞
      (fun p : aZ => N.cO (p, f p)) := by
  have hinj : Function.Injective (fun p : aZ => N.cO (p, f p)) := by
    intro p q hpq
    have h := congrArg (fun x => (N.dD x).1) hpq
    rw [N.aib ⟨mem_univ _, hdom p⟩,
      N.aib ⟨mem_univ _, hdom q⟩] at h
    exact h
  exact ⟨vu2 N f hf hdom,
    ((oXa N f hf hdom).continuous.isClosedEmbedding hinj).isEmbedding⟩
theorem gyJ [T2Space M] (N : d9 g)
    (f : aZ → ℝ) (hf : Ql (𝓡 2) 𝓘(ℝ, ℝ) ∞ f)
    (hdom : ∀ p, f p ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    at2 N.carrier
      (range (fun p : aZ => N.cO (p, f p))) N.lK := by
  let height : ℝ × aZ → ℝ := fun z => (1 - z.1) * f z.2
  have hsmooth : Ql (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ height :=
    (contMDiff_const.sub contMDiff_fst).mul (hf.comp contMDiff_snd)
  have hzero : (0 : ℝ) ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    ⟨neg_neg_of_pos (inv_pos.mpr N.epsilon_pos), inv_pos.mpr N.epsilon_pos⟩
  have ju (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (p : aZ) :
      height (t, p) ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    have h := convex_Ioo _ _ (hdom p) hzero (sub_nonneg.mpr ht.2) ht.1
      (show (1 - t) + t = 1 by ring)
    simpa only [height, smul_eq_mul, mul_zero, add_zero] using h
  refine ⟨fun z => N.cO (z.2, height z), ?_, ?_, ?_, ?_⟩
  · exact N.acz.comp
      (contMDiff_snd.prodMk hsmooth).contMDiffOn
      (fun z hz => ⟨mem_univ _, ju z.1 hz.1 z.2⟩)
  · intro t ht
    have hs : Ql (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun p => height (t, p)) := by
      have ad7 : Ql (𝓡 2) 𝓘(ℝ, ℝ) ∞
          ((fun _ : aZ => (1 - t : ℝ)) * f) :=
        (contMDiff_const (c := (1 - t : ℝ))).mul hf
      have heq : ((fun _ : aZ => (1 - t : ℝ)) * f) =
          (fun p => height (t, p)) := by
        funext p
        rfl
      rw [← heq]
      exact ad7
    refine ⟨vu3 N (fun p => height (t, p))
      hs (ju t ht), ?_⟩
    rintro x ⟨p, rfl⟩
    exact N.acj ⟨mem_univ _, ju t ht p⟩
  · simp only [height, sub_zero, one_mul]
  · simpa only [height, sub_self, zero_mul] using N.bkT
theorem vpt :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∀ (M : Type u) [Qc M]
        [Qd (Qa ℝ (Fin 3)) M]
        [Qe (𝓡 3) ∞ M] [Qh M] [Qi M]
        [T2Space M] [T3Space M]
        (g : RiemannianMetric 3 M) (_D : aO g)
        (N N' : d9 g),
        N.epsilon ≤ l8 → N'.epsilon ≤ l8 →
        ∀ a ∈ Ioo (-N'.epsilon⁻¹) N'.epsilon⁻¹, ∀ q : aZ,
          N'.cO (q, a) ∈ N.carrier →
          |(N.dD (N'.cO (q, a))).2| ≤
            3 * N.epsilon⁻¹ / 4 →
          at2 N.carrier
            (range (fun p : aZ => N'.cO (p, a)))
            N.lK := by
  obtain ⟨l8, hpos, cQ, r7⟩ := jDR.{u}
  refine ⟨l8, hpos, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g D N N' hN hN' a ha q hy mJ
  obtain ⟨_, _, f, hf, adr, _, hrange⟩ := r7 M g D N N' hN hN' a ha q hy mJ
  have hdom (p : aZ) : f p ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    have h := abs_lt.mp (adr p)
    have hpos := inv_pos.mpr N.epsilon_pos
    constructor <;> linarith [h.1, h.2]
  rw [hrange]
  exact gyJ N f hf hdom
end PoincareMT.nF
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.nF
theorem vkA :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ (1 / 200 : ℝ) ∧
      ∀ (M : Type u) [Qc M]
        [Qd (Qa ℝ (Fin 3)) M]
        [Qe (𝓡 3) ∞ M] [Qh M] [Qi M] [T3Space M]
        (g : RiemannianMetric 3 M) (D : aO g) (K : axp g),
        K.epsilon ≤ oB → (∀ N ∈ K.vP, N.connection = D) →
        g.e6 univ ≠ ⊤ →
        ∀ (U : Set M) (A : ae2 U) (W : Set M),
          W = A.tail true (1 / 2) → IsOpen W → Qm (frontier W) →
          W ⊆ K.X → closure W ⊆ U →
          ∃ Z : ae2 W,
            (∃ B : ℝ, ∀ x ∈ Z.tail false (1 / 2), D.aF x ≤ B) ∧
            (∀ B : ℝ, ∃ a ∈ Ioo (0 : ℝ) 1,
              ∀ x ∈ Z.tail true a, B < D.aF x) ∧
            ∀ x ∈ Z.tail true (1 / 2),
              ∃ N ∈ K.vP, N.center = x ∧ N.connection = D ∧ N.carrier ⊆ W := by
  obtain ⟨oB, hpos, cQ, hratio⟩ := iG.cIg.{u}
  refine ⟨oB, hpos, cQ, ?_⟩
  intro M _ _ _ _ _ ePg g D K hepsilon hD hfinite U A W hWA hWo cW hWK hclosure
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ ePg)
  have hWU : W ⊆ U := hWA.symm ▸ A.c0Y true (by norm_num) (by norm_num)
  have ju : Qj (fun x : U => (A.inverse x).2) := continuous_snd.comp
    (A.yF.continuousOn.comp_continuous continuous_subtype_val (fun x => x.property))
  have kH (x : U) (hx : (1 / 2 : ℝ) < (A.inverse x).2) : x.val ∈ W := by
    rw [hWA]
    exact (A.aIl true (by norm_num) (by norm_num)).mpr ⟨x.property, hx⟩
  have bjc := loR K D hD hfinite
    (fun x : U => (A.inverse x).2) ju
    (fun x => (A.auh x x.property).2.2) hWK hclosure kH
  obtain ⟨B0, hB0⟩ := cW.bddAbove_image D.ayr.continuousOn
  obtain ⟨d, hd, hd1, tW⟩ := bjc (2 * B0)
  let alpha : ℝ := 2 * d - 1
  have aal : alpha ∈ Ioo (0 : ℝ) 1 := by
    dsimp [alpha]
    constructor <;> linarith
  have hR := A.oWV (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  rw [← hWA] at hR
  obtain ⟨R, _hcR, hvR⟩ := hR
  obtain ⟨Z, _hcZ, hvZ, kF⟩ := R.vtJ aal
  have yA (x : M) : (R.inverse x).2 = 2 * (A.inverse x).2 - 1 := by
    rw [hvR]
    dsimp
    ring
  refine ⟨Z, ?_, ?_, ?_⟩
  · have j4 : (1 + alpha) / 2 < 1 := by linarith [aal.2]
    obtain ⟨B, hB⟩ := (A.etu
      (by norm_num : (0 : ℝ) < 1 / 2) j4).bddAbove_image
        D.ayr.continuousOn
    refine ⟨B, ?_⟩
    intro x hx
    have hxZ := (Z.aIl false (by norm_num) (by norm_num)).mp hx
    have nW := (A.aIl true (by norm_num) (by norm_num)).mp (hWA ▸ hxZ.1)
    have jvH : (R.inverse x).2 ≤ alpha := by
      by_contra! hnot
      have hh := (kF x hxZ.1).mpr hnot
      exact (not_lt_of_ge hh.le) hxZ.2
    have abC : x ∈ A.bTj (1 / 2) ((1 + alpha) / 2) := by
      apply (A.b1o (by norm_num) j4).mpr
      refine ⟨hWU hxZ.1, nW.2.le, ?_⟩
      rw [yA] at jvH
      linarith
    exact hB (mem_image_of_mem D.aF abC)
  · intro B
    obtain ⟨e, he, he1, hB⟩ := bjc B
    have ht : 2 * e - 1 ∈ Ioo (0 : ℝ) 1 := by constructor <;> linarith
    have aam : 1 - alpha ∈ Ioo (0 : ℝ) 1 :=
      ⟨sub_pos.mpr aal.2, by linarith [aal.1]⟩
    let c := Poincare.cAL (1 - alpha) (2 * e - 1)
    have hc : c ∈ Ioo (0 : ℝ) 1 :=
      (Poincare.lnN aam).2.1 ht
    refine ⟨c, hc, ?_⟩
    intro x hx
    have hxZ := (Z.aIl true hc.1 hc.2).mp hx
    have vu6 : Poincare.cAL (1 - alpha) (2 * e - 1) <
        Poincare.cAL (1 - alpha) (R.inverse x).2 := by
      simpa only [hvZ, if_true, c] using hxZ.2
    have hh := ((Poincare.vdg aam).lt_iff_lt
      ht (R.auh x hxZ.1).2).mp vu6
    apply hB ⟨x, hWU hxZ.1⟩
    rw [yA] at hh
    linarith
  · intro x hx
    have hxZ := (Z.aIl true (by norm_num) (by norm_num)).mp hx
    have fgF := (kF x hxZ.1).mp hxZ.2
    have jEw : d < (A.inverse x).2 := by
      rw [yA] at fgF
      dsimp [alpha] at fgF
      linarith
    have cfY := tW ⟨x, hWU hxZ.1⟩ jEw
    obtain ⟨N, hN, hcenter⟩ := K.bCK x (hWK hxZ.1)
    have b1r : N.epsilon ≤ oB := (K.aR8 N hN).trans_le hepsilon
    have hNc : N.center ∈ N.carrier := N.abQ N.aay
    have hdisj : Disjoint (frontier W) N.carrier := by
      apply disjoint_left.mpr
      intro y auv hyN
      have bgC := hB0 (mem_image_of_mem D.aF auv)
      have acM := hratio M g D N b1r N.center hNc y hyN
      rw [hcenter] at acM
      linarith
    have hsub : N.carrier ⊆ W := by
      let : Qo N.carrier := Subtype.connectedSpace N.aNT
      have hclopen : IsClopen ((Subtype.val : N.carrier → M) ⁻¹' W) :=
        isClopen_preimage_val hWo hdisj
      have kL := hclopen.eq_univ ⟨⟨N.center, hNc⟩, hcenter.symm ▸ hxZ.1⟩
      intro y hy
      have hh : (⟨y, hy⟩ : N.carrier) ∈ (univ : Set N.carrier) := mem_univ _
      rw [← kL] at hh
      exact hh
    exact ⟨N, hN, hcenter, hD N hN, hsub⟩
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology intervalIntegral
universe u
namespace PoincareMT.k6
private theorem vGm {b : ℝ} (hb : 0 < b)
    (f : ℝ → ℝ) (hf : Qk f (Icc 0 b)) :
    Tendsto (fun r => (∫ t in 0..r, f t) / r) (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) := by
  let : Fact ((0 : ℝ) ∈ Icc 0 b) := ⟨⟨le_rfl, hb.le⟩⟩
  have hi : IntervalIntegrable f volume 0 0 := by simp
  have hd := intervalIntegral.integral_hasDerivWithinAt_right
    (s := Icc 0 b) (t := Icc 0 b) hi
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc 0) (hf 0 ⟨le_rfl, hb.le⟩)
  have hl := hasDerivWithinAt_iff_tendsto_slope.mp hd
  rw [Icc_sdiff_left, nhdsWithin_Ioc_eq_nhdsGT hb] at hl
  change Tendsto (fun r => slope (fun u => ∫ t in 0..u, f t) 0 r)
    (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) at hl
  simpa only [slope_def_field, intervalIntegral.integral_same, sub_zero] using hl
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
private theorem vGn {q r : G.Point} (h : q = r)
    (v : G.Horizontal q) :
    G.e9.q8.inner q v v =
      G.e9.q8.inner r (h ▸ v) (h ▸ v) := by
  cases h
  rfl
theorem vGo
    (E : acB G T x) {Z : G.Horizontal x} {b : ℝ}
    (hb : (Z, b) ∈ E.domain) (hpos : 0 < b) :
    bI0 (E.adZ Z b hb hpos) 0 / 2 =
      G.e9.q8.inner x Z Z := by
  obtain ⟨hpoint, hA⟩ := E.eO0 Z b hb hpos
  have hinner := vGn hpoint ((E.adZ Z b hb hpos).zP 0)
  rw [hA] at hinner
  simp only [map_smul, smul_apply, smul_eq_mul] at hinner
  simp only [bI0, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul,
    zero_add, hinner]
  ring
theorem o0G
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) {Z : G.Horizontal x} {b : ℝ}
    (hb : (Z, b) ∈ E.domain) (hpos : 0 < b) :
    Tendsto (E.bmG Z) (𝓝[>] (0 : ℝ))
      (𝓝 (G.e9.q8.inner x Z Z)) := by
  let P := cIP E Z b hb hpos
  have hc : Qk (bI0 P.adZ) (Icc 0 b) := by
    simpa only [nU, Real.sqrt_zero, Real.sqrt_sq hpos.le] using
      (lud j5 P.adZ).continuousOn
  have hl :=
    (vGm hpos (bI0 P.adZ) hc).div_const 2
  have hvalue : bI0 P.adZ 0 / 2 =
      G.e9.q8.inner x Z Z := vGo E hb hpos
  rw [hvalue] at hl
  have heq : E.bmG Z =ᶠ[𝓝[>] (0 : ℝ)]
      (fun r => (∫ t in 0..r, bI0 P.adZ t) / r / 2) := by
    filter_upwards [Ioc_mem_nhdsGT hpos] with r hr
    have akt := (E.bIZ Z).out (E.bkW Z) hb ⟨hr.1.le, hr.2⟩
    rw [E.c0M Z r akt hr.1,
      o0H jo j5 E akt hr.1,
      lwI jo j5 P
        (by simpa only [Real.sqrt_sq hpos.le] using ⟨hr.1.le, hr.2⟩)]
    ring
  exact hl.congr' heq.symm
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Topology intervalIntegral
universe u
namespace PoincareMT.k6.cIR
open Proofs.M09
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ c : ℝ} {x y : G.Point}
  {q : zH G T τ₁ τ₂ x y}
  {p : zH G T τ₁ c x (q.curve c)} (D : cIR q p)
theorem vGv (j5 : aaM.{u} n) :
    Tendsto (fun d => ∫ s in (c - 2 * d)..(c - d),
      aD5 G (cbl D.index D.lift p.curve q.curve (c - 3 * d / 2) (d / 2))
        (aEb G
          (cbl D.index D.lift p.curve q.curve (c - 3 * d / 2) (d / 2))) s)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨C, _, hbound⟩ := D.vIC j5
  have zQ := D.vIB j5
  let e := fun d s => ‖deriv (bAF (fun t => (D.lift (p.curve t)).2.val)
    (fun t => (D.lift (q.curve t)).2.val) (c - 3 * d / 2) (d / 2)) s‖ ^ 2
  have a6o : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun d => C * (d + ∫ s in (c - 2 * d)..(c - d), e d s))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [add_zero, mul_zero] using (a6o.add zQ.2).const_mul C
  apply squeeze_zero_norm' ?_ hlim
  filter_upwards [Ioo_mem_nhdsGT (by linarith [D.radius_pos] : 0 < D.radius / 2)] with d hd
  have cQ : 2 * d < D.radius := by linarith [hd.2]
  have hE : Qn (e d) volume (c - 2 * d) (c - d) :=
    zQ.1 d hd.1 cQ
  calc
    _ ≤ ∫ s in (c - 2 * d)..(c - d), C * (1 + e d s) := by
      apply intervalIntegral.norm_integral_le_of_norm_le (by linarith [hd.1])
        (ae_of_all _ (fun s hs => ?_)) ((intervalIntegrable_const.add hE).const_mul C)
      exact hbound _ _ s ⟨by linarith [hs.1], by linarith [hs.2, hd.1]⟩
    _ = C * (d + ∫ s in (c - 2 * d)..(c - d), e d s) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add intervalIntegrable_const hE,
        intervalIntegral.integral_const, smul_eq_mul]
      ring
end PoincareMT.k6.cIR
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option synthInstance.maxSize 2048
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} (p : zH G T τ₁ τ₂ x y)
  (b : G.jN.index)
  (lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
    G.jN.wA b)
private noncomputable local instance cIM :
    Qp (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance cA5 :
    Qs ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private noncomputable local instance c1t :
    Qp
      (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance cA6 :
    Qs ℝ (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private noncomputable local instance d9a :
    Qp (Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance euf :
    Qs ℝ (Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem o1G
    (v8 : ao8.{0} n) (j5 : aaM.{u} n)
    (E : ahK G p.curve (Ioo τ₁ τ₂) p.zP)
    (atM : b6c G p E)
    {U : Set G.Point} (hU : IsOpen U)
    (hlift : Qg (gI n) (gI n) ∞ lift U)
    (hright : ∀ q ∈ U, (G.jN.cylinder b).tol9 (lift q) = q)
    {a c : ℝ} (hac : a < c) (hAa : Real.sqrt τ₁ ≤ a) (hcB : c ≤ Real.sqrt τ₂)
    (hsrc : ∀ s ∈ Icc a c, p.curve (s ^ 2) ∈ U) :
    Qr ℝ ∞ (fun s => (lift (p.curve (s ^ 2))).2.val) (Icc a c) := by
  let u := fun s => (lift (p.curve (s ^ 2))).2.val
  let x₀ := (lift (p.curve (a ^ 2))).2
  let B := cuf (G.jN.wA b) (G.jN.metric b).metric T x₀
  let V := cgL b (fun s => (lift (p.curve (s ^ 2))).1) x₀
  obtain ⟨hB, hV⟩ := o1H b x₀ p lift j5 hright
    (Icc_subset_Icc hAa hcB) hsrc
  obtain ⟨hu, hud, hd⟩ := lxE p b lift j5 hlift hright
    hac hAa hcB hsrc
  have hPd := o1I p b lift x₀ v8 j5 E atM
    hU hlift hright hAa hcB hsrc
  exact (ODE.vDV hac (G.jN.wA b).isOpen B V
    hB hV (fun z hz v hv => lxF (G.jN.wA b)
      (G.jN.metric b).metric T x₀ z.1 hz.2 v hv) u (deriv u) hu
        (fun s _ => (lift (p.curve (s ^ 2))).2.property) hud hd hPd).1
theorem vIR
    (v8 : ao8.{0} n) (j5 : aaM.{u} n)
    (E : ahK G p.curve (Ioo τ₁ τ₂) p.zP)
    (atM : b6c G p E)
    {U : Set G.Point} (hU : IsOpen U)
    (hlift : Qg (gI n) (gI n) ∞ lift U)
    (hright : ∀ q ∈ U, (G.jN.cylinder b).tol9 (lift q) = q)
    {a c : ℝ} (hac : a < c) (hAa : Real.sqrt τ₁ ≤ a) (hcB : c ≤ Real.sqrt τ₂)
    (hsrc : ∀ s ∈ Icc a c, p.curve (s ^ 2) ∈ U) :
    Qg (𝓘(ℝ, ℝ)) (gI n) ∞ (fun s => p.curve (s ^ 2)) (Icc a c) := by
  have hu := o1G p b lift v8 j5 E atM
    hU hlift hright hac hAa hcB hsrc
  have oD : Qg (𝓘(ℝ, ℝ)) (𝓡 n) ∞
      (fun s => (lift (p.curve (s ^ 2))).2) (Icc a c) := by
    intro s hs
    exact (ContMDiffWithinAt.subtypeVal_comp_iff (G.jN.wA b) _ _ s).mp
      (hu.contMDiffOn s hs)
  have hθ : Qg (𝓘(ℝ, ℝ)) (𝓡∂ 1) ∞
      (fun s => (lift (p.curve (s ^ 2))).1) (Icc a c) := by
    apply eQR (𝓘(ℝ, ℝ))
      (G.oZ.interval (G.jN.interval b))
    have hc : Qg (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) ∞ (fun s : ℝ => T - s ^ 2) (Icc a c) :=
      (contDiff_const.sub (contDiff_id.pow 2)).contMDiff.contMDiffOn
    exact hc.congr (fun s hs => c1u p b lift hright
      (c1y p (Icc_subset_Icc hAa hcB hs)) (hsrc s hs))
  have aAA := (G.jN.cylinder b).smooth.comp_contMDiffOn (hθ.prodMk oD)
  exact aAA.congr (fun s hs => (hright _ (hsrc s hs)).symm)
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} (p : zH G T τ₁ τ₂ x y)
  (b : G.jN.index)
  (lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
    G.jN.wA b)
theorem vJI
    (j5 : aaM.{u} n) {U K : Set G.Point}
    (hlift : Qg (gI n) (gI n) ∞ lift U)
    (hright : ∀ q ∈ U, (G.jN.cylinder b).tol9 (lift q) = q)
    (hKU : K ⊆ U) {κ : ℝ} (hκ : 0 ≤ κ)
    (atg : ∀ q ∈ K, ∀ v : Qa ℝ (Fin n),
      κ * ‖v‖ ^ 2 ≤ ((G.jN.metric b).metric (lift q).1.val).inner (lift q).2 v v)
    {a c : ℝ} (hac : a < c) (hAa : Real.sqrt τ₁ ≤ a) (hcB : c ≤ Real.sqrt τ₂)
    (hsrc : ∀ s ∈ Icc a c, p.curve (s ^ 2) ∈ K) :
    κ * ‖(lift (p.curve (c ^ 2))).2.val - (lift (p.curve (a ^ 2))).2.val‖ ^ 2 ≤
      (Real.sqrt τ₂ - Real.sqrt τ₁) *
        ∫ s in Real.sqrt τ₁..Real.sqrt τ₂, aFz p s := by
  let v := fun s => (lift (p.curve (s ^ 2))).2.val
  have ijS : ∀ s ∈ Icc a c, p.curve (s ^ 2) ∈ U := fun s hs => hKU (hsrc s hs)
  obtain ⟨hv, hvd, cYm⟩ :=
    lxE p b lift j5 hlift hright hac hAa hcB ijS
  have hder : Qn (fun s => ‖deriv v s‖ ^ 2) volume a c :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hac.le).mpr
      ((memLp_two_iff_integrable_sq_norm cYm.aestronglyMeasurable).mp cYm)
  have hk : Qn (aFz p) volume
      (Real.sqrt τ₁) (Real.sqrt τ₂) := d9k p j5
  have hkp : Qn (aFz p) volume a c := by
    apply hk.mono_set
    simpa only [uIcc_of_le hac.le, uIcc_of_le (Real.sqrt_le_sqrt p.ad4.le)] using
      Icc_subset_Icc hAa hcB
  have hi := intervalIntegral.integral_mono_on_of_le_Ioo hac.le (hder.const_mul κ) hkp
    (fun s hs => (atg _ (hsrc s (Ioo_subset_Icc_self hs)) (deriv v s)).trans_eq
      (vJJ b lift p hlift hright hAa hcB ijS hs))
  rw [intervalIntegral.integral_const_mul] at hi
  have hn (s : ℝ) : 0 ≤ aFz p s :=
    (G.e9.q8.toRiemannianMetric.toCore (p.curve (s ^ 2))).re_inner_nonneg _
  have oL := intervalIntegral.integral_mono_interval hAa hac.le hcB
    (ae_of_all _ hn) hk
  have kXq : 0 ≤ ∫ s in Real.sqrt τ₁..Real.sqrt τ₂, aFz p s :=
    intervalIntegral.integral_nonneg (Real.sqrt_le_sqrt p.ad4.le) (fun s _ => hn s)
  have aWY := o0a hac.le hv
    (fun s hs => (hvd s hs).differentiableAt.differentiableWithinAt) cYm
  calc
    κ * ‖v c - v a‖ ^ 2 ≤ κ * ((c - a) * ∫ s in a..c, ‖deriv v s‖ ^ 2) :=
      mul_le_mul_of_nonneg_left aWY hκ
    _ = (c - a) * (κ * ∫ s in a..c, ‖deriv v s‖ ^ 2) := by ring
    _ ≤ (c - a) * ∫ s in a..c, aFz p s :=
      mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hac.le)
    _ ≤ (c - a) * ∫ s in Real.sqrt τ₁..Real.sqrt τ₂, aFz p s :=
      mul_le_mul_of_nonneg_left oL (sub_nonneg.mpr hac.le)
    _ ≤ (Real.sqrt τ₂ - Real.sqrt τ₁) *
        ∫ s in Real.sqrt τ₁..Real.sqrt τ₂, aFz p s :=
      mul_le_mul_of_nonneg_right (sub_le_sub hcB hAa) kXq
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option synthInstance.maxSize 2048
open Set
open scoped Manifold ContDiff Bundle NNReal Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
theorem vJp
    (E : acB G T x) (Z : G.Horizontal x)
    (b : G.jN.index)
    (lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
      G.jN.wA b)
    {U : Set G.Point}
    (hlift : Qg (gI n) (gI n) ∞ lift U)
    (htime : ∀ q ∈ U, (lift q).1.val = G.e9.rW q)
    {D : Set ℝ} (akt : ∀ s ∈ D, (Z, s) ∈ E.domain)
    (hsrc : ∀ s ∈ D, E.gamma Z s ∈ U) :
    Qg (𝓘(ℝ, ℝ)) (𝓡∂ 1) ∞ (fun s => (lift (E.gamma Z s)).1) D ∧
      ∀ s ∈ D, (lift (E.gamma Z s)).1.val = T - s ^ 2 := by
  let metric := G.e9.q8.toRiemannianMetric
  let : Qp (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : InnerProductSpace ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
    ⟨metric⟩
  have hγ : Qg (𝓘(ℝ, ℝ)) (gI n) ∞ (E.gamma Z) D :=
    E.dCi.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn akt
  refine ⟨fun s hs => ((hlift.comp hγ hsrc) s hs).fst, ?_⟩
  intro s hs
  exact (htime _ (hsrc s hs)).trans (E.clock Z s (akt s hs))
theorem vJq
    (j5 : aaM.{u} n)
    (b : G.jN.index) (x₀ : G.jN.wA b)
    {d : ℝ} (hd : 0 < d)
    (θ : ℝ → (G.oZ.interval (G.jN.interval b)).Point)
    (hθ : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓡∂ 1) ∞ θ (Icc 0 d))
    (lB : ∀ s ∈ Icc 0 d, (θ s).val = T - s ^ 2)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsCompact S)
    (hconvex : Convex ℝ S) (hsub : S ⊆ G.jN.wA b) :
    let B := cuf (G.jN.wA b) (G.jN.metric b).metric T x₀
    let V := cgL b θ x₀
    ∃ m : ℝ, 0 < m ∧ ∃ K : ℝ≥0,
      (∀ z ∈ Icc 0 d ×ˢ S, ∀ v : EuclideanSpace ℝ (Fin n), m * ‖v‖ ^ 2 ≤ B z v v) ∧
      ∀ s ∈ Icc 0 d,
        LipschitzOnWith K (fun z => B (s, z)) S ∧
        LipschitzOnWith K
          (fun z => M08.auF (Icc 0 d) (G.jN.wA b) B (s, z)) S ∧
        LipschitzOnWith K
          (fun z => M08.auF (Icc 0 d) (G.jN.wA b) V (s, z)) S := by
  dsimp only
  apply vDK hd (G.jN.wA b).isOpen hS hconvex hsub
  · exact gAE (G.jN.wA b)
      (G.jN.metric b).metric (G.jN.metric b).smooth T x₀ (fun s hs => by
        rw [← lB s hs]
        exact (θ s).property)
  · exact ijQ b θ x₀ j5 hθ
  · intro z hz v hv
    exact lxF (G.jN.wA b) (G.jN.metric b).metric
      T x₀ z.1 hz.2 v hv
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
private theorem lum {q r : G.Point} (h : q = r)
    (v : G.Horizontal r) (c : ℝ) :
    aKR G q (h.symm ▸ (c • v)).val =
      c * aKR G r v.val := by
  cases h
  change aKR G q (c • v.val) = _
  rw [map_smul, smul_eq_mul]
private theorem lun (j5 : aaM.{u} n)
    {q r : G.Point} (h : q = r) (v : G.Horizontal r) (c : ℝ) :
    arB G.wC q (h.symm ▸ (c • v)) (h.symm ▸ (c • v)) =
      c ^ 2 * arB G.wC r v v := by
  cases h
  rw [jEZ j5, iik j5]
  ring
variable {T a b : ℝ} {x y : G.Point} {p : zH G T a b x y}
theorem vAz
    (j5 : aaM.{u} n) (R : agU G p)
    {s : ℝ} (hs : s ∈ Ioo (Real.sqrt a) (Real.sqrt b)) :
    2 * s ^ 2 * (s - Real.sqrt a) ^ 2 * ct5 G p
        (fun t => aQB G (afA G.wC)
          (p.curve t)) (s ^ 2) =
      -(2 * s ^ 2 * (s - Real.sqrt a) ^ 2) *
        aQB G (afA G.wC) (R.curve s) -
      2 * (s - Real.sqrt a) ^ 2 * afA G.wC (R.curve s) -
      2 * s * (s - Real.sqrt a) ^ 2 *
        aKR G (R.curve s) (R.zP s).val +
      (s - Real.sqrt a) ^ 2 * arB G.wC (R.curve s)
        (R.zP s) (R.zP s) := by
  have hsC : s ∈ nU a b := Ioo_subset_Icc_self hs
  have hbase := R.agrees s hsC
  have hscalar : aKR G (R.curve s) (R.zP s).val =
      (2 * s) * aKR G (p.curve (s ^ 2))
        (p.zP (s ^ 2)).val := by
    rw [R.doh s hs]
    exact lum hbase _ _
  have asQ : arB G.wC (R.curve s)
      (R.zP s) (R.zP s) =
        (2 * s) ^ 2 * arB G.wC (p.curve (s ^ 2))
          (p.zP (s ^ 2)) (p.zP (s ^ 2)) := by
    rw [R.doh s hs]
    exact lun j5 hbase _ _
  rw [hscalar, asQ, hbase]
  unfold ct5 aKR
  have hs0 : s ≠ 0 := ((Real.sqrt_nonneg a).trans_lt hs.1).ne'
  field_simp [hs0]
theorem vAs
    (j5 : aaM.{u} n) (R : agU G p)
    {s : ℝ} (hs : s ∈ Ioo (Real.sqrt a) (Real.sqrt b)) :
    derivWithin (d87 R) (nU a b) s +
      2 * s ^ 2 * (s - Real.sqrt a) ^ 2 * ct5 G p
        (fun t => aQB G (afA G.wC)
          (p.curve t)) (s ^ 2) =
      4 * s * (s - Real.sqrt a) * afA G.wC (R.curve s) +
      2 * s ^ 2 * (s - Real.sqrt a) ^ 2 *
        aQB G (afA G.wC) (R.curve s) +
      (s - Real.sqrt a) ^ 2 * arB G.wC (R.curve s)
        (R.zP s) (R.zP s) := by
  rw [vAA j5 R (Ioo_subset_Icc_self hs),
    vAz j5 R hs]
  ring
end PoincareMT.k6
end
section
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} [Qc M] [T3Space M]
  [SecondCountableTopology M] [Qo M] [NoncompactSpace M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
omit [SecondCountableTopology M] [NoncompactSpace M] in
private theorem wpB
    (hC : ai0.{u}) {T : ℝ} (F : bY n M (Icc 0 T))
    {O : M} (S : bd4 F O) (hT : 0 ≤ T)
    (hcomplete : mC (F.metric 0))
    (m5 : ∀ t ∈ Icc 0 T, ∀ x (v : Qb (𝓡 n) x),
      0 ≤ (F.connection t).e4 x v v)
    {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ t ∈ Icc 0 T, ∀ x, (F.connection t).aF x ≤ B)
    (oC : ∀ x, (F.connection 0).aF x ≤ 0) :
    ∀ x t, t ∈ Icc 0 T → (F.connection t).aF x ≤ 0 := by
  apply S.phP (show 0 ∈ Icc 0 T from ⟨le_rfl, hT⟩)
    hcomplete (u := fun x t => (F.connection t).aF x)
    (du := fun x t => (F.connection t).laplacian (F.connection t).aF x +
      2 * (F.connection t).z6 x) (C := 2 * B) (B := B)
    (by positivity) Subset.rfl
  · have hreg : Qk (fun z : ℝ × M => (F.connection z.1).aF z.2)
        (Icc 0 T ×ˢ univ) := (hC.azp n M (Icc 0 T) F).continuousOn
    have hswap : Qj (fun z : M × ℝ => (z.2, z.1)) :=
      continuous_snd.prodMk continuous_fst
    exact hreg.comp (f := fun z : M × ℝ => (z.2, z.1))
      hswap.continuousOn (fun z hz => ⟨hz.2, hz.1⟩)
  · intro t ht
    exact Poincare.bY.ad8.fTC hC _ F t ht
  · intro x t ht
    exact hC.ay4 n M (Icc 0 T) F t ⟨ht.1.le, ht.2⟩ x
  · intro x t ht
    exact hbound t ht x
  · intro x t ht
    have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
    have asQ := (F.connection t).dDg
      (hC.acO n M (F.metric t) (F.connection t)) x (m5 t ht' x)
    have hnonneg : 0 ≤ (F.connection t).aF x :=
      Finset.sum_nonneg (fun i _ => m5 t ht' x _)
    have aQ9 := mul_le_mul_of_nonneg_right (hbound t ht' x) hnonneg
    nlinarith
  · exact oC
theorem piI
    (hC : ai0.{u}) (F : bY n M (Iic 0))
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
    {a : ℝ} (ha : a < 0)
    (oC : ∀ x, (F.connection a).aF x ≤ 0) :
    ∀ x, (F.connection 0).aF x ≤ 0 := by
  classical
  have hshift : (fun t : ℝ => t + a) '' Icc 0 (-a) ⊆ Iic 0 := by
    rintro _ ⟨t, ht, rfl⟩
    change t + a ≤ 0
    linarith [ht.2]
  have hne : (Icc 0 (-a)).Nontrivial := by
    refine ⟨0, ⟨le_rfl, by linarith⟩, -a, ⟨by linarith, le_rfl⟩, ?_⟩
    linarith
  let G := F.translate a hshift ordConnected_Icc hne
  have hzero : (0 : ℝ) ∈ Icc 0 (-a) := ⟨le_rfl, by linarith⟩
  have cmX : mC (G.metric 0) := by
    simpa only [G, translate, zero_add] using hcomplete a ha.le
  have kq (t : ℝ) (ht : t ∈ Icc 0 (-a)) (x : M) :
      (G.connection t).iQ x ≤ K :=
    hbound (t + a) (by linarith [ht.2]) x
  have cgg (t : ℝ) (ht : t ∈ Icc 0 (-a)) (x : M) :
      (G.connection t).aaO x :=
    yZ (t + a) (by linarith [ht.2]) x
  obtain ⟨C, hCpos, hderiv⟩ :=
    F.ioz hC
      (a := a - 1) (b := 0) (δ := 1) (K := K)
      (by linarith) (fun _ ht => ht.2) (by norm_num)
      (hcomplete _ (by linarith)) (fun t ht => hbound t ht.2) 1
  obtain ⟨B, _, hsmooth⟩ := RiemannianMetric.kTG n hK
  let O : M := Classical.choice inferInstance
  obtain ⟨S, _⟩ := hsmooth (G.metric 0) (G.connection 0) cmX (kq 0 hzero) O
  have cg7 : ∀ t ∈ Icc 0 (-a), ∀ y (v w z : Qb (𝓡 n) y),
      |(G.connection t).j7 (G.connection t).v9
        y ![v, w, z]| ≤ (n : ℝ) * C * (G.metric t).cV y v *
          (G.metric t).cV y w * (G.metric t).cV y z := by
    intro t ht y v w z
    apply ((G.connection t).fkb
      (hC.acO n M (G.metric t) (G.connection t)) y v w z).trans
    have hd : (G.connection t).aah 1 y ≤ C :=
      hderiv (t + a) (by constructor <;> linarith [ht.1, ht.2]) y
    have hnorm (v : Qb (𝓡 n) y) : 0 ≤ (G.metric t).cV y v :=
      Real.sqrt_nonneg _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg n))
        (hnorm v)) (hnorm w)) (hnorm z)
  let exhaustion := G.iox O 0 hzero S K
    ((n : ℝ) * C) (-a) hK (by positivity)
    (fun t ht => by simpa only [sub_zero, abs_of_nonneg ht.1] using ht.2)
    kq cg7
  have eNf (t : ℝ) (ht : t ∈ Icc 0 (-a)) (x : M) :
      (G.connection t).aF x ≤ (n : ℝ) ^ 2 * K :=
    (le_abs_self _).trans (((G.connection t).bkD x).trans
      (mul_le_mul_of_nonneg_left (kq t ht x) (sq_nonneg _)))
  have akj : ∀ x t, t ∈ Icc 0 (-a) → (G.connection t).aF x ≤ 0 := by
    refine wpB hC G exhaustion
      (by linarith) cmX ?_ (by positivity) eNf ?_
    · intro t ht x v
      exact ((G.connection t).aH9
        (hC.acO n M (G.metric t) (G.connection t)) x (cgg t ht x) v).1
    · intro x
      exact (congrArg (fun t => (F.connection t).aF x ≤ 0) (zero_add a)).mpr
        (oC x)
  intro x
  have hx := akj x (-a) ⟨by linarith, le_rfl⟩
  change (F.connection (-a + a)).aF x ≤ 0 at hx
  exact (congrArg (fun t => (F.connection t).aF x ≤ 0) (neg_add_cancel a)).mp hx
theorem lyu
    (hC : ai0.{u}) (F : bY n M (Iic 0))
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
    (aBm : ∃ p : M, 0 < (F.connection 0).aF p) :
    ∀ a ≤ 0, ∃ x : M, 0 < (F.connection a).aF x := by
  intro a ha
  rcases lt_or_eq_of_le ha with ha | rfl
  · by_contra hn
    push Not at hn
    obtain ⟨p, hp⟩ := aBm
    exact hp.not_ge (F.piI
      hC hcomplete yZ hK hbound ha hn p)
  · exact aBm
end PoincareMT.bY
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.bY
theorem wrw
    {n : ℕ} {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (hC : ai0.{u}) (F : bY n M (Iic 0))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    (V : (x : M) → Qb (𝓡 n) x)
    (bhe : Ql (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V))
    {c : ℝ} (hc : c ≠ 0)
    (hV : ∀ x, ∀ v : Qb (𝓡 n) x,
      (F.connection 0).connection V x v = c • v) :
    ∀ x, (F.connection 0).iQ x = 0 := by
  intro x
  have hD := hC.acO n M (F.metric 0) (F.connection 0)
  have aag := (F.connection 0).lHZ
    hD V bhe c hV x
  have m5 (w : Qb (𝓡 n) x) : (F.connection 0).e4 x w w ≤ 0 := by
    have h := F.wrx
      hC yZ x (V x) w aag
    rw [(F.connection 0).wry
      hD V bhe c hV] at h
    exact nonpos_of_mul_nonpos_right h (mul_pos (by norm_num) (sq_pos_of_ne_zero hc))
  have hscalar : (F.connection 0).aF x = 0 := by
    apply le_antisymm
    · exact Finset.sum_nonpos fun i _ => m5 ((F.metric 0).orthonormalBasis x i)
    · exact ((F.connection 0).eay
        hD x (yZ 0 le_rfl x)).1
  apply le_antisymm
  · simpa only [hscalar, mul_zero] using
      (F.connection 0).b1X hD x (yZ 0 le_rfl x)
  · exact Real.sqrt_nonneg _
end PoincareMT.bY
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal NNReal
universe u
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type u} [Qc M]
  [Qh M] [Qi M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
omit [Qh M] [Qi M] [T3Space M] in
private theorem wyb
    (g h : RiemannianMetric n M) {C : ℝ} (hC : 0 < C)
    (hbound : ∀ x (v : Qb (𝓡 n) x),
      h.cV x v ≤ C * g.cV x v)
    (x y : M) : h.edist x y ≤ ENNReal.ofReal C * g.edist x y := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hdiv : h.edist x y / ENNReal.ofReal C ≤ g.edist x y := by
    apply le_of_forall_gt_imp_ge_of_dense
    intro r hr
    obtain ⟨γ, hγ0, hγ1, aFm, bxq⟩ :=
      Manifold.exists_lt_of_riemannianEDist_lt hr
    have uj := dxh g h γ 0 1 C hC.le
      (fun _ _ => hbound _)
    have hdist : h.edist x y ≤ h.pathELength γ 0 1 := by
      let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
        ⟨h.toRiemannianMetric⟩
      exact Manifold.riemannianEDist_le_pathELength aFm hγ0 hγ1 zero_le_one
    apply (ENNReal.div_le_iff (ENNReal.ofReal_ne_zero_iff.mpr hC)
      ENNReal.ofReal_ne_top).mpr
    exact (hdist.trans uj).trans (by
      rw [mul_comm r]
      exact mul_le_mul_right bxq.le _)
  simpa only [mul_comm] using
    (ENNReal.div_le_iff (ENNReal.ofReal_ne_zero_iff.mpr hC)
      ENNReal.ofReal_ne_top).mp hdiv
private theorem wyc
    (g h : RiemannianMetric n M) {C : ℝ} (hC : 0 < C)
    (hbound : ∀ x (v : Qb (𝓡 n) x),
      h.cV x v ≤ C * g.cV x v) (s : Set M) :
    h.e6 s ≤ ENNReal.ofReal C ^ n * g.e6 s := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qt (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let m₁ : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨h.toRiemannianMetric⟩
  let : Qt (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨h.inner, h.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let m₂ : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let Cn : ℝ≥0 := ⟨C, hC.le⟩
  have hcoe : (Cn : ℝ≥0∞) = ENNReal.ofReal C := ENNReal.coe_nnreal_eq Cn
  have zO : @LipschitzWith M M m₁.toPseudoEMetricSpace m₂.toPseudoEMetricSpace
      Cn id := by
    intro x y
    change h.edist x y ≤ (Cn : ℝ≥0∞) * g.edist x y
    rw [hcoe]
    exact wyb g h hC hbound x y
  have z8 := @LipschitzWith.hausdorffMeasure_image_le M M m₁ m₂
    inferInstance inferInstance inferInstance inferInstance (K := Cn) (f := id)
    zO (d := (n : ℝ)) (by positivity) s
  simp only [Set.image_id, ENNReal.rpow_natCast, hcoe] at z8
  change (Measure.euclideanHausdorffMeasure n) s ≤ _ *
    (@Measure.euclideanHausdorffMeasure M m₁ inferInstance inferInstance n) s
  simp only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply,
    ENNReal.smul_def, smul_eq_mul]
  exact (mul_le_mul_right z8 _).trans_eq (by ac_rfl)
theorem wyd
    [SecondCountableTopology M]
    (g h : RiemannianMetric n M) (Dg : aO g) (Dh : aO h)
    (hn : 1 ≤ n) (hgc : mC g) (hhc : mC h)
    (hRg : ∀ x (v : Qb (𝓡 n) x), 0 ≤ Dg.e4 x v v)
    (hRh : ∀ x (v : Qb (𝓡 n) x), 0 ≤ Dh.e4 x v v)
    {C : ℝ} (hC : 0 < C)
    (yI : ∀ x (v : Qb (𝓡 n) x),
      h.cV x v ≤ C * g.cV x v)
    (ano : ∀ x (v : Qb (𝓡 n) x),
      g.cV x v ≤ C * h.cV x v) (p : M) :
    h.aEt p ≤ C ^ (2 * n) * g.aEt p := by
  have hball (r : ℝ) : h.e6 (h.ball p r) ≤
      ENNReal.ofReal C ^ n * g.e6 (g.ball p (C * r)) :=
    (wyc g h hC yI _).trans
      (mul_le_mul_right (measure_mono
        (dxi h g p r C hC
          (fun x _ => ano x))) _)
  have hlim := (g.dlz Dg hn hgc hRg p).comp
    (Filter.Tendsto.const_mul_atTop hC tendsto_id)
  have abK : Tendsto (fun r : ℝ =>
      C ^ n * (g.e6 (g.ball p (C * r))).toReal / r ^ n)
      atTop (𝓝 (C ^ (2 * n) * g.aEt p)) := by
    have haux := hlim.const_mul (C ^ (2 * n))
    apply haux.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    simp only [Function.comp_apply, id_eq, mul_pow, pow_mul]
    field_simp
    ring
  apply le_of_tendsto_of_tendsto (h.dlz Dh hn hhc hRh p)
    abK
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  apply div_le_div_of_nonneg_right _ (pow_nonneg hr.le n)
  have hv := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      (g.b44 hgc p (C * r))) (hball r)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hC.le] using hv
end PoincareMT.RiemannianMetric
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} [Qc M]
  [Qh M] [Qi M] [T3Space M] [SecondCountableTopology M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem wye
    (hC : ai0.{u}) (F : bY n M (Iic 0))
    (hn : 1 ≤ n) (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
    {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) (p : M) :
    (F.metric b).aEt p ≤
      Real.exp ((n : ℝ) ^ 3 * K * |b - a|) ^ (2 * n) *
        (F.metric a).aEt p := by
  have m5 (t : ℝ) (ht : t ≤ 0) (x : M) (v : Qb (𝓡 n) x) :
      |(F.connection t).e4 x v v| ≤
        ((n : ℝ) ^ 3 * K) * (F.metric t).inner x v v := by
    have hnorm := (F.connection t).bxt x v
    have hdim : Module.finrank ℝ (Qb (𝓡 n) x) = n :=
      finrank_euclideanSpace_fin
    simp only [Fintype.card_fin, hdim] at hnorm
    have hQ : 0 ≤ (F.metric t).inner x v v := by
      by_cases hv : v = 0
      · subst v; simp
      · exact ((F.metric t).pos x v hv).le
    exact hnorm.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hbound t ht x) (by positivity)) hQ)
  apply RiemannianMetric.wyd
    (F.metric a) (F.metric b) (F.connection a) (F.connection b) hn
    (hcomplete a ha) (hcomplete b hb)
    (fun x v => ((F.connection a).aH9
      (hC.acO n M (F.metric a) (F.connection a)) x (yZ a ha x) v).1)
    (fun x v => ((F.connection b).aH9
      (hC.acO n M (F.metric b) (F.connection b)) x (yZ b hb x) v).1)
    (Real.exp_pos _) _ _ p
  · intro x v
    exact F.cHS (convex_Iic 0) (Subset.refl _) x v
      ((n : ℝ) ^ 3 * K) (fun t ht => m5 t ht x v) ha hb
  · intro x v
    simpa only [abs_sub_comm a b] using
      F.cHS (convex_Iic 0) (Subset.refl _) x v
        ((n : ℝ) ^ 3 * K) (fun t ht => m5 t ht x v) hb ha
theorem plF
    {m : ℕ} {N : Type u} [Qc N]
    [Qh N] [Qi N] [T3Space N] [SecondCountableTopology N]
    [Qd (Qa ℝ (Fin (m + 1))) N] [Qe (𝓡 (m + 1)) ∞ N]
    (hC : ai0.{u}) (F : bY (m + 1) N (Iic 0))
    (hm : 0 < m) (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K) (p : N) :
    AntitoneOn (fun t => (F.metric t).aEt p) (Iic 0) := by
  have hinterior {a b : ℝ} (hab : a ≤ b) (hb : b < 0) :
      (F.metric b).aEt p ≤ (F.metric a).aEt p := by
    have hJ : Icc a b ⊆ interior (Iic (0 : ℝ)) := by
      rw [interior_Iic]
      exact fun t ht => ht.2.trans_lt hb
    have hspec := F.wod hC hm hJ
      (fun t ht => hcomplete t (ht.2.trans hb.le))
      (fun t ht => yZ t (ht.2.trans hb.le))
      (mul_nonneg (sq_nonneg ((m + 1 : ℕ) : ℝ)) hK)
      (fun t ht x => (le_abs_self _).trans
        (((F.connection t).bkD x).trans
          (mul_le_mul_of_nonneg_left (hbound t (ht.2.trans hb.le) x)
            (sq_nonneg _)))) p
    exact hspec.2 ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  intro a ha b hb hab
  change a ≤ 0 at ha
  change b ≤ 0 at hb
  rcases lt_or_eq_of_le hb with bl4 | rfl
  · exact hinterior hab bl4
  rcases lt_or_eq_of_le hab with eaM | rfl
  · have abE : Tendsto (fun t : ℝ =>
        Real.exp (((m + 1 : ℕ) : ℝ) ^ 3 * K * |0 - t|) ^ (2 * (m + 1)) *
          (F.metric a).aEt p)
        (𝓝[<] 0) (𝓝 ((F.metric a).aEt p)) := by
      have hc : Qj (fun t : ℝ =>
          Real.exp (((m + 1 : ℕ) : ℝ) ^ 3 * K * |0 - t|) ^ (2 * (m + 1)) *
            (F.metric a).aEt p) := by fun_prop
      simpa using (hc.tendsto 0).mono_left
        (show 𝓝[<] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    apply ge_of_tendsto abE
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds eaM)] with t ht hat
    have acM := F.wye
      hC (by omega) hcomplete yZ hbound ht.le le_rfl p
    exact acM.trans (mul_le_mul_of_nonneg_left (hinterior hat.le ht) (by positivity))
  · exact le_rfl
end PoincareMT.bY
end
end
section
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ}
theorem wyh (F : bY n M J) (p : M) (t : ℝ)
    (x : Poincare.atD (Qa ℝ (Fin n)) p)
    (v w : Qb (𝓡 n) x) :
    ((F.baq p).connection t).e4 x v w =
      (F.connection t).e4 x
        (mfderiv (𝓡 n) (𝓡 n) Subtype.val x v)
        (mfderiv (𝓡 n) (𝓡 n) Subtype.val x w) := by
  apply ((F.baq p).connection t).bgB
    (F.connection t) isOpen_univ contMDiff_subtype_val.contMDiffOn
    (fun _ _ _ _ => rfl) (mem_univ x)
theorem wyi
    (hC : kD.{u}) (F : bY n M J) (p : M) (t : ℝ)
    (x : Poincare.atD (Qa ℝ (Fin n)) p)
    (v : Qb (𝓡 n) x) :
    mvfderiv (𝓡 n) (fun y => ((F.baq p).connection t).aF y)
        x v =
      mvfderiv (𝓡 n) (fun y => (F.connection t).aF y) x
        (mfderiv (𝓡 n) (𝓡 n) Subtype.val x v) := by
  have hscalar : (fun y => ((F.baq p).connection t).aF y) =
      (F.connection t).aF ∘ Subtype.val := by
    funext y
    exact F.c0u p t y
  rw [hscalar]
  have hs := (hC.acO n M (F.metric t) (F.connection t)).atH
  exact mvfderiv_comp_apply x (hs.mdifferentiable (by simp) x)
    ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) x) v
end PoincareMT.bY
namespace Poincare.bY.ad8
open PoincareMT
variable {n : ℕ} {M : Type u} [Qc M] [T3Space M]
  [SecondCountableTopology M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem wnL
    (hC : kD.{u}) {T₀ T₁ : ℝ}
    (F : bY n M (Ioo T₀ T₁))
    (hcomplete : ∀ t ∈ Ioo T₀ T₁, mC (F.metric t))
    (kq : ∀ t ∈ Ioo T₀ T₁, ∀ x,
      (F.connection t).aaO x)
    (hbound : ∀ p : M, ∀ a b : ℝ, a < b → Icc a b ⊆ Ioo T₀ T₁ →
      ∃ K : ℝ, ∀ s ∈ Icc a b, ∀ x ∈ connectedComponent p,
        (F.connection s).iQ x ≤ K) :
    ∀ t ∈ Ioo T₀ T₁, ∀ x : M, ∀ v : Qb (𝓡 n) x,
      ∃ dR : ℝ,
        Qq (fun s => (F.connection s).aF x) dR
          (Ioo T₀ T₁) t ∧
        0 ≤ dR + (F.connection t).aF x / (t - T₀) +
          2 * mvfderiv (𝓡 n) (fun y => (F.connection t).aF y) x v +
          2 * (F.connection t).e4 x v v := by
  intro t ht x v
  let U := Poincare.atD (Qa ℝ (Fin n)) x
  let x' : U := ⟨x, mem_connectedComponent⟩
  let G := F.baq x
  obtain ⟨w, hw⟩ := ((G.metric t).aXJ
    (F.metric t) (f := Subtype.val) x' (fun _ _ => rfl)).surjective v
  have cmX : ∀ s ∈ Ioo T₀ T₁, mC (G.metric s) :=
    fun s hs => F.ffz x s (hcomplete s hs)
  have fTG : ∀ s ∈ Ioo T₀ T₁, ∀ y,
      (G.connection s).aaO y :=
    fun s hs y => (F.er4 x s y).mpr
      (kq s hs y)
  have lAn : ∀ a b : ℝ, a < b → Icc a b ⊆ Ioo T₀ T₁ →
      ∃ K : ℝ, ∀ s ∈ Icc a b, ∀ y, (G.connection s).iQ y ≤ K := by
    intro a b hab hJ
    obtain ⟨K, hK⟩ := hbound x a b hab hJ
    refine ⟨K, fun s hs y => ?_⟩
    rw [F.ffA]
    exact hK s hs y y.property
  obtain ⟨dR, hdR, hineq⟩ := lGX hC G
    cmX fTG lAn t ht x' w
  refine ⟨dR, ?_, ?_⟩
  · simpa only [G, F.c0u] using hdR
  · dsimp only [G] at hineq
    rw [F.wyi hC] at hineq
    simpa only [F.c0u, F.wyh, hw]
      using hineq
end Poincare.bY.ad8
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.bY
theorem piv
    {m : ℕ} (hC : ai0.{u}) (hm : 0 < m) (k : ℕ)
    {S A r scale : ℝ} (hS : 0 < S) (hA : 0 < A) (hr : 0 < r)
    (jg : 0 < scale) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : Type u) [Qc M] [T3Space M] [SecondCountableTopology M]
        [Qd (Qa ℝ (Fin (m + 1))) M]
        [Qe (𝓡 (m + 1)) ∞ M] (J : Set ℝ)
        (F : bY (m + 1) M J) (a b : ℝ),
        a < b → Icc a b ⊆ interior J →
        (∀ t ∈ Icc a b, mC (F.metric t)) →
        (∀ t ∈ Icc a b, ∀ x : M,
          (F.connection t).aaO x) →
        ∀ p : M, b - a ≤ A / (((m + 1 : ℕ) : ℝ) ^ 2 * S) →
        r / 4 + (4 * ((m + 1 : ℕ) : ℝ) * scale + 8 * S / scale) * (b - a) < r / 2 →
        (∀ t ∈ Icc a b, ∀ x ∈ (F.metric b).ball p r,
          (F.connection t).aF x ≤ S) →
        ∀ t ∈ Ioc a b, ∀ x : M,
          (F.metric b).edist p x ≤ ENNReal.ofReal (r / 4) →
          (F.connection t).aah k x ≤ C / (t - a) ^ ((k : ℝ) / 2) := by
  let K := ((m + 1 : ℕ) : ℝ) ^ 2 * S
  have hK : 0 < K := by dsimp only [K]; positivity
  obtain ⟨C, hCpos, axL⟩ := hC.bfE (m + 1) k K A r hK hA hr
  refine ⟨C, hCpos, ?_⟩
  intro M _ _ _ _ _ J F a b hab hJ hcomplete yZ p htime o8 hscalar
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have m5 (t : ℝ) (ht : t ∈ Icc a b) (x : M)
      (v : Qb (𝓡 (m + 1)) x) : 0 ≤ (F.connection t).e4 x v v :=
    ((F.connection t).aH9
      (hC.acO (m + 1) M (F.metric t) (F.connection t)) x (yZ t ht x) v).1
  have hball (t : ℝ) (ht : t ∈ Icc a b) (R : ℝ) :
      (F.metric t).ball p R ⊆ (F.metric b).ball p R :=
    F.c2c hJ p R ht hb ht.2
      (fun s hs x _ v => m5 s hs x v)
  have j4 (t : ℝ) (ht : t ∈ Icc a b) (x : M)
      (hx : x ∈ (F.metric t).ball p (r / 2)) (v : Qb (𝓡 (m + 1)) x) :
      (F.connection t).e4 x v v ≤ S * (F.metric t).inner x v v := by
    have hx' : x ∈ (F.metric b).ball p r :=
      (hball t ht (r / 2) hx).trans_le (ENNReal.ofReal_le_ofReal (by linarith))
    have h := ((F.connection t).aH9
      (hC.acO (m + 1) M (F.metric t) (F.connection t)) x
        (yZ t ht x) v).2
    have hv : 0 ≤ (F.metric t).inner x v v := by
      by_cases hv : v = 0
      · subst v; simp
      · exact ((F.metric t).pos x v hv).le
    exact h.trans (mul_le_mul_of_nonneg_right (hscalar t ht x hx') hv)
  have hshift : (fun t : ℝ => t + a) '' Icc 0 (b - a) ⊆ J := by
    rintro _ ⟨t, ht, rfl⟩
    exact interior_subset (hJ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hne : (Icc (0 : ℝ) (b - a)).Nontrivial :=
    ⟨0, ⟨le_rfl, by linarith⟩, b - a, ⟨by linarith, le_rfl⟩, by linarith⟩
  let Ft := F.translate a hshift ordConnected_Icc hne
  have hcompact : Qm (closure ((Ft.metric 0).ball p r)) := by
    change IsCompact (closure ((F.metric (0 + a)).ball p r))
    rw [zero_add]
    let : Bundle.RiemannianBundle (Qb (𝓡 (m + 1)) : M → Type _) :=
      ⟨(F.metric a).toRiemannianMetric⟩
    let : Qt (Qa ℝ (Fin (m + 1)))
        (Qb (𝓡 (m + 1)) : M → Type _) :=
      ⟨⟨(F.metric a).inner, (F.metric a).toContinuousRiemannianMetric.continuous,
        fun _ _ _ => rfl⟩⟩
    let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 (m + 1)) M
    apply ((F.metric a).aEl (hcomplete a ha) p r).of_isClosed_subset
      isClosed_closure
    apply closure_minimal
    · exact fun x hx => (show (F.metric a).edist p x < ENNReal.ofReal r from hx).le
    · exact isClosed_le (continuous_const.edist continuous_id) continuous_const
  have kq : ∀ t ∈ Icc 0 (b - a), ∀ x ∈ (Ft.metric 0).ball p r,
      (Ft.connection t).iQ x ≤ K := by
    intro t ht x hx
    have ht' : t + a ∈ Icc a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hx' : x ∈ (F.metric a).ball p r := by
      simpa only [Ft, translate, zero_add] using hx
    have h := (F.connection (t + a)).b1X
      (hC.acO (m + 1) M (F.metric (t + a)) (F.connection (t + a))) x
      (yZ (t + a) ht' x)
    exact h.trans (mul_le_mul_of_nonneg_left
      (hscalar (t + a) ht' x (hball a ha r hx')) (by positivity))
  have hderiv := axL M (b - a) (by linarith) htime Ft p hcompact kq
  intro t ht x hx
  have lHk := (jLR hC F hm hab.le hJ hcomplete m5 p
    hS.le jg (by positivity : 0 ≤ r / 4) j4 o8 a ha x hx).2
  have hx' : x ∈ (Ft.metric 0).ball p (r / 2) := by
    simpa only [Ft, translate, zero_add] using lHk
  have h := hderiv (t - a) ⟨by linarith [ht.1], by linarith [ht.2]⟩ x hx'
  change (F.connection (t - a + a)).aah k x ≤
    C / (t - a) ^ ((k : ℝ) / 2) at h
  rwa [_root_.sub_add_cancel] at h
end PoincareMT.bY
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.bY
theorem wn0
    {m : ℕ} {M : Type u} [Qc M] [T3Space M]
    [Qd (Qa ℝ (Fin (m + 1))) M]
    [Qe (𝓡 (m + 1)) ∞ M] {J : Set ℝ}
    (hC : kD.{u}) (hm : 0 < m)
    (F : bY (m + 1) M J) {a b S K : ℝ}
    (hJ : Icc a b ⊆ interior J)
    (hcomplete : ∀ t ∈ Icc a b, mC (F.metric t))
    (m5 : ∀ t ∈ Icc a b, ∀ x : M,
      ∀ v : Qb (𝓡 (m + 1)) x, 0 ≤ (F.connection t).e4 x v v)
    (z5 : ∀ x : M, (F.connection a).aF x ≤ S)
    (htime : ∀ t ∈ Ioc a b, ∀ x : M,
      (F.connection t).aF x ≤ K / (t - a)) :
    ∃ B : ℝ, 0 < B ∧ ∀ t ∈ Icc a b, ∀ x : M,
      (F.connection t).aF x ≤ B := by
  obtain ⟨C, hCpos, hlocal⟩ := wnG m hm
  let S₀ := max S 1
  let r := 1 / Real.sqrt S₀
  have hS₀ : 0 < S₀ := zero_lt_one.trans_le (le_max_right _ _)
  have hr : 0 < r := div_pos zero_lt_one (Real.sqrt_pos.mpr hS₀)
  have bOk : 1 / r ^ 2 = S₀ := by
    dsimp only [r]
    rw [div_pow, one_pow, Real.sq_sqrt hS₀.le, one_div_one_div]
  refine ⟨Real.exp (C * max K 1) / r ^ 2, by positivity, ?_⟩
  intro t ht x
  have hself : (F.metric t).edist x x = 0 := by
    let : Bundle.RiemannianBundle (Qb (𝓡 (m + 1)) : M → Type _) :=
      ⟨(F.metric t).toRiemannianMetric⟩
    exact Manifold.riemannianEDist_self
  have hx : x ∈ (F.metric t).ball x r := by
    change (F.metric t).edist x x < ENNReal.ofReal r
    rw [hself]
    exact ENNReal.ofReal_pos.mpr hr
  have h := hlocal M hC J F a b r (max K 1) hJ hr (le_max_right _ _)
    hcomplete m5 x (fun y _ => (z5 y).trans (bOk ▸ le_max_left S 1))
    (fun s hs y _ => (htime s hs y).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr hs.1.le))) t ht x hx
  simpa only [hself, ENNReal.toReal_zero, sub_zero] using h
theorem wnu
    {n : ℕ} {M : Type u} [Qc M] [T3Space M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {J : Set ℝ} (hC : kD.{u})
    (F : bY n M J) (p : M) {a b K : ℝ}
    (hJ : Icc a b ⊆ interior J)
    (hcomplete : ∀ t ∈ Icc a b, mC (F.metric t))
    (yZ : ∀ t ∈ Icc a b, ∀ x ∈ connectedComponent p,
      (F.connection t).aaO x)
    (z5 : ∃ S : ℝ, 0 ≤ S ∧ ∀ x ∈ connectedComponent p,
      (F.connection a).bEA S x)
    (htime : ∀ t ∈ Ioc a b, ∀ x ∈ connectedComponent p,
      (F.connection t).aF x ≤ K / (t - a)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc a b, ∀ x ∈ connectedComponent p,
      (F.connection t).iQ x ≤ B := by
  by_cases hn : n ≤ 1
  · exact ⟨0, le_rfl, fun t _ x _ =>
      F.phT hn t x⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm : 0 < m := by omega
  let G := F.baq p
  obtain ⟨S, hS, oC⟩ := z5
  have hscalar (x : Poincare.atD (Qa ℝ (Fin (m + 1))) p) :
      (G.connection a).aF x ≤
        ((m + 1 : ℕ) : ℝ) ^ 2 * (((m + 1 : ℕ) : ℝ) ^ 2 * S) := by
    rw [F.c0u]
    exact (le_abs_self _).trans
      (((F.connection a).bkD x).trans
        (mul_le_mul_of_nonneg_left
          ((F.connection a).jfs x S hS
            (oC x x.property) (hC.acO _ M _ _)) (sq_nonneg _)))
  obtain ⟨B, hB, hb⟩ :=
    G.wn0 hC hm hJ
      (fun t ht => F.ffz p t (hcomplete t ht))
      (fun t ht x v => ((G.connection t).aH9
        (hC.acO _ _ _ _) x
        ((F.er4 p t x).mpr
          (yZ t ht x x.property)) v).1) hscalar (by
        intro t ht x
        rw [F.c0u]
        exact htime t ht x x.property)
  refine ⟨((m + 1 : ℕ) : ℝ) ^ 2 * B, by positivity, ?_⟩
  intro t ht x hx
  have h := hb t ht ⟨x, hx⟩
  rw [F.c0u] at h
  exact ((F.connection t).b1X
    (hC.acO _ M _ _) x (yZ t ht x hx)).trans
      (mul_le_mul_of_nonneg_left h (sq_nonneg _))
end PoincareMT.bY
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.bY
theorem zdX
    {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin 3)) M]
    [Qe (𝓡 3) ∞ M] [Qh M] [Qi M]
    [T2Space M] [T3Space M] [SecondCountableTopology M] [Qo M]
    (F : bY 3 M (Iio 0))
    {κ : ℝ} (hκ : 0 < κ)
    (mK : ∀ t < 0, ∀ x,
      (F.connection t).iQ x ≤ 9 * (F.connection t).aF x)
    (hscalar : ∀ x, MonotoneOn (fun t => (F.connection t).aF x) (Iio 0))
    (ark : ∀ t < 0, ∀ p : M, ∀ r : ℝ, 0 < r →
      (∀ s ∈ Ioc (t - r ^ 2) t, ∀ q ∈ (F.metric t).ball p r,
        |(F.connection s).iQ q| ≤ r⁻¹ ^ 2) →
      ENNReal.ofReal (κ * r ^ 3) ≤
        m7 (F.metric t) ((F.metric t).ball p r))
    {t : ℝ} (ht : t < 0) :
    a9p (F.metric t) (F.connection t) (κ / 729) := by
  refine ⟨div_pos hκ (by norm_num), ?_⟩
  intro p r hr hbound
  have hr9 : 0 < r / 9 := by positivity
  have hsub : (F.metric t).ball p (r / 9) ⊆ (F.metric t).ball p r := by
    intro q hq
    exact lt_of_lt_of_le hq (ENNReal.ofReal_le_ofReal (by linarith))
  have fTD : ∀ s ∈ Ioc (t - (r / 9) ^ 2) t,
      ∀ q ∈ (F.metric t).ball p (r / 9),
      |(F.connection s).iQ q| ≤ (r / 9)⁻¹ ^ 2 := by
    intro s hs q hq
    have hs0 : s < 0 := hs.2.trans_lt ht
    have hnorm := mK s hs0 q
    have htrace := (F.connection t).bkD q
    have hmono := hscalar q hs0 ht hs.2
    have yP := (le_abs_self _).trans (hbound q (hsub hq))
    have fiW : 0 ≤ (F.connection s).iQ q := Real.sqrt_nonneg _
    rw [abs_of_nonneg fiW]
    have jg : (r / 9)⁻¹ ^ 2 = 81 * r⁻¹ ^ 2 := by
      rw [inv_div, div_pow]
      norm_num [div_eq_mul_inv]
    rw [jg]
    norm_num at hnorm htrace
    have e9m := (le_abs_self _).trans htrace
    linarith
  have hvol := ark t ht p (r / 9) hr9 fTD
  have hconstant : κ * (r / 9) ^ 3 = (κ / 729) * r ^ 3 := by ring
  rw [hconstant] at hvol
  exact hvol.trans (MeasureTheory.measure_mono hsub)
end PoincareMT.bY
end
section
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle
namespace PoincareMT.aO
variable {N : Type*} [Qc N] [Qh N] [Qi N]
  [T3Space N] [Qd (Qa ℝ (Fin 2)) N]
  [Qe (𝓡 2) ∞ N] [CompactSpace N] [Nonempty N]
  {g h : RiemannianMetric 2 N}
theorem zfm
    (D : aO g) (D' : aO h)
    (hunit : ∀ x, D.aF x = 1)
    (j3N : ∀ x, D'.aF x < 1) :
    g.e6.real univ < h.e6.real univ := by
  let : h.e6.IsOpenPosMeasure := h.b9a
  have hc : Qj (fun x => 1 - D'.aF x) :=
    continuous_const.sub D'.ayr
  have hi := hc.integrable_of_hasCompactSupport
    (μ := h.e6) (HasCompactSupport.of_compactSpace _)
  have hiR := D'.ayr.integrable_of_hasCompactSupport
    (μ := h.e6) (HasCompactSupport.of_compactSpace _)
  have hpos := integral_pos_of_integrable_nonneg_nonzero hc hi
    (fun x => (sub_pos.mpr (j3N x)).le)
    (ne_of_gt (sub_pos.mpr (j3N (Classical.arbitrary N))))
  rw [integral_sub (integrable_const (1 : ℝ)) hiR] at hpos
  have heq := D.zfl D'
  simp only [hunit, integral_const, smul_eq_mul, mul_one] at heq hpos
  linarith
end PoincareMT.aO
end
end
section
set_option backward.isDefEq.respectTransparency true
open MeasureTheory Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.a9f
variable {M : Type*} [Qc M] [Qh M] [Qi M]
  [T3Space M] [CompactSpace M] [Qo M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
theorem zkq
    {g : ℕ → RiemannianMetric 2 M} (D : ∀ k, aO (g k)) {c : ℝ}
    (hc : 0 < c)
    (hR : TendstoUniformly (fun k x => (D k).aF x) (fun _ => c) atTop) :
    ∀ᶠ k in atTop, (g k).e6.real univ ≤ 16 * Real.pi / c := by
  filter_upwards [Metric.tendstoUniformly_iff.mp hR (c / 2) (by positivity)] with k hk
  have hlo : ∀ x, c / 2 ≤ (D k).aF x := by
    intro x
    have h := (abs_lt.mp (show |c - (D k).aF x| < c / 2 from
      by simpa only [Real.dist_eq] using hk x)).2
    linarith
  have hi := (D k).ayr.integrable_of_hasCompactSupport
    (μ := (g k).e6) (HasCompactSupport.of_compactSpace _)
  have aeW := integral_mono (integrable_const (c / 2)) hi hlo
  rw [integral_const, smul_eq_mul] at aeW
  have ajC := (D k).jeT
  apply (le_div_iff₀ hc).mpr
  nlinarith
end PoincareMT.a9f
end
section
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.aO
variable {M : Type*} [Qc M] [Qh M] [Qi M]
  [T3Space M] [PreconnectedSpace M] [CompactSpace M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  {g : RiemannianMetric 2 M}
theorem zlp (D : aO g)
    {f : M → ℝ} {lambda : ℝ}
    (hf : Ql (𝓡 2) 𝓘(ℝ, ℝ) 2 f)
    (adR : ∀ x, ∀ v w : Qb (𝓡 2) x,
      D.e4 x v w + D.k8 f x v w = lambda * g.inner x v w)
    (eaz : ∀ x, 0 ≤ D.aF x)
    {p z : M} (hpz : f p < f z) {c : ℝ}
    (abC : ∀ s t : ℝ, f p < s → t < f z → s ≤ t →
      ∀ H : ℝ → ℝ, Qj H →
        (∫ x in f ⁻¹' Icc s t, H (f x) ∂g.e6) =
          c * ∫ u in Icc s t, H u) :
    c * (D.aF z - D.aF p) ≤
      ∫ x, D.aF x ∂g.e6 := by
  let r : ℝ → ℝ := fun t => D.aF p * Real.exp (t - f p)
  have hr : Continuous r := by fun_prop
  have hrd (t : ℝ) : HasDerivAt r (r t) t := by
    convert ((hasDerivAt_id t).sub_const (f p)).exp.const_mul (D.aF p)
      using 1 <;> first | rfl | simp [r]
  have hR (x : M) : D.aF x = r (f x) :=
    D.fql hf adR p x
  have hbound (s t : ℝ) (hps : f p < s) (htz : t < f z) (hst : s ≤ t) :
      c * (r t - r s) ≤ ∫ x, D.aF x ∂g.e6 := by
    have h := abC s t hps htz hst r hr
    have hi : (∫ u in Icc s t, r u) = r t - r s := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hst]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hrd u)
        (hr.intervalIntegrable s t)
    rw [hi] at h
    have hleft : (∫ x in f ⁻¹' Icc s t, r (f x) ∂g.e6) =
        ∫ x in f ⁻¹' Icc s t, D.aF x ∂g.e6 := by
      exact integral_congr_ae (Eventually.of_forall fun x => (hR x).symm)
    rw [hleft] at h
    rw [← h]
    exact setIntegral_le_integral D.kQm
      (Eventually.of_forall eaz)
  obtain ⟨u, v, hu, hv, hua, hvb, huv, j4i, j4j⟩ :=
    exists_seq_strictAnti_strictMono_tendsto hpz
  have hlim := ((hr.tendsto (f z)).comp j4j).sub ((hr.tendsto (f p)).comp j4i)
  have aWT := le_of_tendsto' (hlim.const_mul c)
    (fun n => hbound (u n) (v n) (hua n).1 (hvb n).2 (huv n n).le)
  rwa [← hR z, ← hR p] at aWT
omit [PreconnectedSpace M] in
theorem zlq [Qo M]
    (D : aO g) {f : M → ℝ} {lambda : ℝ}
    (hf : Ql (𝓡 2) 𝓘(ℝ, ℝ) 2 f)
    (adR : ∀ x, ∀ v w : Qb (𝓡 2) x,
      D.e4 x v w + D.k8 f x v w = lambda * g.inner x v w)
    (eaz : ∀ x, 0 ≤ D.aF x)
    {p z : M} (hpz : f p < f z) {c : ℝ}
    (abC : ∀ s t : ℝ, f p < s → t < f z → s ≤ t →
      ∀ H : ℝ → ℝ, Qj H →
        (∫ x in f ⁻¹' Icc s t, H (f x) ∂g.e6) =
          c * ∫ u in Icc s t, H u) :
    c * (D.aF z - D.aF p) ≤ 8 * Real.pi :=
  (D.zlp hf adR eaz hpz abC).trans
    D.jeT
end PoincareMT.aO
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.je
open M36
local notation "E" => EuclideanSpace ℝ (Fin 3)
def ew9 (a : ℝ) : Set E :=
  {p | p 0 ∈ Ioo (-a) a ∧ p 1 ∈ Ioo (-a) a ∧ p 2 ∈ Ioo 0 a}
theorem xzY (a : ℝ) : IsOpen (ew9 a) := by
  exact ((isOpen_Ioo.preimage (by fun_prop)).inter
    ((isOpen_Ioo.preimage (by fun_prop)).inter
      (isOpen_Ioo.preimage (by fun_prop))))
theorem xzZ {a : ℝ} (ha : 0 ≤ a) :
    m7 (RiemannianMetric.aFI 3) (ew9 a) =
      ENNReal.ofReal (4 * a ^ 3) := by
  rw [Proofs.M15.auP,
    RiemannianMetric.d3F]
  let lo : Fin 3 → ℝ := ![-a, -a, 0]
  let hi : Fin 3 → ℝ := ![a, a, a]
  have hset : ew9 a = WithLp.ofLp ⁻¹' (univ.pi fun i => Ioo (lo i) (hi i)) := by
    ext p
    change (p 0 ∈ Ioo (-a) a ∧ p 1 ∈ Ioo (-a) a ∧ p 2 ∈ Ioo 0 a) ↔
      ∀ i ∈ (univ : Set (Fin 3)), p i ∈ Ioo (lo i) (hi i)
    constructor
    · intro h i _
      fin_cases i
      · exact h.1
      · exact h.2.1
      · exact h.2.2
    · intro h
      exact ⟨h 0 (mem_univ _), h 1 (mem_univ _), h 2 (mem_univ _)⟩
  rw [hset, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    (MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)).nullMeasurableSet,
    Real.volume_pi_Ioo]
  simp only [lo, hi, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, sub_neg_eq_add, sub_zero]
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ a + a),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (a + a) * (a + a))]
  congr 1
  ring
theorem pI1 {a : ℝ} (ha : 0 ≤ a) {p : E} (hp : p ∈ ew9 a) :
    ‖p‖ ≤ 2 * a := by
  have h0 : |p 0| ≤ a := (abs_lt.mpr hp.1).le
  have h1 : |p 1| ≤ a := (abs_lt.mpr hp.2.1).le
  have h2 : |p 2| ≤ a := by rw [abs_of_pos hp.2.2.1]; exact hp.2.2.2.le
  have hn : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  have hs0 := (sq_le_sq₀ (abs_nonneg _) ha).mpr h0
  have hs1 := (sq_le_sq₀ (abs_nonneg _) ha).mpr h1
  have hs2 := (sq_le_sq₀ (abs_nonneg _) ha).mpr h2
  simp only [sq_abs] at hs0 hs1 hs2
  nlinarith [norm_nonneg p]
theorem lYw (p : E) : ‖aDs p‖ ≤ ‖p‖ := by
  have hsplit := congrArg (fun A : E →L[ℝ] E →L[ℝ] ℝ => A p p)
    dcO
  change inner ℝ (aDs p) (aDs p) +
    ahr p * ahr p = inner ℝ p p at hsplit
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hsplit
  nlinarith [norm_nonneg p, norm_nonneg (aDs p),
    mul_self_nonneg (ahr p)]
theorem xzD {M : Type*} [Qc M]
    [Qd E M] [Qe (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
    (N : d9 g) {z a : ℝ} (hz : -N.epsilon⁻¹ < z)
    (hright : z + 1 < N.epsilon⁻¹) (ha : 0 ≤ a) (dTb : a ≤ 1 / 3)
    {p : E} (hp : p ∈ ew9 a) {t : ℝ} (ht : t ∈ Icc 0 1) :
    t • p ∈ aL0 N z ∧ ‖aDs (t • p)‖ < 1 := by
  have ju : ahr (t • p) = t * p 2 := by
    rw [map_smul]
    rfl
  have htp : 0 ≤ t * p 2 := mul_nonneg ht.1 hp.2.2.1.le
  have htpa : t * p 2 ≤ a :=
    (mul_le_mul_of_nonneg_right ht.2 hp.2.2.1.le).trans (by simpa using hp.2.2.2.le)
  refine ⟨?_, ?_⟩
  · change ahr (t • p) + z ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹
    rw [ju]
    constructor <;> linarith
  · have hn := pI1 ha hp
    have hnorm : ‖t • p‖ ≤ 2 * a := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_left hn ht.1).trans
        (by nlinarith only [ht.2, ha])
    exact ((lYw _).trans hnorm).trans_lt (by linarith)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.je
local notation "E" => cZ
local notation "Bilin" => E →L[ℝ] E →L[ℝ] ℝ
noncomputable local instance afe7 : Qp Bilin :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afe8 : Qs ℝ Bilin :=
  ContinuousLinearMap.toNormedSpace
private theorem xGe {J : Set ℝ}
    (A : ℝ × E → Bilin) (hA : Qr ℝ ∞ A (J ×ˢ univ))
    {U : Set E} (hU : IsOpen U)
    (X : Fin 2 → (y : E) → Qb (𝓡 3) y)
    (hX : ∀ i, Qg (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, E)) ∞ (T% (X i)) U) :
    Qg (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × E => A p (X 0 p.2) (X 1 p.2)) (J ×ˢ U) := by
  have hXi (i : Fin 2) : Qr ℝ ∞ (X i) U := by
    intro x hx
    have h := (Bundle.contMDiffAt_totalSpace.mp
      ((hX i).contMDiffAt (hU.mem_nhds hx))).2
    have hs : ContDiffAt ℝ ∞ (X i) x := by
      simpa using contMDiffAt_iff_contDiffAt.mp h
    exact hs.contDiffWithinAt
  have pLa (i : Fin 2) : Qr ℝ ∞ (fun p : ℝ × E => X i p.2) (J ×ˢ U) :=
    (hXi i).comp contDiffOn_snd (fun _ hp => hp.2)
  have hscalar := ((hA.mono (prod_mono Subset.rfl (subset_univ U))).clm_apply
    (pLa 0)).clm_apply (pLa 1)
  have hid : Qg (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × E) ∞
      (fun p : ℝ × E => (p.1, p.2)) (J ×ˢ U) :=
    contMDiffOn_fst.prodMk_space contMDiffOn_snd
  exact hscalar.contMDiffOn.comp hid (fun _ hp => hp)
theorem xGf {J : Set ℝ}
    (F : bY 3 E J) (A : ℝ × E → Bilin)
    (hA : ∀ t, ContDiff ℝ ∞ (fun y => A (t, y)))
    (caP : Qr ℝ ∞ A (J ×ˢ univ)) (m : ℕ) :
    Qk (fun p : ℝ × E => aYV
      (F.metric p.1) (F.connection p.1) (fun y v => A (p.1, y) (v 0) (v 1)) m p.2)
      (J ×ˢ univ) := by
  let C : ℝ × E → Bilin := fun p => A p - (F.metric p.1).jd p.2
  have hC (t : ℝ) : ContDiff ℝ ∞ (fun y => C (t, y)) :=
    (hA t).sub (contDiff_iff_contDiffAt.mpr (F.metric t).afL)
  have hCJ : Qr ℝ ∞ C (J ×ˢ univ) :=
    caP.sub (rH.lL7 F)
  let T : ℝ → r6 3 E 2 := fun t y v => C (t, y) (v 0) (v 1)
  have hT (t : ℝ) : vX (T t) := M36.ebg (hC t)
  have aLS (U : Set E) (hU : IsOpen U)
      (X : Fin 2 → (y : E) → Qb (𝓡 3) y)
      (hX : ∀ i, Qg (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, E)) ∞ (T% (X i)) U) :
      Qg (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × E => T p.1 p.2 (fun i => X i p.2)) (J ×ˢ U) :=
    xGe C hCJ hU X hX
  change ContinuousOn (fun p : ℝ × E => ∑ j ∈ Finset.range (m + 1),
    ((F.metric p.1).acp
      ((F.connection p.1).aaC (T p.1) j) p.2) ^ 2) (J ×ˢ univ)
  apply continuousOn_finsetSum
  intro j _
  have hsmooth (k : ℕ) (s : ℝ) :
      vX ((F.connection s).aaC (T s) k) := by
    induction k with
    | zero => exact hT s
    | succ k ih => exact M04.aBA _ ih
  exact (M04.jyJ F
    (fun s => (F.connection s).aaC (T s) j)
    (fun s => hsmooth j s)
    (fun U hU X hX => M04.dzv F
      hT aLS j hU hX)).continuousOn
theorem xGg {J : Set ℝ}
    (F : bY 3 E J) {U : Set E} (hU : IsOpen U) (A : ℝ × E → Bilin)
    (hA : ∀ t, Qr ℝ ∞ (fun y => A (t, y)) U)
    (caP : Qr ℝ ∞ A (J ×ˢ U)) (m : ℕ) :
    Qk (fun p : ℝ × E => aYV
      (F.metric p.1) (F.connection p.1) (fun y v => A (p.1, y) (v 0) (v 1)) m p.2)
      (J ×ˢ U) := by
  intro p hp
  obtain ⟨B, hB, hBJ, V, hV, hpV, _hVU, heq⟩ :=
    xyo hU A hA caP hp.2
  have hcont := (xGf F B hB hBJ m
    p ⟨hp.1, mem_univ p.2⟩).mono (prod_mono Subset.rfl (subset_univ U))
  apply hcont.congr_of_eventuallyEq_of_mem (hx := hp)
  have dkB : Prod.snd ⁻¹' V ∈ 𝓝 p :=
    continuous_snd.continuousAt.preimage_mem_nhds (hV.mem_nhds hpV)
  filter_upwards [mem_nhdsWithin_of_mem_nhds dkB] with q hq
  apply rH.jOs
  filter_upwards [hV.mem_nhds hq] with y hy
  funext v
  exact congrArg (fun B : Bilin => B (v 0) (v 1)) (heq q.1 y hy).symm
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.je
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem fng (g : RiemannianMetric n M) (x : M)
    (L : Qa ℝ (Fin n) →L[ℝ] Qb (𝓡 n) x)
    (v w : Qa ℝ (Fin n)) :
    inner ℝ (M04.aSO g x L v) w = g.inner x (L v) (L w) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change inner ℝ
    ((InnerProductSpace.toDual ℝ (Qa ℝ (Fin n))).symm
      (((g.inner x).bilinearComp L L) v)) w = _
  exact InnerProductSpace.toDual_symm_apply
theorem xEd (g : RiemannianMetric n M) (x : M)
    (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] TangentSpace (𝓡 n) x)
    (V : TangentSpace (𝓡 n) x) (i : Fin n) :
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    inner ℝ (b i) (e.symm V) =
      ∑ j, M04.aXd g x e.toContinuousLinearMap i j *
        g.inner x V (e (b j)) := by
  classical
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let A := M04.aSO g x e.toContinuousLinearMap
  have hinv : A.IsInvertible := M04.c0v g x e
  have hexpand : (∑ j, g.inner x V (e (b j)) • b j) = A (e.symm V) := by
    conv_rhs => rw [← b.sum_repr (A (e.symm V))]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    rw [b.repr_apply_apply, real_inner_comm]
    change _ = inner ℝ (M04.aSO g x e.toContinuousLinearMap (e.symm V))
      (b j)
    rw [fng]
    simp only [ContinuousLinearEquiv.coe_coe, e.apply_symm_apply]
  change inner ℝ (b i) (e.symm V) = _
  calc
    _ = inner ℝ (b i) (A.inverse (A (e.symm V))) := by rw [hinv.inverse_apply_self]
    _ = _ := by
      rw [← hexpand, map_sum, inner_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [map_smul, inner_smul_right]
      change g.inner x V (e (b j)) * M04.aXd g x e.toContinuousLinearMap i j = _
      ring
theorem pIf (g : RiemannianMetric n M) (x : M)
    (e : Qa ℝ (Fin n) ≃L[ℝ] Qb (𝓡 n) x)
    {gamma : ℝ} (kN : gamma < 1)
    (jG : ∀ v : Qa ℝ (Fin n),
      (1 - gamma) * ‖v‖ ^ 2 ≤ g.inner x (e v) (e v)) :
    ‖(M04.aSO g x e.toContinuousLinearMap).inverse‖ ≤
      (1 - gamma)⁻¹ := by
  let A := M04.aSO g x e.toContinuousLinearMap
  have hinv : A.IsInvertible := M04.c0v g x e
  have hpos : 0 < 1 - gamma := sub_pos.mpr kN
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hpos.le)
  intro v
  have afR := jG (A.inverse v)
  have hpair := fng g x e.toContinuousLinearMap (A.inverse v) (A.inverse v)
  change inner ℝ (A (A.inverse v)) (A.inverse v) = _ at hpair
  rw [hinv.self_apply_inverse] at hpair
  change inner ℝ v (A.inverse v) = g.inner x (e (A.inverse v)) (e (A.inverse v)) at hpair
  have hinner := real_inner_le_norm v (A.inverse v)
  by_cases hz : ‖A.inverse v‖ = 0
  · change ‖A.inverse v‖ ≤ _
    rw [hz]
    positivity
  · have hn : 0 < ‖A.inverse v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    have hmul : (1 - gamma) * ‖A.inverse v‖ ≤ ‖v‖ := by
      apply le_of_mul_le_mul_right _ hn
      calc
        (1 - gamma) * ‖A.inverse v‖ * ‖A.inverse v‖ =
            (1 - gamma) * ‖A.inverse v‖ ^ 2 := by ring
        _ ≤ g.inner x (e (A.inverse v)) (e (A.inverse v)) := afR
        _ = inner ℝ v (A.inverse v) := hpair.symm
        _ ≤ ‖v‖ * ‖A.inverse v‖ := hinner
    change ‖A.inverse v‖ ≤ (1 - gamma)⁻¹ * ‖v‖
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ hpos).mpr (by nlinarith only [hmul])
theorem xyj (g : RiemannianMetric n M) (x : M)
    (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] TangentSpace (𝓡 n) x) :
    let A := M04.aSO g x e.toContinuousLinearMap
    A.inverse - ContinuousLinearMap.id ℝ _ =
      -(A.inverse.comp (A - ContinuousLinearMap.id ℝ _)) := by
  let A := M04.aSO g x e.toContinuousLinearMap
  have hinv : A.IsInvertible := M04.c0v g x e
  apply ContinuousLinearMap.ext
  intro v
  change A.inverse v - v = -(A.inverse (A v - v))
  rw [map_sub, hinv.inverse_apply_self]
  abel
set_option backward.isDefEq.respectTransparency false in
theorem xEe
    {g0 g1 : RiemannianMetric n M} (D0 : aO g0) (D1 : aO g1)
    {x : M} (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] TangentSpace (𝓡 n) x)
    {X Y : (y : M) → TangentSpace (𝓡 n) y}
    (Z : Fin n → (y : M) → TangentSpace (𝓡 n) y)
    (hX : MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      (T% X) x)
    (hY : MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      (T% Y) x)
    (hZ : ∀ j, MDifferentiableAt (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (T% (Z j)) x)
    (hZx : ∀ j, Z j x = e (EuclideanSpace.basisFun (Fin n) ℝ j)) (i : Fin n) :
    let H : r6 n M 2 :=
      fun y v ↦ g1.inner y (v 0) (v 1) - g0.inner y (v 0) (v 1)
    inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)
      (e.symm (D1.connection Y x (X x) - D0.connection Y x (X x))) =
      (1 / 2 : ℝ) * ∑ j, M04.aXd g1 x e.toContinuousLinearMap i j *
        (M04.aHm D0 H ![X, Y, Z j] x +
          M04.aHm D0 H ![Y, X, Z j] x -
          M04.aHm D0 H ![Z j, X, Y] x) := by
  dsimp only
  rw [xEd g1 x e _ i, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hpair := M04.lhM D0 D1 hX hY (hZ j)
  dsimp only at hpair
  rw [hZx j] at hpair
  rw [← hpair]
  ring
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
open aaI Proofs.wI
noncomputable local instance affd : Qp (aaT 3) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance affe : Qs ℝ (aaT 3) :=
  ContinuousLinearMap.toNormedSpace
noncomputable local instance afff : Qp (afh 3) :=
  Prod.normedAddCommGroup
noncomputable local instance affg : Qs ℝ (afh 3) :=
  Prod.normedSpace
theorem jUh {g0 : k5}
    (standard : agj g0) {theta A : ℝ}
    (lX : theta < 1) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : kW.{u}) (_hinitial : F.n5 = g0)
        (S : anL F.n5),
      HEq S standard.flow →
      ∀ (t : ℝ) (hT : t ∈ F.lG) (_hn : Nonempty (F.slice t).carrier)
        (i : Fin (F.event t hT).w6) (J : Set ℝ) (U : Set (F.slice t).carrier)
        (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J U)
        (initial : asT F t hT i A)
        (eta : ℝ), 0 < eta → eta ≤ 1 / 2 →
      atT F S A eta e initial.chart →
      ∀ (s : ℝ) (hs : s ∈ J), s ≤ theta →
      ∀ x ∈ F.n5.metric.ball 0 A,
        ‖aax (a6Z e initial.chart s hs) x -
          aax (S.metric s).jd x‖ ≤ C * eta := by
  obtain ⟨C, hC, hbound⟩ := pLd standard.flow
    (by simpa only [standard.aNY] using lX)
    (M36.byJ g0 hA.le)
  refine ⟨C, hC, ?_⟩
  intro F z5 S hS t hT hn i J U e initial eta jh a5R comparison s hs hst x hx
  have htime : s ∈ Icc 0 theta := ⟨(comparison.choose_spec.2.2.1 s hs).1, hst⟩
  have nQ : 2 ≤ ⌊eta⁻¹⌋₊ := by
    apply Nat.le_floor
    have := (le_div_iff₀ jh).mpr (show (2 : ℝ) * eta ≤ 1 by linarith)
    simpa only [one_div, Nat.cast_ofNat] using this
  have hU : IsOpen (F.n5.metric.ball 0 A) :=
    (aVT initial).open_source
  have himage : initial.chart '' F.n5.metric.ball 0 A = U :=
    comparison.choose_spec.2.2.2.1
  have hUopen : IsOpen U := himage ▸ (aVT initial).open_target
  have hmap : MapsTo initial.chart (F.n5.metric.ball 0 A) U := by
    intro y hy
    exact himage ▸ mem_image_of_mem initial.chart hy
  have hsmooth := ivP e hUopen hU initial.a4n hmap s hs
  have hclosed : x ∈ {y | g0.metric.edist 0 y ≤ ENNReal.ofReal A} := by
    rw [← z5]
    change F.n5.metric.edist 0 x ≤ ENNReal.ofReal A
    change F.n5.metric.edist 0 x < ENNReal.ofReal A at hx
    exact le_of_lt hx
  have hnorm (j : ℕ) (hj : j ≤ 2) :=
    (lZE e initial.chart comparison jh s hs hx
      (hj.trans nQ)).le
  cases z5
  cases hS
  exact hbound s htime _ hU _ hsmooth x hclosed hx eta jh.le hnorm
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
universe u
namespace PoincareMT.je
theorem ivX {g0 : k5}
    (P : bTO.{u} g0) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ, 0 < A → ∀ theta : ℝ, theta < 1 →
      ∃ eta : ℝ, 0 < eta ∧ eta ≤ 1 / 2 ∧
        ∀ (F : kW.{u}) (_hinitial : F.n5 = g0)
          (O : adG F),
          HEq O.anT P.agW.flow →
          ∀ (t : ℝ) (hT : t ∈ F.lG) (_hn : Nonempty (F.slice t).carrier)
            (i : Fin (F.event t hT).w6) (J : Set ℝ)
            (U : Set (F.slice t).carrier)
            (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J U)
            (initial : asT F t hT i A),
            atT F O.anT A eta e initial.chart →
            0 < F.parameters.h t → ∀ (s : ℝ) (hs : s ∈ J), s ≤ theta →
            ∀ x ∈ F.n5.metric.ball 0 A,
              c / (2 * (1 - s) * (F.parameters.h t) ^ 2) ≤
                (F.connection (t + s / ((F.parameters.h t)⁻¹ ^ 2))).aF
                  (e.forward s hs (initial.chart x)) := by
  obtain ⟨c, hc, apU⟩ := (Classical.choice P.eba).clO
  refine ⟨c, hc, ?_⟩
  intro A hA theta lX
  obtain ⟨eta, jh, a5R, hbound⟩ :=
    Proofs.wI.jUk P hc lX hA apU
  refine ⟨eta, jh, a5R, ?_⟩
  intro F z5 O oq
  exact hbound F z5 O.anT oq
theorem xzk
    {F : kW.{u}} (O : adG F)
    {t c theta A eta Q D : ℝ} (hT : t ∈ F.lG)
    [Nonempty (F.slice t).carrier] (i : Fin (F.event t hT).w6)
    (lX : 0 < theta) (hA : F.n5.s9.radius + 5 < A)
    (htH : t < O.H) (hD : 0 < D)
    (hbound : ∀ (J : Set ℝ) (U : Set (F.slice t).carrier)
      (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J U)
      (initial : asT F t hT i A),
      atT F O.anT A eta e initial.chart →
      ∀ (s : ℝ) (hs : s ∈ J), s ≤ theta →
      ∀ x ∈ F.n5.metric.ball 0 A,
        c / (2 * (1 - s) * (F.parameters.h t) ^ 2) ≤
          (F.connection (t + s / ((F.parameters.h t)⁻¹ ^ 2))).aF
            (e.forward s hs (initial.chart x)))
    (aSc : bJn F O t hT i A eta theta)
    (y : (F.slice t).carrier) (hy : y ∈ ((F.event t hT).caps i).carrier)
    (hscalar : (F.connection t).aF y ≤ D * Q) :
    c / (2 * D) ≤ Q * (F.parameters.h t) ^ 2 := by
  have hh : 0 < F.parameters.h t :=
    F.parameters.h_pos t (F.ao7 (F.aiI hT))
  have ahL := Proofs.wI.fm5 O hT i
    lX hA htH hbound aSc y hy
  have jG := (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2)
    (sq_pos_of_pos hh))).mp (ahL.trans hscalar)
  apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hD)).mpr
  nlinarith
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.je
noncomputable def bP8 (K eta : ℝ) : ℝ :=
  max (Real.exp 4) (Real.exp (4 + K / (2 * eta)) / eta)
theorem pJF {K eta Q R X t : ℝ}
    (hK : 0 ≤ K) (jh : 0 < eta) (hQ : bP8 K eta ≤ Q)
    (ht : 0 ≤ t) (hR : R ≤ K * Q)
    (ab5 : 0 < X →
      2 * X * (Real.log X + Real.log (1 + t) - 3) ≤ R) : X ≤ eta * Q := by
  have a3W : 0 < Q :=
    (Real.exp_pos 4).trans_le ((le_max_left _ _).trans hQ)
  by_contra hnot
  have hX : eta * Q < X := lt_of_not_ge hnot
  have cBf : 0 < X := (mul_pos jh a3W).trans hX
  have hexp : Real.exp (4 + K / (2 * eta)) ≤ eta * Q := by
    have h := (div_le_iff₀ jh).mp ((le_max_right _ _).trans hQ)
    simpa only [mul_comm] using h
  have hlog : 4 + K / (2 * eta) ≤ Real.log X := by
    simpa only [Real.log_exp] using
      (Real.log_le_log_iff (Real.exp_pos _) cBf).mpr (hexp.trans hX.le)
  have kWL : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
  have b8K : 0 ≤ K / (2 * eta) := div_nonneg hK (by positivity)
  have xg : 0 < 1 + K / (2 * eta) := by linarith
  have aQ9 : 2 * X * (1 + K / (2 * eta)) ≤ R :=
    (mul_le_mul_of_nonneg_left (by linarith :
      1 + K / (2 * eta) ≤ Real.log X + Real.log (1 + t) - 3)
      (by positivity : 0 ≤ 2 * X)).trans (ab5 cBf)
  have hstrict : 2 * (eta * Q) * (1 + K / (2 * eta)) < K * Q :=
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hX (by norm_num)) xg).trans_le
      (aQ9.trans hR)
  have hid : 2 * (eta * Q) * (1 + K / (2 * eta)) = K * Q + 2 * eta * Q := by
    field_simp [jh.ne']
    ring
  rw [hid] at hstrict
  nlinarith [mul_pos jh a3W]
theorem gHW (P : aBn.{u})
    {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} {D : aO g}
    {U : Set M} {t K eta Q : ℝ} (awX : dpS D t U)
    (hK : 0 ≤ K) (jh : 0 < eta) (hQ : bP8 K eta ≤ Q)
    {x : M} (hx : x ∈ U) (bau : D.aF x ≤ K * Q) :
    |D.iQ x| ≤ (13 * max K 1) * Q ∧
      D.agn x ≤ eta * Q := by
  have dES : Real.exp 4 ≤ Q := (le_max_left _ _).trans hQ
  have a3W : 0 < Q := (Real.exp_pos 4).trans_le dES
  have xBj : D.aF x ≤ max K 1 * Q :=
    bau.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) a3W.le)
  have dOH : Real.exp 4 ≤ max K 1 * Q := dES.trans (by
    nlinarith [le_max_right K 1])
  constructor
  · rw [abs_of_nonneg (show 0 ≤ D.iQ x from Real.sqrt_nonneg _)]
    have h := (Proofs.wI.gHb P awX hx).trans
      (mul_le_mul_of_nonneg_left (max_le xBj dOH) (by norm_num : (0 : ℝ) ≤ 13))
    simpa only [mul_assoc] using h
  · exact pJF hK jh hQ awX.1 bau
      (awX.2.2 x hx)
theorem xAP (P : aBn.{u})
    (G : uO.{u}) (awX : eOJ G)
    {t K eta Q : ℝ} (ht : t ∈ G.interval) (hK : 0 ≤ K) (jh : 0 < eta)
    (hQ : bP8 K eta ≤ Q) {x : (G.slice t).carrier}
    (bau : G.scalar ⟨t, x⟩ ≤ K * Q) :
    |G.aPX ⟨t, x⟩| ≤ (13 * max K 1) * Q ∧
      (G.connection t).agn x ≤ eta * Q := by
  have hp := awX t ht
  have aar : aUJ (G.connection t) t :=
    ⟨hp.2.1, fun y _ => hp.2.2.1 y, fun y _ => hp.2.2.2 y⟩
  exact gHW P aar hK jh hQ (mem_univ x) bau
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
private theorem xDO
    (F : kW.{u}) {t q : ℝ} (ht : t ∈ F.vO) (hq : 0 < q)
    (U : Set (F.slice t).carrier) :
    ∃ e : rJ F (F.slice t) t q (Icc 0 0) U,
      ∀ hs x, x ∈ U → HEq (e.forward 0 hs x) x := by
  obtain ⟨e0, based⟩ := iuR F t ht U
  have lB (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 0) : t + s / q = t + s / 1 := by
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    simp only [hs0, zero_div]
  let e := Proofs.je.bm9 e0 hq ordConnected_Icc id
    (mapsTo_id _) (strictMono_id.strictMonoOn _) lB
  refine ⟨e, ?_⟩
  intro hs x hx
  exact (Proofs.je.bo7 e0 hq ordConnected_Icc id
    (mapsTo_id _) (strictMono_id.strictMonoOn _) lB 0 hs x).trans (based _ x hx)
theorem lYY
    (g0 : k5) (K : agd)
    {A eta : ℝ} (hA : 0 < A) (jh : 0 < eta) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ (F : kW.{u}), F.n5 = g0 → F.aj5 = K →
      ∀ (S : anL F.n5), S.base.lifetime = 1 →
      ∀ (t : ℝ) (hT : t ∈ F.lG), ∀ [Nonempty (F.slice t).carrier],
        F.parameters.delta t ≤ delta → ∀ i : Fin (F.event t hT).w6,
          ∃ e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2)
              (Icc 0 0)
              ((F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t)),
            ∃ initial : asT F t hT i A,
              atT F S A eta e initial.chart ∧
              ∀ hs x,
                x ∈ (F.metric t).ball ((F.event t hT).caps i).tip
                  (A * F.parameters.h t) → HEq (e.forward 0 hs x) x := by
  let kappa := min (eta / 2) (A + 1)⁻¹
  have aaS : 0 < kappa := lt_min (by positivity) (by positivity)
  have pKq : kappa < eta := (min_le_left _ _).trans_lt (by linarith only [jh])
  have cJ3 : A < kappa⁻¹ := by
    have h := one_div_le_one_div_of_le aaS (min_le_right (eta / 2) (A + 1)⁻¹)
    simp only [one_div, inv_inv] at h
    linarith only [h]
  have horder : ⌊eta⁻¹⌋₊ ≤ ⌊kappa⁻¹⌋₊ :=
    Nat.floor_mono ((inv_le_inv₀ jh aaS).mpr pKq.le)
  obtain ⟨delta, hdelta, comparison⟩ :=
    lK7.{u} g0 K aaS
  refine ⟨delta, hdelta, ?_⟩
  intro F z5 hK S bMt t hT hn cQ i
  obtain ⟨Q, ace, ahJ⟩ := comparison F z5 hK t hT cQ i
  obtain ⟨initial, himage, hmap⟩ := xz5 F t hT i hA cJ3 Q ace
    (ahJ A hA cJ3.le)
  let U := (F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t)
  let V := F.n5.metric.ball 0 A
  have hU : IsOpen U := M04.bcl _ _ _
  have hV : IsOpen V := M04.bcl _ _ _
  have hsub : V ⊆ F.n5.metric.ball 0 kappa⁻¹ :=
    fun _ hx => hx.trans_le (ENNReal.ofReal_le_ofReal cJ3.le)
  have hh : 0 < F.parameters.h t :=
    F.parameters.h_pos t (F.ao7 (F.aiI hT))
  obtain ⟨e, based⟩ := xDO F (F.aiI hT)
    (sq_pos_of_pos (inv_pos.mpr hh)) U
  obtain ⟨bound, hbound, qO⟩ := Q.aX1
  have xDP : bound < eta ^ 2 :=
    hbound.trans (pow_lt_pow_left₀ pKq aaS.le (by decide))
  refine ⟨e, initial, ?_, based⟩
  refine ⟨bound, xDP, bMt, ?_, himage, ?_⟩
  · intro s hs
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    subst s
    exact ⟨le_rfl, S.base.ayl⟩
  · intro s hs x hx
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    subst s
    have yA (y : cZ) (hy : y ∈ V)
        (v : Fin 2 → Qb (𝓡 3) y) :
        e.abL 0 hs (initial.chart y)
            (mfderiv (𝓡 3) (𝓡 3) initial.chart y (v 0))
            (mfderiv (𝓡 3) (𝓡 3) initial.chart y (v 1)) =
          (((F.event t hT).vP i).b9.scale)⁻¹ ^ 2 *
            dcU ((F.event t hT).ah7 i).metric Q.map y v := by
      have hyU : initial.chart y ∈ U := by
        change initial.chart y ∈ (F.metric t).ball _ _
        rw [← himage]
        exact mem_image_of_mem initial.chart hy
      rw [Proofs.wI.fXA hU e hs (based hs) hyU]
      let gQ := M13.ado (F.metric t) ((F.parameters.h t)⁻¹ ^ 2)
        (sq_pos_of_pos (inv_pos.mpr hh))
      have hpull := rH.gEY F t hT i Q gQ
        (fun _ _ _ => rfl) hV hsub hmap hy
      exact congrArg (fun T : cZ →L[ℝ] cZ →L[ℝ] ℝ =>
        T (v 0) (v 1)) hpull
    have d7 : (⟨S.metric 0, S.connection 0⟩ :
        Σ g : RiemannianMetric 3 cZ, aO g) =
        ⟨F.n5.metric, F.n5.connection⟩ :=
      Sigma.ext S.base.aPW S.base.b6J
    let B : r6 3 cZ 2 := fun y v =>
      e.abL 0 hs (initial.chart y)
        (mfderiv (𝓡 3) (𝓡 3) initial.chart y (v 0))
        (mfderiv (𝓡 3) (𝓡 3) initial.chart y (v 1))
    have oq := congrArg
      (fun p : Σ g : RiemannianMetric 3 cZ, aO g =>
        aYV p.1 p.2 B ⌊eta⁻¹⌋₊ x) d7
    change aYV (S.metric 0) (S.connection 0) B ⌊eta⁻¹⌋₊ x ≤ bound
    rw [oq]
    have acP : ∀ᶠ y in 𝓝 x, B y = (fun v =>
        (((F.event t hT).vP i).b9.scale)⁻¹ ^ 2 *
          dcU ((F.event t hT).ah7 i).metric Q.map y v) := by
      filter_upwards [hV.mem_nhds hx] with y hy
      funext v
      exact yA y hy v
    rw [rH.jOs _ _ acP ⌊eta⁻¹⌋₊]
    exact (Proofs.je.pHv _ _ _ horder x).trans
      (qO x (hsub hx))
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 12
open Set
open scoped Manifold ContDiff
namespace PoincareMT.je
open Proofs.je M36 rH
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "V" => n6
theorem xzG
    {epsilon jT1 C L : ℝ} (hepsilon : 0 < epsilon)
    (xzH : 0 < jT1) (hC : 0 ≤ C) (hL : 0 ≤ L) :
    ∃ omega aeY : ℝ, 0 < omega ∧ omega ≤ jT1 ∧ omega ≤ 1 ∧
      0 < aeY ∧ aeY ≤ epsilon ∧ aeY ≤ 1 / 200 ∧
      ∀ {delta k R c : ℝ}, 0 < delta → delta ≤ aeY →
      |k - 1| ≤ (16 / 5 : ℝ) * delta →
      (∀ r ∈ Ioo (-epsilon⁻¹) epsilon⁻¹, r + c ∈ Ioo (-R) R) →
      ∀ B : ℝ → abl,
      (∀ v ∈ Icc (-1 - omega) 0, ∀ (theta : aZ) (a b : Fin 3),
        Qr ℝ ∞
          (fun p : V => vh (B v) (chartAt E₂ theta) p a b)
          ((chartAt E₂ theta).target ×ˢ Ioo (-R) R)) →
      (∀ v ∈ Icc (-1 - omega) 0, ∀ (theta : aZ) (r : ℝ),
        r ∈ Ioo (-R) R → ∀ j ≤ ⌊epsilon⁻¹⌋₊,
          ‖iteratedFDeriv ℝ j (amj (B v) theta r) (0 : E) -
            iteratedFDeriv ℝ j (apG v) (0 : E)‖ ≤
              C * delta + L * omega) →
      0 < k ∧ MapsTo (fun u : ℝ => u / k) (Icc (-1 : ℝ) 0) (Icc (-1 - omega) 0) ∧
        aiP epsilon (Icc (-1 : ℝ) 0)
          (fun u z v w => k * awJ 1 c (B (u / k)) z v w) := by
  obtain ⟨Z, K, hZ, hK, zQ⟩ :=
    xzI (Nat.floor epsilon⁻¹)
  let a := epsilon / (2 * (K + 1))
  have ha : 0 < a := div_pos hepsilon (by positivity)
  have fnf : 2 * (K + 1) * a = epsilon := by
    dsimp only [a]
    field_simp
  have hKa : K * a ^ 2 < epsilon ^ 2 := by
    have hcoef : K < 4 * (K + 1) ^ 2 := by nlinarith only [hK, sq_nonneg K]
    calc
      _ < 4 * (K + 1) ^ 2 * a ^ 2 := mul_lt_mul_of_pos_right hcoef (sq_pos_of_pos ha)
      _ = _ := by rw [← fnf]; ring
  let M := 2 * C + (16 / 5 : ℝ) * Z
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  let omega := min jT1 (min 1 (a / (8 * (L + 1))))
  have a5f : 0 < omega := lt_min xzH (lt_min zero_lt_one (by positivity))
  have xzJ : omega ≤ jT1 := min_le_left _ _
  have pI2 : omega ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have xzK : omega ≤ a / (8 * (L + 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  let aeY := min epsilon (min (1 / 200) (min (5 * omega / 32) (a / (4 * (M + 1)))))
  have aPB : 0 < aeY := by
    apply lt_min hepsilon
    apply lt_min (by norm_num)
    exact lt_min (by positivity) (by positivity)
  have dUK : aeY ≤ epsilon := min_le_left _ _
  have aGb : aeY ≤ 1 / 200 := (min_le_right _ _).trans (min_le_left _ _)
  have xzL : aeY ≤ 5 * omega / 32 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have lYs : aeY ≤ a / (4 * (M + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have xzM : 2 * L * omega ≤ a / 4 := by
    have h := (le_div_iff₀ (by positivity : 0 < 8 * (L + 1))).mp xzK
    nlinarith only [h, a5f.le]
  have xzN : M * aeY ≤ a / 4 := by
    have h := (le_div_iff₀ (by positivity : 0 < 4 * (M + 1))).mp lYs
    nlinarith only [h, aPB.le]
  let W := 2 * (C * aeY + L * omega) + Z * ((16 / 5 : ℝ) * aeY)
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hWa : W ≤ a := by
    have heq : W = M * aeY + 2 * L * omega := by dsimp only [W, M]; ring
    rw [heq]
    linarith only [xzN, xzM, ha]
  have hstrict : K * W ^ 2 < epsilon ^ 2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW hWa 2) hK).trans_lt hKa
  refine ⟨omega, aeY, a5f, xzJ, pI2, aPB, dUK, aGb, ?_⟩
  intro delta k R c hdelta pI3 hk sW B hsmooth qO
  have xzO : (16 / 5 : ℝ) * delta ≤ omega / 2 := by
    linarith only [pI3, xzL]
  have gHR : (16 / 5 : ℝ) * delta ≤ 1 / 4 := by
    linarith only [pI3, aGb]
  obtain ⟨fXN, lB⟩ := xzP
    a5f.le pI2 xzO gHR hk
  have iwo : 0 < k := by linarith only [fXN.1]
  have hk2 : k ≤ 2 := by linarith only [fXN.2]
  refine ⟨iwo, lB, ?_, K * W ^ 2, hstrict, ?_⟩
  · intro u hu
    exact xzQ k (B (u / k))
      (hsmooth _ (lB hu)) sW
  · intro u hu z hz
    have fXK := sW z.2 hz
    have hzero : (0 : E₂) ∈ (chartAt E₂ z.1).target := by
      rw [bfL]
      trivial
    have hB : ContDiffAt ℝ ∞ (amj (B (u / k)) z.1 (z.2 + c))
        (0 : E) := by
      apply fTd
      intro i j
      exact (hsmooth _ (lB hu) z.1 i j).contDiffAt
        (((chartAt E₂ z.1).open_target.prod isOpen_Ioo).mem_nhds ⟨hzero, fXK⟩)
    have hA : 0 ≤ C * delta + L * omega := by positivity
    have oO : 0 ≤ (16 / 5 : ℝ) * delta := by positivity
    have hbound := zQ iwo hk2 hu.2 c (B (u / k)) z.1 z.2 hB
      (C * delta + L * omega) ((16 / 5 : ℝ) * delta) hA oO hk
      (qO _ (lB hu) z.1 _ fXK)
    have cQ : 2 * (C * delta + L * omega) + Z * ((16 / 5 : ℝ) * delta) ≤ W := by
      dsimp only [W]
      gcongr
    have hnonneg : 0 ≤ 2 * (C * delta + L * omega) +
        Z * ((16 / 5 : ℝ) * delta) := by positivity
    exact hbound.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hnonneg cQ 2) hK)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.je
open Proofs.wI
theorem pGL
    (P : aqZ.{u}) {F : kW.{u}}
    (ab5 : ai7 F) {base Q a K : ℝ}
    {U : Set (F.slice base).carrier}
    (e : rJ F (F.slice base) base Q (Icc a 0) U)
    (hU : IsOpen U) (ha : a ≤ 0) (hK : 0 ≤ K)
    (agZ : ∀ hs y, y ∈ U → HEq (e.forward 0 hs y) y)
    (hRm : ∀ s (hs : s ∈ Icc a 0), ∀ y ∈ U,
      (F.connection (base + s / Q)).iQ (e.forward s hs y) ≤ K * Q)
    (tO : 6 * K * (-a) ≤ 1 / 2) :
    ∀ s (hs : s ∈ Icc a 0), ∀ x ∈ U, ∀ v : Qb (𝓡 3) x,
      (F.metric base).inner x v v ≤
        2 * (F.metric (base + s / Q)).inner (e.forward s hs x)
          (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) x v)
          (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) x v) ∧
      (F.metric (base + s / Q)).inner (e.forward s hs x)
          (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) x v)
          (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) x v) ≤
        2 * (F.metric base).inner x v v := by
  classical
  have hQ := e.iO
  have hmem : MapsTo (fun z : ℝ => Q * z) (Icc (a / Q) 0) (Icc a 0) := by
    intro z hz
    exact ⟨by simpa only [mul_comm] using (div_le_iff₀ hQ).mp hz.1,
      mul_nonpos_of_nonneg_of_nonpos hQ.le hz.2⟩
  have hmono : StrictMonoOn (fun z : ℝ => Q * z) (Icc (a / Q) 0) :=
    fun _ _ _ _ h => mul_lt_mul_of_pos_left h hQ
  have lB (z : ℝ) (_hz : z ∈ Icc (a / Q) 0) :
      base + z / 1 = base + (Q * z) / Q := by
    rw [div_one, mul_div_cancel_left₀ z hQ.ne']
  let f : rJ F (F.slice base) base 1 (Icc (a / Q) 0) U :=
    Proofs.je.bm9 e (by norm_num) ordConnected_Icc
      (fun z => Q * z) hmem hmono lB
  have bo8 : ∀ hs y, y ∈ U → HEq (f.forward 0 hs y) y := by
    intro hs y hy
    have he := Proofs.je.bo7 e
      (by norm_num) ordConnected_Icc (fun z => Q * z) hmem hmono lB 0 hs y
    have cbq (z : ℝ) (hz : z ∈ Icc a 0) (hzero : z = 0) :
        HEq (e.forward z hz y) y := by
      subst z
      exact agZ ⟨ha, le_rfl⟩ y hy
    exact he.trans (cbq _ _ (mul_zero Q))
  have lY1 (z : ℝ) (hz : z ∈ Icc (a / Q) 0) (x : (F.slice base).carrier)
      (hx : x ∈ U) :
      (F.connection (base + z / 1)).iQ (f.forward z hz x) ≤ K * Q := by
    exact Proofs.je.jUa e (by norm_num) ordConnected_Icc
      (fun z => Q * z) hmem hmono lB hRm z hz x hx
  intro s hs x hx v
  have hsQ : s / Q ∈ Icc (a / Q) 0 :=
    ⟨div_le_div_of_nonneg_right hs.1 hQ.le, div_nonpos_of_nonpos_of_nonneg hs.2 hQ.le⟩
  have hcancel : Q * (s / Q) = s := mul_div_cancel₀ s hQ.ne'
  let value (z : ℝ) : ℝ := if hz : z ∈ Icc a 0 then e.abL z hz x v v else 0
  have yA (z : ℝ) (hz : z ∈ Icc (a / Q) 0) :
      bec f x v z = Q⁻¹ * value (Q * z) := by
    simp only [bec, dif_pos hz, value, dif_pos (hmem hz)]
    simpa only [one_div] using Proofs.je.eUY e
      (by norm_num) ordConnected_Icc (fun z => Q * z) hmem hmono lB z hz x v v
  have eKE : 6 * (K * Q) * (-(s / Q)) ≤ 1 / 2 := by
    have htime := (mul_le_mul_of_nonneg_left (neg_le_neg hs.1)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) hK)).trans tO
    have heq : 6 * (K * Q) * (-(s / Q)) = 6 * K * (-s) := by
      field_simp [hQ.ne']
    rw [heq]
    exact htime
  have d7 : (F.metric base).inner x v v ≤ 2 * bec f x v (s / Q) ∧
      bec f x v (s / Q) ≤ 2 * (F.metric base).inner x v v := by
    simpa only [gHX f x v (s / Q) hsQ] using
      gHY P ab5 f hU bo8 hx v hsQ eKE
        (fun z hz => lY1 z hz x hx)
  rw [yA _ hsQ, hcancel] at d7
  simpa only [value, dif_pos hs, rJ.abL,
    ← mul_assoc, inv_mul_cancel₀ hQ.ne', one_mul] using d7
theorem xBu
    {F : kW.{u}} {base Q a radius : ℝ} (p : (F.slice base).carrier)
    (e : rJ F (F.slice base) base Q (Icc a 0)
      ((F.metric base).ball p radius))
    (s : ℝ) (hs : s ∈ Icc a 0)
    (d7 : ∀ x ∈ (F.metric base).ball p radius, ∀ v : Qb (𝓡 3) x,
      (F.metric (base + s / Q)).inner (e.forward s hs x)
          (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) x v)
          (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) x v) ≤
        2 * (F.metric base).inner x v v) :
    e.forward s hs '' (F.metric base).ball p radius ⊆
      (F.metric (base + s / Q)).ball (e.forward s hs p) (2 * radius) := by
  let chart := rH.aWD e (M04.bcl _ _ _) s hs
  apply Proofs.je.iwG (F.metric base) (F.metric (base + s / Q))
    chart (p := p) (hsource := Subset.refl _)
  intro x hx v
  change (F.metric (base + s / Q)).inner (e.forward s hs x)
      (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) x v)
      (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) x v) ≤
    4 * (F.metric base).inner x v v
  have hn : 0 ≤ (F.metric base).inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact ((F.metric base).pos x v hv).le
  linarith only [d7 x hx v, hn]
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.je
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
theorem xxA (hC : kD.{u})
    {J : Set ℝ} (F : bY 3 M J) :
    Qj (fun z : J × M =>
      (F.connection z.1.val).laplacian (F.connection z.1.val).aF z.2 +
        2 * (F.connection z.1.val).z6 z.2) := by
  have hmap : Qj (fun z : J × M => (z.1.val, z.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hL := M04.eOj F
    (hC.azp 3 M J F)
  have hE := hL.add ((M04.dMY F).const_mul 2)
  have h := hE.comp_continuous hmap (fun z => ⟨z.1.property, mem_univ z.2⟩)
  exact h
theorem xxB (hC : kD.{u})
    {J : Set ℝ} (F : bY 3 M J) :
    Qj (fun z : J × M =>
      aje (F.metric z.1.val) (F.connection z.1.val) z.2) := by
  have hmap : Qj (fun z : J × M => (z.1.val, z.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hG := (aKp.pEO hC F).comp_continuous
    hmap (fun z => ⟨z.1.property, mem_univ z.2⟩)
  simpa only [dEm, RiemannianMetric.cV,
    Function.comp_apply]
    using hG.sqrt
variable [Qh M] [Qi M] [T3Space M] [CompactSpace M]
private theorem pIn (hC : kD.{u})
    {J : Set ℝ} (F : bY 3 M J) (t : J)
    (N : nJ (F.metric t.val)) (aeS : N.connection = F.connection t.val)
    (A : J × M → ℝ) (hA : Qj A) (p : ℝ) (hp : 0 ≤ p)
    (hbound : ∃ b : ℝ, b < N.aan ∧ ∀ x ∈ N.carrier,
      A (t, x) ≤ b * (F.connection t.val).aF x ^ p) :
    ∃ b' : ℝ, b' < N.aan ∧ ∀ᶠ s : J in 𝓝 t,
      ∀ x ∈ N.carrier, A (s, x) ≤ b' * (F.connection s.val).aF x ^ p := by
  obtain ⟨m, hm, _, _, _, hfloor, _⟩ := gHD N
  rw [aeS] at hfloor
  obtain ⟨b, hb, hbound⟩ := hbound
  let b' := (b + N.aan) / 2
  have lX4 : b' < N.aan := by dsimp only [b']; linarith
  have o8 : 0 < b' - b := by dsimp only [b']; linarith
  let c := (b' - b) * m ^ p
  have hc : 0 < c := mul_pos o8 (Real.rpow_pos_of_pos hm p)
  have hmap : Qj (fun z : J × M => (z.1.val, z.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hR := (hC.azp 3 M J F).continuousOn.comp_continuous
    hmap (fun z => ⟨z.1.property, mem_univ z.2⟩)
  let G : J × M → ℝ := fun z => b' * (F.connection z.1.val).aF z.2 ^ p - A z
  have hG : Qj G := (continuous_const.mul
    (hR.rpow_const (fun _ => Or.inr hp))).sub hA
  have hbase := hG.comp (continuous_const.prodMk continuous_snd :
    Qj (fun z : J × M => (t, z.2)))
  have hdiff := (hG.sub hbase).abs
  have iJ : ∀ᶠ s : J in 𝓝 t, ∀ x ∈ (univ : Set M),
      |G (s, x) - G (t, x)| < c / 2 := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro x _
    exact hdiff.continuousAt.eventually (Iio_mem_nhds (by
      change |G (t, x) - G (t, x)| < c / 2
      simpa only [sub_self, abs_zero] using half_pos hc))
  refine ⟨b', lX4, ?_⟩
  filter_upwards [iJ] with s hs x hx
  have aoK := Real.rpow_le_rpow hm.le (hfloor x hx) hp
  have abK := mul_le_mul_of_nonneg_left aoK o8.le
  have hold := hbound x hx
  have aby : c ≤ G (t, x) := by
    dsimp only [c, G]
    nlinarith
  have apo := (abs_lt.mp (hs x (mem_univ x))).1
  change A (s, x) ≤ b' * (F.connection s.val).aF x ^ p
  dsimp only [G] at aby apo
  linarith
theorem xuX (hC : kD.{u})
    {J : Set ℝ} (F : bY 3 M J) (t : J)
    (N : nJ (F.metric t.val)) (aeS : N.connection = F.connection t.val) :
    ∃ b' : ℝ, b' < N.aan ∧ ∀ᶠ s : J in 𝓝 t,
      ∀ x ∈ N.carrier,
        aje (F.metric s.val) (F.connection s.val) x ≤
          b' * (F.connection s.val).aF x ^ (3 / 2 : ℝ) := by
  apply pIn hC F t N aeS
    (fun z => aje (F.metric z.1.val) (F.connection z.1.val) z.2)
    (xxB hC F) (3 / 2) (by norm_num)
  simpa only [aeS] using N.aND
theorem xuY (hC : kD.{u})
    {J : Set ℝ} (F : bY 3 M J) (t : J)
    (N : nJ (F.metric t.val)) (aeS : N.connection = F.connection t.val) :
    ∃ b' : ℝ, b' < N.aan ∧ ∀ᶠ s : J in 𝓝 t,
      ∀ x ∈ N.carrier,
        |(F.connection s.val).laplacian (F.connection s.val).aF x +
          2 * (F.connection s.val).z6 x| ≤
          b' * (F.connection s.val).aF x ^ 2 := by
  have h := pIn hC F t N aeS
    (fun z => |(F.connection z.1.val).laplacian (F.connection z.1.val).aF z.2 +
      2 * (F.connection z.1.val).z6 z.2|)
    (xxA hC F).abs 2 (by norm_num) (by
      simpa only [aeS, Real.rpow_two] using N.aUC)
  simpa only [Real.rpow_two] using h
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle BigOperators ENNReal
universe u
namespace PoincareMT.Proofs.je
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
private theorem xus {g : RiemannianMetric 3 M}
    (D : aO g) (x : M) :
    g.acp D.v9 x = Real.sqrt (D.z6 x) := by
  classical
  let d := Module.finrank ℝ (Qb (𝓡 3) x)
  let b := g.orthonormalBasis x
  let e : (Fin 2 → Fin d) ≃ (Fin d × Fin d) :=
    { toFun := fun a => (a 0, a 1)
      invFun := fun p => ![p.1, p.2]
      left_inv := by intro a; funext i; fin_cases i <;> rfl
      right_inv := by rintro ⟨i, j⟩; rfl }
  change Real.sqrt (∑ a : Fin 2 → Fin d, (D.e4 x (b (a 0)) (b (a 1))) ^ 2) =
    Real.sqrt (∑ i, ∑ j, (D.e4 x (b i) (b j)) ^ 2)
  congr 1
  calc
    _ = ∑ p : Fin d × Fin d, (D.e4 x (b p.1) (b p.2)) ^ 2 := by
      apply Fintype.sum_equiv e
      intro a
      rfl
    _ = _ := by
      simp only [Fintype.sum_prod_type]
      rfl
theorem xut {g : RiemannianMetric 3 M}
    (D : aO g) (x : M) (v : Qb (𝓡 3) x) :
    |D.e4 x v v| ≤ Real.sqrt (D.z6 x) * g.inner x v v := by
  have h := M04.dMZ g
    (M04.isSmoothCovariantTensor_ricciEvaluation D) x ![v, v]
  simp only [aO.v9, xus,
    Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have hV : 0 ≤ g.inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (g.pos x v hv).le
  have hN := Real.sqrt_nonneg (D.z6 x)
  have ad7 := mul_nonneg hN hV
  nlinarith [sq_abs (D.e4 x v v), abs_nonneg (D.e4 x v v)]
theorem pG6 [CompactSpace M]
    {a b : ℝ} (F : bY 3 M (Icc a b)) :
    ∃ K : ℝ, 0 < K ∧ ∀ t ∈ Icc a b, ∀ x : M,
      ∀ v : Qb (𝓡 3) x,
        |(F.connection t).e4 x v v| ≤ K * (F.metric t).inner x v v := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_univ : Qm (univ : Set M))).bddAbove_image
    (M04.dMY F)
  let K := Real.sqrt (max B 0 + 1)
  have hK : 0 < K := Real.sqrt_pos.mpr (by linarith [le_max_right B 0])
  refine ⟨K, hK, ?_⟩
  intro t ht x v
  have hsq : (F.connection t).z6 x ≤ max B 0 + 1 := by
    have h := hB ⟨(t, x), ⟨ht, mem_univ x⟩, rfl⟩
    exact h.trans ((le_max_left B 0).trans (by linarith))
  have hnorm : Real.sqrt ((F.connection t).z6 x) ≤ K := Real.sqrt_le_sqrt hsq
  have hv : 0 ≤ (F.metric t).inner x v v := by
    by_cases hzero : v = 0
    · simp [hzero]
    · exact ((F.metric t).pos x v hzero).le
  exact (xut (F.connection t) x v).trans
    (mul_le_mul_of_nonneg_right hnorm hv)
theorem ivE
    [CompactSpace M] [Qh M] [Qi M] [T3Space M]
    {a b : ℝ} (F : bY 3 M (Icc a b)) :
    ∃ K : ℝ, 0 < K ∧ ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      (∀ x : M, ∀ v : Qb (𝓡 3) x,
        (F.metric t).cV x v ≤
          Real.exp (K * |t - s|) * (F.metric s).cV x v) ∧
      (∀ x y : M, (F.metric t).edist x y ≤
        ENNReal.ofReal (Real.exp (K * |t - s|)) * (F.metric s).edist x y) ∧
      ∀ A : Set M, m7 (F.metric t) A ≤
        ENNReal.ofReal (Real.exp (K * |t - s|)) ^ 3 *
          m7 (F.metric s) A := by
  obtain ⟨K, hK, m5⟩ := pG6 F
  refine ⟨K, hK, ?_⟩
  intro s hs t ht
  have hnorm (x : M) (v : Qb (𝓡 3) x) :
      (F.metric t).cV x v ≤
        Real.exp (K * |t - s|) * (F.metric s).cV x v :=
    F.cHS (convex_Icc a b) Subset.rfl x v K
      (fun tau kB => m5 tau kB x v) hs ht
  exact ⟨hnorm,
    nD.eo7 (F.metric s) (F.metric t) (Real.exp_pos _) hnorm,
    nD.lOS
      (F.metric s) (F.metric t) (Real.exp_pos _) hnorm⟩
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.je
open M36 rH M45
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [Qc M]
  [Qd E M] [Qe (𝓡 3) ∞ M]
theorem fXv {g0 : RiemannianMetric 3 M}
    (N : d9 g0) (g : RiemannianMetric 3 M) {Q : ℝ} (hQ : 0 < Q)
    (theta : aZ) (s : ℝ) {p : E} (hp : p ∈ aL0 N s) :
    (aEY g Q hQ).c7 (aku N theta s) p =
      amj
        (fun z v w => Q * oP g N.cO z v w) theta s p := by
  apply cg4
  intro i j
  rw [amj, bMn]
  have jU : aqK p + (0, s) =
      (aDs p, ahr p + s) := by
    apply Prod.ext
    · exact add_zero _
    · rfl
  rw [jU]
  change Q * g.inner (aku N theta s p)
      (mfderiv (𝓡 3) (𝓡 3) (aku N theta s) p
        (EuclideanSpace.basisFun (Fin 3) ℝ i))
      (mfderiv (𝓡 3) (𝓡 3) (aku N theta s) p
        (EuclideanSpace.basisFun (Fin 3) ℝ j)) = _
  rw [dpN N theta s hp, dpN N theta s hp]
  have hP (k : Fin 3) : aDs (EuclideanSpace.basisFun (Fin 3) ℝ k) =
      (oK k).1 :=
    congrArg Prod.fst (b1T k)
  simp only [vh, bXy, hP]
  rfl
theorem xvz :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M : Type u} [Qc M] [Qd E M] [Qe (𝓡 3) ∞ M],
      ∀ {g0 : RiemannianMetric 3 M} (N : d9 g0), N.epsilon ≤ 1 / 200 →
      ∀ (g : RiemannianMetric 3 M) (D : aO g) {Q t : ℝ}, 0 < Q →
        t ∈ Icc (-1 : ℝ) 0 →
        acF N.epsilon t
          (fun z v w => Q * oP g N.cO z v w) →
        ∀ x ∈ N.carrier, |D.aF x| ≤ C * Q := by
  obtain ⟨C, hC, hbound⟩ := xvS
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ g0 N cQ g D Q t hQ ht lZ x hx
  let z := N.dD x
  have hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    (N.aa3 x hx).2
  let f := aku N z.1 z.2
  let U := aL0 N z.2
  have hU : IsOpen U := bjo N z.2
  have hzero : (0 : E) ∈ U := bmU N hz
  have hf : Qg (𝓡 3) (𝓡 3) ∞ f U := fun y hy =>
    (a9g N z.1 z.2 hy).contMDiffWithinAt
  have hinv : ∀ y ∈ U, (mfderiv (𝓡 3) (𝓡 3) f y).IsInvertible :=
    fun y hy => chv N z.1 z.2 hy
  obtain ⟨gE, DE, W, hW, aTp, hWU, d7⟩ :=
    iu5 g hU hzero hf hinv
  let gQ := aEY gE Q hQ
  let DQ := byK gE DE Q hQ
  have hcoeff : gQ.jd =ᶠ[𝓝 0]
      amj
        (fun z v w => Q * oP g N.cO z v w) z.1 z.2 := by
    filter_upwards [hW.mem_nhds aTp] with y hy
    calc
      gQ.jd y = Q • gE.jd y := rfl
      _ = Q • g.c7 f y := congrArg (fun A => Q • A) (d7 y hy)
      _ = (aEY g Q hQ).c7 f y := rfl
      _ = _ := fXv N g hQ z.1 z.2 (hWU hy)
  have hscalar : DE.aF 0 = D.aF (f 0) :=
    DE.av9 D hW (hf.mono hWU)
      (fun y hy v w => congrArg (fun B => B v w) (d7 y hy)) aTp
  have jg : DQ.aF 0 = DE.aF 0 / Q := by
    have h := M13.bgV gE gQ (Diffeomorph.refl (𝓡 3) E ∞)
      Q hQ (c2z hQ) DE DQ 0
    simpa only [Diffeomorph.coe_refl, id_eq] using h
  have hfzero : f 0 = x := by
    rw [show f 0 = N.cO (z.1, z.2) from cJg N z.1 z.2]
    exact bk7 N hx
  have h := hbound N.epsilon_pos cQ ht lZ z hz gQ DQ hcoeff
  rw [jg, hscalar, hfzero, abs_div, abs_of_pos hQ] at h
  exact (div_le_iff₀ hQ).mp h
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
namespace PoincareMT.je
theorem pHK {M : Type*} [Qc M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M] [T2Space M]
    {g : RiemannianMetric 3 M} (N : d9 g)
    (hR : N.connection.aF N.center = 1) {Q : ℝ} (hQ : 0 < Q) :
    (N.cJC Q⁻¹ (inv_pos.mpr hQ)).epsilon = N.epsilon ∧
      (N.cJC Q⁻¹ (inv_pos.mpr hQ)).scale⁻¹ ^ 2 = Q ∧
      (N.cJC Q⁻¹ (inv_pos.mpr hQ)).connection.aF
        (N.cJC Q⁻¹ (inv_pos.mpr hQ)).center = Q ∧
      (N.cJC Q⁻¹ (inv_pos.mpr hQ)).center = N.center ∧
      (N.cJC Q⁻¹ (inv_pos.mpr hQ)).carrier = N.carrier ∧
      (N.cJC Q⁻¹ (inv_pos.mpr hQ)).cO = N.cO := by
  have jg : N.scale = 1 := by
    rw [N.aye, hR, Real.one_rpow]
  refine ⟨rfl, ?_, ?_, rfl, rfl, rfl⟩
  · change (Real.sqrt Q⁻¹ * N.scale)⁻¹ ^ 2 = Q
    rw [jg, mul_one, inv_pow, Real.sq_sqrt (inv_nonneg.mpr hQ.le), inv_inv]
  · change (M13.aol N.connection Q⁻¹ (inv_pos.mpr hQ)).aF N.center = Q
    rw [M13.dEp, hR, one_div, inv_inv]
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open scoped Manifold ContDiff Bundle Matrix
namespace PoincareMT.Proofs.je
private theorem xwB (A B : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x : cZ) :
    aav (A * B) x = aav A (aav B x) := by
  change WithLp.toLp 2 ((A.1 * B.1) *ᵥ x.ofLp) =
    WithLp.toLp 2 (A.1 *ᵥ (B.1 *ᵥ x.ofLp))
  rw [Matrix.mulVec_mulVec]
private theorem xwC (x : cZ) : aav 1 x = x := by
  change Matrix.toEuclideanLin (1 : Matrix (Fin 3) (Fin 3) ℝ) x = x
  simp
private theorem pHU
    (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x : cZ) :
    aav A (aav A⁻¹ x) = x := by
  rw [← xwB, mul_inv_cancel, xwC]
private noncomputable def xwD
    (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    Diffeomorph (𝓡 3) (𝓡 3) cZ cZ ∞ where
  toFun := aav A
  invFun := aav A⁻¹
  left_inv := by
    intro x
    simpa only [inv_inv] using pHU A⁻¹ x
  right_inv := pHU A
  contMDiff_toFun := contMDiff_iff_contDiff.mpr
    (Matrix.toEuclideanLin A.1).toContinuousLinearMap.contDiff
  contMDiff_invFun := contMDiff_iff_contDiff.mpr
    (Matrix.toEuclideanLin (A⁻¹).1).toContinuousLinearMap.contDiff
private theorem pHV
    (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x : cZ) :
    mfderiv (𝓡 3) (𝓡 3) (aav A) x =
      (Matrix.toEuclideanLin A.1).toContinuousLinearMap := by
  rw [mfderiv_eq_fderiv]
  exact (Matrix.toEuclideanLin A.1).toContinuousLinearMap.hasFDerivAt.fderiv
theorem pHW
    {g : RiemannianMetric 3 cZ} (D : aO g)
    (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : cZ,
        g.inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
    (u v : cZ) :
    D.e4 0 u u * g.inner 0 v v = D.e4 0 v v * g.inner 0 u u := by
  have hR (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (a b : cZ) :
      D.e4 0 (aav A a) (aav A b) = D.e4 0 a b := by
    let f := xwD A
    have hf : ame g g f 1 := by
      intro y c d
      change g.inner (aav A y)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) y c)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) y d) = _
      simpa only [one_mul] using nY A y c d
    have h := M13.cGE g g f 1 zero_lt_one hf D D 0 a b
    change D.e4 (aav A 0)
      (mfderiv (𝓡 3) (𝓡 3) (aav A) 0 a)
      (mfderiv (𝓡 3) (𝓡 3) (aav A) 0 b) = D.e4 0 a b at h
    rw [pHV] at h
    change D.e4 (Matrix.toEuclideanLin A.1 0)
      (aav A a) (aav A b) = D.e4 0 a b at h
    rwa [map_zero] at h
  have hG (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (a b : cZ) :
      g.inner 0 (aav A a) (aav A b) = g.inner 0 a b := by
    have h := nY A 0 a b
    rw [pHV] at h
    change g.inner (Matrix.toEuclideanLin A.1 0)
      (aav A a) (aav A b) = g.inner 0 a b at h
    rwa [map_zero] at h
  let e0 : cZ := EuclideanSpace.single 0 1
  have hdiag (w : cZ) :
      D.e4 0 w w = ‖w‖ ^ 2 * D.e4 0 e0 e0 ∧
        g.inner 0 w w = ‖w‖ ^ 2 * g.inner 0 e0 e0 := by
    obtain ⟨A, hA⟩ := nD.lOj w
    have mJ : EuclideanSpace.single (0 : Fin 3) ‖w‖ = ‖w‖ • e0 := by
      ext i
      simp [e0, EuclideanSpace.single]
    rw [mJ] at hA
    have m5 := hR A (‖w‖ • e0) (‖w‖ • e0)
    have bvI := hG A (‖w‖ • e0) (‖w‖ • e0)
    rw [hA] at m5 bvI
    constructor
    · change M13.a9V D 0 w w = _
      change M13.a9V D 0 w w =
        M13.a9V D 0 (‖w‖ • e0) (‖w‖ • e0) at m5
      rw [m5]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, M13.cGF]
      ring
    · rw [bvI]
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
  rw [(hdiag u).1, (hdiag v).1, (hdiag u).2, (hdiag v).2]
  ring
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.Proofs.je
theorem lXc {g0 : k5}
    (standard : agj g0) {theta : ℝ}
    (aWv : 0 ≤ theta) (lX : theta < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ s ∈ Icc 0 theta, ∀ t ∈ Icc 0 theta,
      ∀ x : cZ, ∀ w : Qb (𝓡 3) x,
        (standard.flow.metric t).cV x w ≤
          Real.exp (K * |t - s|) * (standard.flow.metric s).cV x w := by
  have htime : theta < standard.flow.base.lifetime := by
    rwa [standard.aNY]
  obtain ⟨B, hB, hbound⟩ := standard.flow.base.bf1
    theta aWv htime
  let K := 3 * B + 1
  have hK : 0 < K := by dsimp only [K]; linarith
  have hsub : Icc 0 theta ⊆ Ico 0 standard.flow.base.lifetime :=
    fun _ hs => ⟨hs.1, hs.2.trans_lt htime⟩
  refine ⟨K, hK, ?_⟩
  intro s hs t ht x w
  apply standard.flow.base.flow.cHS
    (convex_Icc 0 theta) hsub x w K _ hs ht
  intro tau kB
  have hinner : 0 ≤ (standard.flow.metric tau).inner x w w := by
    by_cases hw : w = 0
    · simp [hw]
    · exact ((standard.flow.metric tau).pos x w hw).le
  have kq : (standard.flow.connection tau).iQ x ≤ B :=
    (le_abs_self _).trans (hbound tau kB x)
  have h := M04.cz7 (standard.flow.connection tau) x w
  norm_num only [Nat.cast_ofNat] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) hinner)
theorem pHb {g0 : k5}
    (standard : agj g0) {theta : ℝ}
    (aWv : 0 ≤ theta) (lX : theta < 1) :
    ∃ Lambda : ℝ, 0 < Lambda ∧ ∀ s ∈ Icc 0 theta,
      ∀ x y : cZ,
        g0.metric.edist x y ≤ ENNReal.ofReal Lambda * (standard.flow.metric s).edist x y := by
  obtain ⟨K, hK, hbound⟩ := lXc standard aWv lX
  let Lambda := Real.exp (K * theta)
  refine ⟨Lambda, Real.exp_pos _, ?_⟩
  intro s hs
  apply nD.eo7 (standard.flow.metric s) g0.metric (Real.exp_pos _)
  intro x w
  have h := hbound s hs 0 ⟨le_rfl, aWv⟩ x w
  have z5 : standard.flow.metric 0 = g0.metric := standard.flow.base.aPW
  rw [z5] at h
  have cya : K * |(0 : ℝ) - s| ≤ K * theta := by
    rw [zero_sub, abs_neg, abs_of_nonneg hs.1]
    exact mul_le_mul_of_nonneg_left hs.2 hK.le
  exact h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr cya)
    (Real.sqrt_nonneg _))
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.Proofs.je
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ} {U : Set M} {g : RiemannianMetric n M}
theorem xxF (D : aO g) {k : ℕ}
    {T : ℝ → r6 n M k}
    (hT : ∀ s, vX (T s))
    (aLS : ∀ (V : Set M), IsOpen V →
      ∀ (Y : Fin k → (y : M) → Qb (𝓡 n) y),
        (∀ i, Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
          ∞ (T% (Y i)) V) →
        Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × M ↦ T p.1 p.2 (fun i ↦ Y i p.2)) (J ×ˢ V))
    (hU : IsOpen U) {X : Fin (k + 1) → (y : M) → Qb (𝓡 n) y}
    (hX : ∀ i, Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% (X i)) U) :
    Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M ↦ D.j7 (T p.1) p.2
        (fun i ↦ X i p.2)) (J ×ˢ U) := by
  classical
  have fO := M04.cf2 hU
    (aLS U hU (fun i ↦ X i.succ) (fun i ↦ hX i.succ)) (hX 0)
  have bHJ (i : Fin k) :
      Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M ↦ T p.1 p.2 (Function.update (fun j ↦ X j.succ p.2) i
          (D.connection (X i.succ) p.2 (X 0 p.2)))) (J ×ˢ U) := by
    let Z := fun y ↦ D.connection (X i.succ) y (X 0 y)
    have hZ : Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
        ∞ (T% Z) U := M04.gwI D hU (hX 0) (hX i.succ)
    have hY (j : Fin k) :
        Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
          ∞ (T% (Function.update (fun l ↦ X l.succ) i Z j)) U := by
      by_cases hj : j = i
      · subst j
        simpa only [Function.update_self] using hZ
      · simpa only [Function.update_of_ne hj] using hX j.succ
    apply (aLS U hU (Function.update (fun j ↦ X j.succ) i Z) hY).congr
    intro p hp
    congr 1
    funext j
    by_cases hj : j = i <;> simp [hj, Z]
  have hsum := contMDiffOn_finsetSum
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) ↦ bHJ i)
  apply (fO.sub hsum).congr
  intro p hp
  exact (M04.bWh D (hT p.1) hU hX hp.2).symm
theorem xxE (D : aO g) {k : ℕ}
    {T : ℝ → r6 n M k}
    (hT : ∀ s, vX (T s))
    (aLS : ∀ (V : Set M), IsOpen V →
      ∀ (Y : Fin k → (y : M) → Qb (𝓡 n) y),
        (∀ i, Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
          ∞ (T% (Y i)) V) →
        Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × M ↦ T p.1 p.2 (fun i ↦ Y i p.2)) (J ×ˢ V))
    (m : ℕ) (hU : IsOpen U) {X : Fin (k + m) → (y : M) → Qb (𝓡 n) y}
    (hX : ∀ i, Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% (X i)) U) :
    Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M ↦ D.aaC (T p.1) m p.2
        (fun i ↦ X i p.2)) (J ×ˢ U) := by
  have hsmooth (m : ℕ) (s : ℝ) :
      vX (D.aaC (T s) m) := by
    induction m with
    | zero => exact hT s
    | succ m ih => exact M04.aBA D ih
  induction m generalizing U with
  | zero => exact aLS U hU X hX
  | succ m ih =>
    exact xxF D (hsmooth m)
      (fun V hV Y hY ↦ ih hV hY) hU hX
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.je
private theorem jRr
    {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (x : M)
    (i : Fin (Module.finrank ℝ (Qb (𝓡 3) x))) :
    g.cV x (g.orthonormalBasis x i) = 1 := by
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change Real.sqrt (inner ℝ (g.orthonormalBasis x i) (g.orthonormalBasis x i)) = 1
  rw [real_inner_self_eq_norm_sq, (g.orthonormalBasis x).norm_eq_one]
  norm_num
theorem xmx
    {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (D : aO g)
    (hD : D.adt) (x : M) :
    D.z6 x ≤ 81 * (D.iQ x) ^ 2 := by
  have hdim : Module.finrank ℝ (Qb (𝓡 3) x) = 3 := finrank_euclideanSpace_fin
  have hb (i j : Fin (Module.finrank ℝ (Qb (𝓡 3) x))) :
      (D.e4 x (g.orthonormalBasis x i) (g.orthonormalBasis x j)) ^ 2 ≤
        (3 * D.iQ x) ^ 2 := by
    have h := D.fkP hD x
      (g.orthonormalBasis x i) (g.orthonormalBasis x j)
    simp only [Nat.cast_ofNat, jRr, mul_one,
      aO.aXU] at h
    exact (sq_abs _).symm.trans_le ((sq_le_sq₀ (abs_nonneg _) (by
      have hnonneg : 0 ≤ D.iQ x := Real.sqrt_nonneg _
      positivity)).mpr h)
  calc
    D.z6 x ≤ ∑ _i : Fin (Module.finrank ℝ (Qb (𝓡 3) x)),
        ∑ _j : Fin (Module.finrank ℝ (Qb (𝓡 3) x)),
          (3 * D.iQ x) ^ 2 :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hb i j))
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim, nsmul_eq_mul]
      ring
theorem xmy
    (hC : kD.{u}) (PA : ecb.{u})
    (T K : ℝ) (hT : 0 < T) (hT1 : T ≤ 1) (hK : 0 < K) :
    ∃ A : ℝ, 0 < A ∧
      ∀ (M : Type u) [Qc M]
        [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [T2Space M] [SecondCountableTopology M] [CompactSpace M],
      ∀ F : bY 3 M (Icc 0 T),
        (∀ t ∈ Icc 0 T, ∀ x : M, (F.connection t).iQ x ≤ K) →
        ∀ x : M, aje (F.metric T) (F.connection T) x ≤ A ∧
          |(F.connection T).laplacian (F.connection T).aF x +
            2 * (F.connection T).z6 x| ≤ A := by
  obtain ⟨B1, hB1, hone⟩ := PA.bfE 1 K K 1 hK hK zero_lt_one
  obtain ⟨B2, hB2, htwo⟩ := PA.bfE 2 K K 1 hK hK zero_lt_one
  let A1 := B1 / T ^ (1 / 2 : ℝ)
  let A2 := B2 / T
  have hA1 : 0 < A1 := div_pos hB1 (Real.rpow_pos_of_pos hT _)
  have hA2 : 0 < A2 := div_pos hB2 hT
  refine ⟨9 * A1 + 27 * A2 + 162 * K ^ 2 + 1, by positivity, ?_⟩
  intro M _ _ _ _ _ _ F acn x
  have htime : T ≤ K / K := by simpa only [div_self hK.ne'] using hT1
  have hcompact : Qm (closure ((F.metric 0).ball x 1)) := isClosed_closure.isCompact
  have hball : x ∈ (F.metric 0).ball x (1 / 2) := by
    change (F.metric 0).edist x x < ENNReal.ofReal (1 / 2)
    rw [← RiemannianMetric.toEMetricSpace_edist]
    have hz := @edist_self M (F.metric 0).toEMetricSpace.toPseudoEMetricSpace x
    rw [hz]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  have h1 : (F.connection T).aah 1 x ≤ A1 := by
    simpa only [Nat.cast_one] using hone M T hT htime F x hcompact
      (fun t ht y _hy => acn t ht y) T ⟨hT, le_rfl⟩ x hball
  have h2 : (F.connection T).aah 2 x ≤ A2 := by
    simpa only [Nat.cast_ofNat, div_self (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one] using
      htwo                                    M T hT htime F x hcompact (fun t ht y _hy => acn t ht y)
        T ⟨hT, le_rfl⟩ x hball
  have hD := PA.acO M (F.metric T) (F.connection T)
  constructor
  · apply M45.pEC
    intro v hv
    have h := Proofs.M09.lVJ hC (F.metric T) (F.connection T) x v
    have hnorm : (F.metric T).cV x v = 1 := by
      change Real.sqrt _ = 1
      rw [hv, Real.sqrt_one]
    norm_num only [Nat.cast_ofNat, pow_succ, pow_zero, mul_one, hnorm] at h
    nlinarith [sq_nonneg K]
  · have ab7 := (F.connection T).fS2 hD x
    have awc := xmx (F.connection T) hD x
    have xmz : 0 ≤ (F.connection T).z6 x :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have bz3 : 0 ≤ (F.connection T).iQ x := Real.sqrt_nonneg _
    have aek := (sq_le_sq₀ bz3 hK.le).mpr (acn T ⟨hT.le, le_rfl⟩ x)
    have hsum := abs_add_le ((F.connection T).laplacian (F.connection T).aF x)
      (2 * (F.connection T).z6 x)
    rw [abs_of_nonneg (mul_nonneg (by norm_num) xmz)] at hsum
    norm_num only [Nat.cast_ofNat, pow_succ, pow_zero] at ab7
    nlinarith
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
open Proofs.wI
variable {F : kW.{u}} {C : l5.{u}}
  {origin a : ℝ} {U : Set C.carrier}
private theorem pEx
    (e : rJ F C origin 1 (Icc a 0) U) (ha : a < 0) :
    ∃ r : ℝ, a < r ∧ r < 0 ∧
      Disjoint F.lG (Ioc (origin + a / 1) (origin + r / 1)) := by
  have hab : origin + a / 1 < origin + 0 / 1 := by simp only [div_one]; linarith
  obtain ⟨b, hab, hb0, hfree⟩ := rH.dpK F
    (e.afN (mem_image_of_mem _ (show a ∈ Icc a 0 from ⟨le_rfl, ha.le⟩))) hab
  refine ⟨b - origin, ?_, ?_, ?_⟩
  · simp only [div_one] at hab
    linarith
  · simp only [zero_div, add_zero] at hb0
    linarith
  · simpa only [div_one, add_sub_cancel] using hfree
theorem xmg
    (P : alX.{u})
    (e : rJ F C origin 1 (Icc a 0) U) (ha : a < 0)
    {x : C.carrier} (hx : x ∈ U) {H : ℝ}
    (hbound : ∀ s : ℝ, ∀ hs : s ∈ Ioc a 0,
      (F.connection (origin + s / 1)).aF
        (e.forward s ⟨hs.1.le, hs.2⟩ x) ≤ H) :
    (F.connection (origin + a / 1)).aF
      (e.forward a ⟨le_rfl, ha.le⟩ x) ≤ H := by
  obtain ⟨r, har, hr0, hfree⟩ := pEx e ha
  have haI : a ∈ Icc a 0 := ⟨le_rfl, ha.le⟩
  have hrI : r ∈ Icc a 0 := ⟨har.le, hr0.le⟩
  have hab : origin + a / 1 < origin + r / 1 := by
    simp only [div_one]
    linarith
  have hJ : Icc (origin + a / 1) (origin + r / 1) ⊆ F.vO :=
    F.aJc.out (e.afN (mem_image_of_mem _ haI))
      (e.afN (mem_image_of_mem _ hrI))
  have hVI : Icc a r ⊆ Icc a 0 := Icc_subset_Icc le_rfl hr0.le
  have lB : MapsTo (fun s : ℝ => origin + s / 1) (Icc a r)
      (Icc (origin + a / 1) (origin + r / 1)) := by
    intro s hs
    simp only [div_one]
    constructor <;> linarith [hs.1, hs.2]
  let P44 : aqZ.{u} := ⟨P.m04, P.m13.a4h⟩
  have hc := lVD P44 e hx hab hJ hfree a haI
    ⟨le_rfl, hab.le⟩ hVI lB
  have hlim : Tendsto (aUQ e x) (𝓝[>] a) (𝓝 (aUQ e x a)) :=
    ((hc a ⟨le_rfl, har.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE har)).mono
      Ioi_subset_Ici_self
  have h := le_of_tendsto hlim (by
    filter_upwards [Ioc_mem_nhdsGT har] with s hs
    rw [byR e x s ⟨hs.1.le, hs.2.trans hr0.le⟩]
    exact hbound s ⟨hs.1, hs.2.trans hr0.le⟩)
  simpa only [byR e x a haI] using h
theorem xl5
    (e : rJ F C origin 1 (Icc a 0) U)
    (hU : IsOpen U) (ha : a < 0) {x : C.carrier} (hx : x ∈ U)
    (v : Qb (𝓡 3) x) {H : ℝ}
    (hbound : ∀ s : ℝ, ∀ hs : s ∈ Ioc a 0,
      e.abL s ⟨hs.1.le, hs.2⟩ x v v ≤ H) :
    e.abL a ⟨le_rfl, ha.le⟩ x v v ≤ H := by
  obtain ⟨r, har, hr0, hfree⟩ := pEx e ha
  have haI : a ∈ Icc a 0 := ⟨le_rfl, ha.le⟩
  have hrI : r ∈ Icc a 0 := ⟨har.le, hr0.le⟩
  have hab : origin + a / 1 < origin + r / 1 := by
    simp only [div_one]
    linarith
  have hJ : Icc (origin + a / 1) (origin + r / 1) ⊆ F.vO :=
    F.aJc.out (e.afN (mem_image_of_mem _ haI))
      (e.afN (mem_image_of_mem _ hrI))
  let S := F.am3 _ _ hab hJ hfree
  let f := (S.identify ⟨origin + a / 1, ⟨le_rfl, hab.le⟩⟩).symm ∘ e.forward a haI
  let V := mfderiv (𝓡 3) (𝓡 3) f x v
  have xmh : Qk (fun t => (S.flow.metric t).inner (f x) V V)
      (Icc (origin + a / 1) (origin + r / 1)) := by
    intro t ht
    exact (S.flow.equation t ht (f x) V V).continuousWithinAt
  have lB : MapsTo (fun s : ℝ => origin + s / 1) (Icc a r)
      (Icc (origin + a / 1) (origin + r / 1)) := by
    intro s hs
    simp only [div_one]
    constructor <;> linarith [hs.1, hs.2]
  have hc : Qk (bec e x v) (Icc a r) := by
    apply (xmh.comp (by fun_prop : ContinuousOn
      (fun s : ℝ => origin + s / 1) (Icc a r)) lB).congr
    intro s hs
    exact lVE e hU hx v hab hJ hfree a s haI
      ⟨hs.1, hs.2.trans hr0.le⟩ ⟨le_rfl, hab.le⟩ (lB hs)
  have hlim : Tendsto (bec e x v) (𝓝[>] a) (𝓝 (bec e x v a)) :=
    ((hc a ⟨le_rfl, har.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE har)).mono
      Ioi_subset_Ici_self
  have h := le_of_tendsto hlim (by
    filter_upwards [Ioc_mem_nhdsGT har] with s hs
    change bec e x v s ≤ H
    classical
    simp only [bec, dif_pos (show s ∈ Icc a 0 from
      ⟨hs.1.le, hs.2.trans hr0.le⟩)]
    exact hbound s ⟨hs.1, hs.2.trans hr0.le⟩)
  classical
  simpa only [bec, dif_pos haI] using h
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
open PoincareMT.Proofs.M12
theorem xmi
    (P : alX.{u}) {F : kW.{u}}
    {W : al9 F} (H : apc W)
    {C : l5.{u}} {origin scale : ℝ}
    {J : mO} {U : TopologicalSpace.Opens C.carrier}
    (e : rJ F C origin scale J.domain U)
    (htime : ∀ s ∈ J.domain, origin + s / scale ∈ W.interval)
    (l7 : ∀ s hs, e.forward s hs '' (U : Set C.carrier) ⊆
      aUP F (origin + s / scale)) :
    ∃ G : bY 3 U ((fun s : ℝ => origin + s / scale) '' J.domain),
      ∀ (s : ℝ) (hs : s ∈ J.domain) (x : U) (v w : Qb (𝓡 3) x),
        (F.metric (origin + s / scale)).inner (e.forward s hs x.val)
          (mfderiv (𝓡 3) (𝓡 3) (fun y : U => e.forward s hs y.val) x v)
          (mfderiv (𝓡 3) (𝓡 3) (fun y : U => e.forward s hs y.val) x w) =
            (G.metric (origin + s / scale)).inner x v w := by
  have htG : ∀ s ∈ J.domain, origin + s / scale ∈ H.generalized.interval := by
    intro s hs
    rw [H.aPg]
    exact htime s hs
  obtain ⟨d, _hpoints, bEK⟩ :=
    H.cJP C origin scale J.domain U U.isOpen htG e l7
  obtain ⟨geometry⟩ := eO2 H.generalized P.m11 P.m12
  let R := geometry.realization
  have aar : (ap5 origin scale d.iO J).domain ⊆
      H.generalized.interval := by
    rintro _ ⟨s, hs, rfl⟩
    exact htG s hs
  let metric := eO3 R d aar
  let gauges := P.m12.gauges H.generalized.point Sigma.fst (dBz H.generalized)
    R.e9 R.slices R.oZ R.jN geometry.wC
  obtain ⟨ordinary⟩ := gauges.gxi U
    (ap5 origin scale d.iO J)
    (clZ R d aar) metric (fun p _hp => geometry.equation p)
  refine ⟨ordinary.flow, ?_⟩
  intro s hs x v w
  have hm := eO4 R d aar metric ⟨s, hs⟩
    (geometry.ag2 (origin + s / scale)) x v w
  rw [bEK s hs x.val x.property] at hm
  have yI : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (e.forward s hs) x.val :=
    (e.aa6 s hs x.val x.property).contMDiffAt (U.isOpen.mem_nhds x.property)
  have hder := mfderiv_comp x (yI.mdifferentiableAt (by simp))
    (contMDiff_subtype_val (n := ∞) x |>.mdifferentiableAt (by simp))
  change mfderiv (𝓡 3) (𝓡 3) (fun y : U => e.forward s hs y.val) x = _ at hder
  rw [ordinary.ahN, hder]
  simp only [ContinuousLinearMap.comp_apply]
  rw [hm]
  dsimp only [rJ.abL]
  exact (mul_div_cancel_left₀ _ e.iO.ne').symm
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle BigOperators ENNReal
universe u
namespace PoincareMT.je
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {D : aO g}
theorem gG8 (D : aO g)
    (x : M) (k : ℝ)
    (hsec : ∀ v w : Qb (𝓡 3) x,
      aO.afl g x v w → k < D.oH x v w) :
    6 * k < D.aF x := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  let d := Module.finrank ℝ (Qb (𝓡 3) x)
  have hdim : d = 3 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3
    exact finrank_euclideanSpace_fin
  have hinner (i j : Fin d) : g.inner x (b i) (b j) = if i = j then 1 else 0 :=
    b.inner_eq_ite i j
  have hstrict (i j : Fin d) (hij : i ≠ j) :
      k < D.jW x (b i) (b j) (b i) (b j) := by
    have horth : aO.afl g x (b i) (b j) := by
      simp [aO.afl, hinner, hij]
    have h := hsec (b i) (b j) horth
    simpa only [aO.oH, horth.1, horth.2.1,
      horth.2.2, mul_one, zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero, div_one] using h
  have hle (i j : Fin d) :
      (if i = j then 0 else k) ≤ D.jW x (b i) (b j) (b i) (b j) := by
    by_cases hij : i = j
    · subst j
      simp [aO.jW, M04.fdg]
    · simpa only [if_neg hij] using (hstrict i j hij).le
  have hsum : (∑ i : Fin d, ∑ j : Fin d, if i = j then 0 else k) = 6 * k := by
    calc
      _ = ∑ i : Fin d, ∑ j : Fin d, (k - if i = j then k else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        split_ifs <;> ring
      _ = _ := by
        simp [Finset.sum_sub_distrib, hdim]
        ring
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  rw [← hsum]
  exact Finset.sum_lt_sum (fun a _ => Finset.sum_le_sum (fun c _ => hle a c))
    ⟨i, Finset.mem_univ i, Finset.sum_lt_sum (fun c _ => hle i c)
      ⟨j, Finset.mem_univ j, by simpa only [if_neg hij] using hstrict i j hij⟩⟩
theorem fWT {C : ℝ} (N : aBD g D C)
    {x : M} (hx : x ∈ N.carrier) : 0 < D.aF x := by
  simpa only [mul_zero] using
    gG8 D x 0 (N.bPk x hx)
theorem pEn {C : ℝ} (N : aBD g D C)
    {x : M} (hx : x ∈ N.carrier) :
    D.aF x ≤ aem g D N.carrier := by
  have hb : BddAbove (range (fun y : N.carrier => D.aF y.1)) := by
    apply (N.compact.bddAbove_image
      (nD.atH D).continuous.continuousOn).mono
    rintro _ ⟨y, rfl⟩
    exact mem_image_of_mem _ y.2
  exact le_csSup hb (mem_range.mpr ⟨⟨x, hx⟩, rfl⟩)
theorem pEo {C : ℝ} (N : aBD g D C)
    {x y : M} (hx : x ∈ N.carrier) (hy : y ∈ N.carrier) :
    D.aF y < (C / 6) * D.aF x := by
  have htrace := gG8 D x
    (C⁻¹ * aem g D N.carrier) (N.a6h x hx)
  have abK := mul_lt_mul_of_pos_left htrace N.an2
  have hcancel : C * (6 * (C⁻¹ * aem g D N.carrier)) =
      6 * aem g D N.carrier := by
    field_simp [N.an2.ne']
  rw [hcancel] at abK
  have bgC := pEn N hy
  nlinarith
theorem pEp {C Q : ℝ}
    (N : aBD g D (2 * C)) {x : M}
    (hx : x ∈ N.carrier) (hQ : D.aF x = Q)
    {y : M} (hy : y ∈ N.carrier) : D.aF y < (C / 3) * Q := by
  have h := pEo N hx hy
  rw [hQ] at h
  convert h using 1
  ring
theorem lVC {C : ℝ} (N : aBD g D C)
    {x : M} (hx : x ∈ N.carrier) :
    aog g N.carrier <
      ENNReal.ofReal (C * D.aF x ^ (-1 / 2 : ℝ)) := by
  have hb : BddBelow (range (fun y : N.carrier =>
      D.aF y.1 ^ (-1 / 2 : ℝ))) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact Real.rpow_nonneg (fWT N y.2).le _
  have hi := csInf_le hb (mem_range.mpr ⟨⟨x, hx⟩, rfl⟩)
  exact N.bvH.trans_le (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left hi N.an2.le))
theorem xl3 {C : ℝ} (N : aBD g D C)
    {x : M} (hx : x ∈ N.carrier) :
    N.carrier ⊆ g.ball x (C * D.aF x ^ (-1 / 2 : ℝ)) := by
  intro y hy
  exact ((bqQ N.carrier x y).trans
    (gFt hx hy)).trans_lt (lVC N hx)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
set_option maxHeartbeats 1200000 in
theorem pEJ
    (F : kW.{u}) {T : ℝ} (hT : T ∈ F.lG)
    [Nonempty (F.slice T).carrier] :
    Disjoint F.lG (Ioo (F.event T hT).kQ T) := by
  let event := F.event T hT
  have hdomain := F.aiI hT
  have hprefix : Icc 0 T ⊆ F.vO :=
    F.aJc.out F.zero_mem hdomain
  have aec : event.kQ ∈ F.vO :=
    hprefix ⟨event.ayz, event.ag9.le⟩
  apply Set.disjoint_left.mpr
  intro S hS hSI
  let := rH.jAs F (F.aiI hS) hdomain hSI.2.le
  let c := (event.kQ + S) / 2
  have hc : event.kQ < c ∧ c < S := by
    dsimp only [c]
    constructor <;> linarith [hSI.1]
  have afm : Icc c S ×ˢ (univ : Set (F.slice event.kQ).carrier) ⊆
      Ico event.kQ T ×ˢ univ :=
    fun _ hp => ⟨⟨hc.1.le.trans hp.1.1, hp.1.2.trans_lt hSI.2⟩, hp.2⟩
  have hcompact : Qm (Icc c S ×ˢ (univ : Set (F.slice event.kQ).carrier)) :=
    isCompact_Icc.prod (F.aLV event.kQ aec)
  have hnorm : Qk
      (fun p : ℝ × (F.slice event.kQ).carrier =>
        (event.aiO.connection p.1).iQ p.2) (Icc c S ×ˢ univ) :=
    (nD.lQs event.aiO).mono afm
  obtain ⟨B, hB⟩ := hcompact.bddAbove_image hnorm
  have hbound (t : ℝ) (ht : t ∈ Icc c S) (x : (F.slice t).carrier) :
      (F.connection t).iQ x ≤ B := by
    have htime : t ∈ Ico event.kQ T :=
      ⟨hc.1.le.trans ht.1, ht.2.trans_lt hSI.2⟩
    let q := (event.abr ⟨t, htime⟩).symm x
    have hhom : ame (event.aiO.metric t) (F.metric t)
        (event.abr ⟨t, htime⟩) 1 := by
      intro y v w
      simpa only [one_mul] using event.bhk ⟨t, htime⟩ y v w
    have heq := M13.b4W _ _ _ 1 zero_lt_one hhom
      (event.aiO.connection t) (F.connection t) q
    have cye : (F.connection t).iQ x =
        (event.aiO.connection t).iQ q := by
      simpa only [q, Diffeomorph.apply_symm_apply, div_one] using heq
    have hBq : (event.aiO.connection t).iQ q ≤ B := by
      apply hB
      exact ⟨(t, q), ⟨ht, mem_univ q⟩, rfl⟩
    exact cye.trans_le hBq
  obtain ⟨t, ht, x, hx⟩ := rH.icX F hS B c hc.2
  exact (not_lt_of_ge (hbound t ⟨ht.1.le, ht.2.le⟩ x)) hx
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
local notation:max D ".laplacian_nonneg_of_isLocalMin" =>
  PoincareMT.aO.eIN D
set_option autoImplicit false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
theorem pEE
    (P : cnA.{u})
    {J : Set ℝ} (F : bY 3 M J) {U : Set M}
    (hcompact : Qm U) (hopen : IsOpen U)
    {a b m : ℝ} (hab : a ≤ b) (hJ : Icc a b ⊆ J)
    (oC : ∀ x ∈ U, m ≤ (F.connection a).aF x) :
    ∀ t ∈ Icc a b, ∀ x ∈ U, m ≤ (F.connection t).aF x := by
  rcases lt_or_eq_of_le hab with hab | rfl
  · let f : ℝ → M → ℝ := fun t x => (F.connection t).aF x - m
    let v : ℝ → M → ℝ := fun t x =>
      (F.connection t).laplacian (F.connection t).aF x +
        2 * (F.connection t).z6 x
    have hf : Qk (Function.uncurry f) (Icc a b ×ˢ U) :=
      ((P.azp M J F).continuousOn.mono
        (prod_mono hJ (subset_univ U))).sub continuousOn_const
    have hderiv : ∀ t ∈ Icc a b, ∀ x ∈ U,
        Qq (fun s => f s x) (v t x) (Icc a b) t := by
      intro t ht x _hx
      exact ((P.ay4 M J F t (hJ ht) x).mono hJ).sub_const m
    have hmin : ∀ t ∈ Ioc a b, ∀ x ∈ U,
        (∀ y ∈ U, f t x ≤ f t y) → f t x < 0 → -0 * f t x ≤ v t x := by
      intro t _ht x hx hmin _hneg
      have hlocal : IsLocalMin (F.connection t).aF x := by
        filter_upwards [hopen.mem_nhds hx] with y hy
        exact (sub_le_sub_iff_right m).mp (hmin y hy)
      have ab7 := (F.connection t).laplacian_nonneg_of_isLocalMin
        (nD.atH (F.connection t) x) hlocal
      have m5 : 0 ≤ (F.connection t).z6 x :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      simp only [neg_zero, zero_mul]
      exact add_nonneg ab7 (mul_nonneg (by norm_num) m5)
    have h := M04.gFI hcompact (K := 0)
      hab f v hf hderiv hmin (fun x hx => sub_nonneg.mpr (oC x hx))
    intro t ht x hx
    exact sub_nonneg.mp (h t ht x hx)
  · intro t ht x hx
    have heq : t = a := le_antisymm ht.2 ht.1
    subst t
    exact oC x hx
theorem pEF
    (P : cnA.{u})
    {J : Set ℝ} (F : bY 3 M J) {U : Set M}
    (hcompact : Qm U) (hopen : IsOpen U)
    {a b : ℝ} (hab : a ≤ b) (hJ : Icc a b ⊆ J) {x : M} (hx : x ∈ U) :
    ∃ q ∈ U, (F.connection a).aF q ≤
      (F.connection b).aF x := by
  obtain ⟨q, hq, hmin⟩ := hcompact.exists_isMinOn ⟨x, hx⟩
    (nD.atH (F.connection a)).continuous.continuousOn
  exact ⟨q, hq, pEE P F hcompact hopen hab hJ
    hmin b ⟨hab, le_rfl⟩ x hx⟩
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {D : aO g}
theorem lVG (P : alX.{u})
    {t Q L : ℝ} {U : Set M} (ab5 : dpS D t U)
    (hQ : Real.exp 4 ≤ Q) (hL : 1 ≤ L) {x : M} (hx : x ∈ U)
    (hscalar : D.aF x ≤ L * Q) :
    D.iQ x ≤ 13 * (L * Q) := by
  have a3W : 0 < Q := (Real.exp_pos 4).trans_le hQ
  have hQL : Q ≤ L * Q := by nlinarith
  exact (Proofs.wI.gHb P.towI ab5 hx).trans
    (mul_le_mul_of_nonneg_left (max_le hscalar (hQ.trans hQL)) (by norm_num))
theorem xmS {t : ℝ} {U : Set M}
    (ab5 : dpS D t U) {x : M} (hx : x ∈ U) :
    -6 ≤ D.aF x := by
  have hden : 0 < 1 + 4 * t := by linarith [ab5.1]
  have hfloor : (-6 : ℝ) ≤ -6 / (1 + 4 * t) := by
    apply (le_div_iff₀ hden).2
    nlinarith [ab5.1]
  exact hfloor.trans (ab5.2.1 x hx)
theorem xmO {t Q L : ℝ} {U : Set M}
    (ab5 : dpS D t U) (hQ : 6 ≤ Q) (hL : 1 ≤ L)
    {x : M} (hx : x ∈ U) : -(L * Q) ≤ D.aF x := by
  have hQL : 6 ≤ L * Q := by nlinarith
  exact (by linarith : -(L * Q) ≤ -6).trans (xmS ab5 hx)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.je
section Isometry
variable {M X : Type u} [Qc M] [Qc X]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qd (Qa ℝ (Fin 3)) X]
  [Qe (𝓡 3) ∞ M] [Qe (𝓡 3) ∞ X]
  [T3Space M] [T3Space X]
  {g : RiemannianMetric 3 M} {h : RiemannianMetric 3 X}
noncomputable def lVr
    (f : Diffeomorph (𝓡 3) (𝓡 3) M X ∞) (hf : ame g h f 1)
    (D : aO g) (D' : aO h) {C : ℝ}
    (N : aBD h D' C) : aBD g D C := by
  let : T25Space M := T3Space.t25Space
  let : T2Space M := T25Space.t2Space
  let : T25Space X := T3Space.t25Space
  let : T2Space X := T25Space.t2Space
  have hi := gG7 f hf
  have himage (U : Set X) : f.symm '' U = f ⁻¹' U :=
    f.symm.toEquiv.image_eq_preimage_symm U
  have hscalar (x : M) : D.aF x = D'.aF (f x) :=
    (nD.gFq f hf D D' x).symm
  have hsup : aem g D (f ⁻¹' N.carrier) =
      aem h D' N.carrier := by
    rw [← himage]
    exact nD.ptE f.symm hi _ _ N.carrier
  have hdiam : aog g (f ⁻¹' N.carrier) = aog h N.carrier := by
    rw [← himage]
    exact nD.puB _ _ f.symm hi N.carrier
  have hrange : range (fun x : f ⁻¹' N.carrier =>
      D.aF x.val ^ (-1 / 2 : ℝ)) =
      range (fun x : N.carrier => D'.aF x.val ^ (-1 / 2 : ℝ)) := by
    ext r
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨⟨f x.val, x.property⟩, ?_⟩
      change D'.aF (f x.val) ^ (-1 / 2 : ℝ) = D.aF x.val ^ (-1 / 2 : ℝ)
      rw [hscalar]
    · rintro ⟨x, rfl⟩
      refine ⟨⟨f.symm x.val, ?_⟩, ?_⟩
      · change f (f.symm x.val) ∈ N.carrier
        rw [f.apply_symm_apply]
        exact x.property
      change D.aF (f.symm x.val) ^ (-1 / 2 : ℝ) =
        D'.aF x.val ^ (-1 / 2 : ℝ)
      rw [hscalar, f.apply_symm_apply]
  have hpair (x : M) (v w : Qb (𝓡 3) x)
      (hvw : aO.afl g x v w) :
      aO.afl h (f x)
        (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w) := by
    unfold aO.afl
    rw [hf, hf, hf]
    simpa only [aO.afl, one_mul] using hvw
  have adi (x : M) (v w : Qb (𝓡 3) x) :
      D'.oH (f x)
        (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w) =
          D.oH x v w := by
    simpa only [div_one] using M13.dkO _ _ f 1 zero_lt_one hf
      D D' x v w
  refine {
    an2 := N.an2
    basepoint := f.symm N.basepoint
    carrier := f ⁻¹' N.carrier
    arX := ?_
    compact := by rw [← himage]; exact N.compact.image f.symm.continuous
    topology := ?_
    bPk := fun x hx v w hvw =>
      (adi x v w) ▸ N.bPk (f x) hx _ _ (hpair x v w hvw)
    a6h := ?_
    bIJ := by rw [hrange, hdiam]; exact N.bIJ
    bvH := by rw [hrange, hdiam]; exact N.bvH
  }
  · rw [← himage, N.arX]
    exact lVq f.symm N.basepoint
  · rcases N.topology with hK | hK
    · exact Or.inl ⟨(himage N.carrier) ▸
        pEf f.symm (Classical.choice hK)⟩
    · exact Or.inr ⟨(himage N.carrier) ▸
        pEf f.symm (Classical.choice hK)⟩
  · intro x hx v w hvw
    rw [hsup, ← adi x v w]
    exact N.a6h (f x) hx _ _ (hpair x v w hvw)
end Isometry
variable {F : kW.{u}} {W : al9 F}
  (H : apc W) {t : ℝ} (ht : t ∈ H.generalized.interval)
  (l7 : t ∉ F.lG)
include l7
theorem xlv {epsilon C : ℝ}
    (x : (H.generalized.slice t).carrier)
    (N : aBD (F.metric t) (F.connection t) C)
    (hx : H.history.forward t ht x ∈ N.carrier) :
    Nonempty (aRg (F := H.generalized) t x epsilon C) := by
  let f := jSN H t ht l7
  have hf : ame (H.generalized.metric t) (F.metric t) f 1 := by
    intro y v w
    change (F.metric t).inner (H.history.forward t ht y)
      (mfderiv (𝓡 3) (𝓡 3) (H.history.forward t ht) y v)
      (mfderiv (𝓡 3) (𝓡 3) (H.history.forward t ht) y w) = _
    rw [H.history.amg, one_mul]
  exact ⟨aRg.component
    (lVr f hf (H.generalized.connection t) (F.connection t) N) hx⟩
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.je
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [T2Space M] {J : Set ℝ}
omit [T2Space M] in
theorem jU0
    (F : bY n M J) {b t : ℝ} (hbt : b ≤ t) (hJ : Icc b t ⊆ J)
    (hsec : ∀ s ∈ Icc b t, ∀ x : M, ∀ v w : Qb (𝓡 n) x,
      0 ≤ (F.connection s).jW x v w v w)
    (x : M) (v : Qb (𝓡 n) x) :
    (F.metric t).inner x v v ≤ (F.metric b).inner x v v := by
  exact F.irG (convex_Icc b t) hJ x v
    (fun s hs => M04.c0D
      (F.connection s) x (hsec s hs x) v) ⟨le_rfl, hbt⟩ ⟨hbt, le_rfl⟩ hbt
theorem pNl
    (F : bY n M J) {b t K : ℝ} (hbt : b ≤ t) (hJ : Icc b t ⊆ J)
    (x : M)
    (hsec : ∀ s ∈ Icc b t, ∀ v w : Qb (𝓡 n) x,
      0 ≤ (F.connection s).jW x v w v w)
    (hscalar : ∀ s ∈ Icc b t, (F.connection s).aF x ≤ K)
    (v : Qb (𝓡 n) x) :
    Real.exp (-2 * K * (t - b)) * (F.metric b).inner x v v ≤
      (F.metric t).inner x v v := by
  let q (s : ℝ) := (F.metric s).inner x v v
  let f (s : ℝ) := Real.exp (2 * K * (s - b)) * q s
  have hq (s : ℝ) : 0 ≤ q s := by
    by_cases hv : v = 0
    · simp [q, hv]
    · exact ((F.metric s).pos x v hv).le
  have hderiv (s : ℝ) (hs : s ∈ Icc b t) :
      Qq f
        (Real.exp (2 * K * (s - b)) *
          (2 * K * q s - 2 * (F.connection s).e4 x v v)) (Icc b t) s := by
    convert! ((((hasDerivAt_id s).sub_const b).const_mul (2 * K)).exp.hasDerivWithinAt.mul
      ((F.equation s (hJ hs) x v v).mono hJ)) using 1
    dsimp only [f, q, id, Pi.neg_apply]
    ring
  have hmono : MonotoneOn f (Icc b t) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc b t)
      (fun s hs => (hderiv s hs).continuousWithinAt)
      (fun s hs => (hderiv s (interior_subset hs)).mono interior_subset)
    intro s hs
    apply mul_nonneg (Real.exp_pos _).le
    have m5 := (F.connection s).pxM
      x (hsec s (interior_subset hs)) v
    have hbound := mul_le_mul_of_nonneg_right (hscalar s (interior_subset hs)) (hq s)
    change (F.connection s).e4 x v v ≤ (F.connection s).aF x * q s at m5
    linarith
  have h := hmono ⟨le_rfl, hbt⟩ ⟨hbt, le_rfl⟩ hbt
  simp only [f, sub_self, mul_zero, Real.exp_zero, one_mul] at h
  have hmul := mul_le_mul_of_nonneg_left h (Real.exp_pos (-2 * K * (t - b))).le
  have hcancel : Real.exp (-2 * K * (t - b)) * Real.exp (2 * K * (t - b)) = 1 := by
    rw [← Real.exp_add]
    convert Real.exp_zero using 1
    congr 1
    ring
  rwa [← mul_assoc, hcancel, one_mul] at hmul
theorem pMS
    (F : bY n M J) {b v A L : ℝ} {U : Set M}
    (hA : 1 ≤ A) (hL : 0 < L) (hv : 0 ≤ v) (hJ : Icc b (b + v) ⊆ J)
    (hsec : ∀ s ∈ Icc b (b + v), ∀ x : M, ∀ w z : Qb (𝓡 n) x,
      0 ≤ (F.connection s).jW x w z w z)
    (hscalar : ∀ x ∈ U, ∀ s ∈ Icc b (b + v), (F.connection s).aF x ≤ 8 * L)
    (aed : A * L * v ≤ 1 / 64) :
    ∀ s ∈ Icc b (b + v), ∀ x ∈ U, ∀ w : Qb (𝓡 n) x,
      Real.exp (-1 / 4 : ℝ) * (F.metric b).inner x w w ≤ (F.metric s).inner x w w ∧
        (F.metric s).inner x w w ≤ (F.metric b).inner x w w := by
  intro s hs x hx w
  have hsub : Icc b s ⊆ Icc b (b + v) := Icc_subset_Icc le_rfl hs.2
  have hlocal := pNl F hs.1 (hsub.trans hJ) x
    (fun u hu => hsec u (hsub hu) x) (fun u hu => hscalar x hx u (hsub hu)) w
  have hLv : L * v ≤ 1 / 64 := by
    have h := mul_le_mul_of_nonneg_right hA (mul_nonneg hL.le hv)
    nlinarith
  have hexp : Real.exp (-1 / 4 : ℝ) ≤ Real.exp (-2 * (8 * L) * (s - b)) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (show s - b ≤ v by linarith [hs.2]) hL.le
    nlinarith
  have hnonneg : 0 ≤ (F.metric b).inner x w w := by
    by_cases hw : w = 0
    · simp [hw]
    · exact ((F.metric b).pos x w hw).le
  exact ⟨(mul_le_mul_of_nonneg_right hexp hnonneg).trans hlocal,
    jU0 F hs.1 (hsub.trans hJ)
      (fun u hu => hsec u (hsub hu)) x w⟩
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set MeasureTheory
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.je
theorem xMC {d v A : ℝ} (hd : 0 < d)
    (hv : v ≤ d / 2) (hA : A ≤ 3 * Real.sqrt d) :
    A / (2 * Real.sqrt (d - v)) ≤ 3 / Real.sqrt 2 := by
  have ht : 0 < d - v := by linarith
  have htwo : 0 < Real.sqrt 2 := by positivity
  have yT : Real.sqrt d ≤ Real.sqrt 2 * Real.sqrt (d - v) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by linarith)
  have aek : Real.sqrt 2 * Real.sqrt 2 = 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hmul := mul_le_mul_of_nonneg_right yT htwo.le
  have aJ9 : (Real.sqrt 2 * Real.sqrt (d - v)) * Real.sqrt 2 =
      2 * Real.sqrt (d - v) := by
    calc
      _ = (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt (d - v) := by ring
      _ = _ := by rw [aek]
  rw [aJ9] at hmul
  apply (div_le_iff₀ (by positivity : 0 < 2 * Real.sqrt (d - v))).2
  apply hA.trans
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ htwo).2
  nlinarith
theorem l1o
    (P : b1b.{u} 3)
    {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    [Qo M] [T3Space M] [SecondCountableTopology M] [CompactSpace M]
    {b t c sigma a eta : ℝ} (hbt : b < t) (hc : 0 < c) (oO : 0 < sigma)
    (gIs : sigma ≤ (t - b) / 2) (ha : a = sigma * Real.exp (-5 / c))
    (jh : 0 < eta) (auU : eta < a)
    (F : bY 3 M (Icc b t))
    (hscalar : ∀ s ∈ Icc b t, ∀ y : M, 0 ≤ (F.connection s).aF y)
    (x : M) :
    ∃ _hL : an6 F t (t - b),
      ∃ path : adA F t 0 (t - b - eta),
        path.curve 0 = x ∧ aEx F t 0 (t - b - eta) path ∧
        ag4 F t 0 (t - b - eta) path.curve ≤ 3 * Real.sqrt (t - b) ∧
        ∃ v ∈ Icc a sigma,
          v * (F.connection (b + v)).aF (path.curve (t - b - v)) ≤ c ∧
          (F.connection (b + v)).aF (path.curve (t - b - v)) ≤ c / a ∧
          aat F t x (path.curve (t - b - v)) (t - b - v) ≤
            3 / Real.sqrt 2 := by
  let d := t - b
  have hd : 0 < d := sub_pos.mpr hbt
  have fYx := pNz hc oO
  rw [← ha] at fYx
  have dBJ : 0 < a := fYx.1
  have gIy : a < sigma := fYx.2
  have lKZ : eta < t - b := by linarith
  obtain ⟨hL, path, hstart, hmin, afT⟩ :=
    xMi P hbt jh lKZ F x
  let f : ℝ → ℝ := fun v => aBX F t path.curve (d - v)
  let r : ℝ → ℝ := fun v =>
    (F.connection (b + v)).aF (path.curve (d - v))
  have hfi : Qn f volume eta d := by
    have hi := (path.a1G.comp_sub_left d).symm
    have lB : d - (t - b - eta) = eta := by dsimp [d]; ring
    simpa only [sub_zero, lB] using hi
  have hf : ∀ v ∈ Icc eta d, 0 ≤ f v := by
    intro v hv
    apply pNA path hscalar
    dsimp [d] at hv ⊢
    constructor <;> linarith [hv.1, hv.2]
  have hr (v : ℝ) (hv : v ∈ Icc a sigma) : 0 ≤ r v := by
    apply hscalar
    constructor <;> linarith [hv.1, hv.2]
  have hsc : ∀ v ∈ Icc a sigma, Real.sqrt (d / 2) * r v ≤ f v := by
    intro v hv
    have lB : t - (d - v) = b + v := by dsimp [d]; ring
    have yT : Real.sqrt (d / 2) ≤ Real.sqrt (d - v) :=
      Real.sqrt_le_sqrt (by dsimp [d]; linarith [hv.2])
    let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
      ⟨(F.metric (b + v)).toRiemannianMetric⟩
    have aOh : 0 ≤ (F.metric (b + v)).inner (path.curve (d - v))
        (jV (n := 3) path.curve (d - v))
        (jV (n := 3) path.curve (d - v)) := by
      change 0 ≤ inner ℝ (jV (n := 3) path.curve (d - v))
        (jV (n := 3) path.curve (d - v))
      exact real_inner_self_nonneg
    have fO := mul_le_mul_of_nonneg_right yT (hr v hv)
    have kJ := mul_nonneg (Real.sqrt_nonneg (d - v)) aOh
    dsimp [f, aBX]
    rw [lB]
    dsimp [r] at fO
    nlinarith
  have j4 : (∫ v in eta..d, f v) ≤ 3 * Real.sqrt d := by
    change (∫ v in eta..d, aBX F t path.curve (d - v)) ≤ _
    rw [intervalIntegral.integral_comp_sub_left, sub_self]
    exact afT
  obtain ⟨v, hv, fnF⟩ := xMD hc oO gIs ha
    auU f r hfi hf hsc j4
  have lX : 0 < d - v := by dsimp [d]; linarith [hv.2]
  have pNB : d - v ≤ t - b - eta := by dsimp [d]; linarith [hv.1]
  have l1P : d - v ≤ t - b := by dsimp [d]; linarith [hv.1]
  let pNC := jU9 path lX pNB
  have xME : ag4 F t 0 (d - v) pNC.curve ≤
      3 * Real.sqrt d :=
    (pNy path lX pNB hscalar).trans afT
  have dEF := Proofs.M09.cve hL lX l1P pNC hstart rfl
  refine ⟨hL, path, hstart, hmin, afT, v, hv, fnF, ?_, ?_⟩
  · apply (le_div_iff₀ dBJ).2
    simpa only [mul_comm] using
      (mul_le_mul_of_nonneg_right hv.1 (hr v hv)).trans fnF
  · exact dEF.trans (xMC hd
      (hv.2.trans gIs) xME)
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set MeasureTheory
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.je
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J}
private theorem l1T (T : ℝ) (alpha : ℝ → M) :
    Proofs.M09.aM7 F T alpha = M08.axb F T alpha := rfl
theorem jU5
    (jo : kD.{u}) (T d : ℝ) (hd : 0 < d)
    (ko : Icc (T - d) T ⊆ J) (alpha : ℝ → M) {U : Set ℝ}
    (hU : IsOpen U) (hI : Icc 0 (Real.sqrt d) ⊆ U)
    (aal : Qg (𝓘(ℝ, ℝ)) (𝓡 n) ∞ alpha U) :
    Qn (Proofs.M09.aM7 F T alpha) volume 0 (Real.sqrt d) := by
  apply M08.l1U F jo T (Real.sqrt_nonneg d)
    hU hI alpha aal
  intro s hs
  apply ko
  have aek : s ^ 2 ≤ d := by
    simpa only [Real.sq_sqrt hd.le] using
      (sq_le_sq₀ hs.1 (Real.sqrt_nonneg d)).2 hs.2
  constructor <;> nlinarith [sq_nonneg s]
theorem xMg
    (jo : kD.{u}) (T d : ℝ) (hd : 0 < d)
    (ko : Icc (T - d) T ⊆ J) (alpha : ℝ → M) {U : Set ℝ}
    (hU : IsOpen U) (hI : Icc 0 (Real.sqrt d) ⊆ U)
    (aal : Qg (𝓘(ℝ, ℝ)) (𝓡 n) ∞ alpha U) :
    ∃ path : adA F T 0 d,
      path.curve = (fun tau => alpha (Real.sqrt tau)) ∧
      ag4 F T 0 d path.curve =
        ∫ s in 0..Real.sqrt d, Proofs.M09.aM7 F T alpha s := by
  have hT : T ∈ J := ko ⟨sub_le_self T hd.le, le_rfl⟩
  have htime : ∀ tau ∈ Icc 0 d, T - tau ∈ J := fun tau kB =>
    ko ⟨sub_le_sub_left kB.2 T, sub_le_self T kB.1⟩
  have hcont : Qk alpha (Icc (Real.sqrt 0) (Real.sqrt d)) := by
    simpa only [Real.sqrt_zero] using aal.continuousOn.mono hI
  have hreg : Qg (𝓘(ℝ, ℝ)) (𝓡 n) 1 alpha
      (Ioo (Real.sqrt 0) (Real.sqrt d)) := by
    simpa only [Real.sqrt_zero] using
      (aal.of_le (by simp)).mono (Ioo_subset_Icc_self.trans hI)
  have hint : Qn (M08.axb F T alpha) volume
      (Real.sqrt 0) (Real.sqrt d) := by
    simpa only [Real.sqrt_zero, l1T] using
      jU5 (F := F) jo T d hd ko alpha hU hI aal
  let path := M08.dFj F T 0 d le_rfl hd hT htime alpha hcont hreg hint
  refine ⟨path, rfl, ?_⟩
  simpa only [M08.chR, Real.sqrt_zero, l1T] using
    M08.fnH F T 0 d le_rfl hd hT htime alpha hcont hreg hint
def pNE {T tau theta : ℝ}
    {path : adA F T 0 tau} (R : a1F path)
    (lX : 0 < theta) (hle : theta ≤ tau) :
    a1F (jU9 path lX hle) where
  curve := R.curve
  domain := R.domain
  acq := R.acq
  adn := (Icc_subset_Icc le_rfl (Real.sqrt_le_sqrt hle)).trans R.adn
  smooth := R.smooth
  agrees := fun s hs => R.agrees s ⟨hs.1, hs.2.trans (Real.sqrt_le_sqrt hle)⟩
theorem xMp {T tau theta : ℝ}
    {path : adA F T 0 tau} (R : a1F path)
    (lX : 0 < theta) (hle : theta ≤ tau) :
    (∫ s in 0..Real.sqrt theta, Proofs.M09.aM7 F T R.curve s) =
      ag4 F T 0 theta (jU9 path lX hle).curve := by
  simpa only [M08.chR, Real.sqrt_zero, l1T,
    pNE] using
    M08.idj (pNE R lX hle)
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.je
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
theorem pNZ [T2Space M]
    (h04 : kD.{u}) {T : ℝ} (F : bY 3 M (Icc 0 T))
    (yZ : ∀ t ∈ Icc 0 T, ∀ x, (F.connection t).aaO x)
    {B : ℝ} (hbound : ∀ t ∈ Icc 0 T, ∀ x, (F.connection t).aF x ≤ B)
    (t : ℝ) (ht : t ∈ Icc 0 T) (x : M) :
    2 * (F.connection t).z6 x ≤
      (2 * B) * (F.connection t).aF x := by
  have hD := h04.acO 3 M (F.metric t) (F.connection t)
  have m5 (v : Qb (𝓡 3) x) : 0 ≤ (F.connection t).e4 x v v :=
    ((F.connection t).aH9 hD x
      (yZ t ht x) v).1
  have hscalar : 0 ≤ (F.connection t).aF x :=
    Finset.sum_nonneg (fun _ _ => m5 _)
  have hsq := (F.connection t).dDg hD x m5
  have aj7 := mul_le_mul_of_nonneg_right (hbound t ht x) hscalar
  nlinarith
theorem xNz [T2Space M] [CompactSpace M]
    (h04 : kD.{u}) {T : ℝ} (F : bY 3 M (Icc 0 T))
    (yZ : ∀ t ∈ Icc 0 T, ∀ x, (F.connection t).aaO x)
    {B : ℝ} (hbound : ∀ t ∈ Icc 0 T, ∀ x, (F.connection t).aF x ≤ B)
    (oC : ∀ x, (F.connection 0).aF x ≤ 0) :
    ∀ x t, t ∈ Icc 0 T → (F.connection t).aF x ≤ 0 := by
  apply Poincare.acI.dyL
    (F := fun x t => (F.connection t).aF x)
    (F' := fun x t => (F.connection t).laplacian (F.connection t).aF x +
      2 * (F.connection t).z6 x) (K := 2 * B)
  · exact (h04.azp 3 M (Icc 0 T) F).continuousOn.comp
      (f := fun z : M × ℝ => (z.2, z.1))
      (continuous_snd.prodMk continuous_fst).continuousOn (fun z hz => ⟨hz.2, hz.1⟩)
  · intro x t ht
    exact h04.ay4 3 M (Icc 0 T) F t ⟨ht.1.le, ht.2⟩ x
  · intro x t ht _ hmax
    have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
    have ab7 := (F.connection t).laplacian_nonpos_of_isLocalMax
      (Poincare.bY.ad8.fTC h04 _ F t ht')
      (Filter.Eventually.of_forall hmax)
    linarith [pNZ h04 F yZ hbound t ht' x]
  · exact oC
theorem xNA [T2Space M]
    (h04 : kD.{u}) {T : ℝ} (F : bY 3 M (Icc 0 T))
    {O : M} (S : bY.bd4 F O)
    (kZ : ∀ r : ℝ, Qm {x | S.toFun x ≤ r})
    (yZ : ∀ t ∈ Icc 0 T, ∀ x, (F.connection t).aaO x)
    {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ t ∈ Icc 0 T, ∀ x, (F.connection t).aF x ≤ B)
    (oC : ∀ x, (F.connection 0).aF x ≤ 0) :
    ∀ x t, t ∈ Icc 0 T → (F.connection t).aF x ≤ 0 := by
  apply S.phN kZ
    (u := fun x t => (F.connection t).aF x)
    (du := fun x t => (F.connection t).laplacian (F.connection t).aF x +
      2 * (F.connection t).z6 x) (C := 2 * B) (B := B)
    (by positivity) Subset.rfl
  · exact (h04.azp 3 M (Icc 0 T) F).continuousOn.comp
      (f := fun z : M × ℝ => (z.2, z.1))
      (continuous_snd.prodMk continuous_fst).continuousOn (fun z hz => ⟨hz.2, hz.1⟩)
  · intro t ht
    exact Poincare.bY.ad8.fTC h04 _ F t ht
  · intro x t ht
    exact h04.ay4 3 M (Icc 0 T) F t ⟨ht.1.le, ht.2⟩ x
  · intro x t ht
    exact hbound t ht x
  · intro x t ht
    simpa only [add_sub_cancel_left] using
      pNZ h04 F yZ hbound t ⟨ht.1.le, ht.2⟩ x
  · exact oC
theorem xNu
    [T3Space M] [SecondCountableTopology M] [Qo M]
    (h04 : kD.{u}) (F : bY 3 M (Iic 0)) (O : M)
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    (a K : ℝ) (ha : a < 0) (hK : 0 ≤ K)
    (hbound : ∀ t ∈ Icc (a - 1) 0, ∀ x, (F.connection t).iQ x ≤ K)
    (hflat : ∀ x, (F.connection a).iQ x = 0) :
    ∀ t ∈ Icc a 0, ∀ x, (F.connection t).iQ x = 0 := by
  classical
  have hshift : (fun t : ℝ => t + a) '' Icc 0 (-a) ⊆ Iic 0 := by
    rintro _ ⟨t, ht, rfl⟩
    change t + a ≤ 0
    linarith [ht.2]
  have hne : (Icc 0 (-a)).Nontrivial := by
    refine ⟨0, ⟨le_rfl, by linarith⟩, -a, ⟨by linarith, le_rfl⟩, ?_⟩
    linarith
  let G := F.translate a hshift ordConnected_Icc hne
  have hzero : (0 : ℝ) ∈ Icc 0 (-a) := ⟨le_rfl, by linarith⟩
  have kq (s : ℝ) (hs : s ∈ Icc 0 (-a)) (x : M) :
      (G.connection s).iQ x ≤ K :=
    hbound (s + a) (by constructor <;> linarith [hs.1, hs.2]) x
  have cgg (s : ℝ) (hs : s ∈ Icc 0 (-a)) (x : M) :
      (G.connection s).aaO x :=
    yZ (s + a) (by linarith [hs.2]) x
  have eNf (s : ℝ) (hs : s ∈ Icc 0 (-a)) (x : M) :
      (G.connection s).aF x ≤ (3 : ℝ) ^ 2 * K :=
    (le_abs_self _).trans (((G.connection s).bkD x).trans
      (mul_le_mul_of_nonneg_left (kq s hs x) (sq_nonneg _)))
  have oC (x : M) : (G.connection 0).aF x ≤ 0 := by
    have h := (F.connection a).bkD x
    rw [hflat x, mul_zero] at h
    change (F.connection (0 + a)).aF x ≤ 0
    exact (congrArg (fun s => (F.connection s).aF x ≤ 0) (zero_add a)).mpr
      ((le_abs_self _).trans h)
  have hscalar : ∀ x s, s ∈ Icc 0 (-a) → (G.connection s).aF x ≤ 0 := by
    by_cases hc : Qm (univ : Set M)
    · let : CompactSpace M := ⟨hc⟩
      exact xNz h04 G cgg eNf oC
    · let : NoncompactSpace M := ⟨hc⟩
      obtain ⟨D, _, hderiv⟩ := F.ioz h04
        (a := a - 1) (b := 0) (δ := 1) (K := K)
        (by linarith) (fun _ ht => ht.2) (by norm_num)
        (hcomplete (a - 1) (by linarith)) hbound 1
      let K₁ := max K (3 * D)
      have hK₁ : 0 ≤ K₁ := hK.trans (le_max_left _ _)
      have cg7 : ∀ s ∈ Icc 0 (-a), ∀ x (v w z : Qb (𝓡 3) x),
          |(G.connection s).j7 (G.connection s).v9
            x ![v, w, z]| ≤ K₁ * (G.metric s).cV x v *
              (G.metric s).cV x w * (G.metric s).cV x z := by
        intro s hs x v w z
        apply ((G.connection s).fkb
          (h04.acO 3 M (G.metric s) (G.connection s)) x v w z).trans
        have hd : (G.connection s).aah 1 x ≤ D :=
          hderiv (s + a) (by constructor <;> linarith [hs.1, hs.2]) x
        have hnorm (v : Qb (𝓡 3) x) : 0 ≤ (G.metric s).cV x v :=
          Real.sqrt_nonneg _
        have hcoeff : (3 : ℝ) * (G.connection s).aah 1 x ≤ K₁ :=
          (mul_le_mul_of_nonneg_left hd (by norm_num)).trans (le_max_right _ _)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcoeff (hnorm v)) (hnorm w)) (hnorm z)
      obtain ⟨_, _, hS⟩ := G.phC
        0 (-a) K₁ hzero
        (fun s hs => by simpa only [sub_zero, abs_of_nonneg hs.1] using hs.2)
        (fun s hs => hcomplete (s + a) (by linarith [hs.2])) hK₁
        (fun s hs x => (kq s hs x).trans (le_max_left _ _)) cg7
      obtain ⟨S, _, kZ⟩ := hS O
      exact xNA h04 G S kZ cgg
        (by positivity) eNf oC
  have xNB (s : ℝ) (hs : s ∈ Icc 0 (-a)) (x : M) :
      (G.connection s).iQ x = 0 := by
    apply le_antisymm
    · exact ((G.connection s).b1X
        (h04.acO 3 M (G.metric s) (G.connection s)) x (cgg s hs x)).trans
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hscalar x s hs))
    · exact Real.sqrt_nonneg _
  intro t ht x
  have hs : t - a ∈ Icc 0 (-a) := by constructor <;> linarith [ht.1, ht.2]
  have h := xNB (t - a) hs x
  change (F.connection (t - a + a)).iQ x = 0 at h
  exact (congrArg (fun s => (F.connection s).iQ x = 0)
    (sub_add_cancel t a)).mp h
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.je
private local instance {J : Set ℝ} (L : akC.{u} J) :
    Qc L.carrier.carrier := L.carrier.topologicalSpace
private local instance {J : Set ℝ} (L : akC.{u} J) :
    Qd (Qa ℝ (Fin 3)) L.carrier.carrier := L.carrier.chartedSpace
private local instance {J : Set ℝ} (L : akC.{u} J) :
    Qe (𝓡 3) ∞ L.carrier.carrier := L.carrier.isManifold
private local instance {J : Set ℝ} (L : akC.{u} J) :
    T3Space L.carrier.carrier := L.carrier.t3Space
theorem chS {H : ℝ≥0∞} (hfinite : H ≠ ⊤) :
    acV H = Ioc (-H.toReal) 0 := by
  ext t
  constructor
  · rintro ⟨ht, hH⟩
    have h := (ENNReal.ofReal_lt_iff_lt_toReal (neg_nonneg.mpr ht) hfinite).mp hH
    exact ⟨by linarith, ht⟩
  · rintro ⟨hH, ht⟩
    exact ⟨ht, (ENNReal.ofReal_lt_iff_lt_toReal (neg_nonneg.mpr ht) hfinite).mpr
      (by linarith)⟩
theorem ecM {H : ℝ≥0∞} (hH : 0 < H) (hfinite : H ≠ ⊤) :
    0 < H.toReal := ENNReal.toReal_pos hH.ne' hfinite
theorem pNL {H : ℝ≥0∞} (hfinite : H ≠ ⊤) :
    interior (acV H) = Ioo (-H.toReal) 0 := by
  rw [chS hfinite, interior_Ioc]
def pNO {H : ℝ≥0∞} (hH : 0 < H) (hfinite : H ≠ ⊤)
    (L : akC.{u} (acV H)) :
    bY 3 L.carrier.carrier (Ioo (-H.toReal) 0) :=
  Poincare.Geometry.bY.ad8.asr L.flow
    (by rw [chS hfinite]; exact Ioo_subset_Ioc_self)
    ordConnected_Ioo (by
      have hT := ecM hH hfinite
      exact ⟨-3 * H.toReal / 4, ⟨by linarith, by linarith⟩,
        -H.toReal / 4, ⟨by linarith, by linarith⟩, by linarith⟩)
theorem xMS (h04 : kD.{u})
    {J : Set ℝ} (L : akC.{u} J) (t : ℝ) (ht : t ∈ J)
    (x : L.carrier.carrier) : 0 ≤ (L.flow.connection t).aF x :=
  ((L.flow.connection t).eay
    (h04.acO 3 L.carrier.carrier (L.flow.metric t) (L.flow.connection t))
    x (L.au2 t ht x)).1
theorem jVb (h04 : kD.{u})
    {J : Set ℝ} (L : akC.{u} J) (t : ℝ) (ht : t ∈ J)
    (x : L.carrier.carrier) (v : Qb (𝓡 3) x) :
    0 ≤ (L.flow.connection t).e4 x v v ∧
      (L.flow.connection t).e4 x v v ≤
        (L.flow.connection t).aF x * (L.flow.metric t).inner x v v :=
  (L.flow.connection t).aH9
    (h04.acO 3 L.carrier.carrier (L.flow.metric t) (L.flow.connection t))
    x (L.au2 t ht x) v
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.je
theorem xNs
    {F : uO.{u}} {C : l5.{u}}
    {origin scale : ℝ} {I : Set ℝ} {U : Set C.carrier}
    (e : abI F C origin scale I U) (hU : IsOpen U)
    (h0 : 0 ∈ I) (g : RiemannianMetric 3 C.carrier)
    (o x : C.carrier) (p : F.point) (hp : e.aaF 0 h0 o = p)
    {r : ℝ} (hx : x ∈ g.ball o r) (hsource : g.ball o r ⊆ U)
    (hbound : ∀ y ∈ g.ball o r, ∀ v : Qb (𝓡 3) y,
      e.abL 0 h0 y v v ≤ 2 * g.inner y v v) :
    ∃ y ∈ (F.metric p.1).ball p.2 (2 * r / Real.sqrt scale),
      e.aaF 0 h0 x = (⟨p.1, y⟩ : F.point) := by
  subst p
  let f := e.fVa hU 0 h0
  let h := F.metric (origin + 0 / scale)
  have hC : 0 < 2 / Real.sqrt scale := div_pos two_pos (Real.sqrt_pos.mpr e.iO)
  have himage := g.evj h f o hC hsource
    (fun y hy => ((e.aa6 0 h0 y hy).contMDiffAt
      (hU.mem_nhds hy)).of_le (by simp))
    (fun y hy v => xNk g h v
      (mfderiv (𝓡 3) (𝓡 3) (e.forward 0 h0) y v) e.iO (hbound y hy v))
  refine ⟨e.forward 0 h0 x, ?_, rfl⟩
  have hmem := himage ⟨x, hx, rfl⟩
  have hr : (2 / Real.sqrt scale) * r = 2 * r / Real.sqrt scale := by ring
  change h.edist (e.forward 0 h0 o) (e.forward 0 h0 x) < _ at hmem ⊢
  simpa only [hr] using hmem
section Convergence
variable {S : aew.{u}} {J : Set ℝ}
  (C : ab9 S J)
private local instance : Qc C.limit.carrier.carrier :=
  C.limit.carrier.topologicalSpace
private local instance : Qd (Qa ℝ (Fin 3)) C.limit.carrier.carrier :=
  C.limit.carrier.chartedSpace
private local instance : Qe (𝓡 3) ∞ C.limit.carrier.carrier := C.limit.carrier.isManifold
end Convergence
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aKp
theorem lVZ
    {F : kW.{u}} {C : l5.{u}}
    {origin scale : ℝ} {I : Set ℝ} (U : TopologicalSpace.Opens C.carrier)
    (e : rJ F C origin scale I U)
    (hcompact : Qm (U : Set C.carrier))
    (hconnected : IsConnected (U : Set C.carrier))
    (s : ℝ) (hs : s ∈ I) (g : RiemannianMetric 3 U) (D : aO g)
    (d7 : ∀ y : U, ∀ v w : Qb (𝓡 3) y,
      g.inner y v w = (F.metric (origin + s / scale)).inner (e.forward s hs y.val)
        (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward s hs z.val) y v)
        (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward s hs z.val) y w))
    (x : U) :
    (∀ y : U, ∀ v w : Qb (𝓡 3) y,
      aO.afl g y v w → 0 < D.oH y v w) ↔
    auT F (origin + s / scale) (e.forward s hs x.val) := by
  have hf : Ql (𝓡 3) (𝓡 3) ∞ (fun y : U => e.forward s hs y.val) := by
    intro y
    exact ((e.aa6 s hs y.val y.property).contMDiffAt
      (U.isOpen.mem_nhds y.property)).comp y (contMDiff_subtype_val (n := ∞) y)
  have hpoint (y : U) := Proofs.wI.fWZ D
    (F.connection (origin + s / scale)) isOpen_univ hf.contMDiffOn
    (fun z _hz => d7 z) (mem_univ y)
  have himage := je.dUF e U.isOpen hcompact hconnected
    s hs x.property
  constructor
  · intro hpos y hy
    obtain ⟨z, hz, rfl⟩ := himage.symm ▸ hy
    exact (hpoint ⟨z, hz⟩).mp (hpos ⟨z, hz⟩)
  · intro hpos y
    apply (hpoint y).mpr
    apply hpos _
    rw [← himage]
    exact mem_image_of_mem _ y.property
end PoincareMT.aKp
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.aKp
open PoincareMT.M04 Proofs.wI
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [CompactSpace M] {J : Set ℝ}
theorem xne (F : bY 3 M J)
    {t : ℝ} (ht : t ∈ J)
    (hpos : ∀ x : M, ∀ u v : Qb (𝓡 3) x,
      aO.afl (F.metric t) x u v →
        0 < (F.connection t).oH x u v) :
    ∀ᶠ s in 𝓝[J] t, ∀ x : M, ∀ u v : Qb (𝓡 3) x,
      aO.afl (F.metric s) x u v →
        0 < (F.connection s).oH x u v := by
  obtain ⟨c, hc, hmin⟩ := gHf F ht isClosed_univ
    (fun x _ => hpos x)
  obtain ⟨P⟩ := iuY F
  let q : ℝ × P.carrier → ℝ := fun p =>
    (F.connection p.1).jW (P.point p.2) (P.left p.2) (P.right p.2)
      (P.left p.2) (P.right p.2) /
      aj1 (F.metric p.1) (P.point p.2) (P.left p.2) (P.right p.2)
  have acN (s : ℝ) (z : P.carrier) :
      0 < aj1 (F.metric s) (P.point z) (P.left z) (P.right z) :=
    cAr (F.metric s) _ _ _ (P.independent z)
  have hq (z : P.carrier) : c ≤ q (t, z) :=
    (le_div_iff₀ (acN t z)).mpr (hmin _ (mem_univ _) _ _)
  have hprod : ∀ᶠ p : ℝ × P.carrier in (𝓝[J] t) ×ˢ 𝓝ˢ (univ : Set P.carrier),
      c / 2 < q p := by
    apply isCompact_univ.mem_prod_nhdsSet_of_forall
    intro z _
    have iJ := (P.gHh (t, z) ⟨ht, mem_univ z⟩).eventually
      (Ioi_mem_nhds ((half_lt_self hc).trans_le (hq z)))
    simp only [nhdsWithin_prod_eq, nhdsWithin_univ] at iJ
    convert! iJ using 1
  have iJ : ∀ᶠ s in 𝓝[J] t, ∀ z : P.carrier, c / 2 < q (s, z) :=
    hprod.curry.mono (fun _ hs z => hs.self_of_nhdsSet z (mem_univ z))
  filter_upwards [iJ] with s hs x u v huv
  have h := P.complete s (c / 2) (fun z =>
    (le_div_iff₀ (acN s z)).mp (hs z).le) x u v
  have hcuv : c / 2 ≤ (F.connection s).jW x u v u v := by
    simpa [aj1, huv.1, huv.2.1, huv.2.2] using h
  have kq := (half_pos hc).trans_le hcuv
  simpa [aO.oH, huv.1, huv.2.1, huv.2.2] using kq
theorem xnf [T2Space M] [SecondCountableTopology M]
    (F : bY 3 M J) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) (hst : s ≤ t)
    (hpos : ∀ x : M, ∀ u v : Qb (𝓡 3) x,
      aO.afl (F.metric s) x u v →
        0 < (F.connection s).oH x u v) :
    ∀ x : M, ∀ u v : Qb (𝓡 3) x,
      aO.afl (F.metric t) x u v →
        0 < (F.connection t).oH x u v := by
  rcases lt_or_eq_of_le hst with hst | rfl
  · obtain ⟨c, hc, hmin⟩ := gHf F hs isClosed_univ
      (fun x _ => hpos x)
    have hbound := jST F hst hc.le
      (F.interval.out hs ht) isOpen_univ isClosed_univ hmin t ⟨hst.le, le_rfl⟩
    intro x u v huv
    have hcuv : c ≤ (F.connection t).jW x u v u v := by
      simpa [aj1, huv.1, huv.2.1, huv.2.2] using hbound x (mem_univ x) u v
    have kq := hc.trans_le hcuv
    simpa [aO.oH, huv.1, huv.2.1, huv.2.2] using kq
  · exact hpos
theorem pEM {a b t : ℝ}
    (F : bY 3 M (Icc a b)) (hat : a < t) (htb : t ≤ b)
    (hpos : ∀ x : M, ∀ u v : Qb (𝓡 3) x,
      aO.afl (F.metric t) x u v →
        0 < (F.connection t).oH x u v) :
    ∃ s ∈ Ioo a t, ∀ x : M, ∀ u v : Qb (𝓡 3) x,
      aO.afl (F.metric s) x u v →
        0 < (F.connection s).oH x u v := by
  have iJ := xne F ⟨hat.le, htb⟩ hpos
  have hdom : Icc a b ∈ 𝓝[<] t := by
    filter_upwards [Ioo_mem_nhdsLT hat] with s hs
    exact ⟨hs.1.le, hs.2.le.trans htb⟩
  have bpW := iJ.filter_mono (nhdsWithin_le_of_mem hdom)
  obtain ⟨s, hs, hsp⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT hat) bpW).exists
  exact ⟨s, hs, hsp⟩
end PoincareMT.aKp
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aKp
open PoincareMT.bfX
open Poincare.Geometry.avP.Operator
open PoincareMT.M04
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [T2Space M] {g : RiemannianMetric 3 M}
local instance (x : M) : FiniteDimensional ℝ (Qb (𝓡 3) x) :=
  VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin 3))
    (Qb (𝓡 3) : M → Type _) x
omit [T2Space M] in
private theorem pEZ (x : M) (v : TangentSpace (𝓡 3) x)
    (hv : g.inner x v v = 1) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∃ b : OrthonormalBasis (Fin 3) ℝ (TangentSpace (𝓡 3) x), b 0 = v := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hnorm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := (real_inner_self_eq_norm_sq v).symm.trans hv
    nlinarith [norm_nonneg v]
  have hon : Orthonormal ℝ
      (({0} : Set (Fin 3)).domRestrict (fun _ : Fin 3 => v)) := by
    let : Subsingleton ↥({0} : Set (Fin 3)) := Set.subsingleton_singleton.coe_sort
    exact ⟨fun _ => hnorm, Subsingleton.pairwise⟩
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 3) x) = 3 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3
    exact finrank_euclideanSpace_fin
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (𝕜 := ℝ) (E := TangentSpace (𝓡 3) x) (ι := Fin 3)
    (v := fun _ => v) (s := {0}) (by simpa using hdim) hon
  exact ⟨b, hb 0 (mem_singleton 0)⟩
omit [T2Space M] in
private theorem xof (D : aO g)
    (hD : D.adt) (x : M) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let A := aei.a7F.symm (D.a4s hD x)
    ∀ v w : TangentSpace (𝓡 3) x,
      D.bed x ![v, w] = inner ℝ v (A w) := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  dsimp only
  intro v w
  have h := congrArg (fun T : aei (TangentSpace (𝓡 3) x) 2 => T ![v, w])
    (aei.a7F.apply_symm_apply (D.a4s hD x))
  simpa only [aei.fHj, aei.hN7,
    D.cJR, ContinuousLinearMap.coe_coe] using h.symm
omit [T2Space M] in
theorem pEQ (D : aO g)
    (hD : D.adt) (x : M) (c : ℝ) :
    (letI : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      D.a4s hD x ∈ a1Q c) ↔
    (∀ v : TangentSpace (𝓡 3) x, g.inner x v v = 1 →
      0 ≤ D.bed x ![v, v]) ∧
    ∀ v w : TangentSpace (𝓡 3) x,
      g.inner x v v = 1 → g.inner x w w = 1 →
      D.bed x ![v, v] ≤
        c * D.bed x ![w, w] := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let A := aei.a7F.symm (D.a4s hD x)
  have heval := xof D hD x
  have hunit (v : TangentSpace (𝓡 3) x) : g.inner x v v = 1 ↔ ‖v‖ = 1 := by
    change inner ℝ v v = 1 ↔ ‖v‖ = 1
    rw [real_inner_self_eq_norm_sq]
    constructor
    · intro h
      nlinarith [norm_nonneg v]
    · intro h
      rw [h]
      norm_num
  have hsym : A.toLinearMap.IsSymmetric := by
    intro v w
    simp only [ContinuousLinearMap.coe_coe]
    rw [real_inner_comm w (A v)]
    change inner ℝ w (A v) = inner ℝ v (A w)
    rw [← heval, ← heval, D.pE0 hD]
  change A.toLinearMap.IsSymmetric ∧ _ ↔ _
  constructor
  · intro h
    refine ⟨fun v hv => ?_, fun v w hv hw => ?_⟩
    · rw [heval]
      exact h.2.1 v ((hunit v).mp hv)
    · rw [heval, heval]
      exact h.2.2 v w ((hunit v).mp hv) ((hunit w).mp hw)
  · rintro ⟨hnonneg, hratio⟩
    refine ⟨hsym, fun v hv => ?_, fun v w hv hw => ?_⟩
    · rw [← heval]
      exact hnonneg v ((hunit v).mpr hv)
    · rw [← heval, ← heval]
      exact hratio v w ((hunit v).mpr hv) ((hunit w).mpr hw)
theorem xnC
    (D : aO g) (hD : D.adt) (x : M) (m : ℝ)
    (hsec : ∀ u v : Qb (𝓡 3) x,
      m * aj1 g x u v ≤ D.jW x u v u v)
    (v : Qb (𝓡 3) x) (hv : g.inner x v v = 1) :
    m ≤ D.bed x ![v, v] := by
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨b, hb⟩ := pEZ x v hv
  have h := hsec (b 1) (b 2)
  have acN : aj1 g x (b 1) (b 2) = 1 := by
    change inner ℝ (b 1) (b 1) * inner ℝ (b 2) (b 2) -
      (inner ℝ (b 1) (b 2)) ^ 2 = 1
    simp [b.inner_eq_ite]
  rw [acN, mul_one] at h
  have heq := D.fW1 hD x b 0 0
  rw [D.cJR] at heq
  change D.bed x ![b 0, b 0] =
    D.jW x (b 1) (b 2) (b 1) (b 2) at heq
  rw [← heq] at h
  simpa only [hb] using h
omit [T2Space M] in
theorem xnD
    (D : aO g) (x : M)
    (hsec : ∀ u v : Qb (𝓡 3) x, 0 ≤ D.jW x u v u v)
    (v : Qb (𝓡 3) x) (hv : g.inner x v v = 1) :
    D.bed x ![v, v] ≤ D.aF x / 2 := by
  have m5 : 0 ≤ D.e4 x v v :=
    Finset.sum_nonneg fun i _ => hsec v (g.orthonormalBasis x i)
  change D.aF x / 2 * g.inner x v v - D.e4 x v v ≤ _
  rw [hv, mul_one]
  exact sub_le_self _ m5
theorem xnF
    (D : aO g) (hD : D.adt) (x : M)
    {c : ℝ} (hc : 1 ≤ c)
    (ab5 : letI : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      D.a4s hD x ∈ a1Q c)
    (v : TangentSpace (𝓡 3) x) (hv : g.inner x v v = 1) :
    D.aF x / (c + 2) ≤ D.e4 x v v := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨b, hb⟩ := pEZ x v hv
  let a : Fin 3 → ℝ := fun i => D.bed x ![b i, b i]
  have hunit (i : Fin 3) : g.inner x (b i) (b i) = 1 := b.inner_eq_one i
  have hratio := ((pEQ D hD x c).mp ab5).2
  have h01 : a 0 ≤ c * a 1 := hratio _ _ (hunit 0) (hunit 1)
  have h02 : a 0 ≤ c * a 2 := hratio _ _ (hunit 0) (hunit 2)
  have hscalar : D.aF x = 2 * (a 0 + a 1 + a 2) := by
    have htrace := D.fW2 hD x b
    have heq (i : Fin 3) : a i = bxm
        (fun i j k l => D.jW x (b i) (b j) (b k) (b l)) i i := by
      exact (D.cJR hD x _).symm.trans
        (D.fW1 hD x b i i)
    simpa only [gll, Matrix.trace, Matrix.diag_apply,
      Fin.sum_univ_three, ← heq] using htrace
  have m5 : D.e4 x v v = a 1 + a 2 := by
    have heval : a 0 = D.aF x / 2 - D.e4 x v v := by
      change D.aF x / 2 * g.inner x (b 0) (b 0) -
        D.e4 x (b 0) (b 0) = _
      rw [hb, hv, mul_one]
    linarith only [hscalar, heval]
  apply (div_le_iff₀ (by linarith : 0 < c + 2)).mpr
  rw [hscalar, m5]
  nlinarith only [h01, h02]
end PoincareMT.aKp
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
universe u
namespace PoincareMT
theorem apl.restrict
    {F : kW.{u}} {I J : Set ℝ} {r : ℝ}
    (h : apl F I r) (hJI : J ⊆ I) :
    apl F J r := by
  intro t ht
  exact h t (hJI ht)
theorem apl.mono_radius
    {F : kW.{u}} {J : Set ℝ} {r iwb : ℝ}
    (h : apl F J r) (hr : 0 < iwb) (hle : iwb ≤ r) :
    apl F J iwb := by
  have hr' : 0 < r := hr.trans_le hle
  have hinv : r⁻¹ ≤ iwb⁻¹ := (inv_le_inv₀ hr' hr).2 hle
  have hpow : r⁻¹ ^ 2 ≤ iwb⁻¹ ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.mpr hr'.le) hinv 2
  intro t ht htF x hscalar
  exact h t ht htF x (hpow.trans hscalar)
theorem apF.jSP
    {K : agd} {p : afC K}
    {F : kW.{u}} {O : adG F}
    (h : apF p F O) {nO : ℝ} (hr : 0 < nO)
    (hle : nO ≤ p.r (Fin.last p.i)) :
    apl F (abg O ∩ cu7 p) nO := by
  intro t ht htF x hscalar
  obtain ⟨j, hj⟩ := Proofs.wI.pIr p.i ht.2
  have bIF : j.val ≤ p.i := Nat.le_of_lt_succ j.isLt
  have hrj : nO ≤ p.r j :=
    hle.trans (p.che (show j.val ≤ (Fin.last p.i).val from bIF))
  exact (h.canonical j bIF).mono_radius hr hrj t ⟨ht.1, hj⟩ htF x hscalar
theorem adG.fXE
    {F : kW.{u}} {cJX dqE : adG F}
    (hH : cJX.H ≤ dqE.H) :
    abg cJX ⊆ abg dqE := by
  intro t ht
  exact ⟨ht.1, ht.2.trans_le hH⟩
def adG.ecp {F : kW.{u}}
    (O : adG F) (H : ℝ) (hH : 0 < H) (hle : H ≤ O.H) :
    adG F where
  H := H
  bMv := hH
  adn := fun _ ht => O.adn ⟨ht.1, ht.2.trans_le hle⟩
  anT := O.anT
theorem apF.cnD
    {K : agd} {p : afC K}
    {F : kW.{u}} {cJX dqE : adG F}
    (h : apF p F dqE) (hH : cJX.H ≤ dqE.H) :
    apF p F cJX := by
  have hJ := adG.fXE hH
  exact {
    alW := h.alW
    aZ0 := h.aZ0
    aaX := h.aaX
    C_eq := h.C_eq
    admissible := h.admissible
    amQ := fun t ht => h.amQ t (hJ ht)
    canonical := fun j hj t ht => h.canonical j hj t ⟨hJ ht.1, ht.2⟩
    asd := fun j hj t ht => h.asd j hj t ⟨hJ ht.1, ht.2⟩
    eaY := fun j hj t ht => h.eaY j hj t ⟨hJ ht.1, ht.2⟩
    dD5 := fun j hj t ht => h.dD5 j hj t ⟨hJ ht.1, ht.2⟩
    dD6 := fun j hj t ht => h.dD6 j hj t ⟨hJ ht.1, ht.2⟩
    eaZ := fun j hj t ht => h.eaZ j hj t ⟨hJ ht.1, ht.2⟩ }
theorem aJk.cnD
    {K : agd} {p : afC K}
    {F : kW.{u}} {cJX dqE : adG F}
    {nO bo1 : ℝ} (h : aJk p F dqE nO bo1)
    (hH : cJX.H ≤ dqE.H) :
    aJk p F cJX nO bo1 := by
  have hJ := adG.fXE hH
  exact {
    r_eq := fun t ht => h.r_eq t ⟨hJ ht.1, ht.2⟩
    bcC := fun t ht => h.bcC t ⟨hJ ht.1, ht.2⟩
    h_eq := fun t ht => h.h_eq t ⟨hJ ht.1, ht.2⟩ }
theorem aJk.bwg
    {K : agd} {p : afC K}
    {F : kW.{u}} {O : adG F}
    {nO pIs fm8 : ℝ}
    (h : aJk p F O nO pIs)
    (hle : pIs ≤ fm8) :
    aJk p F O nO fm8 where
  r_eq := h.r_eq
  bcC := fun t ht => (h.bcC t ht).trans hle
  h_eq := h.h_eq
theorem aIo.cnD
    {F : kW.{u}} {cJX dqE : adG F}
    (h : aIo F (abg dqE))
    (hH : cJX.H ≤ dqE.H) :
    aIo F (abg cJX) :=
  aIo.restrict
    (adG.fXE hH) h
theorem bMw.cnD
    {K : agd} {p : afC K}
    {F : kW.{u}} {cJX dqE : adG F}
    (h : bMw p dqE) (hH : cJX.H ≤ dqE.H)
    (hstart : wO p.i < cJX.H) :
    bMw p cJX :=
  ⟨hstart, hH.trans h.2⟩
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
local notation:max D ".laplacian_nonneg_of_isLocalMin" =>
  PoincareMT.aO.eIN D
set_option autoImplicit false
open scoped Manifold ContDiff Bundle ENNReal Topology
open Set Filter
universe u
namespace PoincareMT.je
set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem xtZ
    (P : cnA.{u})
    {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    {T L G : ℝ} (hT : 0 < T) (hL : 0 ≤ L)
    (F : bY 3 M (Icc 0 T)) {C : Set M} (hC : Qm C)
    (eta : ℝ → M → ℝ)
    (jh : Qk (Function.uncurry eta) (Icc 0 T ×ˢ C))
    (a0o : ∀ t ∈ Icc 0 T, ∀ x ∈ C, eta t x ≤ 1)
    (fq : ∀ t ∈ Icc 0 T, ∀ x ∈ C \ interior C, eta t x = 0)
    (hsupport : M04.ffM F.metric F.connection T C eta L G)
    (jG : ∀ t ∈ Icc 0 T, ∀ x ∈ C, -1 ≤ (F.connection t).aF x)
    (z5 : ∀ x ∈ C, 3 / 4 ≤ (F.connection 0).aF x) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ C,
      7 / 4 * eta t x - 1 - 7 / 4 * L * t ≤
        (F.connection t).aF x := by
  let f : ℝ → M → ℝ := fun t x =>
    (F.connection t).aF x + 1 - 7 / 4 * eta t x + 7 / 4 * L * t
  have hR := P.azp M (Icc 0 T) F
  have fmY (t : ℝ) (ht : t ∈ Icc 0 T) :
      Ql (𝓡 3) 𝓘(ℝ, ℝ) ∞ (F.connection t).aF := by
    have sO : Ql (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        (fun x : M => (t, x)) := contMDiff_const.prodMk contMDiff_id
    exact ContMDiffOn.comp_contMDiff (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ).prod (𝓡 3))
      (I'' := 𝓘(ℝ, ℝ)) (f := fun x : M => (t, x))
      (g := fun z : ℝ × M => (F.connection z.1).aF z.2)
      hR sO (fun x => ⟨ht, mem_univ x⟩)
  have hf : Qk (Function.uncurry f) (Icc 0 T ×ˢ C) := by
    exact (((hR.continuousOn.mono (prod_mono Subset.rfl (subset_univ C))).add
      continuousOn_const).sub (continuousOn_const.mul jh)).add
        (continuous_const.mul continuous_fst).continuousOn
  have oC : ∀ x ∈ C, 0 ≤ f 0 x := by
    intro x hx
    have hR0 := z5 x hx
    have he := a0o 0 ⟨le_rfl, hT.le⟩ x hx
    dsimp only [f]
    nlinarith
  have aq1 : ∀ t ∈ Icc 0 T, ∀ x ∈ C \ interior C, 0 ≤ f t x := by
    intro t ht x hx
    have hR0 := jG t ht x hx.1
    have hLt := mul_nonneg hL ht.1
    dsimp only [f]
    rw [fq t ht x hx]
    nlinarith
  have hs : ∀ t ∈ Ioc 0 T, ∀ x ∈ interior C,
      (∀ y ∈ C, f t x ≤ f t y) → f t x < 0 →
      ∀ delta > 0, ∃ psi : ℝ → ℝ, ∃ v : ℝ,
        psi t = f t x ∧
        (∀ᶠ s in 𝓝[Icc 0 t] t, f s x ≤ psi s) ∧
        HasDerivWithinAt psi v (Icc 0 t) t ∧ -0 * f t x - delta ≤ v := by
    intro t ht x hx hmin hneg delta hdelta
    have htT : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
    have hxC : x ∈ C := interior_subset hx
    have aqp : 0 < eta t x := by
      have hR0 := jG t htT x hxC
      have hLt := mul_nonneg hL ht.1.le
      dsimp only [f] at hneg
      nlinarith
    obtain ⟨e, ed, U, hU, hxU, he, heq, ibK, ibL, hed, _, jy9⟩ :=
      hsupport t ht x hx aqp (delta / (7 / 4)) (by positivity)
    have hlocal : IsLocalMin
        (fun y => (F.connection t).aF y - 7 / 4 * e t y) x := by
      filter_upwards [ibK, isOpen_interior.mem_nhds hx] with y hey hy
      have hxy := hmin y (interior_subset hy)
      dsimp only [f] at hxy
      rw [heq]
      linarith
    have hsmooth : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞
        (fun y => (F.connection t).aF y - 7 / 4 * e t y) x :=
      (fmY t htT x).sub (contMDiffAt_const.mul
        (he.contMDiffAt (hU.mem_nhds hxU)))
    have bgJ := (F.connection t).laplacian_nonneg_of_isLocalMin hsmooth hlocal
    have xt1 : Qg (𝓡 3) 𝓘(ℝ, ℝ) ∞
        (fun y => (7 / 4 : ℝ) * e t y) U := contMDiffOn_const.mul he
    rw [M04.ljG (F.connection t) hU
      (fmY t htT).contMDiffOn xt1 hxU,
      (F.connection t).beZ] at bgJ
    let v := (F.connection t).laplacian (F.connection t).aF x +
      2 * (F.connection t).z6 x - 7 / 4 * ed + 7 / 4 * L
    let psi : ℝ → ℝ := fun s =>
      (F.connection s).aF x + 1 - 7 / 4 * e s x + 7 / 4 * L * s
    refine ⟨psi, v, ?_, ?_, ?_, ?_⟩
    · dsimp only [psi, f]
      rw [heq]
    · filter_upwards [ibL] with s hes
      dsimp only [f, psi]
      linarith
    · have hRd := (P.ay4 M (Icc 0 T) F t htT x).mono
        (show Icc 0 t ⊆ Icc 0 T from fun s hs => ⟨hs.1, hs.2.trans ht.2⟩)
      have htd : Qq (fun s : ℝ => 7 / 4 * L * s)
          (7 / 4 * L) (Icc 0 t) t := by
        simpa only [id_eq, mul_one] using
          (((hasDerivAt_id t).const_mul (7 / 4 * L)).hasDerivWithinAt)
      exact ((hRd.add_const 1).sub (hed.const_mul (7 / 4))).add htd
    · have m5 : 0 ≤ (F.connection t).z6 x :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      dsimp only [v]
      norm_num only [neg_zero, zero_mul, zero_sub]
      linarith
  have akj := M04.fMI
    hC hT f oC aq1 hf hs
  intro t ht x hx
  have h := akj t ht x hx
  dsimp only [f] at h
  linarith
theorem pEw (P : cnA.{u}) :
    lW9.{u} := by
  intro K a hK ha
  obtain ⟨L, G, hL, _, aix⟩ := M04.lik 3 K 1 a hK ha
  let tau : ℝ := min 1 (min (1 / K) (1 / (4 * (L + 1))))
  have kB : 0 < tau := by
    dsimp only [tau]
    exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  refine ⟨tau, kB, min_le_left _ _, ?_⟩
  intro M _ _ _ _ _ T hT F p hcompact hRm jG z5
  let S : ℝ := min T tau
  have hS : 0 < S := lt_min hT kB
  have hST : S ≤ T := min_le_left _ _
  have hSK : S ≤ 1 / K :=
    (min_le_right T tau).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hSJ : Icc 0 S ⊆ Icc 0 T := fun _ hs => ⟨hs.1, hs.2.trans hST⟩
  let F' : bY 3 M (Icc 0 S) := {
    metric := F.metric
    connection := F.connection
    interval := ordConnected_Icc
    nontrivial := ⟨0, ⟨le_rfl, hS.le⟩, S, ⟨hS.le, le_rfl⟩, ne_of_lt hS⟩
    smooth := F.smooth.mono (prod_mono hSJ Subset.rfl)
    equation t ht x v w := (F.equation t (hSJ ht) x v w).mono hSJ
  }
  have h2T : ∀ t ∈ Icc 0 S, ∀ x ∈ (F'.metric 0).ball p a,
      (F'.connection t).iQ x ≤ K :=
    fun t ht x hx => hRm t (hSJ ht) x hx
  have a5s : p ∈ (F'.metric 0).ball p (a / 2) := by
    let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
      ⟨(F'.metric 0).toRiemannianMetric⟩
    change Manifold.riemannianEDist (𝓡 3) p p < ENNReal.ofReal (a / 2)
    rw [Manifold.riemannianEDist_self]
    exact ENNReal.ofReal_pos.mpr (half_pos ha)
  obtain ⟨Rc, _, _, hC, bqH, an1⟩ :=
    M04.liU F' hK ha hS.le hSK p
      hcompact h2T p a5s
  let C : Set M := {x | (F'.metric 0).edist p x ≤ ENNReal.ofReal Rc}
  have daO : C ⊆ (F'.metric 0).ball p a := by
    intro x hx
    exact (bqH hx).trans_le (ENNReal.ofReal_le_ofReal (by linarith : 3 * a / 4 ≤ a))
  have alI : ∀ t ∈ Icc 0 S,
      closure ((F'.metric t).ball p (M04.ffN 3 1 a)) ⊆ C :=
    an1
  obtain ⟨hpC, eta, jh, _, a0o, fq, hcenter, hsupport⟩ :=
    aix M S hS.le hSK F' p C hC alI
      (fun t ht x hx => h2T t ht x (daO hx))
  have acM := xtZ P hS hL F' hC eta jh a0o
    fq hsupport
    (fun t ht x hx => jG t (hSJ ht) x (daO hx))
    (fun x hx => z5 x (daO hx))
  intro t ht
  have htS : t ∈ Icc 0 S := ht
  have hbound := acM t htS p hpC
  rw [hcenter t htS] at hbound
  have jCx : t ≤ 1 / (4 * (L + 1)) :=
    ht.2.trans ((min_le_right T tau).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  have hden : 0 < 4 * (L + 1) := by positivity
  have htime := (le_div_iff₀ hden).mp jCx
  change 7 / 4 * 1 - 1 - 7 / 4 * L * t ≤ (F.connection t).aF p at hbound
  nlinarith [ht.1]
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.Proofs.je
theorem xKJ (P : alX.{u})
    {F : kW.{u}} {t rho r : ℝ} {x : (F.slice t).carrier}
    (ae8 : ajR F t x F.parameters.epsilon F.parameters.C)
    (jD : 0 < rho) (cll : rho ≤ 1 / 200)
    (tW : rho⁻¹ ^ 2 ≤ (F.connection t).aF x)
    (ab5 : aUJ (F.connection t) t)
    (hr : 0 < r) (hscalar : (F.connection t).aF x ≤ 9 * r⁻¹ ^ 2) :
    ENNReal.ofReal (gHP F.parameters.C * r ^ 3) ≤
      m7 (F.metric t) ((F.metric t).ball x r) ∨
    (∃ N : aBD (F.metric t) (F.connection t) F.parameters.C,
      x ∈ N.carrier) ∨
    ∃ N : amn (F.metric t) F.parameters.epsilon, x ∈ N.carrier := by
  cases ae8 with
  | b9 N hx =>
    left
    have dnX : N.b9.connection.aF N.b9.center ≤ 9 * r⁻¹ ^ 2 := by
      rw [N.a9U, hx]
      exact hscalar
    have jg := wI.l1f N.b9 hr dnX
    have z9 := wI.l1g N.b9 hr jg
    rw [hx] at z9
    rw [M15.auP]
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (min_le_left _ _) (pow_nonneg hr.le 3))).trans z9
  | cap N _hEpsilon hC aeS hx =>
    left
    have dny : rho⁻¹ ^ 2 ≤ N.connection.aF x := by
      rw [aeS]
      exact tW
    have cQ : N.ajj x ≤ 1 / 200 :=
      (wI.l1h N hx jD dny).trans cll
    have l1i : aUJ N.connection t := by
      rw [aeS]
      exact ab5
    have dnX : N.connection.aF x ≤ 9 * r⁻¹ ^ 2 := by
      rw [aeS]
      exact hscalar
    have z9 := wI.l1j P.towI N hx
      (le_max_left 1 F.parameters.C) (hC.trans (le_max_right _ _)) hr
      l1i cQ dnX
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (min_le_right _ _) (pow_nonneg hr.le 3))).trans z9
  | component N hx => exact Or.inr (Or.inl ⟨N, hx⟩)
  | round N hx => exact Or.inr (Or.inr ⟨N, hx⟩)
theorem xKK (P : alX.{u})
    {F : kW.{u}} {t rho r : ℝ} {x : (F.slice t).carrier}
    (ae8 : ajR F t x F.parameters.epsilon F.parameters.C)
    (jD : 0 < rho) (cll : rho ≤ 1 / 200)
    (tW : rho⁻¹ ^ 2 ≤ (F.connection t).aF x)
    (ab5 : aUJ (F.connection t) t) (hr : 0 < r)
    (e : rJ F (F.slice t) t 1 (Icc (-r ^ 2) 0)
      ((F.metric t).ball x r))
    (agZ : ∀ hs y, y ∈ (F.metric t).ball x r → HEq (e.forward 0 hs y) y)
    (kq : ∀ s hs y, y ∈ (F.metric t).ball x r →
      (F.connection (t + s / 1)).iQ (e.forward s hs y) ≤ r⁻¹ ^ 2) :
    ENNReal.ofReal (gHP F.parameters.C * r ^ 3) ≤
      m7 (F.metric t) ((F.metric t).ball x r) ∨
    (∃ N : aBD (F.metric t) (F.connection t) F.parameters.C,
      x ∈ N.carrier) ∨
    ∃ N : amn (F.metric t) F.parameters.epsilon, x ∈ N.carrier := by
  have hzero : (0 : ℝ) ∈ Icc (-r ^ 2) 0 := ⟨neg_nonpos.mpr (sq_nonneg r), le_rfl⟩
  have hx : x ∈ (F.metric t).ball x r := by
    let : Bundle.RiemannianBundle (Qb (𝓡 3) : (F.slice t).carrier → Type _) :=
      ⟨(F.metric t).toRiemannianMetric⟩
    change Manifold.riemannianEDist (𝓡 3) x x < ENNReal.ofReal r
    simpa only [Manifold.riemannianEDist_self] using ENNReal.ofReal_pos.mpr hr
  have hpoint : (⟨t + 0 / 1, e.forward 0 hzero x⟩ :
      (s : ℝ) × (F.slice s).carrier) = ⟨t, x⟩ :=
    Sigma.ext (by simp) (agZ hzero x hx)
  have yA := congrArg (fun q : (s : ℝ) × (F.slice s).carrier =>
    (F.connection q.1).iQ q.2) hpoint
  have yP : (F.connection t).iQ x ≤ r⁻¹ ^ 2 :=
    yA ▸ kq 0 hzero x hx
  have hscalar := (le_abs_self _).trans
    (M10.cS3 (F.metric t) (F.connection t) x)
  norm_num only [Nat.cast_ofNat, show (3 : ℝ) ^ 2 = 9 by norm_num] at hscalar
  exact xKJ P ae8 jD cll tW ab5 hr
    (hscalar.trans (mul_le_mul_of_nonneg_left yP (by norm_num)))
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.Proofs.je
open wI
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem xLC
    {F : kW.{u}} {t : ℝ} {hT : t ∈ F.lG}
    [Nonempty (F.slice t).carrier] {i : Fin (F.event t hT).w6}
    {S : anL F.n5} {A eta : ℝ}
    {J : Set ℝ} {U : Set (F.slice t).carrier}
    (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J U)
    (initial : asT F t hT i A)
    (comparison : atT F S A eta e initial.chart)
    (hzero : (0 : ℝ) ∈ J) (hbase : ∀ y ∈ U, HEq (e.forward 0 hzero y) y)
    (hh : 0 < F.parameters.h t) (jh : 0 < eta) (dnW : eta ≤ 1 / 2)
    {x : cZ} (hx : x ∈ F.n5.metric.ball 0 A)
    (v : TangentSpace (𝓡 3) x) :
    let gQ : RiemannianMetric 3 (F.slice t).carrier :=
      M13.ado (F.metric t) ((F.parameters.h t)⁻¹ ^ 2)
        (sq_pos_of_pos (inv_pos.mpr hh))
    gQ.cV (initial.chart x) (mfderiv (𝓡 3) (𝓡 3) initial.chart x v) ≤
        2 * F.n5.metric.cV x v ∧
      F.n5.metric.cV x v ≤
        2 * gQ.cV (initial.chart x) (mfderiv (𝓡 3) (𝓡 3) initial.chart x v) := by
  let gQ : RiemannianMetric 3 (F.slice t).carrier :=
    M13.ado (F.metric t) ((F.parameters.h t)⁻¹ ^ 2)
      (sq_pos_of_pos (inv_pos.mpr hh))
  have himage : initial.chart '' F.n5.metric.ball 0 A = U :=
    comparison.choose_spec.2.2.2.1
  have hU : IsOpen U := himage ▸ (aVT initial).open_target
  have hxU : initial.chart x ∈ U := himage ▸ mem_image_of_mem initial.chart hx
  have hcoeff : a6Z e initial.chart 0 hzero x v v =
      gQ.inner (initial.chart x) (mfderiv (𝓡 3) (𝓡 3) initial.chart x v)
        (mfderiv (𝓡 3) (𝓡 3) initial.chart x v) := by
    rw [ect,
      fXA hU e hzero hbase hxU]
    rfl
  obtain ⟨hl, hu⟩ := fXB e initial.chart comparison jh 0 hzero hx v
  have oq : S.metric 0 = F.n5.metric := S.base.aPW
  rw [oq, hcoeff] at hl hu
  let B := F.n5.metric.inner x v v
  let V := gQ.inner (initial.chart x) (mfderiv (𝓡 3) (𝓡 3) initial.chart x v)
    (mfderiv (𝓡 3) (𝓡 3) initial.chart x v)
  have hB : 0 ≤ B := by
    by_cases hv : v = 0
    · simp [B, hv]
    · exact (F.n5.metric.pos x v hv).le
  have hV : 0 ≤ V := by
    dsimp only [V]
    by_cases hv : mfderiv (𝓡 3) (𝓡 3) initial.chart x v = 0
    · simp [hv]
    · exact (gQ.pos _ _ hv).le
  have j4 : V ≤ 4 * B := by
    change (1 - eta) * B ≤ V at hl
    change V ≤ (1 + eta) * B at hu
    nlinarith [mul_nonneg (show 0 ≤ 1 / 2 - eta by linarith) hB]
  have jG : B ≤ 4 * V := by
    change (1 - eta) * B ≤ V at hl
    nlinarith [mul_nonneg (show 0 ≤ 1 / 2 - eta by linarith) hB]
  change Real.sqrt V ≤ 2 * Real.sqrt B ∧ Real.sqrt B ≤ 2 * Real.sqrt V
  constructor
  · apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [Real.sq_sqrt hB]⟩
  · apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [Real.sq_sqrt hV]⟩
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.Proofs.je
theorem xLy (g0 : k5)
    {A0 aZH : ℝ} (hA0 : 0 < A0) (fJN : 0 < aZH) :
    ∃ k : ℝ, 0 < k ∧ ∀ x ∈ g0.metric.ball 0 A0,
      ∀ r : ℝ, 0 < r → r ≤ aZH →
        ENNReal.ofReal (k * r ^ 3) ≤
          m7 g0.metric (g0.metric.ball x r) := by
  let D := A0 + aZH + 1
  let V := m7 g0.metric (g0.metric.ball 0 1)
  have hD : 0 < D := by dsimp only [D]; positivity
  have bB7 : 0 < V := M15.oOM g0.metric 0 (by norm_num)
  have ecn : V < ⊤ := M15.jAV
    g0.metric 0 1 (M09.bri g0.metric g0.complete 0 1)
  have lZ8 : 0 < V.toReal := ENNReal.toReal_pos bB7.ne' ecn.ne
  let k := V.toReal / D ^ 3
  have hk : 0 < k := div_pos lZ8 (pow_pos hD 3)
  refine ⟨k, hk, ?_⟩
  intro x hx r hr ck0
  have hball : g0.metric.ball 0 1 ⊆ g0.metric.ball x D := by
    intro y hy
    have hx' : g0.metric.edist x 0 < ENNReal.ofReal A0 := by
      let : Bundle.RiemannianBundle (Qb (𝓡 3) : cZ → Type _) :=
        ⟨g0.metric.toRiemannianMetric⟩
      change Manifold.riemannianEDist (𝓡 3) x 0 < ENNReal.ofReal A0
      rw [Manifold.riemannianEDist_comm]
      exact hx
    calc
      g0.metric.edist x y ≤ g0.metric.edist x 0 + g0.metric.edist 0 y :=
        M36.cuN g0.metric x 0 y
      _ < ENNReal.ofReal A0 + ENNReal.ofReal 1 := ENNReal.add_lt_add hx' hy
      _ = ENNReal.ofReal (A0 + 1) := (ENNReal.ofReal_add hA0.le (by norm_num)).symm
      _ ≤ ENNReal.ofReal D := ENNReal.ofReal_le_ofReal (by dsimp only [D]; linarith)
  have z9 : ENNReal.ofReal (k * D ^ 3) ≤
      m7 g0.metric (g0.metric.ball x D) := by
    have hcancel : k * D ^ 3 = V.toReal := div_mul_cancel₀ _ (pow_ne_zero 3 hD.ne')
    rw [hcancel, ENNReal.ofReal_toReal ecn.ne]
    exact measure_mono hball
  exact pME g0.metric g0.connection x hD hr
    (ck0.trans (by dsimp only [D]; linarith only [hA0]))
    (M09.bri g0.metric g0.complete x D)
    (fun y _hy v => M04.c0D g0.connection y
      (g0.bk5 y) v) z9
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff ENNReal
namespace PoincareMT.Proofs.je
theorem xJL
    {M : Type*} [Qc M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    [Qh M] [Qi M] [T3Space M]
    (g : RiemannianMetric 3 M) {Q : ℝ} (hQ : 0 < Q) (x : M) (k r : ℝ)
    (hdensity : ENNReal.ofReal (k * (Real.sqrt Q * r) ^ 3) ≤
      m7 (M13.ado g Q hQ)
        (RiemannianMetric.ball (M13.ado g Q hQ) x (Real.sqrt Q * r))) :
    ENNReal.ofReal (k * r ^ 3) ≤ m7 g (g.ball x r) := by
  have hpow : Q ^ (3 / 2 : ℝ) = (Real.sqrt Q) ^ 3 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hQ,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
    calc
      Q * Real.sqrt Q = (Real.sqrt Q) ^ 2 * Real.sqrt Q := by rw [Real.sq_sqrt hQ.le]
      _ = _ := by ring
  rw [M13.flW, M13.lOp] at hdensity
  simp only [Real.rpow_eq_pow, Nat.cast_ofNat] at hdensity
  rw [hpow, mul_pow, mul_left_comm k,
    ENNReal.ofReal_mul (pow_nonneg (Real.sqrt_nonneg Q) 3)] at hdensity
  exact (ENNReal.mul_le_mul_iff_right
    (a := ENNReal.ofReal ((Real.sqrt Q) ^ 3))
    (ENNReal.ofReal_pos.mpr (pow_pos (Real.sqrt_pos.mpr hQ) 3)).ne'
    ENNReal.ofReal_ne_top).mp hdensity
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
universe u
namespace PoincareMT.je
open Proofs.wI
theorem xIP
    {F : kW.{u}} {G : uO.{u}}
    (H : aG8 G F)
    {C : l5.{u}} {origin scale : ℝ} {I : Set ℝ}
    (U : TopologicalSpace.Opens C.carrier)
    (hcompact : Qm (U : Set C.carrier))
    (hconnected : IsConnected (U : Set C.carrier))
    (e : rJ F C origin scale I U)
    (q : G.alS) (x : (G.box q).carrier.carrier)
    {p : G.point} (hp : p ∈ c2W G ⟨q, x⟩)
    {s : ℝ} (hs : s ∈ I) (lB : p.1 = origin + s / scale)
    (htime : p.1 ∈ G.interval) {z : C.carrier} (hz : z ∈ U)
    (aar : HEq (H.forward p.1 htime p.2) (e.forward s hs z)) :
    ∃ ht : origin + s / scale ∈ (G.box q).interval,
      H.forward (origin + s / scale) (ba0 G q ht)
        ((G.box q).forward (origin + s / scale) ht x) ∈
          e.forward s hs '' (U : Set C.carrier) := by
  obtain ⟨⟨⟨t, ht⟩, y⟩, ⟨_, hy⟩, rfl⟩ := hp
  change t = origin + s / scale at lB
  subst t
  have hxy : x ∈ connectedComponent y := by
    rw [← connectedComponent_eq hy]
    exact mem_connectedComponent
  have hcont := (H.aa6 _ (ba0 G q ht)).continuous.comp
    ((G.box q).aa6 _ ht).continuous
  have xO := hcont.image_connectedComponent_subset y
    (mem_image_of_mem (H.forward _ (ba0 G q ht) ∘
      (G.box q).forward _ ht) hxy)
  change H.forward _ (ba0 G q ht) ((G.box q).forward _ ht x) ∈
    connectedComponent (H.forward _ (ba0 G q ht)
      ((G.box q).forward _ ht y)) at xO
  have heq : H.forward _ (ba0 G q ht) ((G.box q).forward _ ht y) =
      e.forward s hs z := eq_of_heq aar
  rw [heq, ← dUF e U.isOpen hcompact hconnected s hs hz] at xO
  exact ⟨ht, xO⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
open Proofs.wI Proofs.M12
theorem pLT
    {F : kW.{u}} {W : al9 F}
    (H : apc W) (G : boH H.generalized)
    (acC : avd.{u} 3) (O : adG F)
    {t T A eta theta c mu : ℝ} (hT : t ∈ F.lG)
    [Nonempty (F.slice t).carrier] (i : Fin (F.event t hT).w6)
    (htT : t < T) (hTH : T ≤ O.H) (lX : 0 < theta)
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
    pMc O i hh (htT.trans_le hTH) lX control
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
    jUM := ?_ }, ?_⟩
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
    · have : T ≤ top := by rw [auN]; exact hTH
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
      forward := forward }⟩
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
local notation "GeneralizedFlowCarrierConclusion" => PoincareMT.bDt
set_option autoImplicit false
open Set Function
universe u v
namespace PoincareMT.je
open Proofs.M12 Proofs.wI
theorem pL8
    {F : uO.{u}}
    (R : GeneralizedFlowCarrierConclusion (bT8 F))
    {C : l5.{u}} {origin scale : ℝ} {J : mO}
    {U : TopologicalSpace.Opens C.carrier}
    (e : abI F C origin scale J.domain U)
    (hJ : Qm J.domain) (hU : Qm (U : Set C.carrier))
    (hI : (ap5 origin scale e.iO J).domain ⊆ F.interval)
    {A : Type v} [Qc A] [PreconnectedSpace A]
    (gamma : A → R.e9.Point) (kN : Qj gamma)
    (lB : ∀ t, R.e9.rW (gamma t) ∈
      (ap5 origin scale e.iO J).domain)
    (a1K : ∃ t, gamma t ∈ range (ato R e)) :
    ∀ t, gamma t ∈ range (ato R e) := by
  let : CompactSpace J.domain := isCompact_iff_compactSpace.mp hJ
  let : CompactSpace U := isCompact_iff_compactSpace.mp hU
  let clock := bCH origin scale e.iO J
  let : CompactSpace (ap5 origin scale e.iO J).domain :=
    clock.symm.surjective.compactSpace clock.symm.continuous
  have hclosed : IsClosed (range (ato R e)) :=
    (isCompact_range (eVm R e).continuous).isClosed
  have hopen := pMn R e hI gamma kN lB
  have hall : gamma ⁻¹' range (ato R e) = univ :=
    (show IsClopen (gamma ⁻¹' range (ato R e)) from
      ⟨hclosed.preimage kN, hopen⟩).eq_univ a1K
  intro t
  change t ∈ gamma ⁻¹' range (ato R e)
  rw [hall]
  exact mem_univ t
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
theorem fXl
    {F : kW.{u}} {C D : l5.{u}}
    {origin a : ℝ} {I J : Set ℝ} {U : Set C.carrier} {V : Set D.carrier}
    (e : rJ F C origin 1 I U)
    (f : rJ F D origin 1 J V)
    (ha : a ≤ 0) (hI : Icc a 0 ⊆ I) (hJ : Icc a 0 ⊆ J)
    (x : C.carrier) (hx : x ∈ U) (y : D.carrier) (hy : y ∈ V)
    (yP : e.forward 0 (hI ⟨ha, le_rfl⟩) x =
      f.forward 0 (hJ ⟨ha, le_rfl⟩) y) :
    e.forward a (hI ⟨le_rfl, ha⟩) x = f.forward a (hJ ⟨le_rfl, ha⟩) y := by
  classical
  let events : Set ℝ := (fun s : ℝ => origin + s / 1) ⁻¹' F.lG
  let Q : ℝ → Prop := fun s => ∀ hs : s ∈ Icc a 0,
    e.forward s (hI hs) x = f.forward s (hJ hs) y
  have lB : StrictMono (fun s : ℝ => origin + s / 1) := by
    intro s t hst
    simpa only [div_one, add_comm] using add_lt_add_left hst origin
  have htime : Icc (origin + a / 1) (origin + 0 / 1) ⊆ F.vO :=
    F.aJc.out
      (e.afN (mem_image_of_mem _ (hI ⟨le_rfl, ha⟩)))
      (e.afN (mem_image_of_mem _ (hI ⟨ha, le_rfl⟩)))
  have hfinite : (events ∩ Ioc a 0).Finite := by
    have hf := F.chl isCompact_Icc htime
    apply (hf.preimage lB.injective.injOn).subset
    intro s hs
    exact ⟨hs.1, lB.monotone hs.2.1.le, lB.monotone hs.2.2⟩
  have hQa : Q a := by
    apply Proofs.wI.fWW ha hfinite Q
      (fun _ => yP)
    · intro s hs t ht hst hfree hQt hsQ
      rcases lt_or_eq_of_le hst with hst | rfl
      · have cQ : Icc (origin + s / 1) (origin + t / 1) ⊆ F.vO := by
          intro z hz
          exact htime ⟨(lB.monotone hs.1).trans hz.1,
            hz.2.trans (lB.monotone ht.2)⟩
        have aGM : Disjoint F.lG
            (Ioc (origin + s / 1) (origin + t / 1)) := by
          apply Set.disjoint_left.mpr
          intro z hz hzI
          have hze : z - origin ∈ events := by
            simpa only [events, mem_preimage, div_one, add_sub_cancel] using hz
          exact Set.disjoint_left.mp hfree hze
            (by simp only [div_one] at hzI; constructor <;> linarith [hzI.1, hzI.2])
        let S := F.am3 _ _ (lB hst) cQ aGM
        let ts : Icc (origin + s / 1) (origin + t / 1) :=
          ⟨origin + s / 1, ⟨le_rfl, (lB hst).le⟩⟩
        let tt : Icc (origin + s / 1) (origin + t / 1) :=
          ⟨origin + t / 1, ⟨(lB hst).le, le_rfl⟩⟩
        have he := e.aNd _ _ (lB hst) cQ aGM
          s (hI hsQ) t (hI ht) ts.property tt.property x hx
        have hf := f.aNd _ _ (lB hst) cQ aGM
          s (hJ hsQ) t (hJ ht) ts.property tt.property y hy
        have heq : S.transport ts tt (e.forward s (hI hsQ) x) =
            S.transport ts tt (f.forward s (hJ hsQ) y) := he.trans ((hQt ht).trans hf.symm)
        exact (S.identify ts).symm.injective ((S.identify tt).injective heq)
      · exact hQt hsQ
    · intro c hc hQc
      have hcI : c ∈ Icc a 0 := ⟨hc.2.1.le, hc.2.2⟩
      have hT : origin + c / 1 ∈ F.lG := hc.1
      let : Nonempty (F.slice (origin + c / 1)).carrier := ⟨e.forward c (hI hcI) x⟩
      let event := F.event (origin + c / 1) hT
      let d := max a (event.kQ - origin)
      have had : a ≤ d := le_max_left _ _
      have hdc : d < c := by
        apply max_lt hc.2.1
        have h := event.ag9
        simp only [div_one] at h
        linarith
      have fYo : origin + d / 1 ∈ Ico event.kQ (origin + c / 1) := by
        refine ⟨?_, lB hdc⟩
        have h := le_max_right a (event.kQ - origin)
        dsimp only [d]
        simp only [div_one]
        linarith
      refine ⟨d, ⟨had, hdc.le⟩, hdc, ?_⟩
      intro hdQ
      have he := e.aY5 c (hI hcI) hT d (hI hdQ) fYo x hx
      have hf := f.aY5 c (hJ hcI) hT d (hJ hdQ) fYo y hy
      have xIZ := e.aVR c (hI hcI) hT d (hI hdQ) fYo x hx
      have dMe := f.aVR c (hJ hcI) hT d (hJ hdQ) fYo y hy
      have heq := congrArg event.abT.inverse (he.trans ((hQc hcI).trans hf.symm))
      rw [event.abT.tA (interior_subset xIZ),
        event.abT.tA (interior_subset dMe)] at heq
      exact (event.abr ⟨origin + d / 1, fYo⟩).symm.injective heq
  exact hQa ⟨le_rfl, ha⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open PoincareMT.Generalized.asS
open Set MeasureTheory
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.je
open Proofs.M15
theorem pLS
    (j5 : aaM.{u} 3)
    (acC : avd.{u} 3)
    (bPo : cAx.{u} 3)
    (cH9 : b1b.{u} 3)
    {auO l0 V : ℝ} (U : bvJ.{u} 3 auO l0 V)
    {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    [T3Space M] [SecondCountableTopology M] [Qh M] [Qi M]
    [CompactSpace M] [Qo M]
    {b T tau r : ℝ} (hbt : b < T) (F : bY 3 M (Icc b T)) (x : M)
    (kB : 0 < tau) (exu : tau < T - b) (ecE : tau ≤ auO)
    (A : Set M) (hA : IsOpen A)
    (cb4 : ∀ q ∈ A, aat F T x q tau ≤ l0)
    (z9 : ENNReal.ofReal V ≤ m7 (F.metric (T - tau)) A)
    (hr : 0 < r) (fYf : r ^ 2 ≤ tau)
    (kq : ∀ s ∈ Icc (T - r ^ 2) T, ∀ q ∈ (F.metric T).ball x r,
      (F.connection s).iQ q ≤ r⁻¹ ^ 2) :
    ENNReal.ofReal (U.kappa * r ^ 3) ≤
      m7 (F.metric T) ((F.metric T).ball x r) := by
  let I : mO := {
    domain := Icc b T
    ordConnected := ordConnected_Icc
    nontrivial := F.nontrivial }
  have hT : T ∈ I.domain := ⟨hbt.le, le_rfl⟩
  have hd : 0 < T - b := sub_pos.mpr hbt
  obtain ⟨P⟩ := j5.dno M F.metric I F.smooth
  let G := a4j (I := I) F P
  let t : I.domain := ⟨T, hT⟩
  let y : (G.slices T).Point := P.product.ag2 t x
  have hy : G.e9.rW y.val = T := y.property
  obtain ⟨H⟩ := bPo.conclusion (I.domain × M) (fun q => q.1.val) I G
  obtain ⟨capture⟩ := oOy (I := I) j5 F P T (T - b) hT
  have ko : Icc (T - (T - b)) T ⊆ I.domain := by
    rw [sub_sub_cancel]
  have hcomplete : azg F (Icc (T - (T - b)) T) := by
    simpa only [sub_sub_cancel] using jUG F
  obtain ⟨out, _, _, _⟩ := H.d7W cH9 M I P.product.amx
    (dRa (I := I) F P) F T (T - b) hT hd ko hcomplete capture
  obtain ⟨E⟩ := H.exponential.family T y.val hy
  obtain ⟨S⟩ := oOB (I := I) F P H capture out
    kB exu.le y.val hy E
  have htime : T - tau ∈ I.domain := ⟨by linarith, sub_le_self _ kB.le⟩
  have hcenter : capture.point_map y.val = x := by
    change capture.point_map (P.product.ag2 t x).val = x
    rw [P.product.b1d]
    have h := capture.cIc t x
    rwa [P.product.bIM] at h
  obtain ⟨W, amu, hWS, fNG, idt⟩ := oOA
    (I := I) j5 F P capture out exu htime hy S A hA
      (by simpa only [hcenter] using cb4) z9
  let K : mO := {
    domain := Icc (T - r ^ 2) T
    ordConnected := ordConnected_Icc
    nontrivial := ⟨T - r ^ 2, ⟨le_rfl, sub_le_self _ (sq_nonneg r)⟩,
      T, ⟨sub_le_self _ (sq_nonneg r), le_rfl⟩,
      ne_of_lt (sub_lt_self _ (sq_pos_of_pos hr))⟩ }
  have hKI : K.domain ⊆ I.domain := by
    intro s hs
    exact ⟨by linarith [hs.1], hs.2⟩
  obtain ⟨C, ⟨B⟩⟩ := oOz (I := I)
    j5 acC F P t x hr K rfl hKI kq
  let : CompactSpace (G.slices T).Point :=
    (P.product.ag2 t).toHomeomorph.compactSpace
  let Q : dBu G T y E auO l0 V r K C B := {
    caU := tau
    fgg := kB
    fgi := ecE
    fNv := fYf
    bhj := htime
    dBv := isClosed_closure.isCompact
    stable := S
    W := W
    W_open := amu
    fgj := hWS
    fNw := fNG
    fgk := idt }
  have hbound := U.estimate (I.domain × M) (fun q => q.1.val) I G T y E r K C B Q
  have aJ9 := lk0 (I := I) acC F P t
  have hball : P.product.ag2 t '' (F.metric T).ball x r =
      (G.slices T).abN.ball y r := by
    simpa only [Real.sqrt_one, one_mul] using! aJ9.ceW x r
  change ENNReal.ofReal (U.kappa * r ^ 3) ≤
    m7 (G.slices T).abN
      ((G.slices T).abN.ball y r) at hbound
  rw [← hball] at hbound
  have hvol : m7 (G.slices T).abN
      (P.product.ag2 t '' (F.metric T).ball x r) =
        m7 (F.metric T) ((F.metric T).ball x r) := by
    simpa using! aJ9.b4V ((F.metric T).ball x r)
  rwa [hvol] at hbound
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Topology
universe u
namespace PoincareMT.je
open Proofs.wI
theorem pLV
    (G : uO.{u}) {I : Set ℝ} {b : ℝ}
    (gamma : ℝ → G.point) (hcont : Qk gamma I) (hb : b ∈ I)
    (lB : (gamma b).1 = b) :
    ∃ q : G.alS, ∃ x : (G.box q).carrier.carrier,
      ∃ agg : b ∈ (G.box q).interval,
        gamma b = (⟨b, (G.box q).forward b agg x⟩ : G.point) ∧
        ∀ᶠ t in 𝓝[I] b, gamma t ∈ c2W G ⟨q, x⟩ := by
  obtain ⟨q, l0z, x, hx⟩ := G.bIK (gamma b).1 (gamma b).2
  have agg : b ∈ (G.box q).interval := lB ▸ l0z
  have fX9 : (⟨(gamma b).1, (G.box q).forward (gamma b).1 l0z x⟩ : G.point) =
      gamma b := Sigma.ext rfl (heq_of_eq hx)
  have hcast := congrArg
    (fun t : (G.box q).interval => (⟨t.val, (G.box q).forward t.val t.property x⟩ : G.point))
    (show (⟨(gamma b).1, l0z⟩ : (G.box q).interval) = ⟨b, agg⟩ from
      Subtype.ext lB)
  have hpoint : (⟨b, (G.box q).forward b agg x⟩ : G.point) = gamma b :=
    hcast.symm.trans fX9
  have hmem : gamma b ∈ c2W G ⟨q, x⟩ :=
    ⟨(⟨b, agg⟩, x), ⟨mem_univ _, mem_connectedComponent⟩, hpoint⟩
  refine ⟨q, x, agg, hpoint.symm, ?_⟩
  exact (hcont b hb) ((jUJ G ⟨q, x⟩).mem_nhds hmem)
theorem xIS
    {F : kW.{u}} {G : uO.{u}}
    (H : aG8 G F)
    (q : G.alS) (x : (G.box q).carrier.carrier) {p : G.point}
    (hp : p ∈ c2W G ⟨q, x⟩) (hpos : cJ7 H p) :
    ∃ ht : p.1 ∈ (G.box q).interval,
      auT F p.1
        (H.forward p.1 (ba0 G q ht) ((G.box q).forward p.1 ht x)) := by
  obtain ⟨⟨t, y⟩, ⟨_, hy⟩, rfl⟩ := hp
  have hxy : x ∈ connectedComponent y := by
    rw [← connectedComponent_eq hy]
    exact mem_connectedComponent
  exact ⟨t.property, pL7 H q hxy
    t.property t.property le_rfl (hpos (ba0 G q t.property))⟩
theorem pLW
    {F : kW.{u}} {G : uO.{u}}
    (H : aG8 G F)
    (q : G.alS) (x : (G.box q).carrier.carrier) {p : G.point} {t : ℝ}
    (lB : p.1 = t) (hp : p ∈ c2W G ⟨q, x⟩)
    (hpos : cJ7 H p) :
    ∃ ht : t ∈ (G.box q).interval,
      auT F t
        (H.forward t (ba0 G q ht) ((G.box q).forward t ht x)) := by
  subst t
  exact xIS H q x hp hpos
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.je
open Proofs.wI
structure cJ5 {F : kW.{u}}
    (T : ℝ) (hT : 0 < T) (hTF : T ∈ F.vO)
    (x : (F.slice T).carrier) (r : ℝ) where
  e9 : cnN (F.fkU T hT hTF ⟨x⟩)
  agF : T ∈ e9.history.generalized.interval
  center : (e9.history.generalized.slice T).carrier
  bfG : e9.history.history.forward T agF center = x
  cylinder : abI e9.history.generalized
    (e9.history.generalized.slice T) T 1
    (Icc (-(r / 2) ^ 2) 0)
    ((e9.history.generalized.metric T).ball center (r / 2))
  afN : Icc (T - (r / 2) ^ 2) T ⊆ e9.history.generalized.interval
  based : ∀ h y,
    y ∈ (e9.history.generalized.metric T).ball center (r / 2) →
    cylinder.aaF 0 h y = (⟨T, y⟩ : e9.history.generalized.point)
  curvature : ∀ s hs y,
    y ∈ (e9.history.generalized.metric T).ball center (r / 2) →
    e9.history.generalized.aPX (cylinder.aaF s hs y) ≤
      (r / 2)⁻¹ ^ 2
  dBv : Qm (closure
    ((e9.geometry.toacL.slices T).abN.ball
      ((e9.geometry.ag2 T).identification center) (r / 2)))
private theorem ixc {F : kW.{u}}
    {G : uO.{u}} (H : aG8 G F)
    {s t : ℝ} (hs : s ∈ G.interval) (ht : t ∈ G.interval)
    {x : (G.slice s).carrier} {y : (G.slice t).carrier} (hst : s = t)
    (h : HEq (H.forward s hs x) (H.forward t ht y)) : HEq x y := by
  subst t
  exact heq_of_eq ((H.az5 s hs).injective (eq_of_heq h))
theorem pLP (P : aBn.{u})
    {F : kW.{u}} {T r : ℝ} (hT : 0 < T) (hTF : T ∈ F.vO)
    (x : (F.slice T).carrier) (hr : 0 < r)
    (test : rJ F (F.slice T) T 1
      (Icc (-r ^ 2) 0) ((F.metric T).ball x r))
    (agZ : ∀ h y, y ∈ (F.metric T).ball x r → HEq (test.forward 0 h y) y)
    (kq : ∀ s hs y, y ∈ (F.metric T).ball x r →
      (F.connection (T + s / 1)).iQ (test.forward s hs y) ≤ r⁻¹ ^ 2) :
    Nonempty (cJ5 T hT hTF x r) := by
  obtain ⟨R⟩ := P.jUF (F.fkU T hT hTF ⟨x⟩)
  have ht : T ∈ R.history.generalized.interval := by
    rw [R.history.aPg]
    exact ⟨hT.le, le_rfl⟩
  have alI := test.l0r x hr agZ
  have apn : x ∈ (F.metric T).ball x r := by
    let : Bundle.RiemannianBundle (Qb (𝓡 3) : (F.slice T).carrier → Type _) :=
      ⟨(F.metric T).toRiemannianMetric⟩
    change Manifold.riemannianEDist (𝓡 3) x x < ENNReal.ofReal r
    simpa only [Manifold.riemannianEDist_self] using ENNReal.ofReal_pos.mpr hr
  obtain ⟨y, hy⟩ : x ∈ range (R.history.history.forward T ht) := by
    rw [R.history.b2n]
    exact alI apn
  have hJ : Icc (-(r / 2) ^ 2) 0 ⊆ Icc (-r ^ 2) 0 := by
    intro s hs
    exact ⟨by nlinarith [hs.1, sq_nonneg r], hs.2⟩
  let U := (F.metric T).ball (R.history.history.forward T ht y) (r / 2)
  have hU : U ⊆ (F.metric T).ball x r := by
    intro z hz
    rw [← hy]
    exact hz.trans_le (ENNReal.ofReal_le_ofReal (half_le_self hr.le))
  let e := test.restrict hJ ordConnected_Icc hU
  have htime (s : ℝ) (hs : s ∈ Icc (-(r / 2) ^ 2) 0) :
      T + s / 1 ∈ R.history.generalized.interval := by
    rw [R.history.aPg]
    have hn := F.ao7 (e.afN ⟨s, hs, rfl⟩)
    exact ⟨hn, by simpa using hs.2⟩
  have hreg (s : ℝ) (hs : s ∈ Icc (-(r / 2) ^ 2) 0) :
      e.forward s hs '' U ⊆ aUP F (T + s / 1) := by
    rintro z ⟨w, hw, rfl⟩
    exact (test.jUC (half_pos hr) (half_lt_self hr) hs).choose_spec
      ⟨w, hU hw, rfl⟩
  obtain ⟨d, hd, _⟩ := R.history.cJP (F.slice T) T 1
    (Icc (-(r / 2) ^ 2) 0) U (M04.bcl _ _ _) htime e hreg
  let c := R.history.history.pLQ T ht y (r / 2) d
  have hmaps (z : (R.history.generalized.slice T).carrier)
      (hz : z ∈ (R.history.generalized.metric T).ball y (r / 2)) :
      R.history.history.forward T ht z ∈ U :=
    R.history.history.ixf T ht y (r / 2) ⟨z, hz, rfl⟩
  have hb : ∀ h z,
      z ∈ (R.history.generalized.metric T).ball y (r / 2) →
      c.aaF 0 h z = (⟨T, z⟩ : R.history.generalized.point) := by
    intro h z hz
    apply Sigma.ext (by simp [abI.aaF])
    apply ixc R.history.history (htime 0 h) ht (by simp)
    exact (heq_of_eq (hd 0 h _ (hmaps z hz))).trans
      (agZ (hJ h) _ (hU (hmaps z hz)))
  have hc : ∀ s hs z,
      z ∈ (R.history.generalized.metric T).ball y (r / 2) →
      R.history.generalized.aPX (c.aaF s hs z) ≤ (r / 2)⁻¹ ^ 2 := by
    intro s hs z hz
    have hp := R.history.dqx (T + s / 1) (htime s hs)
      (d.forward s hs (R.history.history.forward T ht z))
    rw [hd s hs _ (hmaps z hz)] at hp
    change (R.history.generalized.connection (T + s / 1)).iQ
      (d.forward s hs (R.history.history.forward T ht z)) ≤ _
    rw [← hp]
    apply (kq s (hJ hs) _ (hU (hmaps z hz))).trans
    exact pow_le_pow_left₀ (inv_nonneg.mpr hr.le)
      ((inv_le_inv₀ hr (half_pos hr)).mpr (half_le_self hr.le)) 2
  refine ⟨{
    e9 := R
    agF := ht
    center := y
    bfG := hy
    cylinder := c
    afN := ?_
    based := hb
    curvature := hc
    dBv := ?_ }⟩
  · intro s hs
    have h := htime (s - T) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    simpa only [div_one, add_sub_cancel] using h
  · have hcompact := pLR R.history ht y hr
      (by simpa only [hy] using alI)
    change IsCompact (closure ((R.geometry.realization.slices T).abN.ball
      ((R.geometry.ag2 T).identification y) (r / 2)))
    rw [← Proofs.M13.eVl R.geometry P.m13 T y (r / 2)]
    convert! hcompact.image (R.geometry.ag2 T).identification.continuous
      using 1
    exact ((R.geometry.ag2 T).identification.toHomeomorph.image_closure
      ((R.history.generalized.metric T).ball y (r / 2))).symm
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.Proofs.je
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qo M]
theorem xJx
    {J K : Set ℝ} {F : bY 3 M J} {G : bY 3 M K}
    {T U d sigma pMs pMt : ℝ} (hd : 0 < d) (oO : 0 < sigma)
    (aFd : an6 F T pMs) (hNew : an6 G U pMt)
    (hold : d * sigma ≤ pMs) (hnew : sigma ≤ pMt)
    (ko : Icc (U - sigma) U ⊆ K)
    (d7 : ∀ s ∈ Icc (0 : ℝ) sigma, ∀ x (v w : Qb (𝓡 3) x),
      (G.metric (U - s)).inner x v w = d⁻¹ * (F.metric (T - d * s)).inner x v w)
    (hscalar : ∀ s ∈ Icc (0 : ℝ) sigma, ∀ x,
      (G.connection (U - s)).aF x =
        d * (F.connection (T - d * s)).aF x)
    (x y : M) :
    aat G U x y sigma ≤ aat F T x y (d * sigma) := by
  obtain ⟨p, hp0, ixu, _hpMin, xJy⟩ :=
    aFd.c0N (d * sigma) (mul_pos hd oO) hold x y
  let q := l0N hd oO ko d7 hscalar p
  have hq0 : q.curve 0 = x := by simpa only [q, l0N, mul_zero] using hp0
  have xJz : q.curve sigma = y := ixu
  have hbound := M09.cve hNew oO hnew q hq0 xJz
  refine hbound.trans_eq ?_
  rw [xJy, xJw hd oO ko d7 hscalar p,
    Real.sqrt_mul hd.le]
  ring
theorem xJr
    (P : b1b.{u} 3)
    [T3Space M] [SecondCountableTopology M] [CompactSpace M]
    {b T sigma : ℝ} (hbt : b < T) (oO : 0 < sigma) (ixt : sigma ≤ 1)
    (F : bY 3 M (Icc b T)) (G : bY 3 M (Icc 0 1))
    (d7 : ∀ s ∈ Icc (0 : ℝ) sigma, ∀ x (v w : Qb (𝓡 3) x),
      (G.metric (1 - s)).inner x v w =
        (T - b)⁻¹ * (F.metric (T - (T - b) * s)).inner x v w)
    (hscalar : ∀ s ∈ Icc (0 : ℝ) sigma, ∀ x,
      (G.connection (1 - s)).aF x =
        (T - b) * (F.connection (T - (T - b) * s)).aF x)
    (x y : M) :
    aat G 1 x y sigma ≤ aat F T x y ((T - b) * sigma) := by
  let : Qh M := borel M
  let : Qi M := ⟨rfl⟩
  have hd : 0 < T - b := sub_pos.mpr hbt
  have hT : T ∈ Icc b T := ⟨hbt.le, le_rfl⟩
  have xJA : Icc (T - (T - b)) T ⊆ Icc b T := by rw [sub_sub_cancel]
  have xJB : azg F (Icc (T - (T - b)) T) := by
    simpa only [sub_sub_cancel] using PoincareMT.je.jUG F
  obtain ⟨aFd⟩ := P.m08 M (Icc b T) F T (T - b) hT hd xJA xJB
  have xJC : Icc ((1 : ℝ) - 1) 1 ⊆ Icc 0 1 := by norm_num
  have xJD : azg G (Icc ((1 : ℝ) - 1) 1) := by
    simpa only [sub_self] using PoincareMT.je.jUG G
  obtain ⟨hNew⟩ := P.m08 M (Icc 0 1) G 1 1 (by norm_num) (by norm_num)
    xJC xJD
  apply xJx hd oO aFd hNew
    (by nlinarith) ixt _ d7 hscalar x y
  intro s hs
  exact ⟨by linarith [hs.1], hs.2⟩
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.Proofs.je
variable {F : kW.{u}} {C : l5.{u}}
  {origin scale : ℝ} {I : Set ℝ}
theorem xLN
    (U : TopologicalSpace.Opens C.carrier) [CompactSpace U]
    (e : rJ F C origin scale I U) (s : ℝ) (hs : s ∈ I)
    (g : RiemannianMetric 3 U)
    (d7 : ∀ y : U, ∀ v w : Qb (𝓡 3) y,
      g.inner y v w = (F.metric (origin + s / scale)).inner (e.forward s hs y.val)
        (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward s hs z.val) y v)
        (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward s hs z.val) y w))
    (q : U) {R : ℝ} (hR : 0 < R) :
    (F.metric (origin + s / scale)).ball (e.forward s hs q.val) (R / 2) ⊆
      (fun y : U => e.forward s hs y.val) '' g.ball q R := by
  obtain ⟨chart, hsource, lC⟩ := jS8 U e s hs q
  have hmap : (chart : U → (F.slice (origin + s / scale)).carrier) =
      fun y : U => e.forward s hs y.val := funext lC
  have jG : ∀ y ∈ chart.source, ∀ v : Qb (𝓡 3) y,
      g.inner y v v ≤ 4 * (F.metric (origin + s / scale)).inner (chart y)
        (mfderiv (𝓡 3) (𝓡 3) chart y v) (mfderiv (𝓡 3) (𝓡 3) chart y v) := by
    intro y _hy v
    have heq := congrArg (fun f : U → (F.slice (origin + s / scale)).carrier =>
      (F.metric (origin + s / scale)).inner (f y)
        (mfderiv (𝓡 3) (𝓡 3) f y v) (mfderiv (𝓡 3) (𝓡 3) f y v)) hmap
    rw [heq, ← d7]
    have hnonneg : 0 ≤ g.inner y v v := by
      by_cases hv : v = 0
      · simp [hv]
      · exact (g.pos y v hv).le
    linarith
  have hcover := l06 g (F.metric (origin + s / scale)) chart
    jG q hR isClosed_closure.isCompact (by rw [hsource]; exact subset_univ _)
  simpa only [hmap] using hcover
theorem jU1
    (U : TopologicalSpace.Opens C.carrier) [CompactSpace U]
    (e : rJ F C origin scale I U) (s : ℝ) (hs : s ∈ I)
    (g : RiemannianMetric 3 U) (D : aO g)
    (d7 : ∀ y : U, ∀ v w : Qb (𝓡 3) y,
      g.inner y v w = (F.metric (origin + s / scale)).inner (e.forward s hs y.val)
        (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward s hs z.val) y v)
        (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward s hs z.val) y w))
    (yA : ∀ y : U, D.aF y =
      (F.connection (origin + s / scale)).aF (e.forward s hs y.val))
    (q : U) {R K : ℝ} (hR : 0 < R)
    (hscalar : ∀ y ∈ g.ball q R, D.aF y ≤ K) :
    ∀ y ∈ (F.metric (origin + s / scale)).ball (e.forward s hs q.val) (R / 2),
      (F.connection (origin + s / scale)).aF y ≤ K := by
  intro y hy
  obtain ⟨z, hz, rfl⟩ := xLN U e s hs g d7 q hR hy
  rw [← yA]
  exact hscalar z hz
theorem xLk
    (U : TopologicalSpace.Opens C.carrier)
    (hcompact : Qm (U : Set C.carrier))
    (hconnected : IsConnected (U : Set C.carrier))
    (e : rJ F C origin scale I U) (s : ℝ) (hs : s ∈ I)
    (g : RiemannianMetric 3 U) (D : aO g)
    (d7 : ∀ y : U, ∀ v w : Qb (𝓡 3) y,
      g.inner y v w = (F.metric (origin + s / scale)).inner (e.forward s hs y.val)
        (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward s hs z.val) y v)
        (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward s hs z.val) y w))
    (hsec : ∀ y : U, ∀ v w : Qb (𝓡 3) y, 0 ≤ D.jW y v w v w)
    (q : U) :
    ∀ y ∈ connectedComponent (e.forward s hs q.val),
      ∀ v : Qb (𝓡 3) y, 0 ≤ (F.connection (origin + s / scale)).e4 y v v := by
  have himage := je.dUF e U.isOpen hcompact hconnected s hs q.property
  intro y hy v
  rw [← himage] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  let zU : U := ⟨z, hz⟩
  let f : U → (F.slice (origin + s / scale)).carrier := fun x => e.forward s hs x.val
  obtain ⟨chart, _hsource, lC⟩ := jS8 U e s hs q
  have hf : Qg (𝓡 3) (𝓡 3) ∞ f univ := by
    intro x _hx
    have hsource : chart.source = univ := _hsource
    have h := chart.contMDiffOn x (by rw [hsource]; exact mem_univ x)
    simpa only [hsource, show (chart : U → (F.slice (origin + s / scale)).carrier) = f
      from funext lC] using h
  have hbij := g.aXJ (F.metric (origin + s / scale))
    (f := f) zU (fun a b => (d7 zU a b).symm)
  obtain ⟨w, hw⟩ := hbij.surjective v
  have m5 := D.bgB (F.connection (origin + s / scale))
    isOpen_univ hf (fun x _hx => d7 x) (mem_univ zU) w w
  rw [hw] at m5
  exact (M04.c0D D zU (hsec zU) w).trans_eq m5
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set MeasureTheory
open scoped Manifold ContDiff Topology intervalIntegral
universe u
namespace PoincareMT.je
open Proofs.M12 Proofs.wI
theorem pMT
    {F : uO.{u}} {G : boH F}
    {C : l5.{u}} [CompactSpace C.carrier]
    {aMI : RiemannianMetric 3 C.carrier} {center : C.carrier}
    {origin T A h c mu theta : ℝ}
    (Q : cvd G C aMI center origin T A h c mu theta)
    (j5 : aaM.{u} 3)
    (hmu : 0 < mu) (hA : 0 < A) (hh : 0 < h) (hc : 0 < c) (lX : theta < 1)
    {budget a tau : ℝ} (eVq : 0 ≤ budget) (ha : 0 < a)
    (kH : budget / Real.sqrt a < mu * A ^ 2 / 4)
    (htop : budget / Real.sqrt a < -(c / 2) * (Real.log (1 - theta) + Real.log 2))
    (lB : Q.top ≤ T - a)
    {x y : G.toacL.Point} (p : zH G.toacL T 0 tau x y)
    (aed : (∫ t in 0..tau, Real.sqrt t * bwk p t) ≤ budget)
    {b : ℝ} (hb : b ∈ Icc 0 tau)
    (w : (G.realization.oZ.interval
      (ap5 origin (h⁻¹ ^ 2) Q.cylinder.iO Q.interval)).Point ×
        Q.source)
    (hinner : w.2.val ∈ aMI.ball center (A * h / 2))
    (fnE : (w.1.val - origin) / h ^ 2 ≤ 1 / 2) :
    p.curve b ≠ ato G.realization Q.cylinder w := by
  have hout (s : ℝ) (hs : s ∈ Icc 0 tau) (hsa : s ≤ a) :
      p.curve s ∉ range (ato G.realization Q.cylinder) := by
    rintro ⟨z, hz⟩
    have cuF : z.1.val ∈ Ioo origin Q.top := Q.dUQ ▸ z.1.property
    have heq := congrArg G.realization.e9.rW hz
    rw [ecJ] at heq
    have hp : G.realization.e9.rW (p.curve s) = T - s := p.ay6 s hs
    rw [hp] at heq
    linarith only [cuF.2, lB, hsa, heq]
  intro heq
  by_cases hba : b ≤ a
  · exact hout b hb hba ⟨w, heq.symm⟩
  · have hab : a < b := lt_of_not_ge hba
    have oT : Q.top - origin ≤ h ^ 2 := by
      nlinarith [Q.gIo, sq_nonneg h]
    obtain ⟨r, hr, hentry⟩ := pMU G j5 Q.cylinder
      Q.afN aMI Q.dUQ hmu hA hh hc lX oT kH htop
      Q.exo Q.dBA center Q.source_eq p Q.jUM ha hab hb.2
      (hout a ⟨ha.le, hab.le.trans hb.2⟩ le_rfl) w heq hinner fnE
    have hroot : budget / Real.sqrt r ≤ budget / Real.sqrt a :=
      div_le_div_of_nonneg_left eVq (Real.sqrt_pos.mpr ha) (Real.sqrt_le_sqrt hr.1)
    have aqO := pMV (ha.trans_le hr.1) hr.2.le hb.2
      (pMW p) (ixI j5 p)
      (ixJ j5 p (ha.trans_le hr.1) hr.2.le hb.2)
      (hroot.trans_lt hentry)
    exact (not_lt_of_ge aed) aqO
theorem xKB
    {F : kW.{u}} {W : al9 F}
    (H : apc W) {G : boH H.generalized}
    {origin T A h c mu theta : ℝ} {center : (F.slice origin).carrier}
    (Q : cvd G (F.slice origin) (F.metric origin) center
      origin T A h c mu theta)
    [CompactSpace (F.slice origin).carrier]
    (D : ddF H Q) (j5 : aaM.{u} 3)
    (hmu : 0 < mu) (hA : 0 < A) (hh : 0 < h) (hc : 0 < c) (lX : theta < 1)
    {budget a tau : ℝ} (eVq : 0 ≤ budget) (ha : 0 < a)
    (kH : budget / Real.sqrt a < mu * A ^ 2 / 4)
    (htop : budget / Real.sqrt a < -(c / 2) * (Real.log (1 - theta) + Real.log 2))
    (xKC : Q.top ≤ T - a)
    {x z : G.toacL.Point} (p : zH G.toacL T 0 tau x z)
    (aed : (∫ t in 0..tau, Real.sqrt t * bwk p t) ≤ budget)
    {b : ℝ} (hb : b ∈ Ioc 0 tau) (lB : T - b = origin)
    (horigin : origin ∈ H.generalized.interval)
    (y : (H.generalized.slice origin).carrier)
    (hy : H.history.forward origin horigin y ∈ (F.metric origin).ball center (A * h / 2)) :
    p.curve b ≠ (⟨origin, y⟩ : H.generalized.point) := by
  intro heq
  obtain ⟨width, oT, iJ⟩ := D.pMX H Q hA hh horigin y hy
  rw [← heq] at iJ
  obtain ⟨r, hr, w, hinner, aBW, hw⟩ := pMY G p
    le_rfl hb.1 hb.2 oT lB iJ
  exact pMT Q j5 hmu hA hh hc lX eVq ha
    kH htop xKC p aed ⟨hr.1.le, hr.2.le.trans hb.2⟩ w hinner aBW hw.symm
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.je
theorem xK6
    {F : kW.{u}} {T rho r k : ℝ} (hTF : T ∈ F.vO)
    (x : (F.slice T).carrier) (jD : 0 < rho) (hr : 0 < r)
    (cQ : r ≤ rho) (hk : 0 < k)
    (e : rJ F (F.slice T) T 1 (Icc (-rho ^ 2) 0)
      ((F.metric T).ball x (2 * rho)))
    (agZ : ∀ hs y, y ∈ (F.metric T).ball x (2 * rho) → HEq (e.forward 0 hs y) y)
    (kq : ∀ s hs y, y ∈ (F.metric T).ball x (2 * rho) →
      (F.connection (T + s / 1)).iQ (e.forward s hs y) ≤ rho⁻¹ ^ 2)
    (z9 : ENNReal.ofReal (k * rho ^ 3) ≤
      m7 (F.metric T) ((F.metric T).ball x rho)) :
    ENNReal.ofReal (Proofs.wI.ecK * k * r ^ 3) ≤
      m7 (F.metric T) ((F.metric T).ball x r) := by
  have hzero : (0 : ℝ) ∈ Icc (-rho ^ 2) 0 := ⟨neg_nonpos.mpr (sq_nonneg rho), le_rfl⟩
  have yP (y : (F.slice T).carrier) (hy : y ∈ (F.metric T).ball x (2 * rho)) :
      (F.connection T).iQ y ≤ rho⁻¹ ^ 2 := by
    have hpoint : (⟨T + 0 / 1, e.forward 0 hzero y⟩ :
        (t : ℝ) × (F.slice t).carrier) = ⟨T, y⟩ :=
      Sigma.ext (by simp) (agZ hzero y hy)
    have yA := congrArg (fun q : (t : ℝ) × (F.slice t).carrier =>
      (F.connection q.1).iQ q.2) hpoint
    exact yA ▸ kq 0 hzero y hy
  exact Proofs.wI.pNo (F.metric T) (F.connection T) x
    jD hr cQ hk
    ((F.aLV T hTF).of_isClosed_subset isClosed_closure (subset_univ _))
    yP z9
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.je
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} {X : Type v} [Qc M] [Qc X]
  [Qd E M] [Qd E X]
  [Qe (𝓡 3) ∞ M] [Qe (𝓡 3) ∞ X]
theorem pFH
    (h : RiemannianMetric 3 X) {f f0 : E → X} {x : E}
    (heq : f =ᶠ[𝓝 x] f0) :
    h.c7 f =ᶠ[𝓝 x] h.c7 f0 := by
  filter_upwards [heq.eventually_nhds] with y hy
  have acP : f =ᶠ[𝓝 y] f0 := hy
  have hd := acP.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3)
  ext a b
  change h.inner (f y) (mfderiv (𝓡 3) (𝓡 3) f y a)
      (mfderiv (𝓡 3) (𝓡 3) f y b) =
    h.inner (f0 y) (mfderiv (𝓡 3) (𝓡 3) f0 y a)
      (mfderiv (𝓡 3) (𝓡 3) f0 y b)
  rw [hd]
  exact congrArg (fun z : X => h.inner z
    (mfderiv (𝓡 3) (𝓡 3) f0 y a)
    (mfderiv (𝓡 3) (𝓡 3) f0 y b)) acP.eq_of_nhds
omit [Qe (𝓡 3) ∞ M] in
theorem xpG
    (h : RiemannianMetric 3 X)
    (psi : PartialDiffeomorph (𝓡 3) (𝓡 3) M X ∞)
    (c : PartialDiffeomorph (𝓡 3) (𝓡 3) X E ∞)
    {y : E} (hy : y ∈ (psi.trans c).target) :
    h.c7 (psi ∘ (psi.trans c).symm) =ᶠ[𝓝 y]
      h.c7 c.symm := by
  apply pFH
  filter_upwards [(psi.trans c).open_target.mem_nhds hy] with z hz
  change z ∈ c.target ∧ c.symm z ∈ psi.target at hz
  exact psi.right_inv hz.2
theorem xoq
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 X)
    (psi : PartialDiffeomorph (𝓡 3) (𝓡 3) M X ∞)
    (c : PartialDiffeomorph (𝓡 3) (𝓡 3) X E ∞)
    {y : E} (hy : y ∈ (psi.trans c).target) (lambda : ℝ) (j : ℕ) :
    iteratedFDeriv ℝ j (fun z => lambda •
      (h.c7 (psi ∘ (psi.trans c).symm) z -
        g.c7 (psi.trans c).symm z)) y =
      lambda • (iteratedFDeriv ℝ j (h.c7 c.symm) y -
        iteratedFDeriv ℝ j (g.c7 (psi.trans c).symm) y) := by
  have htarget : y ∈ c.target := hy.1
  have hs := g.aii
    ((psi.trans c).contMDiffOn_invFun.contMDiffAt
      ((psi.trans c).open_target.mem_nhds hy))
  have ht := h.aii
    (c.contMDiffOn_invFun.contMDiffAt (c.open_target.mem_nhds htarget))
  have heq := xpG h psi c hy
  have zL : (fun z => lambda •
      (h.c7 (psi ∘ (psi.trans c).symm) z -
        g.c7 (psi.trans c).symm z)) =ᶠ[𝓝 y]
      fun z => lambda • (h.c7 c.symm z -
        g.c7 (psi.trans c).symm z) := by
    filter_upwards [heq] with z hz
    rw [hz]
  have cZt := zL.iteratedFDeriv (𝕜 := ℝ) j
  rw [cZt.eq_of_nhds]
  have hsub : ContDiffAt ℝ j
      (fun z => h.c7 c.symm z -
        g.c7 (psi.trans c).symm z) y :=
    (ht.sub hs).of_le (by exact_mod_cast le_top)
  calc
    iteratedFDeriv ℝ j (fun z => lambda •
        (h.c7 c.symm z -
          g.c7 (psi.trans c).symm z)) y =
        lambda • iteratedFDeriv ℝ j
          (fun z => h.c7 c.symm z -
            g.c7 (psi.trans c).symm z) y :=
      iteratedFDeriv_const_smul_apply' hsub
    _ = lambda • (iteratedFDeriv ℝ j (h.c7 c.symm) y -
        iteratedFDeriv ℝ j (g.c7 (psi.trans c).symm) y) := by
      congr 1
      exact iteratedFDeriv_sub_apply (i := j)
        (f := h.c7 c.symm)
        (g := g.c7 (psi.trans c).symm)
        (ht.of_le (by exact_mod_cast le_top)) (hs.of_le (by exact_mod_cast le_top))
theorem xop
    (g : RiemannianMetric 3 M) {lambda : ℝ} (aaY : 0 < lambda) (f : E → M) :
    RiemannianMetric.c7 (M13.ado g lambda aaY) f =
      fun y => lambda • g.c7 f y := by
  funext y
  ext a b
  rfl
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open scoped Manifold ContDiff Bundle
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem xoC
    (D : aO (lN.ayN 0 (by norm_num)))
    (q : aZ) (s : ℝ) (a : ℝ) (ha : a ^ 2 = 1 / 2)
    (e : E ≃L[ℝ] E)
    (he0 : e (EuclideanSpace.basisFun (Fin 3) ℝ 0) =
      a • EuclideanSpace.basisFun (Fin 3) ℝ 0)
    (he1 : e (EuclideanSpace.basisFun (Fin 3) ℝ 1) =
      a • EuclideanSpace.basisFun (Fin 3) ℝ 1) :
    D.curvature (lN.wP.symm (0, s))
      (e (EuclideanSpace.basisFun (Fin 3) ℝ 0))
      (e (EuclideanSpace.basisFun (Fin 3) ℝ 1))
      (e (EuclideanSpace.basisFun (Fin 3) ℝ 1)) =
      (1 / 2 : ℝ) • e (EuclideanSpace.basisFun (Fin 3) ℝ 0) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let p := lN.wP.symm ((0, s) : n6)
  have oq : D.curvature p (b 0) (b 1) (b 1) = b 0 := by
    apply PiLp.ext
    intro i
    change EuclideanSpace.proj i (D.curvature p (b 0) (b 1) (b 1)) = (b 0) i
    rw [lN.pyL 0 (by norm_num) D q s 0 1 1 i]
    fin_cases i <;>
      norm_num [b, oK, EuclideanSpace.basisFun_apply,
        EuclideanSpace.inner_single_left]
  obtain ⟨R, hR⟩ := PoincareMT.Proofs.M03.cmH D p
  rw [he0, he1]
  change D.curvature p (a • b 0) (a • b 1) (a • b 1) = (1 / 2 : ℝ) • (a • b 0)
  rw [← hR]
  simp only [map_smul, LinearMap.smul_apply, smul_smul]
  rw [hR, oq]
  apply congrArg (fun c : ℝ => c • b 0)
  nlinarith only [congrArg (fun c : ℝ => c * a) ha]
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open scoped Manifold ContDiff
namespace PoincareMT.je
theorem pFj
    {n : ℕ} {M : Type*} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g) :
    Qj D.iQ := by
  have hs := (M04.contMDiff_tensorNorm_sq g
    (M04.isSmoothCovariantTensor_riemannEvaluation D)).continuous.sqrt
  convert hs using 1
  funext x
  have hn : g.acp D.wX x = D.iQ x :=
    D.aXU x
  rw [hn]
  exact (Real.sqrt_sq (show 0 ≤ D.iQ x from Real.sqrt_nonneg _)).symm
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
open nD
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem xoZ
    {epsilon : ℝ} (m : ℕ) (hm : m + 1 ≤ Nat.floor epsilon⁻¹)
    {b K : ℝ} (hb : 0 < b) (hK : 1 ≤ K) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M]
      [IsManifold (𝓡 3) ∞ M] [T2Space M] (g : RiemannianMetric 3 M) (N : d9 g),
      N.epsilon = epsilon →
      ∀ (c : PartialDiffeomorph (𝓡 3) (𝓡 3) M E ∞)
        (q : aZ) (s : ℝ), s ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ →
      N.cO (q, s) ∈ c.source →
      let B := RiemannianMetric.c7
        (M13.ado g (N.scale⁻¹ ^ 2)
          (sq_pos_of_pos (inv_pos.mpr N.iO))) c.symm
      ‖c (N.cO (q, s))‖ ≤ K →
      (∀ j ≤ m + 1, ‖iteratedFDeriv ℝ j B (c (N.cO (q, s)))‖ ≤ K) →
      (∀ v, b * ‖v‖ ^ 2 ≤ B (c (N.cO (q, s))) v v) →
      ∀ j ≤ m + 2, ‖iteratedFDeriv ℝ j
        ((c : M → E) ∘ N.bhF q s) 0‖ ≤ D := by
  obtain ⟨KA, hKA, aUl⟩ := psU (m + 1) epsilon
  let alpha := min (1 / 2 : ℝ) b
  have aal : 0 < alpha := lt_min (by norm_num) hb
  let K0 := max KA K
  have hK0 : 1 ≤ K0 := (le_max_left (1 : ℝ) 1).trans (max_le_max hKA hK)
  obtain ⟨D, hD, bfd⟩ := xo6 m aal hK0
  refine ⟨D, hD, ?_⟩
  intro M _ _ _ _ g N hN c q s hs hsource B hcenter hBj xp2 j hj
  have hsN : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by simpa only [hN] using hs
  let gN : RiemannianMetric 3 M := M13.ado g (N.scale⁻¹ ^ 2)
    (sq_pos_of_pos (inv_pos.mpr N.iO))
  let phi := N.bhF q s
  let f := (c : M → E) ∘ phi
  have aW0 : phi 0 = N.cO (q, s) :=
    congrArg N.cO (dT5 q s)
  have hf0 : f 0 = c (N.cO (q, s)) := congrArg c aW0
  obtain ⟨gE, _DE, V, hV, h0V, mJ, hcoeff, _hscalar⟩ :=
    N.lMY q s hsN
  let A := gE.jd
  have jw : ContMDiffOn (𝓡 3) (𝓡 3) ∞ phi V := fun x hx =>
    (N.cnp q s (mJ x hx)).contMDiffWithinAt
  let U := V ∩ phi ⁻¹' c.source
  have hU : IsOpen U := jw.continuousOn.isOpen_inter_preimage hV c.open_source
  have h0U : (0 : E) ∈ U := ⟨h0V, by
    change phi 0 ∈ c.source
    rw [aW0]
    exact hsource⟩
  have hmap : MapsTo f U c.target := fun x hx => c.map_source hx.2
  have hf : ContDiffOn ℝ ∞ f U := by
    intro x hx
    apply (contMDiffAt_iff_contDiffAt.mp ?_).contDiffWithinAt
    exact (c.contMDiffOn_toFun.contMDiffAt (c.open_source.mem_nhds hx.2)).comp x
      (N.cnp q s (mJ x hx.1))
  have d7 (x : E) (hx : x ∈ U) (v w : E) :
      A x v w = B (f x) (fderiv ℝ f x v) (fderiv ℝ f x w) := by
    have he := pFw gN c
      ((N.cnp q s (mJ x hx.1)).mdifferentiableAt
        (by simp)) hx.2
    calc
      A x v w = N.scale⁻¹ ^ 2 * g.c7 phi x v w :=
        congrArg (fun L : E →L[ℝ] E →L[ℝ] ℝ => L v w) (hcoeff x hx.1)
      _ = gN.c7 phi x v w := rfl
      _ = _ := (congrArg (fun L : E →L[ℝ] E →L[ℝ] ℝ => L v w) he).symm
  have hAj : ∀ l ≤ m + 1, ‖iteratedFDeriv ℝ l A 0‖ ≤ KA := by
    apply aUl
      (fun z v w => N.scale⁻¹ ^ 2 * oP g N.cO z v w)
      (by simpa only [hN] using N.aj0.close) hm q s hs gE
    intro i l
    filter_upwards [hV.mem_nhds h0V] with x hx
    exact (congrArg (fun L : E →L[ℝ] E →L[ℝ] ℝ =>
      L (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (EuclideanSpace.basisFun (Fin 3) ℝ l)) (hcoeff x hx)).trans
      (N.lM0 q s (mJ x hx) i l)
  have lNs (v : E) : alpha * ‖v‖ ^ 2 ≤ A 0 v v := by
    calc
      _ ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
      _ ≤ N.scale⁻¹ ^ 2 * g.c7 phi 0 v v :=
        N.psV q s hsN v
      _ = A 0 v v :=
        (congrArg (fun L : E →L[ℝ] E →L[ℝ] ℝ => L v v) (hcoeff 0 h0V)).symm
  have cG4 := pFD gN c
  apply bfd A B f U c.target 0 hU c.open_target h0U
    (fun x _ => (gE.afL x).contDiffWithinAt)
    cG4.1 hf (fun x _ => gE.akx x) cG4.2
    (fun y _ v w => gN.symm _ _ _) hmap d7
    (by rw [hf0]; exact hcenter.trans (le_max_right _ _))
    (fun l hl => (hAj l hl).trans (le_max_left _ _))
    (fun l hl => by rw [hf0]; exact (hBj l hl).trans (le_max_right _ _)) lNs
    (fun v => ?_) j hj
  rw [hf0]
  exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans (xp2 v)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem xo9 {g h : RiemannianMetric 3 E}
    (D : aO g) (D' : aO h) (x : E) {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon) (cQ : epsilon ≤ 1 / 200)
    (kq : D.iQ x ≤ 9)
    (acN : ∀ u v : E, D.jW x u v u v =
      g.inner x u u * g.inner x v v - g.inner x u v ^ 2)
    (yJ : ∀ j ≤ 2,
      g.acp (D.aaC (rH.aUL g h) j) x ≤ epsilon) :
    D'.aF x ≤ 72 := by
  have d7 (u v : E) : |h.inner x u v - g.inner x u v| ≤
      epsilon * (g.cV x u * g.cV x v) := by
    simpa! only [Nat.add_zero, aO.aaC,
      rH.aUL, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
      rH.ebf D 0 x (yJ 0 (by omega)) ![u, v]
  have hpos (v : E) : 0 ≤ g.inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (g.pos x v hv).le
  have afR (v : E) : g.cV x v ^ 2 = g.inner x v v :=
    Real.sq_sqrt (hpos v)
  have adH (u v : E) : |D'.jW x u v u v -
      (g.inner x u u * g.inner x v v - g.inner x u v ^ 2)| ≤
        13 * epsilon * (g.inner x u u * g.inner x v v) := by
    have hh := rH.jN1 D D' x hepsilon
      (show epsilon ≤ 1 / 4 by linarith) kq yJ u v u v
    rw [acN] at hh
    have hp : g.cV x u * g.cV x v *
        g.cV x u * g.cV x v = g.inner x u u * g.inner x v v := by
      rw [← afR, ← afR]
      ring
    rw [hp] at hh
    have hcoeff : (9 + 3 : ℝ) * epsilon + 10 * epsilon ^ 2 ≤ 13 * epsilon := by
      nlinarith
    exact hh.trans (mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (hpos u) (hpos v)))
  have hunit (v : E) (hv : h.inner x v v = 1) : g.inner x v v ≤ 2 := by
    have he := d7 v v
    rw [hv, ← sq, afR] at he
    have oQ : epsilon * g.inner x v v ≤ (1 / 2 : ℝ) * g.inner x v v :=
      mul_le_mul_of_nonneg_right (by linarith) (hpos v)
    linarith [(abs_le.mp he).1]
  have hterm (u v : E) (hu : h.inner x u u = 1) (hv : h.inner x v v = 1) :
      D'.jW x u v u v ≤ 8 := by
    have hprod : g.inner x u u * g.inner x v v ≤ 4 := by
      nlinarith [mul_le_mul (hunit u hu) (hunit v hv) (hpos v) (by norm_num : (0 : ℝ) ≤ 2)]
    have hcoeff : 13 * epsilon ≤ 1 := by linarith
    have zL := mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (hpos u) (hpos v))
    have hp := (abs_le.mp (adH u v)).2
    nlinarith [sq_nonneg (g.inner x u v)]
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : E → Type _) :=
    ⟨h.toRiemannianMetric⟩
  let b := h.orthonormalBasis x
  have hdim : Module.finrank ℝ (Qb (𝓡 3) x) = 3 := by
    simp [TangentSpace]
  have hb (i) : h.inner x (b i) (b i) = 1 := by
    change inner ℝ (b i) (b i) = 1
    simp
  calc
    D'.aF x = ∑ i, ∑ j, D'.jW x (b i) (b j) (b i) (b j) := rfl
    _ ≤ ∑ _i : Fin (Module.finrank ℝ (Qb (𝓡 3) x)),
        ∑ _j : Fin (Module.finrank ℝ (Qb (𝓡 3) x)), (8 : ℝ) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm _ _ (hb i) (hb j)
    _ = 72 := by norm_num [hdim]
theorem xpa
    {M : Type*} [Qc M] [Qd E M] [Qe (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (D : aO g)
    {epsilon : ℝ} (N : amn g epsilon) (cQ : epsilon ≤ 1 / 200)
    {x : M} (hx : x ∈ N.carrier) : D.aF x ≤ 72 * N.scale := by
  obtain ⟨_, _, hB⟩ := rH.jN2
  obtain ⟨_, horder⟩ := M45.jS9 N.epsilon_pos cQ
  obtain ⟨f, V, gB, DB, hfzero, hV, aNU, hf, hinv, kq, acN, adD⟩ :=
    hB N (by linarith) horder (N.inverse x)
  have fW6 : f 0 = x := hfzero.trans (N.z7 hx)
  obtain ⟨gE, DE, W, hW, aTp, hWV, d7⟩ :=
    M45.iu5 g hV aNU hf hinv
  let gQ := aEY gE N.scale N.iO
  let DQ := byK gE DE N.scale N.iO
  have hcoeff : gQ.jd =ᶠ[𝓝 0]
      (fun y => N.scale • g.c7 f y) := by
    filter_upwards [hW.mem_nhds aTp] with y hy
    exact congrArg (fun B => N.scale • B) (d7 y hy)
  obtain ⟨_, _, yJ⟩ := adD gQ hcoeff
  have j4 := xo9 DB DQ 0 N.epsilon_pos.le
    cQ kq acN (fun j hj => yJ j (by omega))
  have ad5 (y : E) (hy : y ∈ W) (v w : E) :
      gE.inner y v w = g.inner (f y) (mfderiv (𝓡 3) (𝓡 3) f y v)
        (mfderiv (𝓡 3) (𝓡 3) f y w) :=
    congrArg (fun B => B v w) (d7 y hy)
  have jg : DQ.aF 0 = DE.aF 0 / N.scale :=
    M13.bgV gE gQ (Diffeomorph.refl (𝓡 3) E ∞)
      N.scale N.iO (rH.c2z N.iO) DE DQ 0
  rw [jg, DE.av9 D hW (hf.mono hWV) ad5 aTp,
    fW6] at j4
  exact (div_le_iff₀ N.iO).mp j4
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.je
variable {M N : Type*} [Qc M] [Qc N]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qd (Qa ℝ (Fin 3)) N]
  [Qe (𝓡 3) ∞ M] [Qe (𝓡 3) ∞ N]
  {g : RiemannianMetric 3 M} {h : RiemannianMetric 3 N}
theorem xo7
    (D : aO g) (x : M) (v w : Qb (𝓡 3) x) :
    -D.agn x ≤ D.oH x v w := by
  apply D.kG1 x
    (neg_nonpos.mpr (le_max_right _ _)) _ v w
  intro a b haa hbb hab
  exact M36.iuy D x
    ⟨haa, hbb, hab⟩
theorem xo8 [T2Space N]
    (D : aO g) (D' : aO h) {Q : ℝ} (hQ : 0 < Q)
    {f : M → N} {U : Set M} (hU : IsOpen U)
    (hf : Qg (𝓡 3) (𝓡 3) ∞ f U)
    (d7 : ∀ y ∈ U, ∀ v w : Qb (𝓡 3) y,
      g.inner y v w = Q * h.inner (f y)
        (mfderiv (𝓡 3) (𝓡 3) f y v) (mfderiv (𝓡 3) (𝓡 3) f y w))
    {x : M} (hx : x ∈ U) (v w : Qb (𝓡 3) x) :
    D.oH x v w = D'.oH (f x)
      (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w) / Q := by
  have hlocal := M36.cyk D
    (M13.aol D' Q hQ) hU hf d7 hx v w
  refine hlocal.trans ?_
  simpa only [Diffeomorph.coe_refl, mfderiv_id, ContinuousLinearMap.id_apply, id_eq]
    using M13.dkO h (M13.ado h Q hQ)
      (Diffeomorph.refl (𝓡 3) N ∞) Q hQ (M13.aNS h Q hQ)
      D' (M13.aol D' Q hQ) (f x)
        (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w)
theorem pFr [T2Space N]
    (D : aO g) (D' : aO h) {Q eta : ℝ} (hQ : 0 < Q)
    {f : M → N} {U : Set M} (hU : IsOpen U)
    (hf : Qg (𝓡 3) (𝓡 3) ∞ f U)
    (d7 : ∀ y ∈ U, ∀ v w : Qb (𝓡 3) y,
      g.inner y v w = Q * h.inner (f y)
        (mfderiv (𝓡 3) (𝓡 3) f y v) (mfderiv (𝓡 3) (𝓡 3) f y w))
    {x : M} (hx : x ∈ U)
    (abH : D'.agn (f x) ≤ eta * Q)
    (v w : Qb (𝓡 3) x) : -eta ≤ D.oH x v w := by
  rw [xo8 D D' hQ hU hf d7 hx v w]
  apply (le_div_iff₀ hQ).mpr
  have hbound := xo7 D' (f x)
    (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w)
  linarith only [abH, hbound]
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem xrh
    {M : Type u} [Qc M] [Qd E M]
    [Qe (𝓡 3) ∞ M] [T2Space M]
    (g : RiemannianMetric 3 M) (D : aO g)
    (Q : ℝ) (hQ : 0 < Q) (center : M)
    (DC : aO (RiemannianMetric.aFF
      (M13.ado g Q hQ) center))
    (z : Poincare.atD E center) :
    DC.aF z = D.aF z.val / Q := by
  let h : RiemannianMetric 3 M := M13.ado g Q hQ
  let DH : aO h := h.abj
  let C := Poincare.atD E center
  have hscalar := DC.av9 DH
    (f := (Subtype.val : C → M)) isOpen_univ
    (Poincare.auM (𝓡 3) C).contMDiff.contMDiffOn
    (fun _ _ _ _ => rfl) (mem_univ z)
  exact hscalar.trans (M13.bgV g h
    (Diffeomorph.refl (𝓡 3) M ∞) Q hQ
    (M13.aNS g Q hQ) D DH z.val)
theorem xri
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓡 3) ∞ M]
    (U : ℕ → Opens E) [∀ i, Nonempty (U i)] (i : ℕ)
    (e : U i → M) (he : Topology.IsOpenEmbedding e)
    (hs : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e) :
    let a := adN.aeT
      (fun j => (U j : Set E)) (fun j => (U j).isOpen) e
    ∃ f : PartialDiffeomorph (𝓡 3) (𝓡 3) E M ∞,
      (f : E → M) = a ∧ f.source = U i ∧ f.target = a '' (U i : Set E) := by
  let a := adN.aeT
    (fun j => (U j : Set E)) (fun j => (U j).isOpen) e
  have ha : (fun x : U i => a x.val) = e := by
    funext x
    exact adN.a6H
      (fun j => (U j : Set E)) (fun j => (U j).isOpen) e x
  have hopen : Topology.IsOpenEmbedding (fun x : U i => a x.val) := ha ▸ he
  have hlocal : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ a (U i) := by
    intro x
    have hcomp : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
        (a ∘ (Subtype.val : U i → E)) x := by
      change IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun y : U i => a y.val) x
      rw [ha]
      exact hs x
    exact (Poincare.auM (𝓡 3) (U i) x).of_comp hcomp
  exact jTb (U i).isOpen hopen hlocal
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.je
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
theorem eUQ (g : RiemannianMetric 3 M)
    {Q : ℝ} (hQ : 0 < Q) (p : M) (r : ℝ) :
    RiemannianMetric.ball (M13.ado g Q hQ) p r =
      g.ball p (r / Real.sqrt Q) := by
  let f := Diffeomorph.refl (𝓡 3) M ∞
  have hf : ame g (M13.ado g Q hQ) f Q := by
    intro x v w
    simp only [f, Diffeomorph.coe_refl, mfderiv_id]
    rfl
  have h := M13.homothety_ball_image g (M13.ado g Q hQ)
    f Q hQ hf p (r / Real.sqrt Q)
  have hs : Real.sqrt Q * (r / Real.sqrt Q) = r := by
    field_simp [(Real.sqrt_pos.mpr hQ).ne']
  simpa only [f, Diffeomorph.coe_refl, id_eq, image_id', hs] using h.symm
variable [T3Space M] [Qh M] [Qi M]
theorem pGA (g : RiemannianMetric 3 M)
    {Q : ℝ} (hQ : 0 < Q) (A : Set M) :
    m7 (M13.ado g Q hQ) A =
      ENNReal.ofReal (Real.sqrt Q ^ 3) * m7 g A := by
  let f := Diffeomorph.refl (𝓡 3) M ∞
  have hf : ame g (M13.ado g Q hQ) f Q := by
    intro x v w
    simp only [f, Diffeomorph.coe_refl, mfderiv_id]
    rfl
  have h := M13.homothety_volume_image g (M13.ado g Q hQ) f Q hQ hf A
  have hp : Real.rpow Q ((3 : ℝ) / 2) = Real.sqrt Q ^ 3 := by
    rw [Real.rpow_eq_pow, Real.rpow_div_two_eq_sqrt (3 : ℝ) hQ.le]
    exact_mod_cast Real.rpow_natCast (Real.sqrt Q) 3
  simpa only [f, Diffeomorph.coe_refl, image_id, Nat.cast_ofNat, hp] using h
theorem xsR
    (g : RiemannianMetric 3 M) {Q v r : ℝ} (hQ : 0 < Q) (p : M)
    (hvol : ENNReal.ofReal (v / Real.sqrt Q ^ 3) ≤
      m7 g (g.ball p (r / Real.sqrt Q))) :
    ENNReal.ofReal v ≤ m7 (M13.ado g Q hQ)
      (RiemannianMetric.ball (M13.ado g Q hQ) p r) := by
  rw [eUQ g hQ, pGA g hQ]
  have hc : 0 < Real.sqrt Q ^ 3 := pow_pos (Real.sqrt_pos.mpr hQ) _
  calc
    ENNReal.ofReal v = ENNReal.ofReal (Real.sqrt Q ^ 3) *
        ENNReal.ofReal (v / Real.sqrt Q ^ 3) := by
      rw [← ENNReal.ofReal_mul hc.le]
      congr 1
      field_simp [hc.ne']
    _ ≤ _ := mul_le_mul_right hvol _
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.je
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qh M] [Qi M] [T3Space M] [SecondCountableTopology M]
theorem xtc
    (g : RiemannianMetric 3 M) (D : aO g) (p0 p : M)
    {A R r K v s : ℝ} (hK : 0 ≤ K) (hA : 0 < A) (hr : 0 < r) (hv : 0 < v)
    (hAR : A ≤ R) (hAr : A + r ≤ R) (hp : p ∈ g.ball p0 A)
    (hcompact : Qm (closure (g.ball p0 (5 * R))))
    (kq : ∀ x ∈ g.ball p0 (5 * R), D.iQ x ≤ K)
    (hvol : ENNReal.ofReal v ≤ g.e6 (g.ball p0 r))
    (hs : 0 < s) (hsR : s ≤ R) :
    0 < RiemannianMetric.cza 3 K R v s ∧
      ENNReal.ofReal (RiemannianMetric.cza 3 K R v s) ≤
        m7 g (g.ball p s) ∧
      m7 g (g.ball p s) < ⊤ := by
  have hR : 0 < R := hA.trans_le hAR
  have hbase : g.ball p0 r ⊆ g.ball p R := by
    intro x hx
    have fJF : g.edist p p0 < ENNReal.ofReal A := by
      have hp' : g.edist p0 p < ENNReal.ofReal A := hp
      simpa only [RiemannianMetric.edist, Manifold.riemannianEDist_comm] using hp'
    calc
      g.edist p x ≤ g.edist p p0 + g.edist p0 x := M36.cuN g p p0 x
      _ < ENNReal.ofReal A + ENNReal.ofReal r := ENNReal.add_lt_add fJF hx
      _ = ENNReal.ofReal (A + r) := (ENNReal.ofReal_add hA.le hr.le).symm
      _ ≤ ENNReal.ofReal R := ENNReal.ofReal_le_ofReal hAr
  have abo : closure (g.ball p (2 * R)) ⊆ g.ball p0 (5 * R) :=
    g.gE9 hA.le (by positivity) (by linarith) hp
  have hc : Qm (closure (g.ball p (2 * R))) :=
    hcompact.of_isClosed_subset isClosed_closure (abo.trans subset_closure)
  have hb := g.gqm D p
    (by norm_num) hK hR hv hc (fun x hx => kq x (abo (subset_closure hx)))
    (hvol.trans (measure_mono hbase)) hs hsR
  have hcs : Qm (closure (g.ball p s)) :=
    hc.of_isClosed_subset isClosed_closure (closure_mono (fun x hx =>
      hx.trans_le (ENNReal.ofReal_le_ofReal (by linarith : s ≤ 2 * R))))
  refine ⟨hb.1, ?_, Proofs.M15.jAV g p s hcs⟩
  simpa only [Proofs.M15.auP] using hb.2
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
namespace bTN
variable {g₀ : k5} {K : agd}
    {P : aEX} {slice : ℝ → l5.{u}}
    {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {T : ℝ}
theorem lKx
    {a0T : ℝ → l5.{u}}
    (E : amG g₀ K P slice metric T)
    (e : Diffeomorph (𝓡 3) (𝓡 3)
      (a0T E.kQ).carrier (slice E.kQ).carrier ∞)
    (t : Set.Ico E.kQ T) :
    ame ((E.aiO.a5z e).metric t.1)
      (E.aiO.metric t.1) e 1 := by
  intro x v w
  simpa only [one_mul] using
    (E.aiO.eOe e t.1 x v w).symm
structure ipQ
    {g₀ : k5} {K : agd}
    {P : aEX} {slice a0T : ℝ → l5.{u}}
    {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {T : ℝ}
    (E : amG g₀ K P slice metric T)
    (p : Diffeomorph (𝓡 3) (𝓡 3)
      (slice E.kQ).carrier (a0T E.kQ).carrier ∞) where
  cm7 :
    a6T (a0T E.kQ) E.terminal
      (E.aiO.a5z p.symm).metric E.ani
      (fun x => E.aaA.map (p.symm x))
      (p.symm ⁻¹' E.aBF) T
theorem jNz
    {g₀ : k5} {K : agd}
    {P : aEX} {slice a0T : ℝ → l5.{u}}
    {metric : ∀ t, RiemannianMetric 3 (slice t).carrier}
    {T : ℝ}
    (E : amG g₀ K P slice metric T)
    (p : Diffeomorph (𝓡 3) (𝓡 3)
      (slice E.kQ).carrier (a0T E.kQ).carrier ∞)
    (U : Set (slice E.kQ).carrier) :
    (fun x => E.aaA.map (p.symm x)) '' (p.symm ⁻¹' U) =
      E.aaA.map '' U := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨p.symm x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨p x, ?_, ?_⟩
    · change p.symm (p x) ∈ U
      simpa using hx
    · simp
end bTN
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.M51
open M10
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [T3Space M] [Qh M] [Qi M]
theorem wEq (g : RiemannianMetric n M)
    {U : Set M} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < m7 g U := by
  obtain ⟨p, hp⟩ := hne
  let e := (chartAt (Qa ℝ (Fin n)) p).symm
  let A := e.source ∩ e ⁻¹' U
  have he : Qg (𝓡 n) (𝓡 n) 1 e e.source := contMDiffOn_chart_symm
  have hei : Qg (𝓡 n) (𝓡 n) 1 e.symm e.target := contMDiffOn_chart
  have heD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn one_ne_zero, hei.mdifferentiableOn one_ne_zero⟩
  have hA : IsOpen A := e.isOpen_inter_preimage hU
  have bo3 : A ⊆ e.source := inter_subset_left
  have bz7 : A.Nonempty := by
    refine ⟨chartAt (Qa ℝ (Fin n)) p p, ?_, ?_⟩
    · exact (chartAt (Qa ℝ (Fin n)) p).map_source (mem_chart_source _ _)
    · change (chartAt (EuclideanSpace ℝ (Fin n)) p).symm
        (chartAt (Qa ℝ (Fin n)) p p) ∈ U
      simpa only [(chartAt (EuclideanSpace ℝ (Fin n)) p).left_inv
        (mem_chart_source _ _)] using hp
  have hj : AEMeasurable (fun y ↦ ENNReal.ofReal (asc g e y))
      (volume.restrict A) :=
    (ENNReal.continuous_ofReal.comp_continuousOn (fun y hy ↦
      (dbU g (he.contMDiffAt
        (e.open_source.mem_nhds (bo3 hy)))).continuousWithinAt)).aemeasurable
      hA.measurableSet
  have al5 : 0 < ∫⁻ y in A, ENNReal.ofReal (asc g e y) := by
    apply bot_lt_iff_ne_bot.mpr
    intro hz
    obtain ⟨y, hy, hzero⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (hA.measure_ne_zero volume bz7) ((lintegral_eq_zero_iff' hj).mp hz)
    exact (ENNReal.ofReal_pos.mpr
      (evZ g (heD.mfderiv_bijective (bo3 hy)).injective)).ne' hzero
  rw [← M10.cBa g e he hei
    hA.measurableSet bo3] at al5
  exact al5.trans_le (measure_mono (by
    rintro _ ⟨y, hy, rfl⟩
    exact hy.2))
theorem wBr (g : RiemannianMetric n M) (x : M) :
    0 < m7 g (connectedComponent x) := by
  let : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (Qa ℝ (Fin n)) M
  exact wEq g isOpen_connectedComponent
    ⟨x, mem_connectedComponent⟩
end PoincareMT.M51
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped intervalIntegral
universe u
namespace PoincareMT.Proofs.wI
theorem l0w {K : agd}
    (p : afC K) {T : ℝ}
    (hT : T ≤ wO (p.i + 1)) :
    3 * Real.sqrt (T - wO (p.i - 1)) < aPZ p := by
  have hH : 0 < wO (p.i + 1) := by unfold wO; positivity
  have hstart : 0 ≤ wO (p.i - 1) := by unfold wO; positivity
  have hroot : 0 < Real.sqrt (wO (p.i + 1)) := Real.sqrt_pos.mpr hH
  have hmono := Real.sqrt_le_sqrt (show T - wO (p.i - 1) ≤
    wO (p.i + 1) by linarith)
  unfold aPZ
  nlinarith [mul_nonneg hH.le hroot.le]
theorem pYJ (P : aBn.{u})
    {K : agd} (p : afC K)
    {F : kW.{u}} {O : adG F}
    (old : apF p F O) (hnext : bMw p O)
    {D : bcN F O} (H : ccb D)
    {tau : ℝ} {y : H.e9.geometry.toacL.Point}
    (path : zH H.e9.geometry.toacL D.time 0 tau
      ((H.e9.geometry.ag2 D.time).identification H.center).val y)
    (kB : tau ≤ D.time - wO (p.i - 1))
    (abf : ag5 H.e9.geometry.toacL path < aPZ p) :
    (∫ s in 0..tau, Real.sqrt s * bwk path s) ≤ ddE p := by
  have hstart : 0 ≤ wO (p.i - 1) := by unfold wO; positivity
  have jUE : tau ≤ D.time := by linarith
  have ko : Icc (D.time - tau) D.time ⊆ H.e9.history.generalized.interval := by
    rw [H.e9.history.aPg]
    intro t ht
    exact ⟨by linarith [ht.1], ht.2⟩
  have hscalar := l9w P old H.e9 path
    D.agF jUE ko
  have hbound := pLN P.m12 path (K := 6) (by norm_num)
    (fun s hs => hscalar s ⟨hs.1.le, hs.2.le⟩)
  have ixe : tau ≤ wO (p.i + 1) :=
    jUE.trans (D.agF.2.le.trans hnext.2)
  have hH : 0 ≤ wO (p.i + 1) := by unfold wO; positivity
  have bHJ := mul_le_mul ixe (Real.sqrt_le_sqrt ixe)
    (Real.sqrt_nonneg tau) hH
  unfold ddE
  nlinarith
theorem yi7 (P : aBn.{u})
    {K : agd} (p : afC K)
    {F : kW.{u}} {O : adG F}
    (old : apF p F O) (hnext : bMw p O)
    {D : bcN F O} (H : ccb D)
    {tau : ℝ} {y : H.e9.geometry.toacL.Point}
    (path : zH H.e9.geometry.toacL D.time 0 tau
      ((H.e9.geometry.ag2 D.time).identification H.center).val y)
    (kB : tau ≤ D.time - wO (p.i - 1))
    (abf : ag5 H.e9.geometry.toacL path < aPZ p) :
    Qn (k6.aFz path) volume 0 (Real.sqrt tau) ∧
      (∫ s in 0..Real.sqrt tau, k6.aFz path s) ≤
        2 * ddE p := by
  refine ⟨?_, (l0q P.m12 path).trans ?_⟩
  · change IntervalIntegrable (fun s =>
      H.e9.geometry.toacL.e9.q8.inner (path.curve (s ^ 2))
        ((2 * s) • path.zP (s ^ 2))
        ((2 * s) • path.zP (s ^ 2))) volume 0 (Real.sqrt tau)
    simpa only [Real.sqrt_zero] using
      k6.d9k path P.m12
  · exact mul_le_mul_of_nonneg_left
      (pYJ P p old hnext H path kB abf) (by norm_num)
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.Proofs.M11
export Poincare.l9.Realization (bTp)
end PoincareMT.Proofs.M11
namespace PoincareMT.Proofs.M11
export Poincare.l9.Realization (dCs)
end PoincareMT.Proofs.M11
namespace PoincareMT.M08
export PoincareMT.acL (eQU)
end PoincareMT.M08
namespace PoincareMT.Proofs.wI
variable {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN 3 X time I}
  (j : G.jN.index)
  (lift : G.Point → (G.oZ.interval (G.jN.interval j)).Point ×
    G.jN.wA j) (x0 : G.jN.wA j)
private noncomputable local instance cIM :
    Qp (Qa ℝ (Fin 3) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance cA5 :
    Qs ℝ (Qa ℝ (Fin 3) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private noncomputable local instance c1t :
    Qp
      (Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance cA6 :
    Qs ℝ
      (Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
noncomputable def edv (q : G.Point) :
    Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ :=
  Proofs.M11.bTp (G.jN.metric j).metric x0
    ((lift q).1.val, (lift q).2.val)
theorem jYI (q : G.Point) (v w : Qa ℝ (Fin 3)) :
    edv j lift x0 q v w =
      ((G.jN.metric j).metric (lift q).1.val).inner (lift q).2 v w :=
  k6.dSa _ _ _ _ _ _ _
theorem l9S {U : Set G.Point}
    (hlift : Qg (gI 3) (gI 3) ∞ lift U) :
    Qk (edv j lift x0) U := by
  apply (Proofs.M11.dCs (G.jN.metric j).metric
    (G.jN.interval j).domain (G.jN.metric j).smooth x0).continuousOn.comp
      ((continuous_subtype_val.comp_continuousOn hlift.continuousOn.fst).prodMk
        (continuous_subtype_val.comp_continuousOn hlift.continuousOn.snd))
  intro q _
  refine ⟨(lift q).1.property, ?_⟩
  change (lift q).2.val ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) x0).target
  rw [(G.jN.wA j).dov]
  exact (lift q).2.property
theorem ynP {U K : Set G.Point}
    (hlift : Qg (gI 3) (gI 3) ∞ lift U)
    (hK : Qm K) (hKU : K ⊆ U) :
    ∃ c : ℝ, 0 < c ∧ ∀ q ∈ K, ∀ v : Qa ℝ (Fin 3),
      c * ‖v‖ ^ 2 ≤ edv j lift x0 q v v := by
  apply M08.eQU hK (edv j lift x0)
    ((l9S j lift x0 hlift).mono hKU)
  intro q _ v hv
  rw [jYI]
  exact ((G.jN.metric j).metric (lift q).1.val).pos (lift q).2 v hv
theorem p0a {T tau : ℝ} {x y : G.Point}
    (p : zH G T 0 tau x y) {U : Set G.Point}
    (hlift : Qg (gI 3) (gI 3) ∞ lift U)
    (hright : ∀ q ∈ U, (G.jN.cylinder j).tol9 (lift q) = q)
    {a b s : ℝ} (ha : 0 ≤ a) (hb : b ≤ Real.sqrt tau) (hs : s ∈ Ioo a b)
    (hsrc : ∀ r ∈ Icc a b, p.curve (r ^ 2) ∈ U) :
    edv j lift x0 (p.curve (s ^ 2))
      (deriv (fun r => (lift (p.curve (r ^ 2))).2.val) s)
      (deriv (fun r => (lift (p.curve (r ^ 2))).2.val) s) = k6.aFz p s := by
  have hab := hs.1.trans hs.2
  have hb0 := ha.trans hab.le
  have hab2 : a ^ 2 < b ^ 2 := (sq_lt_sq₀ ha hb0).mpr hab
  have hb2 : b ^ 2 ≤ tau := by
    simpa only [Real.sq_sqrt p.ad4.le] using
      (sq_le_sq₀ hb0 (Real.sqrt_nonneg tau)).mpr hb
  let q := k6.iij p (a ^ 2) (b ^ 2) (sq_nonneg a) hab2 hb2
  have jtz : ∀ r ∈ nU (a ^ 2) (b ^ 2), q.curve (r ^ 2) ∈ U := by
    intro r hr
    apply hsrc r
    simpa only [nU, Real.sqrt_sq ha, Real.sqrt_sq hb0] using hr
  have hsq : s ∈ Ioo (Real.sqrt (a ^ 2)) (Real.sqrt (b ^ 2)) := by
    simpa only [Real.sqrt_sq ha, Real.sqrt_sq hb0] using hs
  have h := k6.o1S q j lift x0 hlift hright jtz hsq
  have lB := k6.c1u q j lift hright
    (k6.c1y q (Ioo_subset_Icc_self hsq))
    (jtz s (Ioo_subset_Icc_self hsq))
  change (lift (p.curve (s ^ 2))).1.val = T - s ^ 2 at lB
  unfold edv
  rw [lB]
  exact h
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory Manifold
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.Proofs.wI
variable {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN 3 X time I}
  {T tau : ℝ} {x y : G.Point}
theorem yn7 (p : zH G T 0 tau x y)
    {s : ℝ} (hs : s ∈ Ioo 0 (Real.sqrt tau)) :
    (show ℝ from mfderiv (gI 3) 𝓘(ℝ) G.e9.rW
      (p.curve (s ^ 2))
      (mfderiv 𝓘(ℝ, ℝ) (gI 3) (fun r => p.curve (r ^ 2)) s 1)) =
        -(2 * s) := by
  have ht : s ^ 2 ∈ Ioo 0 tau :=
    ⟨sq_pos_of_pos hs.1, (Real.lt_sqrt hs.1.le).mp hs.2⟩
  have hp := ((p.a2Y _ ht).contMDiffAt (isOpen_Ioo.mem_nhds ht)).mdifferentiableAt
    (by simp)
  have hsq : HasDerivAt (fun r : ℝ => r ^ 2) (2 * s) s := by
    simpa using hasDerivAt_pow 2 s
  have fP8 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => r ^ 2) s (1 : ℝ) =
      (2 * s) • (1 : Qb 𝓘(ℝ, ℝ) (s ^ 2)) := by
    have hv := congrArg (fun L : Qb 𝓘(ℝ, ℝ) s →L[ℝ]
      Qb 𝓘(ℝ, ℝ) (s ^ 2) => L 1) hsq.hasFDerivAt.hasMFDerivAt.mfderiv
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => r ^ 2) s (1 : ℝ) =
      (ContinuousLinearMap.toSpanSingleton ℝ (2 * s)) (1 : ℝ) at hv
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul, smul_eq_mul,
      mul_one, one_mul] using hv
  have hchain := mfderiv_comp_apply s (f := fun r : ℝ => r ^ 2) (g := p.curve)
    hp hsq.differentiableAt.mdifferentiableAt (1 : ℝ)
  rw [fP8, map_smul, p.a5B _ ht] at hchain
  let dt : Qb (gI 3) (p.curve (s ^ 2)) →L[ℝ] ℝ :=
    mfderiv (gI 3) 𝓘(ℝ) G.e9.rW (p.curve (s ^ 2))
  have lB : dt (G.e9.ajt (p.curve (s ^ 2))) = 1 :=
    G.e9.ajt_normalized _
  have aPC : dt (p.zP (s ^ 2)).val = 0 :=
    (p.zP (s ^ 2)).property
  change dt (mfderiv 𝓘(ℝ, ℝ) (gI 3)
    (p.curve ∘ fun r => r ^ 2) s 1) = _
  rw [hchain, map_smul, map_add, map_neg, lB, aPC]
  simp only [smul_eq_mul, add_zero, mul_neg, mul_one]
theorem yn8 (p : zH G T 0 tau x y)
    {s : ℝ} (hs : s ∈ Ioo 0 (Real.sqrt tau)) :
    k6.dCj G.e9 (p.curve (s ^ 2))
      (mfderiv 𝓘(ℝ, ℝ) (gI 3) (fun r => p.curve (r ^ 2)) s 1)
      (mfderiv 𝓘(ℝ, ℝ) (gI 3) (fun r => p.curve (r ^ 2)) s 1) =
        k6.aFz p s + 4 * s ^ 2 := by
  have r8 := k6.fQJ p (by simpa only [Real.sqrt_zero] using hs)
  rw [k6.aEb] at r8
  rw [k6.lt7, r8, yn7 p hs]
  unfold k6.aFz
  ring
theorem yn9 (p : zH G T 0 tau x y)
    {D a b C : ℝ}
    (aOh : Qn (k6.aFz p) volume 0 (Real.sqrt tau))
    (hbound : (∫ s in 0..Real.sqrt tau, k6.aFz p s) ≤ D)
    (ha : 0 ≤ a) (hb : b ≤ Real.sqrt tau) (hab : a ≤ b) (hC : 0 < C) :
    k6.cbi G.e9 (p.curve (a ^ 2)) (p.curve (b ^ 2)) ≤
      ENNReal.ofReal ((D + 4 * tau * Real.sqrt tau + (b - a) * C ^ 2) / (2 * C)) := by
  have kB : 0 ≤ tau := p.ad4.le
  have yoa := jYt p
  have lB : Qn (fun s : ℝ => 4 * s ^ 2) volume 0 (Real.sqrt tau) :=
    (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable _ _
  have hint := aOh.add lB
  have hsub : Icc a b ⊆ Icc 0 (Real.sqrt tau) := Icc_subset_Icc ha hb
  have cgJ : Ioo a b ⊆ Ioo 0 (Real.sqrt tau) := Ioo_subset_Ioo ha hb
  have kL : (∫ s in 0..Real.sqrt tau, k6.aFz p s + 4 * s ^ 2) ≤
      D + 4 * tau * Real.sqrt tau := by
    rw [intervalIntegral.integral_add aOh lB]
    apply add_le_add hbound
    have h := intervalIntegral.integral_mono_on (Real.sqrt_nonneg tau) lB
      (intervalIntegrable_const (c := 4 * tau)) (fun s hs => by
        have hs2 : s ^ 2 ≤ tau := by
          simpa only [Real.sq_sqrt kB] using
            (sq_le_sq₀ hs.1 (Real.sqrt_nonneg tau)).mpr hs.2
        linarith)
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using h
  have hnonneg (s : ℝ) : 0 ≤ k6.aFz p s + 4 * s ^ 2 := by
    exact add_nonneg (yoa s) (mul_nonneg (by norm_num) (sq_nonneg s))
  have hpart : (∫ s in a..b, k6.aFz p s + 4 * s ^ 2) ≤
      D + 4 * tau * Real.sqrt tau :=
    (intervalIntegral.integral_mono_interval ha hab hb (ae_of_all _ hnonneg) hint).trans kL
  rcases hab.eq_or_lt with heq | hlt
  · subst b
    rw [k6.lt6]
    exact bot_le
  · have hcont := (k6.cug p).mono
      (show Icc a b ⊆ nU 0 tau by
        simpa only [nU, Real.sqrt_zero] using hsub)
    have hreg := (k6.gAD p).mono
      (show Ioo a b ⊆ Ioo (Real.sqrt 0) (Real.sqrt tau) by
        simpa only [Real.sqrt_zero] using cgJ)
    have yob := hint.mono_set (by rw [uIcc_of_le hab,
      uIcc_of_le (Real.sqrt_nonneg tau)]; exact hsub)
    have h := yoc G.e9 hlt hC
      hcont hreg yob hnonneg (fun s hs =>
        (yn8 p (cgJ hs)).le)
    exact h.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (add_le_add hpart le_rfl) (by positivity)))
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory Function
open scoped Manifold ContDiff Topology intervalIntegral
universe u
namespace PoincareMT.Proofs.M12
end PoincareMT.Proofs.M12
open PoincareMT.aDq.l9
namespace PoincareMT.M08
export PoincareMT.acL (apu)
end PoincareMT.M08
namespace PoincareMT.Proofs.wI
open PoincareMT.Proofs.M12
theorem yiC
    {F : uO.{u}} (G : boH F)
    (j5 : aaM.{u} 3)
    {C : l5.{u}} [CompactSpace C.carrier]
    {origin scale : ℝ} {J : mO}
    {U : TopologicalSpace.Opens C.carrier}
    (e : abI F C origin scale J.domain U)
    (hI : (ap5 origin scale e.iO J).domain ⊆ F.interval)
    (aMI : RiemannianMetric 3 C.carrier) {rho : ℝ} (jD : 0 < rho)
    (hbound : ∀ (s : ℝ) (hs : s ∈ J.domain) (z : U)
      (v : Qb (𝓡 3) z.val),
      scale * ((1 / 2 : ℝ) * aMI.inner z.val v v) ≤ e.abL s hs z.val v v)
    (center : C.carrier) (hsource : (U : Set C.carrier) = aMI.ball center (rho / 2))
    {T tau b : ℝ} {x y : G.toacL.Point}
    (p : zH G.toacL T 0 tau x y)
    (hb : 0 < b) (a8a : b ≤ Real.sqrt tau)
    (himage : MapsTo (fun s => p.curve (s ^ 2)) (Ioo 0 b)
      (range (ato G.realization e)))
    (yiJ : G.realization.e9.rW (p.curve (b ^ 2)) ∈
      (ap5 origin scale e.iO J).domain)
    (hout : p.curve (b ^ 2) ∉ range (ato G.realization e))
    (z : (G.realization.oZ.interval
      (ap5 origin scale e.iO J)).Point × U)
    (hbase : p.curve 0 = ato G.realization e z) (hcenter : z.2.val = center) :
    rho ^ 2 / (16 * b) ≤ ∫ t in 0..tau, Real.sqrt t * bwk p t := by
  have hsub : Ioo 0 b ⊆ Ioo (Real.sqrt 0) (Real.sqrt tau) := by
    simpa only [Real.sqrt_zero] using Ioo_subset_Ioo le_rfl a8a
  obtain ⟨beta, heq, _, l7, lB, zQ⟩ :=
    pYz G e hI aMI (1 / 2) hbound (nonempty_Ioo.mpr hb)
      isOpen_Ioo ((k6.gAD p).mono hsub) himage
  have hpoint : ∀ s ∈ Ioo 0 b,
      (1 / 2 : ℝ) * M08.apu aMI (fun r => (beta r).2.val) s ≤
        k6.aFz p s := by
    intro s hs
    have h := zQ s hs
    change (1 / 2 : ℝ) * M08.apu aMI (fun r => (beta r).2.val) s ≤
      G.toacL.e9.q8.inner (p.curve (s ^ 2))
        (k6.aEb G.toacL (fun r => p.curve (r ^ 2)) s)
        (k6.aEb G.toacL (fun r => p.curve (r ^ 2)) s) at h
    rw [k6.fQJ p (hsub hs)] at h
    exact h
  have hk : Qn (k6.aFz p) volume 0 b := by
    have kL := k6.d9k p j5
    simp only [Real.sqrt_zero] at kL
    apply kL.mono_set
    rw [uIcc_of_le hb.le, uIcc_of_le (Real.sqrt_nonneg tau)]
    exact Icc_subset_Icc le_rfl a8a
  obtain ⟨hfinite, dCI⟩ := l9c aMI hb.le
    (by norm_num : (0 : ℝ) < 1 / 2) l7 (k6.aFz p) hk hpoint
  obtain ⟨xi, hxi, aap, l9d, yiK, bED⟩ :=
    pYA aMI hb l7 hfinite
  have cS2 : Qk (fun s => p.curve (s ^ 2)) (Icc 0 b) := by
    apply (k6.cug p).mono
    simpa only [nU, Real.sqrt_zero] using Icc_subset_Icc le_rfl a8a
  have apV : EqOn (fun t => (beta t).2.val) xi (Ioo 0 b) := aap.symm
  have hstart : xi 0 = center := by
    have yiL : p.curve ((0 : ℝ) ^ 2) = ato G.realization e z := by
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using hbase
    exact (pYB G.realization e hb ⟨le_rfl, hb.le⟩
      cS2 hxi.continuousOn beta heq apV z yiL).trans hcenter
  have o9 : xi b ∉ aMI.ball center (rho / 2) := by
    intro hx
    have hxU : xi b ∈ U := by
      change xi b ∈ (U : Set C.carrier)
      rwa [hsource]
    exact hout ⟨_, (pYC G.realization e hb ⟨hb.le, le_rfl⟩
      cS2 hxi.continuousOn beta heq apV lB yiJ hxU).symm⟩
  have hsep : ENNReal.ofReal (rho / 2) ≤ aMI.edist (xi 0) (xi b) := by
    rw [hstart]
    exact le_of_not_gt o9
  have hdist := pYD aMI hb (by positivity)
    hxi.continuousOn l9d yiK hsep
  rw [sub_zero, bED] at hdist
  have mo := yiI j5 p hb.le a8a
  apply (div_le_iff₀ (by positivity : 0 < 16 * b)).mpr
  nlinarith
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter Function
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.M12
end PoincareMT.Proofs.M12
open PoincareMT.aDq.l9
namespace PoincareMT.Proofs.wI
open PoincareMT.Proofs.M12
theorem l0u
    {F : kW.{u}} {W : al9 F}
    (H : apc W) (G : boH H.generalized)
    {t T A c mu theta : ℝ} (hT : t ∈ F.lG)
    [Nonempty (F.slice t).carrier] (htT : t < T)
    (ko : Icc 0 T ⊆ H.generalized.interval)
    (hA : F.n5.s9.radius + 5 < A / 2)
    (Q : ∀ i : Fin (F.event t hT).w6,
      cvd G (F.slice t) (F.metric t) ((F.event t hT).caps i).tip
        t T A (F.parameters.h t) c mu theta)
    (D : ∀ i, ddF H (Q i))
    {Z : Set H.generalized.point}
    (kO : ∀ v ∈ Z, ∀ i, v ∉ (Q i).gIj)
    (ahL : ∀ y : (H.generalized.slice t).carrier,
      (⟨t, y⟩ : H.generalized.point) ∈ Z →
        H.history.forward t
          (ko ⟨F.ao7 (F.aiI hT), htT.le⟩) y ∈
            fYi F t hT (A / 2)) :
    ∃ N : Set H.generalized.point, IsCompact N ∧ ∃ delta : ℝ, 0 < delta ∧
      ∀ v ∈ Z, v.1 ∈ Icc t (t + delta) → v ∈ N := by
  have ht0 : 0 ≤ t := F.ao7 (F.aiI hT)
  have hh : 0 < F.parameters.h t := F.parameters.h_pos t ht0
  have hsq : 0 < (F.parameters.h t) ^ 2 := sq_pos_of_pos hh
  have agt : 0 < A := by linarith [F.n5.s9.radius_pos]
  obtain ⟨b, htb, hbT, hNo⟩ :=
    rH.dpK F (F.aiI hT) htT
  have hJ : Icc t b ⊆ F.vO := by
    intro s hs
    exact W.afN (H.aPg ▸ ko ⟨ht0.trans hs.1, hs.2.trans hbT.le⟩)
  have hwin : Icc t b ⊆ H.generalized.interval :=
    fun _ hs => ko ⟨ht0.trans hs.1, hs.2.trans hbT.le⟩
  obtain ⟨hK, l7⟩ := jUI F t hT hA
  obtain ⟨N, hN, htrace⟩ := l9e H htb hJ hNo hwin
    hK l7
  have iJ : {s : ℝ | ∀ i, s < (Q i).top} ∈ 𝓝 t :=
    eventually_all.mpr (fun i => Iio_mem_nhds (Q i).ixn)
  obtain ⟨epsilon, hepsilon, hcap⟩ := Metric.mem_nhds_iff.mp iJ
  let delta := min ((b - t) / 2) (min (epsilon / 2) ((F.parameters.h t) ^ 2 / 4))
  have hd : 0 < delta :=
    lt_min (half_pos (sub_pos.mpr htb)) (lt_min (half_pos hepsilon) (by positivity))
  have hdb : delta < b - t := (min_le_left _ _).trans_lt (half_lt_self (sub_pos.mpr htb))
  have hde : delta < epsilon :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hepsilon)
  have ddh : delta ≤ (F.parameters.h t) ^ 2 / 4 :=
    (min_le_right _ _).trans (min_le_right _ _)
  have adJ : ∀ i, t + delta < (Q i).top := by
    apply hcap
    simpa only [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hd] using hde
  refine ⟨N, hN, delta, hd, ?_⟩
  rintro ⟨u, y⟩ hz hu
  change u ∈ Icc t (t + delta) at hu
  have hub : u ∈ Icc t b := ⟨hu.1, by linarith [hu.2]⟩
  apply htrace u hub y
  let S := F.am3 t b htb hJ hNo
  rcases hu.1.eq_or_lt with htu | htu
  · subst u
    have hinv : (S.identify ⟨t, hub⟩).symm (H.history.forward t (hwin hub) y) =
        H.history.forward t (hwin hub) y := by
      exact (S.bqI ((S.identify ⟨t, hub⟩).symm
        (H.history.forward t (hwin hub) y))).symm.trans
          ((S.identify ⟨t, hub⟩).apply_symm_apply _)
    rw [hinv]
    exact ahL y hz
  · generalize hs : (u - t) / (F.parameters.h t) ^ 2 = s
    have hs0 : 0 < s := hs ▸ div_pos (sub_pos.mpr htu) hsq
    have yi4 : s ≤ 1 / 2 := by
      rw [← hs, div_le_iff₀ hsq]
      linarith [hu.2]
    have lB : t + s / ((F.parameters.h t)⁻¹ ^ 2) = u := by
      rw [← hs, inv_pow, div_inv_eq_mul, div_mul_cancel₀ _ hsq.ne']
      ring
    have ahM (i : Fin (F.event t hT).w6) : s ∈ (Q i).interval.domain := by
      rw [(D i).aPg]
      refine ⟨hs0, ?_⟩
      rw [← hs, div_lt_div_iff_of_pos_right hsq]
      linarith [adJ i, hu.2]
    have hinner (i : Fin (F.event t hT).w6) :
        (S.identify ⟨u, hub⟩).symm (H.history.forward u (hwin hub) y) ∉
          (F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t / 2) := by
      cases lB
      exact (D i).yiZ H (Q i) agt hh htb hJ hNo
        (ahM i) yi4 hub y (kO _ hz i)
    intro hbad
    obtain ⟨i, hi⟩ := mem_iUnion.mp hbad
    apply hinner i
    have aao : (A / 2) * F.parameters.h t = A * F.parameters.h t / 2 := by ring
    simpa only [aao] using hi
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.M32
variable {M : Type u} [Qc M] [Qh M] [Qi M]
  [T3Space M] [Qd (Qa ℝ (Fin 2)) M]
  [Qe (𝓡 2) ∞ M] [CompactSpace M] [Qo M]
theorem xR3
    (g : RiemannianMetric 2 M) (D : aO g)
    (yZ : ∀ x, D.aaO x)
    (p : M) (hp : 0 < D.aF p) :
    ∃ oF : ℤ, (oF = 1 ∨ oF = 2) ∧
      ∀ (h : RiemannianMetric 2 M) (Dh : aO h),
        (∫ x, Dh.aF x ∂h.e6) =
          4 * Real.pi * (oF : ℝ) := by
  classical
  have hnonneg (x : M) : 0 ≤ D.aF x := by
    unfold aO.aF aO.e4
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      D.aLF x (yZ x) _ _
  have mo : 0 < ∫ x, D.aF x ∂g.e6 :=
    integral_pos_of_integrable_nonneg_nonzero D.ayr
      D.kQm hnonneg hp.ne'
  obtain ⟨T⟩ := Topology.Surface.jhQ
    (M := M)
  let oF : ℤ :=
    (Nat.card (Topology.Surface.Euler.ali
      T.refinement.coordinates T.refinement.basis) : ℤ) -
      Nat.card (Topology.Surface.aSA T.refinement.face) +
        Nat.card T.refinement.Child
  have oA (h : RiemannianMetric 2 M) (Dh : aO h) :
      (∫ x, Dh.aF x ∂h.e6) = 4 * Real.pi * (oF : ℝ) := by
    simpa only [oF, Int.cast_add, Int.cast_sub, Int.cast_natCast] using
      T.g88 Dh T.length_lt_one
  have aCV : 0 < 4 * Real.pi := by positivity
  rw [oA g D] at mo
  have pPa : 0 < (oF : ℝ) := (mul_pos_iff_of_pos_left aCV).mp mo
  have hbound := D.jeT
  rw [oA g D] at hbound
  have xR4 : (oF : ℝ) ≤ 2 := by
    apply (mul_le_mul_iff_right₀ aCV).mp
    nlinarith [hbound]
  have afkc : (0 : ℤ) < oF := by exact_mod_cast pPa
  have afkd : oF ≤ 2 := by exact_mod_cast xR4
  exact ⟨oF, by omega, oA⟩
end PoincareMT.M32
end
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
theorem pvH
    {J : Set ℝ} [Qo M] [T3Space M] [SecondCountableTopology M]
    (F : bY n M J) (T iE : ℝ) (hT : T ∈ J) (aaJ : 0 < iE)
    (ko : Set.Icc (T - iE) T ⊆ J)
    (acn : azg F (Set.Icc (T - iE) T)) :
    Nonempty (aKl F T iE) := by
  rcases jP9 F T iE hT aaJ ko acn with ⟨hL⟩
  exact pvJ F T iE hT aaJ ko acn
    aXQ hL
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
universe u
namespace PoincareMT
theorem wA0
    (P : aqZ.{u}) :
    fM1.{u} :=
  ⟨rH.wEN P⟩
end PoincareMT
end
