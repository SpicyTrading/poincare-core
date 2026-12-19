/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Path
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Order.WellFoundedSet
import Mathlib.Topology.Connected.TotallyDisconnected
import PoincareCore.Part128
import PoincareCore.Part126
import PoincareCore.Part124
import PoincareCore.Part127
local notation:max "Qa" => NormedAddCommGroup
local notation:max "Qb" => OpenPartialHomeomorph
local notation:max "Qc" => NormedSpace
local notation:max "Qd" => TopologicalSpace
local notation:max "Qe" => IsCompact
local notation:max "Qf" => DecidableEq
local notation:max "Qg" => ContinuousOn
local notation:max "Qh" => EuclideanSpace
local notation:max "Qi" => Continuous
local notation:max "Qj" => LocallyCompactSpace
local notation:max "Qk" => LocallyPathConnectedSpace
local notation:max "Ql" => ContDiff
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
private abbrev E2 := Qh Real (Fin 2)
theorem zG0
    {a b l u : Real} {U : Set E2} (hU : IsOpen U)
    (f : Real × Real -> E2) {W : Set (Real × Real)}
    (hW : IsOpen W) (afm : Icc a b ×ˢ Icc l u ⊆ W)
    (hf : ContDiffOn Real ∞ f W)
    (hinj : ∀ t ∈ Icc a b, InjOn (fun s => f (t, s)) (Icc l u))
    (hder : ∀ t ∈ Icc a b, ∀ s ∈ Icc l u, deriv (fun y => f (t, y)) s ≠ 0)
    (htrace : ∀ t ∈ Icc a b, ∀ s ∈ Icc l u, f (t, s) ∈ U) :
    ∃ K : Set E2, Qe K ∧ K ⊆ U ∧
      ∃ dQ : Real -> Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞,
      (∀ x, dQ a x = x) ∧
      Ql Real ∞ (fun z : Real × E2 => dQ z.1 z.2) ∧
      (∀ t x, x ∉ K -> dQ t x = x) ∧
      ∀ t ∈ Icc a b, ∀ s ∈ Icc l u, dQ t (f (a, s)) = f (t, s) := by
  obtain ⟨F, V, hF, hV, hKV, _, hFeq⟩ :=
    Poincare.Analysis.do3
      (isCompact_Icc.prod isCompact_Icc) hW afm f hf
  have heq (t : Real) (ht : t ∈ Icc a b) (s : Real) (hs : s ∈ Icc l u) :
      F (t, s) = f (t, s) := hFeq (hKV ⟨ht, hs⟩)
  have ceH (t : Real) (ht : t ∈ Icc a b) (s : Real) (hs : s ∈ Icc l u) :
      deriv (fun y => F (t, y)) s = deriv (fun y => f (t, y)) s := by
    apply Filter.EventuallyEq.deriv_eq
    have iJ : ∀ᶠ y in 𝓝 s, (t, y) ∈ V :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (hV.mem_nhds (hKV ⟨ht, hs⟩))
    exact iJ.mono (fun _ hy => hFeq hy)
  obtain ⟨K, hK, hKU, dQ, hi, hs, hfix, aR1⟩ :=
    zGq hU F hF (by
      intro t ht s hsl v hvl he
      apply hinj t ht hsl hvl
      simpa only [heq t ht s hsl, heq t ht v hvl] using he) (by
      intro t ht s hs
      rw [ceH t ht s hs]
      exact hder t ht s hs) (by
      intro t ht s hs
      rw [heq t ht s hs]
      exact htrace t ht s hs)
  refine ⟨K, hK, hKU, dQ, hi, hs, hfix, fun t ht s hs => ?_⟩
  simpa only [heq a ⟨le_rfl, ht.1.trans ht.2⟩ s hs, heq t ht s hs] using
    aR1 t ht s hs
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Reverse
open Poincare.Geometry.Euclidean
def brB (r : Real) : Real := (1 - r ^ 2) / (2 * r)
@[simp] theorem zT0 : brB 1 = 0 := by
  norm_num [brB]
theorem mwO {r R : Real} (hr : 0 < r) (hrR : r ≤ R) :
    brB R ≤ brB r := by
  have hR : 0 < R := hr.trans_le hrR
  apply (div_le_div_iff₀ (by positivity : 0 < 2 * R) (by positivity : 0 < 2 * r)).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hrR) (show 0 ≤ 1 + r * R by positivity)]
theorem qzh {R : Real} (hR : 1 ≤ R) (hR' : R ≤ 5 / 4) :
    -(1 / 4) ≤ brB R ∧ brB R ≤ 0 := by
  constructor
  · apply (le_div_iff₀ (by positivity : 0 < 2 * R)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hR') (show 0 ≤ 5 / 4 + R by linarith)]
  · simpa using mwO (by norm_num : (0 : Real) < 1) hR
theorem zT1 {R t : Real} (hR : 1 ≤ R)
    (ht : t ∈ Icc (brB R) 0) :
    ∃ r ∈ Icc 1 R, brB r = t := by
  have hc : Qg brB (Icc 1 R) := by
    intro r hr
    exact ((continuousAt_const.sub (continuousAt_id.pow 2)).div
      (continuousAt_const.mul continuousAt_id) (by
        change 2 * r ≠ 0
        nlinarith [hr.1])).continuousWithinAt
  exact intermediate_value_Icc' hR hc (by simpa using ht)
end Poincare.Manifold.kG.Reverse
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.cob
private abbrev E2 := Qh Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
theorem zv8
    (k : E2 → E2) (hk : Ql Real ∞ k) (p : S1)
    (hfix : ∀ᶠ x in 𝓝 (p : E2), x ∈ sphere (0 : E2) 1 → k x = x)
    (hnormal : 0 < inner Real (p : E2) (fderiv Real k p p)) :
    ∃ G : Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞,
      G '' closedBall (0 : E2) 1 = closedBall (0 : E2) 1 ∧
      G '' ball (0 : E2) 1 = ball (0 : E2) 1 ∧
      (∀ q : S1, G q = q) ∧ (G : E2 → E2) =ᶠ[𝓝 (p : E2)] k := by
  have zwa : Qi (fun x : E2 => inner Real x (fderiv Real k x x)) :=
    continuous_id.inner ((hk.continuous_fderiv (by simp)).clm_apply continuous_id)
  have hn : ∀ᶠ x in 𝓝 (p : E2), 0 < inner Real x (fderiv Real k x x) :=
    zwa.continuousAt.eventually (lt_mem_nhds hnormal)
  obtain ⟨a, ha, eRB⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hfix hn)
  let χ : ContDiffBump (p : E2) := ⟨a / 2, a, by positivity, by linarith⟩
  let e : E2 → E2 := fun x => x + χ x • (k x - x)
  have he : Ql Real ∞ e := contDiff_id.add (χ.contDiff.smul (hk.sub contDiff_id))
  have qoF (x : E2) (hx : x ∉ closedBall (p : E2) a) :
      e =ᶠ[𝓝 x] id := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
    have hχ : χ y = 0 := χ.zero_of_le_dist (le_of_lt (not_le.mp hy))
    simp [e, hχ]
  have a4o (q : S1) : e q = q := by
    by_cases hq : (q : E2) ∈ closedBall (p : E2) a
    · simp [e, (eRB hq).1 q.property]
    · exact (qoF q hq).eq_of_nhds
  have zwb (q : S1) : 0 < inner Real (q : E2) (fderiv Real e q q) := by
    by_cases hq : (q : E2) ∈ closedBall (p : E2) a
    · have hkq := (eRB hq).1 q.property
      have hd : fderiv Real e q = ContinuousLinearMap.id Real E2 +
          χ q • (fderiv Real k q - ContinuousLinearMap.id Real E2) := by
        have fWz : Ql Real ∞ χ := χ.contDiff
        have hχd := fWz.differentiable (by simp) (q : E2)
        have hkd := hk.differentiable (by simp) (q : E2)
        have hde := (hasFDerivAt_id (q : E2)).add
          (hχd.hasFDerivAt.smul (hkd.hasFDerivAt.sub (hasFDerivAt_id (q : E2))))
        simpa +instances [e, hkq, Pi.add_def, Pi.smul_def, Pi.sub_def] using hde.fderiv
      rw [hd]
      simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.id_apply,
        inner_add_right, inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere, one_pow]
      have hkn := (eRB hq).2
      rcases eq_or_lt_of_le (χ.nonneg (x := (q : E2))) with hzero | hpos
      · rw [← hzero]
        norm_num
      · have hmul := mul_pos hpos hkn
        have hle := χ.le_one (x := (q : E2))
        nlinarith
    · rw [(qoF q hq).fderiv_eq]
      simp
  obtain ⟨ε, hε, _, _, _, _, G, _, hGe, atp, b4Q, cvO⟩ :=
    j5r he a4o zwb isOpen_univ (subset_univ _)
  have heq : e =ᶠ[𝓝 (p : E2)] k := by
    filter_upwards [χ.eventuallyEq_one] with x hx
    simp [e, hx]
  have sW : ∀ᶠ x in 𝓝 (p : E2), |‖x‖ - 1| < ε := by
    have hc : ContinuousAt (fun x : E2 => |‖x‖ - 1|) p := by fun_prop
    exact hc.eventually (gt_mem_nhds (by simpa using hε))
  refine ⟨G, b4Q, cvO, atp, ?_⟩
  filter_upwards [heq, sW] with x hx aYU
  exact (hGe x aYU).trans hx
end Poincare.Manifold.kG.cob
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.akl.cDe
private abbrev E2 := Qh Real (Fin 2)
theorem zEc
    {D : E2 -> E2} (hD : Ql Real ∞ D)
    {P K U V : Set E2} (hP : Qe P) (hK : Qe K) (hKP : K ⊆ P)
    (hV : IsOpen V) (hPV : P ⊆ V ∩ sphere (0 : E2) 1)
    (hfix : ∀ x ∈ V ∩ sphere (0 : E2) 1, D x = x)
    (hinj : ∀ x ∈ P, Injective (fderiv Real D x))
    (lU : ∀ x ∈ P, ∀ᶠ s in 𝓝[<] (0 : Real), ‖D ((1 + s) • x)‖ ≤ 1)
    (hU : IsOpen U) (hKU : K ⊆ U) (hUP : U ∩ sphere (0 : E2) 1 ⊆ P) :
    ∃ S : Set E2, Qe S ∧ S ⊆ U ∧
      ∃ W : Set E2, IsOpen W ∧ K ⊆ W ∧
        ∃ F : Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞,
          (∀ x ∉ S, F x = x) ∧ EqOn F D W ∧
          ∀ x ∈ sphere (0 : E2) 1, F x = x := by
  apply Reverse.qrY hD hP hK hKP
    (fun x hx => hfix x (hPV hx)) _ hU hKU hUP
  intro t ht x hx
  exact zD2 hD hV hfix
    ⟨x, (hPV hx).2⟩ (hPV hx).1 (hinj x hx) (lU x hx) ht
end Poincare.Manifold.kG.akl.cDe
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Plane
variable {E : Type*} [Qa E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = 2)] {n : ℕ} [NeZero n]
theorem zvE
    (e : ℂ ≃ₗᵢ[ℝ] E) (o : Orientation ℝ E (Fin 2))
    {p : Polygon E n} (hp : amq p) :
    ∃ η : ℝ, 0 < η ∧ ∀ α β : ℝ → E, Ql ℝ ∞ α → Ql ℝ ∞ β →
      Periodic α (n : ℝ) → Periodic β (n : ℝ) →
      (∀ t ∈ Icc (0 : ℝ) n, dist (α t) (anj p t) < η) →
      (∀ t ∈ Icc (0 : ℝ) n, dist (β t) (anj p t) < η) →
      (∀ i : ℤ, ∃ ℓ : E →L[ℝ] ℝ, ∀ t : ℝ, |t - i| < 3 / 4 →
        0 < ℓ (deriv α t) ∧ 0 < ℓ (deriv β t)) →
      ∃ F : E ≃ₘ[ℝ] E,
        (∃ K : Set E, Qe K ∧ ∀ x ∉ K, F x = x) ∧
        F '' range α = range β := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  obtain ⟨η, hη, aBd⟩ := qnN
    (K := Icc (0 : ℝ) 1) isCompact_Icc (T := (n : ℝ)) (r := 1 / 8)
    (by linarith) (by norm_num) (by linarith)
    (fun _ => anj p)
    (f2H (fun _ => continuous_const)).continuousOn
    (fun _ _ => qnO p)
    (fun _ _ => hp.dGH)
  refine ⟨η, hη, ?_⟩
  intro α β hα hβ fqL ezt mph mpi aAx
  let H : ℝ → ℝ → E := fun u t => (1 - u) • α t + u • β t
  have hH : Ql ℝ ∞ (fun x : ℝ × ℝ => H x.1 x.2) :=
    ((contDiff_const.sub contDiff_fst).smul (hα.comp contDiff_snd)).add
      (contDiff_fst.smul (hβ.comp contDiff_snd))
  have hper (u : ℝ) : Periodic (H u) (n : ℝ) := by
    intro t
    simp only [H, fqL t, ezt t]
  have hder (u t : ℝ) : HasDerivAt (H u)
      ((1 - u) • deriv α t + u • deriv β t) t :=
    ((hα.differentiable (by simp) t).hasDerivAt.const_smul (1 - u)).add
      ((hβ.differentiable (by simp) t).hasDerivAt.const_smul u)
  have mo (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (i : ℤ)
      (ℓ : E →L[ℝ] ℝ)
      (hℓ : ∀ t : ℝ, |t - i| < 3 / 4 → 0 < ℓ (deriv α t) ∧ 0 < ℓ (deriv β t))
      (t : ℝ) (ht : |t - i| < 3 / 4) :
      0 < ℓ ((1 - u) • deriv α t + u • deriv β t) := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    obtain ⟨ha, hb⟩ := hℓ t ht
    by_cases hu0 : u = 0
    · simpa [hu0] using ha
    · have hup : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
      have := mul_pos hup hb
      have := mul_nonneg (sub_nonneg.mpr hu.2) ha.le
      linarith
  have hlocal (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (s t : ℝ)
      (hst : |s - t| < 1 / 8) (heq : H u s = H u t) : s = t := by
    let i : ℤ := ⌊s + 1 / 2⌋
    have hlo : (i : ℝ) ≤ s + 1 / 2 := Int.floor_le _
    have hhi : s + 1 / 2 < (i : ℝ) + 1 := Int.lt_floor_add_one _
    obtain ⟨ℓ, hℓ⟩ := aAx i
    have hs : s ∈ Ioo ((i : ℝ) - 3 / 4) ((i : ℝ) + 3 / 4) := by
      constructor <;> linarith
    have ht : t ∈ Ioo ((i : ℝ) - 3 / 4) ((i : ℝ) + 3 / 4) := by
      obtain ⟨hl, hr⟩ := abs_lt.mp hst
      constructor <;> linarith
    have hmono : StrictMonoOn (fun v => ℓ (H u v))
        (Ioo ((i : ℝ) - 3 / 4) ((i : ℝ) + 3 / 4)) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
        ((ℓ.continuous.comp
          (continuous_iff_continuousAt.mpr (fun v => (hder u v).continuousAt))).continuousOn)
      intro v hv
      have hv' := interior_subset hv
      have habs : |v - i| < 3 / 4 := by
        apply abs_lt.mpr
        exact ⟨by linarith [hv'.1], by linarith [hv'.2]⟩
      rw [(ℓ.hasFDerivAt.comp_hasDerivAt v (hder u v)).deriv]
      exact mo u hu i ℓ hℓ v habs
    exact hmono.injOn hs ht (congrArg ℓ heq)
  have l7 (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (t : ℝ) : deriv (H u) t ≠ 0 := by
    let i : ℤ := ⌊t + 1 / 2⌋
    have hlo : (i : ℝ) ≤ t + 1 / 2 := Int.floor_le _
    have hhi : t + 1 / 2 < (i : ℝ) + 1 := Int.lt_floor_add_one _
    obtain ⟨ℓ, hℓ⟩ := aAx i
    have ht : |t - i| < 3 / 4 := by
      apply abs_lt.mpr
      constructor <;> linarith
    have hpos := mo u hu i ℓ hℓ t ht
    rw [← (hder u t).deriv] at hpos
    intro hz
    simp [hz] at hpos
  have lZ (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) n) :
      dist (H u t) (anj p t) < η := by
    let z := anj p t
    have hdiff : H u t - z = (1 - u) • (α t - z) + u • (β t - z) := by dsimp [H]; module
    rw [dist_eq_norm, hdiff]
    calc
      ‖(1 - u) • (α t - z) + u • (β t - z)‖ ≤
          ‖(1 - u) • (α t - z)‖ + ‖u • (β t - z)‖ := norm_add_le _ _
      _ = (1 - u) * dist (α t) z + u * dist (β t) z := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr hu.2), abs_of_nonneg hu.1, ← dist_eq_norm, ← dist_eq_norm]
      _ < η := by
        have ha := mph t ht
        have hb := mpi t ht
        by_cases hu0 : u = 0
        · simpa [hu0, z] using ha
        · have hup : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
          have hstrict := mul_lt_mul_of_pos_left hb hup
          have aaj := mul_le_mul_of_nonneg_left ha.le (sub_nonneg.mpr hu.2)
          dsimp [z]
          nlinarith
  obtain ⟨dQ, _, _, ⟨K, hK, hfix⟩, aR1⟩ :=
    mo1 e o (by linarith) zero_le_one H hH hper
      (aBd H (fun u _ => hper u) lZ hlocal) l7
  refine ⟨dQ 1, ⟨K, hK, hfix 1⟩, ?_⟩
  simpa only [H, sub_zero, sub_self, one_smul, zero_smul, add_zero, zero_add]
    using aR1 1 (by simp)
end Poincare.Manifold.kG.Plane
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Plane
private instance : Fact (Module.finrank ℝ ℂ = 2) := ⟨by simp⟩
private instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩
theorem zvi
    (e : ℂ ≃ₗᵢ[ℝ] Qh ℝ (Fin 2))
    {p : Polygon (Qh ℝ (Fin 2)) 3} (hp : amq p)
    {ρ : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (aqC : δ < 2 / 9)
    (htail : ∀ t, δ ≤ |t| → ρ t = |t|)
    (hbound : ∀ t, |t| ≤ ρ t ∧ ρ t ≤ |t| + δ)
    (hρ : Ql ℝ ∞ ρ) (hder : ∀ t, |deriv ρ t| ≤ 1) :
    ∃ F : (Qh ℝ (Fin 2)) ≃ₘ[ℝ] (Qh ℝ (Fin 2)),
      F '' sphere (0 : Qh ℝ (Fin 2)) 1 =
        range (aL6 ρ p) := by
  obtain ⟨R, hR, mo9, drS⟩ :=
    zvp hδ aqC htail hbound hρ hder
  obtain ⟨G, _, hG⟩ := zvt
    (LinearIsometryEquiv.refl ℝ ℂ) Complex.orientation R hR
    (fun q => lt_of_lt_of_le (by norm_num) (mo9 q).1)
  obtain ⟨A, hA⟩ := zvn e p hp.zu8
  let E := e.symm.toContinuousLinearEquiv.toDiffeomorph
  refine ⟨(E.trans G).trans A, ?_⟩
  have c1Y : E '' sphere (0 : Qh ℝ (Fin 2)) 1 = sphere (0 : ℂ) 1 := by
    change e.symm '' sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 = _
    simpa only [map_zero] using e.symm.image_sphere 0 1
  change (fun x => A (G (E x))) '' sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 = _
  rw [← image_image A (fun x => G (E x)), ← image_image G E,
    c1Y, hG, ← drS, ← range_comp]
  congr 1
  exact funext (hA ρ)
end Poincare.Manifold.kG.Plane
end
section
open Set Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Plane
variable {E : Type*} [Qa E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = 2)] {n : ℕ} [NeZero n]
omit [Fact (Module.finrank ℝ E = 2)] [NeZero n] in
theorem amq.zvg {p : Polygon E n}
    (hp : amq p) (k : Fin n) :
    bry p k 1 k = midpoint ℝ
      (bry p k 1 ((finRotate n).symm k))
      (bry p k 1 (finRotate n k)) := by
  have aeH : (finRotate n).symm k ≠ k := by
    intro heq
    have hne := hp.hasNondegenerateEdges ((finRotate n).symm k)
    rw [Equiv.apply_symm_apply, heq] at hne
    exact hne rfl
  have hnext : finRotate n k ≠ k := by
    intro heq
    exact hp.hasNondegenerateEdges k (congrArg p heq.symm)
  rw [qn0]
  simp only [bry, deU _ _ _ aeH,
    deU _ _ _ hnext]
theorem zvh
    (e : ℂ ≃ₗᵢ[ℝ] E) (o : Orientation ℝ E (Fin 2))
    {p : Polygon E n} (hp : amq p) (k : Fin n)
    (had : eez p k) :
    ∃ d : ℝ, 0 < d ∧ d < 1 / 4 ∧
      ∀ δ : ℝ, 0 < δ → δ < d → ∀ ρ : ℝ → ℝ, Ql ℝ ∞ ρ →
        (∀ s, δ ≤ |s| → ρ s = |s|) →
        (∀ s, |s| ≤ ρ s ∧ ρ s ≤ |s| + δ) → (∀ s, |deriv ρ s| ≤ 1) →
        ∃ F : E ≃ₘ[ℝ] E,
          (∃ K : Set E, Qe K ∧ ∀ x ∉ K, F x = x) ∧
          F '' range (aL6 ρ p) =
            range (aL6 ρ (bry p k 1)) := by
  obtain ⟨d, hd, aZL, aR1⟩ := zuS e o
    (bry p k)
    (fun i => qn1 k i (fun _ => contDiff_const) contDiff_id)
    (a := 0) (b := 1) zero_le_one (fun t ht => hp.iGQ k had ht)
  refine ⟨d, hd, aZL, ?_⟩
  intro δ hδ hδd ρ hρ htail hbound hder
  obtain ⟨dQ, _, _, ⟨K, hK, hfix⟩, aaV⟩ := aR1 δ hδ hδd ρ hρ htail hbound hder
  refine ⟨dQ 1, ⟨K, hK, hfix 1⟩, ?_⟩
  simpa only [j5l] using aaV 1 (by simp)
end Poincare.Manifold.kG.Plane
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Metric Filter Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
open bYl
private abbrev Circle := bYl.Circle
private abbrev S2 := sphere (0 : Qh Real (Fin 3)) 1
local notation "Iprod" => ModelWithCorners.prod (𝓡 1) 𝓘(Real, Real)
theorem qtl
    (e : Qb Plane S2)
    (he : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (hsource : closedBall 0 1 ⊆ e.source)
    {ε : Real} (hε : 0 < ε) (T : Qb (Circle × Real) S2)
    (hT : ContMDiffOn Iprod (𝓡 2) ∞ T T.source)
    (hTi : ContMDiffOn (𝓡 2) Iprod ∞ T.symm T.target)
    (bdQ : T.source = univ ×ˢ Ioo (-ε) ε)
    (hcenter : range (fun p : Circle => T (p, 0)) = e '' sphere (0 : Plane) 1)
    (as2 : ∀ p : Circle, ∀ t ∈ Ioo (-ε) 0, T (p, t) ∈ e '' ball 0 1) :
    ∃ d : Qb Plane S2,
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ d d.source ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ d.symm d.target ∧
      closedBall 0 1 ⊆ d.source ∧
      d '' closedBall 0 1 = e '' closedBall 0 1 ∧
      d '' ball 0 1 = e '' ball 0 1 ∧
      (∀ p : Circle, d p = e p) ∧
      ∃ q : Diffeomorph (𝓡 1) (𝓡 1) Circle Circle ∞,
        ∃ η : Real, 0 < η ∧ η < min ε 1 ∧
          ∀ p : Circle, ∀ ρ : Real, |ρ - 1| < η ->
            ρ • (p : Plane) ∈ d.source ∧ d (ρ • (p : Plane)) = T (q p, ρ - 1) := by
  obtain ⟨q, hq⟩ := zHr e he hei hsource hε T hT hTi
    bdQ hcenter
  let E : PartialDiffeomorph (𝓡 2) (𝓡 2) Plane S2 ∞ :=
    { e with contMDiffOn_toFun := he, contMDiffOn_invFun := hei }
  let TT : PartialDiffeomorph Iprod (𝓡 2) (Circle × Real) S2 ∞ :=
    { T with contMDiffOn_toFun := hT, contMDiffOn_invFun := hTi }
  let Q := q.prodCongr (Diffeomorph.refl 𝓘(Real, Real) Real (n := ∞))
  let P := ((radial.trans Q.toPartialDiffeomorph).trans TT).trans E.symm
  have dsi (p : Circle) {ρ : Real} (hρ : 0 < ρ) :
      P (ρ • (p : Plane)) = e.symm (T (q p, ρ - 1)) := by
    change e.symm (T (Q (radial (ρ • (p : Plane))))) = _
    rw [msY p hρ]
    rfl
  have hpE (p : Circle) : (p : Plane) ∈ e.source :=
    hsource (sphere_subset_closedBall p.property)
  have hpP (p : Circle) : (p : Plane) ∈ P.source := by
    change (((p : Plane) ∈ radial.source ∧ radial p ∈ Q.toPartialDiffeomorph.source) ∧
      Q (radial p) ∈ T.source) ∧ T (Q (radial p)) ∈ e.target
    rw [qte]
    refine ⟨⟨⟨ne_zero_of_mem_unit_sphere p, mem_univ _⟩, ?_⟩, ?_⟩
    · change (q p, (0 : Real)) ∈ T.source
      rw [bdQ]
      exact ⟨mem_univ _, by constructor <;> linarith⟩
    · change T (q p, 0) ∈ e.target
      rw [hq]
      exact e.map_source (hpE p)
  have ba3 (p : Circle) : P p = (p : Plane) := by
    simpa only [one_smul, sub_self, hq p, e.left_inv (hpE p)] using dsi p zero_lt_one
  obtain ⟨k, hk, _, hkP⟩ := Poincare.acI.Interior.cYK
    (isCompact_sphere (0 : Plane) 1) P.open_source (fun p hp => hpP ⟨p, hp⟩)
    P.contMDiffOn.contDiffOn
  have bML (p : Circle) : k p = p := (hkP p p.property).eq_of_nhds.trans (ba3 p)
  have bB0 (p : Circle) : Injective (fderiv Real k p) := by
    rw [(hkP p p.property).fderiv_eq]
    have hl := P.isLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (hpP p)
    have hh : Injective (mfderiv (𝓡 2) (𝓡 2) P p) :=
      (hl.mfderivToContinuousLinearEquiv (by simp)).injective
    rw [mfderiv_eq_fderiv] at hh
    convert! hh using 1
  have msZ (p : Circle) :
      ∀ᶠ t in 𝓝[<] (0 : Real), ‖k ((1 + t) • (p : Plane))‖ < 1 := by
    have hc : ContinuousAt (fun t : Real => (1 + t) • (p : Plane)) 0 := by fun_prop
    have heq : ∀ᶠ t in 𝓝 (0 : Real), k ((1 + t) • (p : Plane)) =
        P ((1 + t) • (p : Plane)) := by
      have hh := (hkP p p.property).comp_tendsto (show
        Tendsto (fun t : Real => (1 + t) • (p : Plane)) (𝓝 0) (𝓝 (p : Plane)) by
          simpa using hc.tendsto)
      exact hh
    filter_upwards [heq.filter_mono nhdsWithin_le_nhds,
      Ioo_mem_nhdsLT (show -ε < 0 by linarith),
      Ioo_mem_nhdsLT (show (-1 : Real) < 0 by norm_num)] with t ht htε ht1
    rw [ht, dsi p (by linarith [ht1.1])]
    have hin := as2 (q p) t htε
    obtain ⟨x, hx, hxe⟩ := hin
    rw [show 1 + t - 1 = t by ring, ← hxe,
      e.left_inv (hsource (ball_subset_closedBall hx))]
    exact mem_ball_zero_iff.mp hx
  have hnormal (p : Circle) : 0 < inner Real (p : Plane) (fderiv Real k p p) :=
    ms0 hk bML bB0 msZ p
  obtain ⟨ζ, hζ, hζ1, S, _, _, G, _, hGk, atp, b4Q, cvO⟩ :=
    j5r hk bML hnormal e.open_source
      (fun p hp => hpE ⟨p, hp⟩)
  let U : Set Plane := P.source ∩ interior {x | k x = P x}
  have hU : IsOpen U := P.open_source.inter isOpen_interior
  have dG1 : sphere (0 : Plane) 1 ⊆ U := by
    intro p hp
    exact ⟨hpP ⟨p, hp⟩, mem_interior_iff_mem_nhds.mpr (hkP p hp)⟩
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_sphere (0 : Plane) 1).exists_cthickening_subset_open hU dG1
  let η := min (min ζ δ) (min ε 1 / 2)
  have hη : 0 < η := lt_min (lt_min hζ hδ) (div_pos (lt_min hε zero_lt_one) (by norm_num))
  have dN2 : η < min ε 1 := (min_le_right _ _).trans_lt (by
    have := lt_min hε zero_lt_one
    linarith)
  have hηζ : η ≤ ζ := (min_le_left _ _).trans (min_le_left _ _)
  have hηδ : η ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  let D := G.toPartialDiffeomorph.trans E
  let d := D.toOpenPartialHomeomorph
  have a8z : closedBall (0 : Plane) 1 ⊆ d.source := by
    intro x hx
    change x ∈ univ ∧ G x ∈ e.source
    exact ⟨mem_univ _, hsource (b4Q ▸ mem_image_of_mem G hx)⟩
  have iIy (x : Plane) : d x = e (G x) := rfl
  refine ⟨d, D.contMDiffOn, D.symm.contMDiffOn, a8z, ?_, ?_, ?_, q, η,
    hη, dN2, ?_⟩
  · change (e ∘ G) '' closedBall 0 1 = _
    rw [image_comp, b4Q]
  · change (e ∘ G) '' ball 0 1 = _
    rw [image_comp, cvO]
  · intro p
    rw [iIy, atp]
  · intro p ρ hρ
    have hρ1 : |ρ - 1| < 1 := hρ.trans (dN2.trans_le (min_le_right _ _))
    have aLe : 0 < ρ := by have := (abs_lt.mp hρ1).1; linarith
    have hdist : dist (ρ • (p : Plane)) (p : Plane) = |ρ - 1| := by
      rw [dist_eq_norm, show ρ • (p : Plane) - (p : Plane) =
        (ρ - 1) • (p : Plane) by rw [sub_smul, one_smul], norm_smul]
      simp [Real.norm_eq_abs]
    have iIx : ρ • (p : Plane) ∈ cthickening δ (sphere (0 : Plane) 1) :=
      mem_cthickening_of_dist_le (ρ • (p : Plane)) (p : Plane) δ
        (sphere (0 : Plane) 1) p.property (by rw [hdist]; exact hρ.le.trans hηδ)
    have hxU : ρ • (p : Plane) ∈ U := hδU iIx
    have hxk : k (ρ • (p : Plane)) = P (ρ • (p : Plane)) :=
      show ρ • (p : Plane) ∈ {x | k x = P x} from interior_subset hxU.2
    have hxG : G (ρ • (p : Plane)) = P (ρ • (p : Plane)) := by
      rw [hGk _ (by simpa [norm_smul, Real.norm_eq_abs, abs_of_pos aLe] using
          hρ.trans_le hηζ), hxk]
    have htarget : T (q p, ρ - 1) ∈ e.target := by
      have hh := hxU.1
      change _ ∧ T (Q (radial (ρ • (p : Plane)))) ∈ e.target at hh
      have ht := hh.2
      rw [msY p aLe] at ht
      convert! ht using 1
    refine ⟨?_, ?_⟩
    · change ρ • (p : Plane) ∈ univ ∧ G (ρ • (p : Plane)) ∈ e.source
      refine ⟨mem_univ _, ?_⟩
      rw [hxG, dsi p aLe]
      exact e.map_target htarget
    · rw [iIy, hxG, dsi p aLe, e.right_inv htarget]
end Poincare.Manifold.kG
end
end
section
open Set
namespace Geometry.SimplicialComplex
theorem mYW
    {E : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qf E]
    (K A : SimplicialComplex ℝ E) [Fintype K.faces] (hAK : A ≤ K)
    (kL : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ A.vertices) → s ∈ A.faces)
    {n : ℕ} (p : Fin (n + 2) → E) (hinj : Function.Injective p)
    (am4 : ∀ i, p i ∈ A.vertices)
    (u6 : ∀ i : Fin (n + 1), {p i.castSucc, p i.succ} ∈ A.faces)
    (hcover : A.space = ⋃ i : Fin (n + 1), segment ℝ (p i.castSucc) (p i.succ)) :
    (∀ i : Fin (n + 1),
      (K.m6 {p i.castSucc}).space ∩
          (K.m6 {p i.succ}).space =
        (K.m6 {p i.castSucc, p i.succ}).space) ∧
      (∀ i : Fin (n + 1),
        (K.m6 {p i.castSucc, p i.succ}).space ⊆
            ((K.m6 {p i.castSucc}).link (p i.castSucc)).space ∧
          (K.m6 {p i.castSucc, p i.succ}).space ⊆
            ((K.m6 {p i.succ}).link (p i.succ)).space) ∧
      (∀ i j : Fin (n + 2), i.val + 1 < j.val →
        Disjoint (K.m6 {p i}).space (K.m6 {p j}).space) ∧
      ∀ i j : Fin (n + 1), i ≠ j →
        Disjoint (K.m6 {p i.castSucc, p i.succ}).space
          (K.m6 {p j.castSucc, p j.succ}).space := by
  have acH (i j : Fin (n + 2)) (hij : i.val + 1 < j.val) :
      Disjoint (K.m6 {p i}).space (K.m6 {p j}).space := by
    have hne : i ≠ j := by intro h; have hv := congrArg Fin.val h; omega
    have hnot : {p i, p j} ∉ K.faces := by
      intro hs
      have h := (K.abx8 A hAK kL p hinj
        am4 u6 hcover hne).mp hs
      omega
    rw [disjoint_iff_inter_eq_empty, K.bYL,
      Finset.singleton_union]
    exact K.bh1
      (Finset.insert_nonempty _ _) hnot
  have hstrict (a b : E) (hne : a ≠ b) : ({a} : Finset E) ⊂ {a, b} := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _), ?_⟩
    intro heq
    have hb : b ∈ ({a} : Finset E) := by rw [heq]; simp
    exact hne (Finset.mem_singleton.mp hb).symm
  have hleft (i : Fin (n + 1)) :
      (K.m6 {p i.castSucc, p i.succ}).space ⊆
        (K.m6 {p i.castSucc}).space :=
    zV (K.a04
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)))
  have hright (i : Fin (n + 1)) :
      (K.m6 {p i.castSucc, p i.succ}).space ⊆
        (K.m6 {p i.succ}).space :=
    zV (K.a04
      (Finset.singleton_subset_iff.mpr
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
  refine ⟨?_, ?_, acH, ?_⟩
  · intro i
    rw [K.bYL, Finset.singleton_union]
  · intro i
    have hne : p i.castSucc ≠ p i.succ := by
      intro h
      have heq := congrArg Fin.val (hinj h)
      change i.val = i.val + 1 at heq
      omega
    constructor
    · simpa only [Finset.centroid_singleton, id_eq] using
        zV (K.eg9
          (hAK (am4 i.castSucc)) (hstrict _ _ hne))
    · simpa only [Finset.pair_comm (p i.succ) (p i.castSucc),
        Finset.centroid_singleton, id_eq] using
        zV (K.eg9
          (hAK (am4 i.succ)) (hstrict _ _ hne.symm))
  · intro i j hij
    rcases lt_or_gt_of_ne hij with hij | hji
    · have hsep : i.castSucc.val + 1 < j.succ.val := by
        change i.val + 1 < j.val + 1
        exact Nat.add_lt_add_right hij 1
      exact (acH i.castSucc j.succ hsep).mono (hleft i) (hright j)
    · have hsep : j.castSucc.val + 1 < i.succ.val := by
        change j.val + 1 < i.val + 1
        exact Nat.add_lt_add_right hji 1
      exact ((acH j.castSucc i.succ hsep).mono (hleft j) (hright i)).symm
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qf E]
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
private def abwv : C3 ≃L[ℝ] (Fin 3 → ℝ) where
  toFun x := ![x.2, x.1.1, x.1.2]
  invFun x := ((x 1, x 2), x 0)
  left_inv _ := rfl
  right_inv x := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' r x := by ext i; fin_cases i <;> rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
private theorem abww
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {s : Finset E} (hs : s ∈ K.faces) (hs2 : s.card = 2)
    {p : E} (hps : p ∈ s) (a : E → P2)
    (ha : (K.jZ p).n9 a) (hai : InjOn a (K.jZ p).space)
    (hint : a p ∈ interior (a '' (K.jZ p).space)) :
    (K.aaQ s).vertices.ncard = 2 := by
  classical
  let S := K.jZ p
  have hsS : s ∈ S.faces := ⟨hs, by simpa [Finset.insert_eq_of_mem hps] using hs⟩
  let J := ha.afc hai
  have hJ := ha.apx hai (bnr hK p)
  have hsJ : s.image a ∈ J.faces :=
    (ha.aNm hai (S.subset_space hsS)).mpr hsS
  have dH3 : (s.image a).card = Module.finrank ℝ P2 := by
    rw [Finset.card_image_iff.mpr (hai.mono (S.subset_space hsS)), hs2]
    simp
  have cEc : a p ∈ interior J.space := by
    rw [ha.akX hai]
    exact hint
  have hc := J.coY hJ hsJ dH3
    ⟨a p, subset_convexHull ℝ _ (Finset.mem_image.mpr ⟨p, hps, rfl⟩), cEc⟩
  rw [ha.bYK hai hsS] at hc
  have ace : S.aaQ s = K.aaQ s := by
    rw [show S = K.ags {p} from (K.bUL p).symm]
    exact K.coZ (Finset.singleton_subset_iff.mpr hps)
  rwa [ace] at hc
namespace azB
variable (T : azB E)
theorem gWw : T.marked 3 ≤ T.marked 2 :=
  T.ambient.bYR (T.marked 3) (T.marked 2)
    (T.arG 3) (T.arG 2)
    (fun _ hx ↦ (T.iWG.symm.subset hx).1)
theorem eD2 : T.marked 3 ≤ T.marked 1 :=
  T.ambient.bYR (T.marked 3) (T.marked 1)
    (T.arG 3) (T.arG 1)
    (fun _ hx ↦ (T.iWG.symm.subset hx).2)
theorem iWE (p : (T.marked 2).vertices) :
    (p : E) ∈ (T.marked 3).vertices ↔ (p : E) ∈ (T.marked 1).space := by
  constructor
  · exact fun hp ↦ (T.marked 1).vertices_subset_space (T.eD2 hp)
  · intro hp
    apply T.ambient.bNj (T.marked 3)
      (T.arG 3) (T.arG 2 p.property) (x := (p : E))
    · simp
    · exact T.iWG.subset
        ⟨(T.marked 2).vertices_subset_space p.property, hp⟩
theorem iWv {s : Finset E} (hs : s ∈ (T.marked 2).faces) :
    s ∈ (T.marked 1).faces ↔ s ∈ (T.marked 3).faces := by
  refine ⟨?_, fun h ↦ T.eD2 h⟩
  intro hb
  apply T.cWv 3 s (T.arG 2 hs)
  intro p hps
  have hp : p ∈ (T.marked 2).vertices :=
    (T.marked 2).down_closed hs (Finset.singleton_subset_iff.mpr hps)
      (Finset.singleton_nonempty p)
  exact (T.iWE ⟨p, hp⟩).mpr
    ((T.marked 1).subset_space hb hps)
omit [FiniteDimensional ℝ E] in
theorem reL (p : (T.marked 2).vertices) :
    ((T.marked 2).jZ p).space =
      (T.ambient.jZ p).space ∩ (T.marked 2).space :=
  T.ambient.f6a (T.marked 2) T.finite
    (T.arG 2) (T.cWv 2) p.property
omit [FiniteDimensional ℝ E] in
theorem m1l (p : (T.marked 2).vertices) :
    (p : E) ∈ (T.ambient.jZ p).space := by
  apply (T.ambient.jZ p).vertices_subset_space
  exact ⟨T.arG 2 p.property, by simpa using T.arG 2 p.property⟩
omit [FiniteDimensional ℝ E] in
theorem kmk (p : (T.marked 2).vertices) :
    ((T.marked 2).jZ p).n9 (fun x ↦ (T.chart p x).1) ∧
      InjOn (fun x ↦ (T.chart p x).1) ((T.marked 2).jZ p).space := by
  let pi : C3 →ᴬ[ℝ] P2 := (ContinuousLinearMap.fst ℝ P2 ℝ).toContinuousAffineMap
  have hs : (T.marked 2).jZ p ≤ T.ambient.jZ p :=
    fun _ hs ↦ ⟨T.arG 2 hs.1, T.arG 2 hs.2⟩
  have ha : ((T.marked 2).jZ p).n9 (T.chart p) :=
    fun _ ht ↦ T.bBx p _ (hs ht)
  refine ⟨ha.postcomp pi, ?_⟩
  intro x hx y hy hxy
  have hx' := (T.reL p).subset hx
  have hy' := (T.reL p).subset hy
  apply T.star_injective p hx'.1 hy'.1
  exact Prod.ext hxy (((T.e3X p x hx'.1).mp hx'.2).2.trans
    ((T.e3X p y hy'.1).mp hy'.2).2.symm)
theorem gWv {s : Finset E} (hs : s ∈ (T.marked 2).faces) :
    s.card ≤ 3 := by
  obtain ⟨p, hps⟩ := (T.marked 2).nonempty_of_mem_faces hs
  have hp : p ∈ (T.marked 2).vertices :=
    (T.marked 2).down_closed hs (Finset.singleton_subset_iff.mpr hps)
      (Finset.singleton_nonempty p)
  exact (T.marked 2).abwx hs hps
    (fun x ↦ (T.chart ⟨p, hp⟩ x).1)
    (T.kmk ⟨p, hp⟩).1 (T.kmk ⟨p, hp⟩).2
omit [FiniteDimensional ℝ E] in
theorem kml (p : (T.marked 2).vertices)
    (hp : (p : E) ∈ (T.marked 1).space) :
    (∀ x ∈ (T.ambient.jZ p).space,
      x ∈ (T.marked 0).space ↔ 0 ≤ (T.chart p x).1.1) ∧
    ∀ x ∈ (T.ambient.jZ p).space,
      x ∈ (T.marked 1).space ↔ (T.chart p x).1.1 = 0 := by
  rcases T.duS p with h | h
  · exact False.elim (Set.disjoint_left.mp h.2 (T.m1l p) hp)
  · exact h
theorem m1e {s : Finset E} (hs : s ∈ (T.marked 3).faces) :
    s.card ≤ 2 := by
  obtain ⟨p, hps⟩ := (T.marked 3).nonempty_of_mem_faces hs
  have hpR : p ∈ (T.marked 3).vertices :=
    (T.marked 3).down_closed hs (Finset.singleton_subset_iff.mpr hps)
      (Finset.singleton_nonempty p)
  let pS : (T.marked 2).vertices := ⟨p, T.gWw hpR⟩
  have oq := T.kml pS
    ((T.iWE pS).mp hpR)
  have hRS : (T.marked 3).jZ p ≤ (T.marked 2).jZ p :=
    fun _ ht ↦ ⟨T.gWw ht.1, T.gWw ht.2⟩
  have hRA : (T.marked 3).jZ p ≤ T.ambient.jZ p :=
    fun _ ht ↦ ⟨T.arG 3 ht.1, T.arG 3 ht.2⟩
  apply (T.marked 3).abwy hs hps
    (fun x ↦ (T.chart pS x).1)
    (fun _ ht ↦ (T.kmk pS).1 _ (hRS ht))
    ((T.kmk pS).2.mono (zV hRS))
  intro x hx
  apply (oq.2 x (zV hRA hx)).mp
  exact zV T.eD2
    (zV (show (T.marked 3).jZ p ≤ T.marked 3 from fun _ ht ↦ ht.1) hx)
omit [FiniteDimensional ℝ E] in
theorem abwz (p : (T.marked 2).vertices)
    (lU : (T.ambient.jZ p).space ⊆ (T.marked 0).space) :
    ∃ a : E → P2, ((T.marked 2).jZ p).n9 a ∧
      InjOn a ((T.marked 2).jZ p).space ∧
      a p ∈ interior (a '' ((T.marked 2).jZ p).space) := by
  let c := abwv
  apply T.ambient.qPX (T.marked 2) T.finite
    (T.arG 2) (T.cWv 2) p.property (c ∘ T.chart p)
    ((T.bBx p).postcomp c.toContinuousAffineEquiv.toContinuousAffineMap)
    (fun _ hx _ hy he ↦ T.star_injective p hx hy (c.injective he))
  · change c (T.chart p p) ∈ interior ((c ∘ T.chart p) '' (T.ambient.jZ p).space)
    rw [Set.image_comp]
    exact c.toHomeomorph.isOpenMap.image_interior_subset _
      ⟨T.chart p p, T.dJG p, rfl⟩
  · intro x hx
    change x ∈ (T.marked 2).space ↔ (T.chart p x).2 = 0
    rw [T.e3X p x hx]
    exact and_iff_right (lU hx)
omit [FiniteDimensional ℝ E] in
theorem reM (p : (T.marked 2).vertices)
    (wD : ∀ x ∈ (T.ambient.jZ p).space,
      x ∈ (T.marked 0).space ↔ 0 ≤ (T.chart p x).1.1) :
    ∃ (a : E → P2) (U : Set P2),
      ((T.marked 2).jZ p).n9 a ∧
      InjOn a ((T.marked 2).jZ p).space ∧ IsOpen U ∧ a p ∈ U ∧
      a '' ((T.marked 2).jZ p).space ⊆ {z | 0 ≤ z.1} ∧
      U ∩ {z | 0 ≤ z.1} ⊆ a '' ((T.marked 2).jZ p).space ∧
      ∀ x, a x = (T.chart p x).1 := by
  apply T.ambient.abwA (T.marked 2) T.finite
    (T.arG 2) (T.cWv 2) p.property (T.chart p)
    (T.bBx p) (T.star_injective p) (T.dJG p)
  intro x hx
  rw [T.e3X p x hx, wD x hx]
theorem abwB {s : Finset E}
    (hs : s ∈ (T.marked 3).faces) (hs2 : s.card = 2) :
    ((T.marked 2).aaQ s).vertices.ncard = 1 := by
  obtain ⟨p, hps⟩ := (T.marked 3).nonempty_of_mem_faces hs
  have hpR : p ∈ (T.marked 3).vertices :=
    (T.marked 3).down_closed hs (Finset.singleton_subset_iff.mpr hps)
      (Finset.singleton_nonempty p)
  let pS : (T.marked 2).vertices := ⟨p, T.gWw hpR⟩
  have oq := T.kml pS
    ((T.iWE pS).mp hpR)
  obtain ⟨a, U, ha, hai, hU, hpU, kF, hUS, hval⟩ :=
    T.reM pS oq.1
  apply (T.marked 2).abwC (T.aDd 2)
    (T.gWw hs) hs2 hps a ha hai hU hpU kF hUS
  intro x hxs
  rw [hval x]
  have hsA : s ∈ (T.ambient.jZ p).faces :=
    ⟨T.arG 3 hs, by simpa [Finset.insert_eq_of_mem hps] using T.arG 3 hs⟩
  exact (oq.2 x ((T.ambient.jZ p).subset_space hsA hxs)).mp
    ((T.marked 1).subset_space (T.eD2 hs) hxs)
theorem abwD {s : Finset E}
    (hs : s ∈ (T.marked 2).faces) (hs2 : s.card = 2)
    (lW : s ∉ (T.marked 3).faces) :
    ((T.marked 2).aaQ s).vertices.ncard = 2 := by
  classical
  have hex : ∃ p ∈ s, p ∉ (T.marked 3).vertices := by
    by_contra h
    push Not at h
    exact lW (T.cWv 3 s (T.arG 2 hs) h)
  obtain ⟨p, hps, hpR⟩ := hex
  have hp : p ∈ (T.marked 2).vertices :=
    (T.marked 2).down_closed hs (Finset.singleton_subset_iff.mpr hps)
      (Finset.singleton_nonempty p)
  let pS : (T.marked 2).vertices := ⟨p, hp⟩
  rcases T.duS pS with h | h
  · obtain ⟨a, ha, hai, hint⟩ := T.abwz pS h.1
    exact abww (T.marked 2) (T.aDd 2)
      hs hs2 hps a ha hai hint
  · obtain ⟨a, U, ha, hai, hU, hpU, _, hUS, hval⟩ :=
      T.reM pS h.1
    apply (T.marked 2).abwE (T.aDd 2)
      hs hs2 hps a ha hai hU hpU hUS
    rw [hval p]
    have hnonneg : 0 ≤ (T.chart pS p).1.1 :=
      (h.1 p (T.m1l pS)).mp
        (T.eD1 ((T.marked 2).vertices_subset_space hp))
    have hne : (T.chart pS p).1.1 ≠ 0 := by
      intro hz
      exact hpR ((T.iWE pS).mpr
        ((h.2 p (T.m1l pS)).mpr hz))
    exact lt_of_le_of_ne hnonneg hne.symm
end azB
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex.azB
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qf E] (T : azB E)
local notation "C3" => ((ℝ × ℝ) × ℝ)
open Classical in
theorem iWx {s : Finset E}
    (hs : s ∈ (T.marked 2).faces) (hscard : s.card = 3) :
    let : Fintype T.ambient.faces := T.finite.fintype
    ∃ t ∈ T.ambient.faces, ∃ u ∈ T.ambient.faces,
      s ⊆ t ∧ s ⊆ u ∧ t.card = 4 ∧ u.card = 4 ∧ t ≠ u ∧
      (∀ v ∈ T.ambient.faces, s ⊆ v → v.card = 4 → v = t ∨ v = u) ∧
      c8 ℝ (T.ambient.m6 s).space
        {t.centroid ℝ id, u.centroid ℝ id} ∧
      s.centroid ℝ id ∈ (T.ambient.m6 s).space \
        {t.centroid ℝ id, u.centroid ℝ id} ∧
      ((T.ambient.m6 s).link (s.centroid ℝ id)).space =
        {t.centroid ℝ id, u.centroid ℝ id} := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  obtain ⟨p, hps⟩ := (T.marked 2).nonempty_of_mem_faces hs
  let pS : (T.marked 2).vertices := ⟨p, (T.marked 2).ala hs hps⟩
  have hc : s.card = Module.finrank ℝ C3 := by
    simpa [Module.finrank_prod] using hscard
  have h := T.ambient.iTo
    (T.arG 2 hs) hc hps (T.chart pS)
    (T.bBx pS) (T.star_injective pS) (T.dJG pS)
  simpa [Module.finrank_prod] using h
end Geometry.SimplicialComplex.azB
end
section
open Set
namespace Geometry.SimplicialComplex.azB
variable {E : Type*} [Qa E] [Qc ℝ E] [Qf E]
  (T : azB E)
open Classical in
noncomputable def ad3 (s : Finset E) : Set E :=
  let : Fintype T.ambient.faces := T.finite.fintype
  (T.ambient.m6 s).space ∩ (T.marked 0).space
open Classical in
noncomputable def ak6 (s : Finset E) : Set E :=
  let : Fintype T.ambient.faces := T.finite.fintype
  (((T.ambient.m6 s).link (s.centroid ℝ id)).space ∩
    (T.marked 0).space) ∪ ((T.ambient.m6 s).space ∩ (T.marked 1).space)
noncomputable def aCI (s : Finset E) : Set E :=
  T.ad3 s ∩ (T.marked 2).space
open Classical in
theorem fwQ (s : Finset E) :
    let : Fintype (T.marked 2).faces := (T.aDd 2).fintype
    T.ad3 s ∩ (T.marked 2).space = ((T.marked 2).m6 s).space := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype (T.marked 2).faces := (T.aDd 2).fintype
  change ((T.ambient.m6 s).space ∩ (T.marked 0).space) ∩
    (T.marked 2).space = _
  rw [inter_assoc, inter_eq_right.mpr T.eD1]
  exact T.ambient.aQO
    (T.marked 2) (T.arG 2) s
open Classical in
theorem iWI (s : Finset E) :
    let : Fintype (T.marked 1).faces := (T.aDd 1).fintype
    T.ad3 s ∩ (T.marked 1).space = ((T.marked 1).m6 s).space := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype (T.marked 1).faces := (T.aDd 1).fintype
  change ((T.ambient.m6 s).space ∩ (T.marked 0).space) ∩
    (T.marked 1).space = _
  rw [inter_assoc, inter_eq_right.mpr T.aoY_region]
  exact T.ambient.aQO
    (T.marked 1) (T.arG 1) s
open Classical in
theorem kmh (s : Finset E) :
    let : Fintype (T.marked 2).faces := (T.aDd 2).fintype
    let : Fintype (T.marked 3).faces := (T.aDd 3).fintype
    ((T.marked 2).m6 s).space ∩ (T.marked 1).space =
      ((T.marked 3).m6 s).space := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype (T.marked 2).faces := (T.aDd 2).fintype
  let : Fintype (T.marked 3).faces := (T.aDd 3).fintype
  change ((T.marked 2).m6 s).space ∩ (T.marked 1).space = _
  rw [← T.ambient.aQO
    (T.marked 2) (T.arG 2) s, inter_assoc, T.iWG]
  exact T.ambient.aQO
    (T.marked 3) (T.arG 3) s
open Classical in
theorem abxa {s : Finset E} (hs : s ∈ (T.marked 2).faces) :
    let : Fintype (T.marked 2).faces := (T.aDd 2).fintype
    let : Fintype (T.marked 3).faces := (T.aDd 3).fintype
    T.ak6 s ∩ (T.marked 2).space =
      (((T.marked 2).m6 s).link (s.centroid ℝ id)).space ∪
        ((T.marked 3).m6 s).space := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype (T.marked 2).faces := (T.aDd 2).fintype
  let : Fintype (T.marked 3).faces := (T.aDd 3).fintype
  let N := T.ambient.m6 s
  let L := (T.marked 2).m6 s
  let c := s.centroid ℝ id
  have hND : N.space ∩ (T.marked 2).space = L.space :=
    T.ambient.aQO (T.marked 2) (T.arG 2) s
  have hLN : L ≤ N :=
    T.ambient.bG0 (T.marked 2) (T.arG 2) s
  have ace : (L.link c).space = L.space ∩ (N.link c).space :=
    cEv N L hLN c
      ((T.marked 2).bpt hs)
  have hNL : (N.link c).space ⊆ N.space := zV (fun _ ht => ht.1)
  have lW : T.ak6 s ∩ (T.marked 2).space =
      (L.link c).space ∪ (L.space ∩ (T.marked 1).space) := by
    change (((N.link c).space ∩ (T.marked 0).space) ∪
      (N.space ∩ (T.marked 1).space)) ∩ (T.marked 2).space = _
    ext x
    constructor
    · rintro ⟨hx | hx, hxS⟩
      · exact Or.inl (ace.symm.subset ⟨hND.subset ⟨hNL hx.1, hxS⟩, hx.1⟩)
      · exact Or.inr ⟨hND.subset ⟨hx.1, hxS⟩, hx.2⟩
    · rintro (hx | hx)
      · obtain ⟨hxD, hxN⟩ := ace.subset hx
        have h := hND.symm.subset hxD
        exact ⟨Or.inl ⟨hxN, T.eD1 h.2⟩, h.2⟩
      · have h := hND.symm.subset hx.1
        exact ⟨Or.inr ⟨h.1, hx.2⟩, h.2⟩
  exact lW.trans (congrArg (fun B => (L.link c).space ∪ B)
    (T.kmh s))
open Classical in
theorem kmp (p : (T.marked 2).vertices)
    {s : Finset E} (hps : (p : E) ∈ s) :
    let : Fintype T.ambient.faces := T.finite.fintype
    (T.ambient.m6 s).space ⊆ (T.ambient.jZ p).space := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  change (T.ambient.m6 s).space ⊆ (T.ambient.jZ p).space
  intro x hx
  obtain ⟨t, ht, hst, hxt⟩ := T.ambient.m1A hx
  exact (T.ambient.jZ p).convexHull_subset_space
    ⟨ht, by simpa only [Finset.insert_eq_of_mem (hst hps)] using ht⟩ hxt
theorem cEk (p : (T.marked 2).vertices)
    {s : Finset E} (hps : (p : E) ∈ s) :
    T.ad3 s ⊆ (T.ambient.jZ p).space :=
  fun _ hx => T.kmp p hps hx.1
theorem duU (s t : Finset E) :
    T.ad3 s ∩ T.ad3 t = T.ad3 (s ∪ t) := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  have h := T.ambient.bYL s t
  ext x
  exact ⟨fun hx => ⟨h.subset ⟨hx.1.1, hx.2.1⟩, hx.1.2⟩,
    fun hx => ⟨⟨(h.symm.subset hx.1).1, hx.2⟩, (h.symm.subset hx.1).2, hx.2⟩⟩
theorem m1m {s : Finset E}
    (hne : s.Nonempty) (am4 : (s : Set E) ⊆ (T.marked 2).vertices)
    (hs : s ∉ (T.marked 2).faces) : T.ad3 s = ∅ := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  have hsA : s ∉ T.ambient.faces := fun h => hs (T.cWv 2 s h (fun _ hv => am4 hv))
  change (T.ambient.m6 s).space ∩ (T.marked 0).space = ∅
  rw [T.ambient.bh1 hne hsA, empty_inter]
theorem abwK (s : Finset E) : T.ak6 s ⊆ T.ad3 s := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  have ace : (T.ambient.m6 s).link (s.centroid ℝ id) ≤
      T.ambient.m6 s := fun _ ht => ht.1
  rintro x (hx | hx)
  · exact ⟨zV ace hx.1, hx.2⟩
  · exact ⟨hx.1, T.aoY_region hx.2⟩
theorem eiS {s t : Finset E}
    (hs : s ∈ (T.marked 2).faces) (hst : s ⊂ t) :
    T.ad3 t ⊆ T.ak6 s := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let N := T.ambient.m6 s
  let M := T.ambient.m6 t
  have hMN : M ≤ N := T.ambient.a04 hst.subset
  have hML : M ≤ N.link (s.centroid ℝ id) := by
    intro a ha
    have haN := hMN ha
    have dDE : a ∈ (N.jZ (s.centroid ℝ id)).faces :=
      (T.ambient.bpt (T.arG 2 hs)).symm ▸ haN
    refine ⟨haN, ?_, dDE.2⟩
    intro hcs
    obtain ⟨u, hu, htu, he⟩ := ha.2 _ hcs
    have heq : (⟨u, hu⟩ : T.ambient.faces) = ⟨s, T.arG 2 hs⟩ :=
      T.ambient.aGt he
    have hus : u = s := congrArg Subtype.val heq
    exact hst.not_subset (hus ▸ htu)
  intro x hx
  exact Or.inl ⟨zV hML hx.1, hx.2⟩
end Geometry.SimplicialComplex.azB
end
section
open Set
namespace Geometry
private theorem gbz
    {X E ι : Type*} [Qd X] [Qd E]
    (e : ι → Qb X E) (i j : ι) {x : X}
    (hi : x ∈ (e i).source) (hj : x ∈ (e j).source) :
    e i x ∈ ((e i).symm.trans (e j)).source := by
  refine ⟨(e i).map_source hi, ?_⟩
  change (e i).symm (e i x) ∈ (e j).source
  rw [(e i).left_inv hi]
  exact hj
variable {X E ι : Type*} [Qd X]
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
noncomputable def a8o
    (e : ι → Qb X E)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz E)
    (i j : ι) (x : ((e i).source ∩ (e j).source : Set X)) : SignType :=
  aIV ((e i).symm.trans (e j)) (lV i j)
    ⟨e i x, gbz e i j x.property.1 x.property.2⟩
theorem gUr
    (e : ι → Qb X E)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz E)
    (i j : ι) (x : ((e i).source ∩ (e j).source : Set X)) :
    a8o e lV i j x ≠ 0 :=
  iWe _ _ _
theorem kiO
    (e : ι → Qb X E)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz E)
    (i j : ι) : IsLocallyConstant (a8o e lV i j) := by
  let h := (e i).symm.trans (e j)
  let q : ((e i).source ∩ (e j).source : Set X) → h.source := fun x =>
    ⟨e i x, gbz e i j x.property.1 x.property.2⟩
  have hc : Qi (fun x : ((e i).source ∩ (e j).source : Set X) => e i x) :=
    (e i).continuousOn.comp_continuous continuous_subtype_val (fun x => x.property.1)
  have hq : Qi q := hc.subtype_mk _
  exact (iWf h (lV i j)).comp_continuous hq
theorem abyS
    (e : ι → Qb X E)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz E)
    (i : ι) (x : (e i).source) :
    a8o e lV i i ⟨x, x.property, x.property⟩ = 1 := by
  let h := (e i).symm.trans (e i)
  have hs := gbz e i i x.property x.property
  have heq := e3h h (OpenPartialHomeomorph.refl E)
    (lV i i) (jz E).id_mem hs (mem_univ _)
    (e i).open_target ((e i).map_source x.property)
    (fun y hy => (e i).right_inv hy)
  exact heq.trans (kkg ⟨e i x, mem_univ _⟩)
theorem iSn
    (e : ι → Qb X E)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz E)
    (i j k : ι) (x : X)
    (hi : x ∈ (e i).source) (hj : x ∈ (e j).source) (hk : x ∈ (e k).source) :
    a8o e lV j k ⟨x, hj, hk⟩ *
        a8o e lV i j ⟨x, hi, hj⟩ =
      a8o e lV i k ⟨x, hi, hk⟩ := by
  let hij := (e i).symm.trans (e j)
  let hjk := (e j).symm.trans (e k)
  let hik := (e i).symm.trans (e k)
  have hxij : e i x ∈ hij.source := gbz e i j hi hj
  have hxik : e i x ∈ hik.source := gbz e i k hi hk
  have jU : hij (e i x) = e j x := by
    change e j ((e i).symm (e i x)) = e j x
    rw [(e i).left_inv hi]
  have rfD : hij (e i x) ∈ hjk.source := by
    rw [jU]
    exact gbz e j k hj hk
  let zi : hij.source := ⟨e i x, hxij⟩
  let zm : hjk.source := ⟨hij (e i x), rfD⟩
  let zj : hjk.source := ⟨e j x, gbz e j k hj hk⟩
  let z : (hij.trans hjk).source := ⟨e i x, hxij, rfD⟩
  have hmid : zm = zj := Subtype.ext jU
  let W := (e i).target ∩ (e i).symm ⁻¹' ((e j).source ∩ (e k).source)
  have hW : IsOpen W :=
    (e i).isOpen_inter_preimage_symm ((e j).open_source.inter (e k).open_source)
  have hxW : e i x ∈ W := by
    refine ⟨(e i).map_source hi, ?_⟩
    change (e i).symm (e i x) ∈ (e j).source ∩ (e k).source
    rw [(e i).left_inv hi]
    exact ⟨hj, hk⟩
  have hagree : EqOn (hij.trans hjk) hik W := by
    intro y hy
    change e k ((e j).symm (e j ((e i).symm y))) = e k ((e i).symm y)
    rw [(e j).left_inv hy.2.1]
  have aap := e3h (hij.trans hjk) hik
    ((jz E).trans (lV i j) (lV j k))
    (lV i k) z.property hxik hW hxW hagree
  have hmul := m0M hij hjk (lV i j) (lV j k) z
  calc
    a8o e lV j k ⟨x, hj, hk⟩ *
        a8o e lV i j ⟨x, hi, hj⟩ =
      aIV hjk (lV j k) zj * aIV hij (lV i j) zi := rfl
    _ = aIV hjk (lV j k) zm * aIV hij (lV i j) zi := by
      rw [hmid]
    _ = aIV (hij.trans hjk)
        ((jz E).trans (lV i j) (lV j k)) z := hmul.symm
    _ = a8o e lV i k ⟨x, hi, hk⟩ := aap
end Geometry
end
section
open Set
namespace Geometry.SimplicialComplex
theorem abuv
    {E : Type*} [Qa E] [Qc ℝ E]
    (K A D : SimplicialComplex ℝ E) [Fintype K.faces] [Fintype D.faces]
    (hAK : A ≤ K) (hDK : D ≤ K)
    (kL : ∀ s ∈ K.faces, (∀ p ∈ s, p ∈ A.vertices) → s ∈ A.faces)
    {a b : E} (hab : a ≠ b) (kS : A.space ∩ D.space = {a, b})
    {F : E → E} {h : E → ℝ}
    (hF : K.aaB.n9 F)
    (akf : ∀ s : K.faces, F (s.val.centroid ℝ id) = s.val.br3 A.vertices)
    (hh : K.n9 h)
    (ae5 : ∀ v ∈ K.vertices,
      (v ∈ A.vertices → h v = 1) ∧ (v ∉ A.vertices → h v = 0))
    (hinj : InjOn F K.space) (hmark : F '' D.space = D.space) :
    F '' (D.m6 {a}).space ∪
        F '' (D.m6 {b}).space =
      D.space ∩ {x | (1 / 2 : ℝ) ≤ h x} := by
  obtain ⟨bnG, _⟩ := K.m0Q A D hAK hDK kL hab kS
  have hNK : (K.ai9 A).space ⊆ K.space := by
    intro x hx
    exact K.azA.aaN.subset
      (zV (K.bJ4 A) hx)
  rw [← image_union, ← bnG, hinj.image_inter hNK (zV hDK),
    K.kl3 A hF akf hh ae5, hmark]
  ext x
  constructor
  · rintro ⟨⟨_, hx⟩, hxD⟩
    exact ⟨hxD, hx⟩
  · rintro ⟨hxD, hx⟩
    exact ⟨⟨zV hDK hxD, hx⟩, hxD⟩
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
theorem abuh
    {E : Type*} [Qa E] [Qc ℝ E] [Qf E]
    (K D : SimplicialComplex ℝ E) [Fintype D.faces]
    (hDK : D ≤ K) {p : E} (hp : p ∈ D.vertices) {c : E → E}
    (hmarks : ∀ L : SimplicialComplex ℝ E, L ≤ K → c '' L.space = L.space) :
    c '' (D.m6 {p}).space ⊆ (K.jZ p).space ∩ D.space := by
  have abuE : D.jZ p ≤ K.jZ p :=
    fun _ hs => ⟨hDK hs.1, hDK hs.2⟩
  have cMg : K.jZ p ≤ K := fun _ hs => hs.1
  have abuF : (D.m6 {p}).space ⊆ (K.jZ p).space := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    obtain ⟨t, ht, hst⟩ := D.bHa hp hs
    exact (K.jZ p).convexHull_subset_space (abuE ht) (hst hxs)
  have e3x : (D.m6 {p}).space ⊆ D.space := by
    intro x hx
    exact D.azA.aaN.subset
      (zV (D.bbp {p}) hx)
  rintro y ⟨x, hx, rfl⟩
  exact ⟨(hmarks (K.jZ p) cMg).subset ⟨x, abuF hx, rfl⟩,
    (hmarks D hDK).subset ⟨x, e3x hx, rfl⟩⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Path
variable {F X ι : Type*} [Qa F] [Qc ℝ F]
  [FiniteDimensional ℝ F] [Qd X]
  {e : ι → Qb X F} {a b c : X}
private theorem kl2 {u v : ℝ} (huv : u < v) :
    ∃ K : SimplicialComplex ℝ ℝ, K.faces.Finite ∧ K.space = Icc u v := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ :=
    aa2 huv
  exact ⟨K, hK, hKs⟩
omit [FiniteDimensional ℝ F] in
theorem rdT (p : Path a b)
    (hp : e5 e p.extend (Icc (0 : ℝ) 1)) :
    e5 e p.symm.extend (Icc (0 : ℝ) 1) := by
  obtain ⟨K, hK, hKs⟩ := kl2 (show (0 : ℝ) < 1 from zero_lt_one)
  let A : ℝ →ᴬ[ℝ] ℝ := ContinuousAffineMap.const ℝ ℝ 1 - ContinuousAffineMap.id ℝ ℝ
  have hA : MapsTo A K.space (Icc (0 : ℝ) 1) := by
    intro t ht
    have htI := hKs.subset ht
    change 1 - t ∈ Icc (0 : ℝ) 1
    exact ⟨by linarith [htI.2], by linarith [htI.1]⟩
  have hcomp := hp.afH K hK
    ((K.wY A).afb hK) hA
  rw [← hKs]
  apply hcomp.congr
  intro t _
  change p.extend (1 - t) = p.symm.extend t
  exact (p.extend_symm_apply t).symm
theorem rdU
    (hcover : ∀ x : X, ∃ i, x ∈ (e i).source)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz F)
    (p : Path a b) (q : Path b c)
    (hp : e5 e p.extend (Icc (0 : ℝ) 1))
    (hq : e5 e q.extend (Icc (0 : ℝ) 1)) :
    e5 e (p.trans q).extend (Icc (0 : ℝ) 1) := by
  obtain ⟨K, hK, hKs⟩ := kl2 (show (0 : ℝ) < 1 from zero_lt_one)
  obtain ⟨K0, hK0, aGr⟩ := kl2 (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨K1, hK1, cVK⟩ := kl2 (show (1 / 2 : ℝ) < 1 by norm_num)
  let A0 : ℝ →ᴬ[ℝ] ℝ := (2 : ℝ) • ContinuousAffineMap.id ℝ ℝ
  let A1 : ℝ →ᴬ[ℝ] ℝ := A0 - ContinuousAffineMap.const ℝ ℝ 1
  have hA0 : MapsTo A0 K0.space (Icc (0 : ℝ) 1) := by
    intro t ht
    have htI := aGr.subset ht
    change 2 * t ∈ Icc (0 : ℝ) 1
    exact ⟨by linarith [htI.1], by linarith [htI.2]⟩
  have hA1 : MapsTo A1 K1.space (Icc (0 : ℝ) 1) := by
    intro t ht
    have htI := cVK.subset ht
    change 2 * t - 1 ∈ Icc (0 : ℝ) 1
    exact ⟨by linarith [htI.1], by linarith [htI.2]⟩
  have hleft : e5 e (p.trans q).extend K0.space := by
    apply (hp.afH K0 hK0
      ((K0.wY A0).afb hK0) hA0).congr
    intro t ht
    change p.extend (2 * t) = (p.trans q).extend t
    exact (p.extend_trans_of_le_half q (aGr.subset ht).2).symm
  have hright : e5 e (p.trans q).extend K1.space := by
    apply (hq.afH K1 hK1
      ((K1.wY A1).afb hK1) hA1).congr
    intro t ht
    change q.extend (2 * t - 1) = (p.trans q).extend t
    exact (p.extend_trans_of_half_le q (cVK.subset ht).1).symm
  let J : Bool → SimplicialComplex ℝ ℝ := fun j => if j then K1 else K0
  have hJ (j : Bool) : (J j).faces.Finite := by cases j <;> assumption
  have hPL (j : Bool) : e5 e (p.trans q).extend (J j).space := by
    cases j <;> assumption
  have fj3 : K.space ⊆ ⋃ j, (J j).space := by
    intro t ht
    have htI := hKs.subset ht
    by_cases h : t ≤ 1 / 2
    · exact mem_iUnion.mpr ⟨false, aGr.symm.subset ⟨htI.1, h⟩⟩
    · exact mem_iUnion.mpr ⟨true, cVK.symm.subset ⟨(lt_of_not_ge h).le, htI.2⟩⟩
  rw [← hKs]
  exact dJD hcover lV K hK J hJ
    (p.trans q).continuous_extend.continuousOn hPL fj3
end Path
end
section
open Set Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
open Classical in
theorem j3.abtV
    {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {L C W : Set X}
    (he : j3 e L) (hLC : L ⊆ C)
    (K N D : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hNK : N ≤ K) (hDK : D ≤ K)
    (H : C ≃ₜ K.space) (g : E → C) (hgc : ContinuousOn g K.space)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (F : X → E) (hFc : Continuous F) (hHF : ∀ y : C, (H y : E) = F y)
    (hN : N.space = F '' (C \ interior L)) (hD : D.space = F '' frontier L)
    (A : Set E) {f : E → ℝ} (hf : K.n9 f)
    (hzero : ∀ v ∈ K.vertices, v ∉ A → f v = 0)
    (ac6 : ∀ p ∈ K.vertices, p ∈ A →
      ∃ G : OpenPartialHomeomorph X V3,
        MapsTo (fun z => (g z : X)) (K.jZ p).space G.source ∧
        (K.jZ p).n9 (fun z => G (g z)) ∧
        (∀ i, (e i).symm.trans G ∈ jz V3) ∧
        G.source ⊆ interior C ∩ W ∧
        (G.source ⊆ Lᶜ ∨ ∃ (psi : V3 →ᴬ[ℝ] ℝ) (u : V3),
          psi.contLinear u = 1 ∧
          (∀ y ∈ G.source, y ∈ L ↔ 0 ≤ psi (G y)) ∧
          ∀ y ∈ G.source, y ∈ frontier L ↔ psi (G y) = 0))
    {beta : ℝ} (aam : 0 < beta) (hreg : ∀ v ∈ K.vertices, f v ≠ beta) :
    let R := (fun z => (g z : X)) '' (N.space ∩ {z | beta ≤ f z})
    IsCompact R ∧ R ⊆ interior C ∩ W ∧
      j3 e R ∧ j3 e (L ∪ R) ∧
      frontier R = ((C \ interior L) ∩ {y | f (F y) = beta}) ∪
        (frontier L ∩ {y | beta ≤ f (F y)}) ∧
      frontier (L ∪ R) = (frontier L ∩ {y | f (F y) ≤ beta}) ∪
        ((C \ interior L) ∩ {y | f (F y) = beta}) := by
  classical
  let R := (fun z => (g z : X)) '' (N.space ∩ {z | beta ≤ f z})
  let bpq := ((C \ interior L) ∩ {y | f (F y) = beta}) ∪
    (frontier L ∩ {y | beta ≤ f (F y)})
  let rdJ := (frontier L ∩ {y | f (F y) ≤ beta}) ∪
    ((C \ interior L) ∩ {y | f (F y) = beta})
  have hsupport : ∀ p ∈ K.vertices, p ∈ A →
      MapsTo (fun z => (g z : X)) (K.jZ p).space (interior C ∩ W) := by
    intro p hpK hpA
    obtain ⟨G, hsource, _, _, lU, _⟩ := ac6 p hpK hpA
    exact fun z hz => lU (hsource hz)
  obtain ⟨hcompact, lU, hR, _⟩ := m0C
    K N hK hNK he.closed hLC H g hgc hg F hHF hN A hf hzero hsupport aam
  have hclosed : IsClosed R := hcompact.isClosed
  have hFC : MapsTo F C K.space := by
    intro y hy
    rw [← hHF ⟨y, hy⟩]
    exact (H ⟨y, hy⟩).property
  have hc : ContinuousOn (f ∘ F) C := (hf.continuousOn hK).comp hFc.continuousOn hFC
  have hbounds : frontier R ⊆ bpq ∧ frontier (L ∪ R) ⊆ rdJ :=
    abtW he.closed hclosed hLC
      (fun y hy => (lU hy).1) hc hR
  let e3N (S : Set X) (y : X) : Prop :=
    ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3) (B : OpenPartialHomeomorph X V3),
      ell.contLinear v = 1 ∧ y ∈ B.source ∧ ell (B y) = 0 ∧
      (∀ i, (e i).symm.trans B ∈ jz V3) ∧
      ∀ z ∈ B.source, z ∈ S ↔ 0 ≤ ell (B z)
  have rdK (S : Set X) (y : X) (hy : e3N S y) : y ∈ frontier S := by
    obtain ⟨ell, v, B, hv, hyB, bx7, _, kF⟩ := hy
    have hell : ell.toAffineMap.linear ≠ 0 := by
      intro heq
      have hval : ell.toAffineMap.linear v = 1 := hv
      rw [heq] at hval
      norm_num at hval
    exact ((B.aN7 ell hell kF).apply_mem_iff hyB).mp bx7
  have oW (y : X) (hy : y ∈ C \ interior L) (hyf : f (F y) = beta) :
      e3N R y ∧ e3N (L ∪ R) y := by
    let z : K.space := H ⟨y, hy.1⟩
    have hzy : (z : E) = F y := hHF ⟨y, hy.1⟩
    have hgz : (g z : X) = y := by
      rw [hg z]
      exact congrArg Subtype.val (H.symm_apply_apply ⟨y, hy.1⟩)
    have hfz : f z = beta := by rw [hzy]; exact hyf
    have hzpos : 0 < f z := by rw [hfz]; exact aam
    have ero : ∀ v ∈ K.vertices, f v ≠ f z := by
      intro v hv
      rw [hfz]
      exact hreg v hv
    by_cases hyL : y ∈ L
    · have auv : y ∈ frontier L := ⟨subset_closure hyL, hy.2⟩
      have hzD : (z : E) ∈ D.space := by
        rw [hD]
        exact ⟨y, auv, hzy.symm⟩
      have aij := abtX e K N D hK hNK hDK
        he.closed hLC H g hgc hg F hHF hN hD A hf hzero ac6 z hzD hzpos ero
      dsimp only at aij
      simp only [hfz, hgz] at aij
      obtain ⟨a, u, P, U, hau, gFS, hyP, hyU, a35, b5p,
        _, _, hP, hU, cK9, dtT, _, _⟩ := aij
      exact ⟨⟨-a, -u, P, gFS, hyP, a35, hP, cK9⟩,
        ⟨a, u, U, hau, hyU, b5p, hU, dtT⟩⟩
    · have k8n : ∀ p ∈ K.vertices, p ∈ A →
          ∃ G : OpenPartialHomeomorph X V3,
            MapsTo (fun z => (g z : X)) (K.jZ p).space G.source ∧
            (K.jZ p).n9 (fun z => G (g z)) ∧
            (∀ i, (e i).symm.trans G ∈ jz V3) ∧
            G.source ⊆ interior C ∩ W := by
        intro p hpK hpA
        obtain ⟨G, hsource, jU, hG, g6P, _⟩ := ac6 p hpK hpA
        exact ⟨G, hsource, jU, hG, g6P⟩
      have hzL : (g z : X) ∉ L := by rwa [hgz]
      have m0D := abtY e K N hK hNK he.closed
        hLC H g hgc hg F hHF hN A hf hzero k8n z hzL hzpos ero
      dsimp only at m0D
      simp only [hfz, hgz] at m0D
      obtain ⟨b, w, P, hbw, hyP, hbP, _, hP, cK9, dtT, _, _⟩ := m0D
      exact ⟨⟨b, w, P, hbw, hyP, hbP, hP, cK9⟩,
        ⟨b, w, P, hbw, hyP, hbP, hP, dtT⟩⟩
  have tW (y : X) (hy : y ∈ frontier L) (hyf : beta < f (F y)) : e3N R y := by
    have hyR : y ∈ R := by
      exact hR.symm.subset ⟨⟨hLC (he.closed.frontier_subset hy), hy.2⟩, hyf.le⟩
    obtain ⟨ell, v, P, hv, hyP, dIO, hP, kF, _, _⟩ :=
      he.abtZ hc hR hy (lU hyR).1 hyf
    exact ⟨ell, v, P, hv, hyP, dIO, hP, kF⟩
  have aHg (y : X) (hy : y ∈ frontier L) (hyR : y ∉ R) : e3N (L ∪ R) y := by
    obtain ⟨ell, v, B, hv, hyB, bx7, hB, kF⟩ := he.halfspace y hy
    refine ⟨ell, v, B.restrOpen Rᶜ hclosed.isOpen_compl, hv, ⟨hyB, hyR⟩,
      bx7, ?_, ?_⟩
    · intro i
      exact (e i).blG B (hB i) hclosed.isOpen_compl
    · intro z hz
      change z ∈ L ∪ R ↔ 0 ≤ ell (B z)
      rw [mem_union]
      exact (or_iff_left hz.2).trans (kF z hz.1)
  have rdL (y : X) (hy : y ∈ bpq) : e3N R y := by
    rcases hy with hy | hy
    · exact (oW y hy.1 hy.2).1
    · by_cases heq : f (F y) = beta
      · exact (oW y ⟨hLC (he.closed.frontier_subset hy.1), hy.1.2⟩ heq).1
      · exact tW y hy.1 (lt_of_le_of_ne hy.2 (Ne.symm heq))
  have rdM (y : X) (hy : y ∈ rdJ) : e3N (L ∪ R) y := by
    rcases hy with hy | hy
    · by_cases hyR : y ∈ R
      · have abo : beta ≤ f (F y) := (hR.subset hyR).2
        exact (oW y ⟨hLC (he.closed.frontier_subset hy.1), hy.1.2⟩
          (le_antisymm hy.2 abo)).2
      · exact aHg y hy.1 hyR
    · exact (oW y hy.1 hy.2).2
  refine ⟨hcompact, lU,
    ⟨he.cover, he.compatible, hclosed, fun y hy => rdL y (hbounds.1 hy)⟩,
    ⟨he.cover, he.compatible, he.closed.union hclosed,
      fun y hy => rdM y (hbounds.2 hy)⟩, ?_, ?_⟩
  · exact Subset.antisymm hbounds.1 (fun y hy => rdK R y (rdL y hy))
  · exact Subset.antisymm hbounds.2 (fun y hy => rdK (L ∪ R) y (rdM y hy))
end PoincareMT.aY
end
section
open Set
namespace Geometry
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem abBX
    (h g : Qb E E)
    (hh : h ∈ jz E) (hg : g ∈ jz E)
    (ell m : E →ᴬ[ℝ] ℝ) (v : E) (hv : ell.contLinear v = 1)
    (kH : ∀ y ∈ h.source, 0 ≤ m (h y) ↔ 0 ≤ ell y)
    (abBY : ∀ y ∈ g.source, 0 ≤ m (g y) ↔ 0 ≤ ell y)
    (hagree : ∀ y ∈ h.source ∩ g.source, ell y = 0 → h y = g y)
    {x : E} (hxh : x ∈ h.source) (hxg : x ∈ g.source) (hx : ell x = 0) :
    aIV h hh ⟨x, hxh⟩ = aIV g hg ⟨x, hxg⟩ := by
  let r := g.restr h.source
  have hr : r ∈ jz E := closedUnderRestriction' hg h.open_source
  let c := r.trans h.symm
  have hc : c ∈ jz E :=
    (jz E).trans hr ((jz E).symm hh)
  have bmz (y : E) (hy : y ∈ c.source) :
      y ∈ g.source ∧ y ∈ h.source ∧ g y ∈ h.target :=
    ⟨hy.1.1, interior_subset hy.1.2, hy.2⟩
  have dTn : ∀ y ∈ c.source, 0 ≤ ell (c y) ↔ 0 ≤ ell y := by
    intro y hy
    have hs := bmz y hy
    have hi := kH (h.symm (g y)) (h.map_target hs.2.2)
    rw [h.right_inv hs.2.2] at hi
    exact hi.symm.trans (abBY y hs.1)
  have iVQ : ∀ y ∈ c.source, ell y = 0 → c y = y := by
    intro y hy he
    have hs := bmz y hy
    change h.symm (g y) = y
    rw [← hagree y ⟨hs.2.1, hs.1⟩ he]
    exact h.left_inv hs.2.1
  have heq := hagree x ⟨hxh, hxg⟩ hx
  have hxr : x ∈ r.source := ⟨hxg, by simpa [h.open_source.interior_eq] using hxh⟩
  have hxc : x ∈ c.source := ⟨hxr, by change g x ∈ h.target; rw [← heq]; exact h.map_source hxh⟩
  have hpos := abBZ c hc ell v hv dTn iVQ ⟨x, hxc⟩ hx
  rw [m0M r h.symm hr ((jz E).symm hh) ⟨x, hxc⟩] at hpos
  have hs : aIV h.symm ((jz E).symm hh)
      ⟨g x, hxc.2⟩ = aIV h hh ⟨x, hxh⟩ := by
    convert abup h hh ⟨x, hxh⟩ using 1 <;> simp only [heq]
  have hp : aIV h hh ⟨x, hxh⟩ * aIV g hg ⟨x, hxg⟩ = 1 :=
    (congrArg₂ (fun a b : SignType => a * b) hs
      (kl0 g hg h.open_source ⟨x, hxr⟩)).symm.trans hpos
  generalize aIV h hh ⟨x, hxh⟩ = a at hp ⊢
  generalize aIV g hg ⟨x, hxg⟩ = b at hp ⊢
  cases a <;> cases b <;> simp_all
end Geometry
end
section
namespace PreAbstractSimplicialComplex.afK
variable {V : Type*} [Fintype V] (A : PreAbstractSimplicialComplex V)
open Classical in
theorem rhf
    (p : Triangle A → Fin 3 → V) (hp : ∀ t, Function.Injective (p t))
    (himage : ∀ t, Finset.univ.image (p t) = t.val)
    (sigma : Triangle A → ZMod 2) (t : Triangle A) (v : V) (hv : v ∈ t.val) :
    ∃ d : br4 A, d.2.val = t ∧ cdi A p hp himage sigma d = v := by
  rw [← himage t] at hv
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hv
  refine ⟨eD9 A p hp himage t ((cpU (sigma t)).symm k),
    rfl, ?_⟩
  rw [fxj, Equiv.apply_symm_apply, hk]
open Classical in
theorem gWO
    (p : Triangle A → Fin 3 → V) (hp : ∀ t, Function.Injective (p t))
    (himage : ∀ t, Finset.univ.image (p t) = t.val)
    (sigma : Triangle A → ZMod 2) (d e : br4 A)
    (htri : d.2.val = e.2.val)
    (hstart : cdi A p hp himage sigma d = cdi A p hp himage sigma e) :
    d = e := by
  obtain ⟨⟨t, i⟩, rfl⟩ := e4f A p hp himage d
  obtain ⟨⟨u, j⟩, rfl⟩ := e4f A p hp himage e
  change t = u at htri
  subst u
  rw [fxj, fxj] at hstart
  have hij := (cpU (sigma t)).injective ((hp t) hstart)
  exact congrArg (eD9 A p hp himage t) hij
open Classical in
theorem rhg
    (p : Triangle A → Fin 3 → V) (hp : ∀ t, Function.Injective (p t))
    (himage : ∀ t, Finset.univ.image (p t) = t.val)
    (sigma : Triangle A → ZMod 2) (d : br4 A) :
    cdi A p hp himage sigma d ∈ d.2.val.val := by
  obtain ⟨⟨t, i⟩, rfl⟩ := e4f A p hp himage d
  rw [fxj, abCI, ← himage t]
  exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
open Classical in
theorem abC2
    (p : Triangle A → Fin 3 → V) (hp : ∀ t, Function.Injective (p t))
    (himage : ∀ t, Finset.univ.image (p t) = t.val)
    (sigma : Triangle A → ZMod 2) (d : br4 A) :
    d.1.val = {cdi A p hp himage sigma d, gWN A p hp himage sigma d} := by
  obtain ⟨⟨t, i⟩, rfl⟩ := e4f A p hp himage d
  rw [fxj, km5]
  change (Finset.univ.erase i).image (p t) =
    {p t (cpU (sigma t) i), p t ((cpU (sigma t)).symm i)}
  have hidx (s : ZMod 2) (k : Fin 3) :
      (Finset.univ.erase k) =
        {cpU s k, (cpU s).symm k} := by
    fin_cases s <;> fin_cases k <;> decide
  rw [hidx (sigma t) i, Finset.image_insert, Finset.image_singleton]
open Classical in
theorem abCV
    (p : Triangle A → Fin 3 → V) (hp : ∀ t, Function.Injective (p t))
    (himage : ∀ t, Finset.univ.image (p t) = t.val)
    (sigma : Triangle A → ZMod 2) (d : br4 A) (v : V) (hv : v ∈ d.1.val) :
    v = cdi A p hp himage sigma d ∨ v = gWN A p hp himage sigma d := by
  rw [abC2 A p hp himage sigma d,
    Finset.mem_insert, Finset.mem_singleton] at hv
  exact hv
end PreAbstractSimplicialComplex.afK
end
section
open Set
namespace Geometry.SimplicialComplex
theorem abDu
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E]
    (K A D : SimplicialComplex ℝ E) [Fintype K.faces] [Fintype D.faces]
    (hAK : A ≤ K) (hDK : D ≤ K)
    (dht : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ A.vertices) → s ∈ A.faces)
    (iX3 : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ D.vertices) → s ∈ D.faces)
    (hcard : ∀ s ∈ A.faces, s.card ≤ 2)
    {n : ℕ} (p : Fin (n + 2) → E) (hinj : Function.Injective p)
    (am4 : A.vertices = range p)
    (u6 : ∀ i : Fin (n + 1), {p i.castSucc, p i.succ} ∈ A.faces)
    (hcover : A.space = ⋃ i : Fin (n + 1), segment ℝ (p i.castSucc) (p i.succ))
    (kS : A.space ∩ D.space = {p 0, p (Fin.last (n + 1))})
    {F : E → E} {h : E → ℝ}
    (hF : K.aaB.n9 F) (hh : K.n9 h)
    (akf : ∀ s : K.faces, F (s.val.centroid ℝ id) = s.val.br3 A.vertices)
    (ae5 : ∀ v ∈ K.vertices,
      (v ∈ A.vertices → h v = 1) ∧ (v ∉ A.vertices → h v = 0))
    (hmarks : ∀ L : SimplicialComplex ℝ E, L ≤ K → F '' L.space = L.space) :
    let T := fun i : Fin (n + 2) =>
      ((K.m6 {p i}).link (p i)).space ∪
        (D.m6 {p i}).space
    let J := fun i : Fin (n + 1) => (K.m6 {p i.castSucc, p i.succ}).space
    let Q := fun i : Fin (n + 1) =>
      ((K.m6 {p i.castSucc, p i.succ}).link
        (({p i.castSucc, p i.succ} : Finset E).centroid ℝ id)).space
    F '' ((⋃ i, T i) \ ⋃ i, J i \ Q i) =
      (K.space ∩ {x | h x = (1 / 2 : ℝ)}) ∪
        (F '' (D.m6 {p 0}).space ∪
          F '' (D.m6 {p (Fin.last (n + 1))}).space) := by
  classical
  let B := fun i : Fin (n + 2) => (K.m6 {p i}).space
  let V := fun i : Fin (n + 2) => ((K.m6 {p i}).link (p i)).space
  let d := fun i : Fin (n + 2) => (D.m6 {p i}).space
  let T := fun i : Fin (n + 2) => V i ∪ d i
  let J := fun i : Fin (n + 1) => (K.m6 {p i.castSucc, p i.succ}).space
  let Q := fun i : Fin (n + 1) =>
    ((K.m6 {p i.castSucc, p i.succ}).link
      (({p i.castSucc, p i.succ} : Finset E).centroid ℝ id)).space
  let N := (K.ai9 A).space
  have hp (i : Fin (n + 2)) : p i ∈ A.vertices := by
    rw [am4]
    exact mem_range_self i
  have hpne : p 0 ≠ p (Fin.last (n + 1)) := by
    intro he
    have hv := congrArg Fin.val (hinj he)
    change 0 = n + 1 at hv
    omega
  have bgi (i : Fin (n + 1)) : ({p i.castSucc, p i.succ} : Finset E).card = 2 := by
    have hne : p i.castSucc ≠ p i.succ := by
      intro he
      have hv := congrArg Fin.val (hinj he)
      change i.val = i.val + 1 at hv
      omega
    simp [hne]
  have hfinite : (A.space ∩ D.space).Finite := by
    rw [kS]
    exact (finite_singleton _).insert _
  have hNB : N = ⋃ i, B i := by
    change (K.ai9 A).space = ⋃ i, B i
    rw [K.cVy, am4]
    ext x
    constructor
    · intro hx
      obtain ⟨v, ⟨i, rfl⟩, hxi⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion.mpr ⟨i, hxi⟩
    · intro hx
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      exact mem_iUnion₂.mpr ⟨p i, mem_range_self i, hxi⟩
  have hBN (i : Fin (n + 2)) : B i ⊆ N := by
    rw [hNB]
    exact subset_iUnion B i
  have hVB (i : Fin (n + 2)) : V i ⊆ B i :=
    zV (fun _ hs => hs.1)
  have rhu (i : Fin (n + 2)) : d i ⊆ N ∩ D.space := by
    intro x hx
    have hm := (K.aQO D hDK {p i}).symm.subset hx
    exact ⟨hBN i hm.1, hm.2⟩
  have bnG : N ∩ D.space = d 0 ∪ d (Fin.last (n + 1)) :=
    (K.m0Q A D hAK hDK dht hpne kS).1
  have rhv : F '' N = K.space ∩ {x | (1 / 2 : ℝ) ≤ h x} :=
    K.kl3 A hF akf hh ae5
  have ao2 (i : Fin (n + 1)) :
      F '' Q i = (F '' J i) ∩ {x | h x = (1 / 2 : ℝ)} ∧
        F '' (J i \ Q i) = (F '' J i) ∩ {x | (1 / 2 : ℝ) < h x} := by
    apply K.rdX A hAK dht hF hh akf ae5 hmarks
      (u6 i)
    intro s hs hes
    exact (Finset.eq_of_subset_of_card_le hes (by rw [bgi i]; exact hcard s hs)).symm
  have abDv (x : E) (hxD : x ∈ D.space) : x ∉ ⋃ i, J i \ Q i := by
    intro hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    have hdisj := (K.iVq A D hAK hDK iX3 hfinite
      (u6 i) (bgi i)).1
    exact Set.disjoint_left.mp hdisj hxi.1 hxD
  have hdT (i : Fin (n + 2)) : d i ⊆ (⋃ i, T i) \ ⋃ i, J i \ Q i := by
    intro x hx
    exact ⟨mem_iUnion.mpr ⟨i, Or.inr hx⟩, abDv x (rhu i hx).2⟩
  change F '' ((⋃ i, T i) \ ⋃ i, J i \ Q i) =
    (K.space ∩ {x | h x = (1 / 2 : ℝ)}) ∪ (F '' d 0 ∪ F '' d (Fin.last (n + 1)))
  ext y
  constructor
  · rintro ⟨x, ⟨hxT, hxnot⟩, rfl⟩
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hxT
    rcases hxi with hxV | hxd
    · have hxN : x ∈ N := hBN i (hVB i hxV)
      have hFx := rhv.subset ⟨x, hxN, rfl⟩
      by_cases heq : h (F x) = (1 / 2 : ℝ)
      · exact Or.inl ⟨hFx.1, heq⟩
      · have tW : (1 / 2 : ℝ) < h (F x) := lt_of_le_of_ne hFx.2 (Ne.symm heq)
        obtain ⟨s, hs, hscard, _, hxJ⟩ := (K.rdV A hAK dht hcard
          hF hh akf ae5 hmarks (hp i)).2 x hxV tW
        obtain ⟨_, j, hsub⟩ := (A.klj p u6 hcover s).mp hs
        have hsJ : s = {p j.castSucc, p j.succ} :=
          Finset.eq_of_subset_of_card_le hsub (by rw [bgi j, hscard])
        apply False.elim (hxnot ?_)
        apply mem_iUnion.mpr
        refine ⟨j, ?_⟩
        simpa only [hsJ] using hxJ
    · have eiJ := bnG.subset (rhu i hxd)
      rcases eiJ with hx₀ | hx₁
      · exact Or.inr (Or.inl ⟨x, hx₀, rfl⟩)
      · exact Or.inr (Or.inr ⟨x, hx₁, rfl⟩)
  · rintro (hy | hy)
    · obtain ⟨x, hxN, hxy⟩ := rhv.superset ⟨hy.1, by
        change (1 / 2 : ℝ) ≤ h y
        exact le_of_eq (Eq.symm hy.2)⟩
      have bEx : h (F x) = (1 / 2 : ℝ) := by rw [hxy]; exact hy.2
      have hxB : x ∈ ⋃ i, B i := hNB ▸ hxN
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hxB
      have hxV : x ∈ V i := (K.rdV A hAK dht hcard
        hF hh akf ae5 hmarks (hp i)).1 ⟨hxi, bEx⟩
      refine ⟨x, ⟨mem_iUnion.mpr ⟨i, Or.inl hxV⟩, ?_⟩, hxy⟩
      intro hxJ
      obtain ⟨j, hxj⟩ := mem_iUnion.mp hxJ
      have abDw := ((ao2 j).2.subset ⟨x, hxj, rfl⟩).2
      exact abDw.ne' bEx
    · rcases hy with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · exact ⟨x, hdT 0 hx, rfl⟩
      · exact ⟨x, hdT (Fin.last (n + 1)) hx, rfl⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem abt4
    {E X : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qf E] [Qd X]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {R : Set X} (H : R ≃ₜ K.space) (g : E → R)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    {p : E} (hp : p ∈ K.vertices) (hpR : (g p : X) ∈ interior R)
    (B : Qb X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.jZ p).space B.source)
    (n8 : (K.jZ p).n9 (fun z => B (g z))) :
    c8 V3 (K.jZ p).space ((K.jZ p).link p).space := by
  classical
  obtain ⟨hinj, _, hint⟩ :=
    K.dgd hK H g hg hp hpR B hsource
  let N := K.jZ p
  let f : E → V3 := fun z => B (g z)
  have hN : N.faces.Finite := bnr hK p
  have hpN : p ∈ N.vertices := by
    change {p} ∈ K.faces ∧ insert p {p} ∈ K.faces
    exact ⟨hp, by simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self p)]
      using (show {p} ∈ K.faces from hp)⟩
  have hself : N.jZ p = N := by
    ext s
    change ((s ∈ K.faces ∧ insert p s ∈ K.faces) ∧
      insert p s ∈ K.faces ∧ insert p (insert p s) ∈ K.faces) ↔
      s ∈ K.faces ∧ insert p s ∈ K.faces
    simp only [Finset.insert_idem]
    tauto
  let J := n8.afc hinj
  have hJ : J.faces.Finite := n8.apx hinj hN
  have hpJ : f p ∈ J.vertices := by
    rw [n8.aTS hinj]
    exact ⟨p, hpN, rfl⟩
  have dmh : f p ∈ interior J.space := by
    rw [n8.akX hinj]
    exact hint
  have bpr : (J.jZ (f p)).space = f '' N.space := by
    rw [n8.df7 hinj hpN, hself]
  have a2e : (J.link (f p)).space = f '' (N.link p).space :=
    n8.blI hinj hpN
  have hball := J.f8D hJ hpJ dmh
    (ContinuousLinearEquiv.refl ℝ V3)
  rw [bpr, a2e] at hball
  obtain ⟨A, hA, a53⟩ := (n8.afb hN).akI hinj
  have ace : (N.link p).space ⊆ N.space :=
    zV (show N.link p ≤ N from fun _ hs => hs.1)
  apply hball.bnm ace A hA
  intro x
  rw [a53]
  constructor
  · intro hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, heq⟩
    have hyx : y = x := hinj (ace hy) x.property heq
    exact hyx ▸ hy
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
theorem abC9
    {X ι : Type*} [Qd X] [T2Space X]
    (e : ι → Qb X V3)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (hcover : ∀ x : X, ∃ i, x ∈ (e i).source)
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (f : C(D, U))
    (kH : ∀ x : D, (3 / 4 : ℝ) ≤ ‖(x : V2)‖ → (f x : X) ∈ V) :
    ∃ q : V2 → X, e5 e q D ∧ MapsTo q D U ∧
      ∃ H : C(unitInterval × D, U),
        (∀ x : D, H (0, x) = f x) ∧
        (∀ x : D, (H (1, x) : X) = q x) ∧
        ∀ (t : unitInterval) (x : D), (3 / 4 : ℝ) ≤ ‖(x : V2)‖ →
          (H (t, x) : X) ∈ V := by
  classical
  let := ChartedSpace.cwj e hcover
  let : Qj X := ChartedSpace.locallyCompactSpace V3 X
  obtain ⟨_, _, _, _, _, _, oq, _⟩ := arl (ι := Fin 2)
  obtain ⟨_, ⟨K, hK, hKD, _⟩, _⟩ := oq
  let B : Set V2 := D ∩ {x | (3 / 4 : ℝ) ≤ ‖x‖}
  have hB : Qe B :=
    (isCompact_closedBall (0 : V2) 1).inter_right (isClosed_le continuous_const continuous_norm)
  have hBK : B ⊆ K.space := by rw [hKD]; exact inter_subset_left
  let a : V2 → X := fun x => if hx : x ∈ D then (f ⟨x, hx⟩ : X)
    else (f ⟨0, by simp⟩ : X)
  have ha (x : D) : a x = (f x : X) := by simp only [a, dif_pos x.property]
  have haK : Qg a K.space := by
    rw [hKD]
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (continuous_subtype_val.comp f.continuous).congr (fun x => (ha x).symm)
  have haL : e5 e a (⊥ : SimplicialComplex ℝ V2).space := by
    rw [SimplicialComplex.space_bot]
    exact ⟨continuousOn_empty a, fun x => False.elim x.property⟩
  have haU : MapsTo a K.space U := by
    intro x hx
    have hxD : x ∈ D := hKD ▸ hx
    rw [ha ⟨x, hxD⟩]
    exact (f ⟨x, hxD⟩).property
  have haV : MapsTo a B V := by
    intro x hx
    rw [ha ⟨x, hx.1⟩]
    exact kH ⟨x, hx.1⟩ hx.2
  obtain ⟨q, hq, _, hqU, T, hTU, hT0, hT1, _, aX6⟩ :=
    OpenPartialHomeomorph.abDq
      e lV hcover K ⊥ hK (by exact Set.finite_empty)
      (by simp [SimplicialComplex.space_bot])
      haK haL hU haU hB hBK hV haV
  let j : D → K.space := fun x => ⟨x, hKD.symm ▸ x.property⟩
  have hj : Qi j := continuous_subtype_val.subtype_mk _
  let H : C(unitInterval × D, U) :=
    ⟨fun z => ⟨T (z.1, j z.2), hTU (z.1, j z.2)⟩,
      (T.continuous.comp (continuous_fst.prodMk (hj.comp continuous_snd))).subtype_mk _⟩
  refine ⟨q, hKD ▸ hq, hKD ▸ hqU, H, ?_, ?_, ?_⟩
  · intro x
    exact Subtype.ext ((hT0 (j x)).trans (ha x))
  · intro x
    exact hT1 (j x)
  · intro t x hx
    exact aX6 t (j x) ⟨x.property, hx⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem abt6
    {X ι : Type*} [Qd X] [T2Space X]
    (e : ι → Qb X V3) {R : Set X}
    (hR : j3 e R) (hconn : IsConnected R) (hB : Qe (frontier R))
    (j6 : bKn R)
    {A : Set X} (hA : Qe A) (hAR : A ⊆ R) :
    ∃ C : Set X, Qe C ∧ IsConnected C ∧ j3 e C ∧ C ⊆ R ∧
      (Subtype.val : R → X) ⁻¹' (A ∪ frontier R) ⊆
        interior ((Subtype.val : R → X) ⁻¹' C) ∧
      ∃ D : Set R, Qe D ∧
        (Subtype.val : R → X) ⁻¹' C ⊆ interior D ∧ IsConnected Dᶜ ∧
        ∃ K S : Set X, Qe K ∧ IsConnected K ∧ C ⊆ K ∧ K ⊆ R ∧
          j3 e K ∧ S.Nonempty ∧ Qe S ∧ S ⊆ interior R ∧
          Disjoint (frontier R) S ∧ frontier K = frontier R ∪ S ∧
          (Subtype.val : R → X) ⁻¹' C ⊆
            interior ((Subtype.val : R → X) ⁻¹' K) ∧
          (Subtype.val : R → X) ⁻¹' (A ∪ frontier R) ⊆
            interior ((Subtype.val : R → X) ⁻¹' K) ∧
          frontier ((Subtype.val : R → X) ⁻¹' K) =
            (Subtype.val : R → X) ⁻¹' S ∧
          Disjoint ((Subtype.val : R → X) '' D) S ∧
          ∀ (x : R) (p : Path x x),
            (∀ t, p t ∈ (Subtype.val : R → X) ⁻¹' S) →
            ∃ H : p.Homotopy (Path.refl x),
              ∀ z, H z ∉ (Subtype.val : R → X) ⁻¹' C := by
  let : ConnectedSpace R := isConnected_iff_connectedSpace.mp hconn
  obtain ⟨C, G, hC, bgj, _, hCR, aXy, _, _, _, _, eDY, _⟩ :=
    abxN e hR hconn hB hA hAR
  have m1O : Qe ((Subtype.val : R → X) ⁻¹' C) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hC
      (by simpa only [Subtype.range_coe] using hCR)
  obtain ⟨D, hD, hCD, cfZ, P, F, hP, hCP, hPR, bpB,
      hF, hFi, hBF, cW, aHb, hrel, hDF, hloops⟩ :=
    abt3 e hR hB j6 hC hCR m1O
  obtain ⟨x, hxC⟩ := bgj.nonempty
  have hxP : x ∈ P := hCP hxC
  let K := connectedComponentIn P x
  have hK : Qe K := Set.bnk hP hxP
  have a89 : IsConnected K := isConnected_connectedComponentIn_iff.mpr hxP
  have hKP : K ⊆ P := connectedComponentIn_subset P x
  have hCK : C ⊆ K := bgj.isPreconnected.subset_connectedComponentIn hxC hCP
  have hBC : frontier R ⊆ C := by
    intro y hy
    have hyR := hR.closed.frontier_subset hy
    have hyC : (⟨y, hyR⟩ : R) ∈ (Subtype.val : R → X) ⁻¹' C :=
      interior_subset (eDY (show (⟨y, hyR⟩ : R) ∈
        (Subtype.val : R → X) ⁻¹' (A ∪ frontier R) from Or.inr hy))
    exact hyC
  let : Qk P := bpB.locallyPathConnectedSpace
  have aUt := Set.m1P bpB.closed hK.isClosed
    hKP (Set.bNc hxP) (hBC.trans hCK) cW hrel
  have rfb : (Subtype.val : R → X) ⁻¹' C ⊆
      interior ((Subtype.val : R → X) ⁻¹' K) := by
    rw [aUt.2.2]
    intro y hy
    exact ⟨hCK hy, aHb (Or.inl hy)⟩
  have abxO : Qe ((Subtype.val : R → X) ⁻¹' K) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hK
      (by simpa only [Subtype.range_coe] using hKP.trans hPR)
  have hKne : ((Subtype.val : R → X) ⁻¹' K).Nonempty :=
    ⟨⟨x, hCR hxC⟩, hCK hxC⟩
  have hFne : (F ∩ K).Nonempty := by
    have h := j6.rdG abxO hKne
    rw [aUt.2.1] at h
    obtain ⟨y, hy⟩ := h
    exact ⟨y, hy⟩
  refine ⟨C, hC, bgj, aXy, hCR, eDY, D, hD, hCD, cfZ,
    K, F ∩ K, hK, a89, hCK, hKP.trans hPR,
    bpB.connectedComponentIn hP hxP, hFne, hF.inter_right hK.isClosed,
    inter_subset_left.trans hFi, hBF.mono_right inter_subset_left,
    aUt.1, rfb, ?_, aUt.2.1, hDF.mono_right inter_subset_left, ?_⟩
  · intro y hy
    exact rfb (interior_subset (eDY hy))
  · intro y p hp
    exact hloops y p (fun t => (hp t).1)
end PoincareMT.aY
end
section
open Set Geometry Topology
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem q7q
    {E X ι : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qd X] [T2Space X]
    {e : ι → Qb X V3}
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → X} (hf : e5 e f K.space) (hinj : InjOn f K.space)
    (Q : Qb X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (q : Qb K.space V2) (O : Set E) (F : E → V2)
    (hqs : q.source = Subtype.val ⁻¹' O)
    (abR : ∀ x : K.space, q x = F x) (hF : k7 F O)
    (aSS : ∀ x : K.space, f x ∈ Q.source → x ∈ q.source)
    (J : SimplicialComplex ℝ V3) (hJ : J.faces.Finite) (hJQ : J.space ⊆ Q.target) :
    ∃ (P : SimplicialComplex ℝ V3) (g : V3 → E) (r : V3 → V2),
      P.faces.Finite ∧ P.space = Q '' (f '' K.space ∩ Q.source) ∩ J.space ∧
      fF g P.space ∧ MapsTo g P.space K.space ∧
      (∀ z ∈ P.space, f (g z) ∈ Q.source ∧ Q (f (g z)) = z) ∧
      (∀ x ∈ K.space, f x ∈ Q.source → Q (f x) ∈ J.space → g (Q (f x)) = x) ∧
      fF r P.space ∧ InjOn r P.space ∧
      (∀ z, r z = F (g z)) ∧
      ∀ z ∈ P.space, z ∈ interior J.space → r z ∈ interior (r '' P.space) := by
  obtain ⟨P, g, hP, hPs, hg, hgK, hright, hleft⟩ :=
    hf.egd K hK hinj Q hQ J hJ hJQ
  let r := F ∘ g
  have hgq {z : V3} (hz : z ∈ P.space) :
      (⟨g z, hgK hz⟩ : K.space) ∈ q.source := aSS _ (hright z hz).1
  have aYp : fF r P.space := hF.afH hg
    (fun _ hz ↦ hqs.subset (hgq hz))
  have hri : InjOn r P.space := by
    intro z hz v hv hrv
    have hqeq : q ⟨g z, hgK hz⟩ = q ⟨g v, hgK hv⟩ := by
      simpa only [r, Function.comp_apply, abR] using hrv
    have hgeq := congrArg Subtype.val (q.injOn (hgq hz) (hgq hv) hqeq)
    exact (hright z hz).2.symm.trans ((congrArg (Q ∘ f) hgeq).trans (hright v hv).2)
  refine ⟨P, g, r, hP, hPs, hg, hgK, hright, hleft, aYp, hri, fun _ ↦ rfl, ?_⟩
  intro z hz hzJ
  let V : Set K.space := (fun x : K.space ↦ f x) ⁻¹'
    (Q.source ∩ Q ⁻¹' interior J.space)
  have hV : IsOpen V := (Q.isOpen_inter_preimage isOpen_interior).preimage
    hf.continuousOn.domRestrict
  let U := q '' (V ∩ q.source)
  have hU : IsOpen U := q.isOpen_image_of_subset_source
    (hV.inter q.open_source) inter_subset_right
  have hrzU : r z ∈ U := by
    refine ⟨⟨g z, hgK hz⟩, ⟨?_, hgq hz⟩, abR _⟩
    refine ⟨(hright z hz).1, ?_⟩
    change Q (f (g z)) ∈ interior J.space
    rw [(hright z hz).2]
    exact hzJ
  have hUr : U ⊆ r '' P.space := by
    rintro u ⟨x, ⟨hxV, _⟩, rfl⟩
    have hxP : Q (f x) ∈ P.space := hPs.symm.subset
      ⟨⟨f x, ⟨mem_image_of_mem f x.property, hxV.1⟩, rfl⟩,
        interior_subset hxV.2⟩
    refine ⟨Q (f x), hxP, ?_⟩
    change F (g (Q (f x))) = q x
    rw [hleft x x.property hxV.1 (interior_subset hxV.2), abR]
  exact mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (hU.mem_nhds hrzU) hUr)
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO.Annuli
variable {E : Type*} [Qa E] [Qc ℝ E] [Qf E]
private abbrev z (x : E) : E × ℝ := (x, 0)
private abbrev a : E × ℝ := (0, 1)
omit [Qa E] [Qc ℝ E] [Qf E] in
private theorem zi : Function.Injective (z (E := E)) := fun _ _ h ↦ congrArg Prod.fst h
omit [Qc ℝ E] [Qf E] in
private theorem az (x : E) : a ≠ z x := by
  intro h
  exact one_ne_zero (congrArg Prod.snd h)
omit [Qc ℝ E] in
private theorem bBw (s : Finset E) : a ∉ s.image z := by
  rintro h
  obtain ⟨x, _, hx⟩ := Finset.mem_image.mp h
  exact az x hx.symm
omit [Qa E] [Qc ℝ E] in
private theorem b3A (s : Finset E) : (s.image z).card = s.card :=
  Finset.card_image_iff.mpr zi.injOn
omit [Qa E] [Qc ℝ E] in
private theorem f9K (s t : Finset E) : s.image z ⊆ t.image z ↔ s ⊆ t := by
  constructor
  · intro h x hx
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (h (Finset.mem_image_of_mem _ hx))
    exact zi hyx ▸ hy
  · exact Finset.image_subset_image
omit [Qa E] [Qc ℝ E] in
private theorem iTM : Function.Injective (fun s : Finset E ↦ s.image z) := by
  intro s t h
  exact Finset.Subset.antisymm ((f9K s t).mp h.subset) ((f9K t s).mp h.symm.subset)
omit [Qc ℝ E] in
private theorem mVX (s t : Finset E) :
    s.image z ⊆ insert a (t.image z) ↔ s ⊆ t := by
  constructor
  · intro h x hx
    rcases Finset.mem_insert.mp (h (Finset.mem_image_of_mem _ hx)) with he | hx'
    · exact (az x he.symm).elim
    · obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx'
      exact zi hyx ▸ hy
  · intro h
    exact (Finset.image_subset_image h).trans (Finset.subset_insert _ _)
omit [Qc ℝ E] in
private theorem mVY : Function.Injective (fun s : Finset E ↦ insert a (s.image z)) := by
  intro s t h
  apply iTM
  have he := congrArg (fun u : Finset (E × ℝ) ↦ u.erase a) h
  simpa only [Finset.erase_insert (bBw s), Finset.erase_insert (bBw t)] using he
variable (K L : SimplicialComplex ℝ E) (J : SimplicialComplex ℝ (E × ℝ))
  (q7 : ∀ s, s ∈ J.faces ↔
    (∃ t ∈ K.faces, s = t.image z) ∨ s = {a} ∨
      ∃ t ∈ L.faces, s = insert a (t.image z))
include q7
theorem mVW (s : Finset (E × ℝ)) :
    (s ∈ J.faces ∧ s.card = 3) ↔
      (∃ t ∈ K.faces, t.card = 3 ∧ s = t.image z) ∨
      ∃ t ∈ L.faces, t.card = 2 ∧ s = insert a (t.image z) := by
  constructor
  · rintro ⟨hs, hc⟩
    rcases (q7 s).mp hs with ⟨t, ht, rfl⟩ | rfl | ⟨t, ht, rfl⟩
    · exact Or.inl ⟨t, ht, (b3A t).symm.trans hc, rfl⟩
    · simp only [Finset.card_singleton] at hc; omega
    · rw [Finset.card_insert_of_notMem (bBw t), b3A] at hc
      exact Or.inr ⟨t, ht, by omega, rfl⟩
  · rintro (⟨t, ht, hc, rfl⟩ | ⟨t, ht, hc, rfl⟩)
    · exact ⟨(q7 _).mpr (Or.inl ⟨t, ht, rfl⟩), (b3A t).trans hc⟩
    · exact ⟨(q7 _).mpr (Or.inr (Or.inr ⟨t, ht, rfl⟩)), by
        rw [Finset.card_insert_of_notMem (bBw t), b3A, hc]⟩
theorem iTK
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (dhi : ∀ s ∈ L.faces, ∃ t ∈ L.faces, t.card = 2 ∧ s ⊆ t)
    (hne : L.space.Nonempty) :
    ∀ s ∈ J.faces, ∃ t ∈ J.faces, t.card = 3 ∧ s ⊆ t := by
  intro s hs
  rcases (q7 s).mp hs with ⟨u, hu, rfl⟩ | rfl | ⟨u, hu, rfl⟩
  · obtain ⟨t, ht, hc, hut⟩ := hpure u hu
    exact ⟨t.image z, (q7 _).mpr (Or.inl ⟨t, ht, rfl⟩),
      (b3A t).trans hc, Finset.image_subset_image hut⟩
  · obtain ⟨x, hx⟩ := hne
    obtain ⟨u, hu, _⟩ := SimplicialComplex.mem_space_iff.mp hx
    obtain ⟨t, ht, hc, _⟩ := dhi u hu
    refine ⟨insert a (t.image z),
      (q7 _).mpr (Or.inr (Or.inr ⟨t, ht, rfl⟩)), ?_, by simp⟩
    rw [Finset.card_insert_of_notMem (bBw t), b3A, hc]
  · obtain ⟨t, ht, hc, hut⟩ := dhi u hu
    refine ⟨insert a (t.image z),
      (q7 _).mpr (Or.inr (Or.inr ⟨t, ht, rfl⟩)), ?_,
      Finset.insert_subset_insert _ (Finset.image_subset_image hut)⟩
    rw [Finset.card_insert_of_notMem (bBw t), b3A, hc]
theorem gU9 (s : Finset E) (hsc : s.card = 2)
    (t : Finset (E × ℝ)) :
    (t ∈ J.faces ∧ t.card = 3 ∧ s.image z ⊆ t) ↔
      (∃ u ∈ K.faces, u.card = 3 ∧ s ⊆ u ∧ t = u.image z) ∨
      (s ∈ L.faces ∧ t = insert a (s.image z)) := by
  constructor
  · rintro ⟨ht, htc, hst⟩
    rcases (mVW K L J q7 t).mp ⟨ht, htc⟩ with
      ⟨u, hu, hc, rfl⟩ | ⟨u, hu, hc, rfl⟩
    · exact Or.inl ⟨u, hu, hc, (f9K s u).mp hst, rfl⟩
    · have he : s = u := Finset.eq_of_subset_of_card_le
        ((mVX s u).mp hst) (by omega)
      exact Or.inr ⟨he.symm ▸ hu, by rw [he]⟩
  · rintro (⟨u, hu, hc, hsu, rfl⟩ | ⟨hs, rfl⟩)
    · exact ⟨(q7 _).mpr (Or.inl ⟨u, hu, rfl⟩), (b3A u).trans hc,
        Finset.image_subset_image hsu⟩
    · exact ⟨(q7 _).mpr (Or.inr (Or.inr ⟨s, hs, rfl⟩)), by
        rw [Finset.card_insert_of_notMem (bBw s), b3A, hsc], Finset.subset_insert _ _⟩
open Classical in
theorem q7a (s : Finset E) (hsc : s.card = 2)
    (hcount : {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard =
      if s ∈ L.faces then 1 else 2) :
    {t : Finset (E × ℝ) | t ∈ J.faces ∧ t.card = 3 ∧ s.image z ⊆ t}.ncard = 2 := by
  by_cases hs : s ∈ L.faces
  · rw [if_pos hs] at hcount
    obtain ⟨u, hu⟩ := ncard_eq_one.mp hcount
    have huc : u ∈ K.faces ∧ u.card = 3 ∧ s ⊆ u := hu.symm.subset (mem_singleton u)
    apply ncard_eq_two.mpr
    refine ⟨u.image z, insert a (s.image z), ?_, ?_⟩
    · intro he
      exact bBw u (he.symm ▸ Finset.mem_insert_self _ _)
    · ext t
      rw [mem_ofPred, gU9 K L J q7 s hsc t]
      constructor
      · rintro (⟨v, hv, hc, hsv, rfl⟩ | ⟨_, rfl⟩)
        · left
          have he : v = u := hu.subset ⟨hv, hc, hsv⟩
          rw [he]
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact Or.inl ⟨u, huc.1, huc.2.1, huc.2.2, rfl⟩
        · exact Or.inr ⟨hs, rfl⟩
  · have he : {t : Finset (E × ℝ) | t ∈ J.faces ∧ t.card = 3 ∧ s.image z ⊆ t} =
        (fun t : Finset E ↦ t.image z) ''
          {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t} := by
      ext t
      rw [mem_ofPred, gU9 K L J q7 s hsc t]
      exact ⟨fun h ↦ by
        obtain ⟨u, hu, hc, hsu, he⟩ := h.resolve_right (fun h ↦ hs h.1)
        exact ⟨u, ⟨hu, hc, hsu⟩, he.symm⟩,
        fun ⟨u, ⟨hu, hc, hsu⟩, he⟩ ↦ Or.inl ⟨u, hu, hc, hsu, he.symm⟩⟩
    rw [he, ncard_image_of_injective _ iTM, hcount, if_neg hs]
theorem mVZ (v : E) (t : Finset (E × ℝ)) :
    (t ∈ J.faces ∧ t.card = 3 ∧ {a, z v} ⊆ t) ↔
      ∃ u ∈ L.faces, u.card = 2 ∧ v ∈ u ∧ t = insert a (u.image z) := by
  constructor
  · rintro ⟨ht, htc, hst⟩
    rcases (mVW K L J q7 t).mp ⟨ht, htc⟩ with
      ⟨u, hu, hc, rfl⟩ | ⟨u, hu, hc, rfl⟩
    · exact (bBw u (hst (Finset.mem_insert_self _ _))).elim
    · have hvu : v ∈ u := by
        rcases Finset.mem_insert.mp (hst (show z v ∈ {a, z v} by simp)) with h | h
        · exact (az v h.symm).elim
        · obtain ⟨w, hw, hwv⟩ := Finset.mem_image.mp h
          exact zi hwv ▸ hw
      exact ⟨u, hu, hc, hvu, rfl⟩
  · rintro ⟨u, hu, hc, hv, rfl⟩
    refine ⟨(q7 _).mpr (Or.inr (Or.inr ⟨u, hu, rfl⟩)), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (bBw u), b3A, hc]
    · exact Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_self _ _,
        Finset.singleton_subset_iff.mpr
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hv))⟩
theorem q7b (v : E) :
    {t : Finset (E × ℝ) | t ∈ J.faces ∧ t.card = 3 ∧ {a, z v} ⊆ t}.ncard =
      {t : Finset E | t ∈ L.faces ∧ t.card = 2 ∧ v ∈ t}.ncard := by
  have he : {t : Finset (E × ℝ) | t ∈ J.faces ∧ t.card = 3 ∧ {a, z v} ⊆ t} =
      (fun t : Finset E ↦ insert a (t.image z)) ''
        {t : Finset E | t ∈ L.faces ∧ t.card = 2 ∧ v ∈ t} := by
    ext t
    rw [mem_ofPred, mVZ K L J q7 v t]
    exact ⟨fun ⟨u, hu, hc, hv, he⟩ ↦ ⟨u, ⟨hu, hc, hv⟩, he.symm⟩,
      fun ⟨u, ⟨hu, hc, hv⟩, he⟩ ↦ ⟨u, hu, hc, hv, he.symm⟩⟩
  rw [he, ncard_image_of_injective _ mVY]
open Classical in
theorem mVQ
    (fq : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard =
        if s ∈ L.faces then 1 else 2)
    (lW : ∀ v ∈ L.vertices,
      {t : Finset E | t ∈ L.faces ∧ t.card = 2 ∧ v ∈ t}.ncard = 2) :
    ∀ s ∈ J.faces, s.card = 2 →
      {t : Finset (E × ℝ) | t ∈ J.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2 := by
  intro s hs hsc
  rcases (q7 s).mp hs with ⟨u, hu, rfl⟩ | rfl | ⟨u, hu, rfl⟩
  · have huc : u.card = 2 := (b3A u).symm.trans hsc
    exact q7a K L J q7 u huc (fq u hu huc)
  · simp only [Finset.card_singleton] at hsc; omega
  · have huc : u.card = 1 := by
      rw [Finset.card_insert_of_notMem (bBw u), b3A] at hsc; omega
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp huc
    simp only [Finset.image_singleton]
    rw [q7b K L J q7]
    exact lW v hu
end PoincareMT.aY.dO.Annuli
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qf E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]
omit [FiniteDimensional ℝ E] in
private theorem q6R {v : E} {e t : Finset E}
    (he : e ∈ K.faces) (ht : t ∈ K.faces) (hve : v ∈ e) (het : e ⊆ t) :
    {v, e.centroid ℝ id, t.centroid ℝ id} ∈ K.aaB.faces := by
  classical
  have hv : {v} ∈ K.faces := K.down_closed he (by simpa) (by simp)
  apply (K.bD8 _).mpr
  refine ⟨{{v}, e, t}, Finset.insert_nonempty _ _, ?_, ?_, ?_⟩
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact hv
    · exact he
    · exact ht
  · intro s hs u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs hu
    rcases hs with rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl
    · exact Or.inl subset_rfl
    · exact Or.inl (Finset.singleton_subset_iff.mpr hve)
    · exact Or.inl (Finset.singleton_subset_iff.mpr (het hve))
    · exact Or.inr (Finset.singleton_subset_iff.mpr hve)
    · exact Or.inl subset_rfl
    · exact Or.inl het
    · exact Or.inr (Finset.singleton_subset_iff.mpr (het hve))
    · exact Or.inr het
    · exact Or.inl subset_rfl
  · simp only [Finset.image_insert, Finset.image_singleton, Finset.centroid_singleton, id_eq]
omit [FiniteDimensional ℝ E] [Qf E] in
private theorem q6S {t : Finset E} (ht : t ∈ K.faces) (htc : 2 ≤ t.card)
    {v : E} (hv : v ∈ t) : v ≠ t.centroid ℝ id := by
  intro h
  have hvK : {v} ∈ K.faces := K.down_closed ht
    (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty _)
  have heq := congrArg Subtype.val (K.aGt
    (a₁ := ⟨{v}, hvK⟩) (a₂ := ⟨t, ht⟩)
    ((Finset.centroid_singleton ℝ id v).trans h))
  have hc := congrArg Finset.card heq
  simp only [Finset.card_singleton] at hc
  omega
omit [FiniteDimensional ℝ E] in
theorem abd3
    (L : SimplicialComplex ℝ E)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    {v : E} (hv : v ∈ K.vertices) (hvL : v ∉ L.vertices) :
    (K.aaB.auK (K.ai9 L)).link v =
      K.aaB.link v := by
  ext s
  constructor
  · exact fun hs ↦ ⟨hs.1.1, hs.2.1, hs.2.2.1⟩
  · intro hs
    have ab8 : insert v s ∈ (K.aaB.jZ v).faces := by
      exact ⟨hs.2.2, by simpa only [Finset.insert_idem] using hs.2.2⟩
    have aas := K.iTI L hpure hv hvL ab8
    exact ⟨(K.aaB.auK (K.ai9 L)).down_closed
      aas (Finset.subset_insert _ _) (K.aaB.nonempty_of_mem_faces hs.1),
      hs.2.1, aas⟩
omit [FiniteDimensional ℝ E] in
private theorem q6T
    (L : SimplicialComplex ℝ E)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    {t : Finset E} (ht : t ∈ K.faces) (htc : 2 ≤ t.card)
    (x : ((K.aaB.auK
      (K.ai9 L)).link (t.centroid ℝ id)).vertices) :
    let J := (K.aaB.auK
      (K.ai9 L)).link (t.centroid ℝ id)
    ∃ v, v ∈ t ∧ v ∉ L.vertices ∧ ∃ hvJ : v ∈ J.vertices,
      J.lJ.pZ.Reachable x ⟨v, hvJ⟩ := by
  classical
  let C := K.aaB.auK (K.ai9 L)
  let w := t.centroid ℝ id
  let J := C.link w
  obtain ⟨v, hvK, hvL, ab8⟩ := (K.q6U L hpure).mp
    x.property.2.2
  have f6T := ab8
  rw [← K.bNp hvK] at f6T
  obtain ⟨u, hu, hvu, huw⟩ := f6T.2 w (Finset.mem_insert_self _ _)
  have hut : u = t := congrArg Subtype.val
    (K.aGt (a₁ := ⟨u, hu⟩) (a₂ := ⟨t, ht⟩) huw)
  have hvt : v ∈ t := hut ▸ hvu (Finset.mem_singleton_self _)
  have hvw : v ≠ w := K.q6S ht htc hvt
  have htr : insert v (insert w ({(x : E)} : Finset E)) ∈ C.faces := by
    apply K.iTI L hpure hvK hvL
    exact ⟨ab8.2, by simpa only [Finset.insert_idem] using ab8.2⟩
  have u6 : ({v, (x : E)} : Finset E) ∈ J.faces := by
    refine ⟨C.down_closed htr (by intro y hy; simp only [Finset.mem_insert,
      Finset.mem_singleton] at hy ⊢; tauto) (Finset.insert_nonempty _ _), ?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hvw.symm, fun h ↦ x.property.2.1 (Finset.mem_singleton.mpr h)⟩
    · simpa only [Finset.insert_comm] using htr
  have hvJ : v ∈ J.vertices := J.down_closed u6 (by simp) (by simp)
  exact ⟨v, hvt, hvL, hvJ, J.fvP u6 x ⟨v, hvJ⟩
    (by simp) (by simp)⟩
omit [FiniteDimensional ℝ E] in
private theorem abd4
    (L : SimplicialComplex ℝ E)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    {t : Finset E} (ht : t ∈ K.faces) (htc : 2 ≤ t.card)
    {v u : E} (hv : v ∈ t) (hu : u ∈ t) (hvL : v ∉ L.vertices) (huL : u ∉ L.vertices)
    (hvJ : v ∈ ((K.aaB.auK
      (K.ai9 L)).link (t.centroid ℝ id)).vertices)
    (huJ : u ∈ ((K.aaB.auK
      (K.ai9 L)).link (t.centroid ℝ id)).vertices) :
    ((K.aaB.auK (K.ai9 L)).link
      (t.centroid ℝ id)).lJ.pZ.Reachable ⟨v, hvJ⟩ ⟨u, huJ⟩ := by
  classical
  by_cases hvu : v = u
  · subst u
    exact SimpleGraph.Reachable.refl _
  let C := K.aaB.auK (K.ai9 L)
  let w := t.centroid ℝ id
  let J := C.link w
  obtain ⟨e, he, het, hve, hue, abd5⟩ : ∃ e ∈ K.faces,
      (e ⊆ t ∨ t ⊆ e) ∧ v ∈ e ∧ u ∈ e ∧ e ≠ t := by
    obtain ⟨q, hq, hqc, htq⟩ := hpure t ht
    have d9g : t.card ≤ 3 := (Finset.card_le_card htq).trans_eq hqc
    by_cases ht2 : t.card = 2
    · exact ⟨q, hq, Or.inr htq, htq hv, htq hu,
        fun h ↦ by have := congrArg Finset.card h; omega⟩
    · have ht3 : t.card = 3 := by omega
      have hpair : ({v, u} : Finset E) ⊆ t := by
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact hv
        · exact Finset.mem_singleton.mp ha ▸ hu
      exact ⟨{v, u}, K.down_closed ht hpair (by simp),
        Or.inl hpair, by simp, by simp,
        fun h ↦ by have := congrArg Finset.card h; simp [Finset.card_pair hvu, ht3] at this⟩
  let c := e.centroid ℝ id
  have hcw : c ≠ w := fun h ↦ abd5 (congrArg Subtype.val
    (K.aGt (a₁ := ⟨e, he⟩) (a₂ := ⟨t, ht⟩) h))
  have u6 (a : E) (hat : a ∈ t) (hae : a ∈ e) (haL : a ∉ L.vertices) :
      ({a, c} : Finset E) ∈ J.faces := by
    have haK : a ∈ K.vertices := K.down_closed ht
      (Finset.singleton_subset_iff.mpr hat) (Finset.singleton_nonempty _)
    have cQH : ({a, w, c} : Finset E) ∈ K.aaB.faces := by
      rcases het with het | hte
      · change {a, t.centroid ℝ id, e.centroid ℝ id} ∈ K.aaB.faces
        simpa only [Finset.pair_comm (t.centroid ℝ id) (e.centroid ℝ id)] using
          K.q6R he ht hae het
      · exact K.q6R ht he hat hte
    have n8 : ({a, w, c} : Finset E) ∈ C.faces :=
      K.iTI L hpure haK haL
        ⟨cQH, by simpa only [Finset.insert_idem] using cQH⟩
    refine ⟨C.down_closed n8 (by intro z hz; simp only [Finset.mem_insert,
      Finset.mem_singleton] at hz ⊢; tauto) (by simp), ?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(K.q6S ht htc hat).symm, hcw.symm⟩
    · simpa only [Finset.insert_comm] using n8
  have hvc := u6 v hv hve hvL
  have huc := u6 u hu hue huL
  have hcJ : c ∈ J.vertices := J.down_closed hvc (by simp) (by simp)
  exact (J.fvP hvc ⟨v, hvJ⟩ ⟨c, hcJ⟩ (by simp) (by simp)).trans
    (J.fvP huc ⟨c, hcJ⟩ ⟨u, huJ⟩ (by simp) (by simp))
omit [FiniteDimensional ℝ E] in
theorem abd6
    (L : SimplicialComplex ℝ E)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    {t : Finset E} (ht : t ∈ K.faces) (htc : 2 ≤ t.card)
    (hw : t.centroid ℝ id ∈ (K.aaB.auK
      (K.ai9 L)).vertices) :
    IsConnected ((K.aaB.auK
      (K.ai9 L)).link (t.centroid ℝ id)).space := by
  classical
  let C := K.aaB.auK (K.ai9 L)
  let w := t.centroid ℝ id
  let J := C.link w
  have mVG := K.aaB.f7v
    (K.ai9 L) (K.eCS hpure)
  have hnonempty : Nonempty J.vertices := by
    obtain ⟨q, hq, hqc, hwq⟩ := mVG {w} hw
    have q6V : w ∈ q := hwq (Finset.mem_singleton_self _)
    have hc : (q.erase w).card = 2 := by simp [Finset.card_erase_of_mem q6V, hqc]
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (q.erase w).card by omega)
    have hxt := Finset.mem_erase.mp hx
    exact ⟨⟨x, C.down_closed hq (Finset.singleton_subset_iff.mpr hxt.2) (by simp),
      by simpa only [Finset.mem_singleton] using hxt.1.symm,
      C.down_closed hq (by simpa only [Finset.insert_subset_iff,
        Finset.singleton_subset_iff] using And.intro q6V hxt.2) (by simp)⟩⟩
  let : Nonempty J.vertices := hnonempty
  have r7 : J.lJ.pZ.Connected := by
    refine ⟨?_⟩
    intro x y
    obtain ⟨v, hv, hvL, hvJ, hx⟩ := K.q6T L hpure ht htc x
    obtain ⟨u, hu, huL, huJ, hy⟩ := K.q6T L hpure ht htc y
    exact hx.trans ((K.abd4 L hpure ht htc hv hu hvL huL hvJ huJ).trans
      hy.symm)
  exact (J.f8K r7).isConnected
omit [FiniteDimensional ℝ E] in
theorem abdZ
    (L : SimplicialComplex ℝ E) (hLK : L ≤ K)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (abz : ∀ v ∈ K.vertices, IsConnected (K.link v).space) :
    ∀ w ∈ (K.aaB.auK (K.ai9 L)).vertices,
      IsConnected ((K.aaB.auK
        (K.ai9 L)).link w).space := by
  classical
  let C := K.aaB.auK (K.ai9 L)
  intro w hw
  obtain ⟨t, ht, htw⟩ := (K.cEE w).mp hw.1
  have hpos := (K.nonempty_of_mem_faces ht).card_pos
  by_cases ht1 : t.card = 1
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp ht1
    have hvw : v = w := by simpa only [Finset.centroid_singleton, id_eq] using htw
    rw [← hvw] at hw ⊢
    have hvL : v ∉ L.vertices := by
      intro hvL
      let : Finite L.faces := (Set.Finite.subset (Set.toFinite K.faces) hLK).to_subtype
      exact disjoint_left.mp (K.abdU L hLK)
        (C.subset_space hw (Finset.mem_singleton_self _))
        (L.subset_space hvL (Finset.mem_singleton_self _))
    rw [K.abd3 L hpure ht hvL]
    exact K.q1F ht (abz v ht)
  · subst w
    exact K.abd6 L hpure ht (by omega) hw
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace dO
theorem bJ8
    {E F X ι : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F]
    [FiniteDimensional ℝ F] [Qd X]
    {e : ι → Qb X F}
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz F)
    (K L : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hL : L.faces.Finite)
    {f₀ f₁ : E → X} (h₀ : e5 e f₀ K.space)
    (h₁ : e5 e f₁ L.space)
    (hagree : ∀ x ∈ K.space, x ∈ L.space → f₀ x = f₁ x) :
    ∃ g : E → X, e5 e g (K.space ∪ L.space) ∧
      EqOn g f₀ K.space ∧ EqOn g f₁ L.space := by
  classical
  let g : E → X := fun x => if x ∈ K.space then f₀ x else f₁ x
  have hg₀ : EqOn g f₀ K.space := fun x hx => if_pos hx
  have hg₁ : EqOn g f₁ L.space := by
    intro x hx
    by_cases hxK : x ∈ K.space
    · exact (hg₀ hxK).trans (hagree x hxK hx)
    · exact if_neg hxK
  refine ⟨g, ?_, hg₀, hg₁⟩
  exact e5.cL6 lV K L hK hL
    (h₀.congr (fun x hx => (hg₀ hx).symm))
    (h₁.congr (fun x hx => (hg₁ hx).symm))
end dO
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
theorem mSV
    {E : Type*} [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    (K : SimplicialComplex ℝ E) [Fintype K.faces]
    {s t u : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hu : u ∈ K.faces)
    (hst : s ⊆ t) (hsu : s ⊆ u) (htu : t ≠ u)
    (hI : c8 ℝ (K.m6 s).space
      {t.centroid ℝ id, u.centroid ℝ id})
    (hm : s.centroid ℝ id ∈ (K.m6 s).space \
      {t.centroid ℝ id, u.centroid ℝ id}) :
    (K.m6 s).space =
      segment ℝ (s.centroid ℝ id) (t.centroid ℝ id) ∪
        segment ℝ (s.centroid ℝ id) (u.centroid ℝ id) ∧
    segment ℝ (s.centroid ℝ id) (t.centroid ℝ id) ∩
        segment ℝ (s.centroid ℝ id) (u.centroid ℝ id) = {s.centroid ℝ id} := by
  classical
  let m := s.centroid ℝ id
  let a := t.centroid ℝ id
  let b := u.centroid ℝ id
  have hma : m ≠ a := fun h => hm.2 (Or.inl h)
  have hmb : m ≠ b := fun h => hm.2 (Or.inr h)
  have hab : a ≠ b := by
    intro h
    exact htu (congrArg Subtype.val (K.aGt
      (a₁ := ⟨t, ht⟩) (a₂ := ⟨u, hu⟩) h))
  have u6 (v : Finset E) (hv : v ∈ K.faces) (hsv : s ⊆ v) :
      ({m, v.centroid ℝ id} : Finset E) ∈ (K.m6 s).faces := by
    refine ⟨(K.gVC ⟨s, hs⟩ ⟨v, hv⟩).mpr (Or.inl hsv), ?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with hz | hz
    · exact ⟨s, hs, Subset.rfl, hz.symm⟩
    · exact ⟨v, hv, hsv, (Finset.mem_singleton.mp hz).symm⟩
  have hsub (v : Finset E) (hv : v ∈ K.faces) (hsv : s ⊆ v) :
      segment ℝ m (v.centroid ℝ id) ⊆ (K.m6 s).space := by
    simpa only [Finset.coe_pair, convexHull_pair] using
      (K.m6 s).convexHull_subset_space (u6 v hv hsv)
  have hinter : segment ℝ m a ∩ segment ℝ m b = {m} := by
    apply Subset.antisymm
    · intro z hz
      have h := K.aaB.inter_subset_convexHull (u6 t ht hst).1
        (u6 u hu hsu).1
        ⟨by simpa only [Finset.coe_pair, convexHull_pair] using hz.1,
          by simpa only [Finset.coe_pair, convexHull_pair] using hz.2⟩
      have hpair : ({m, a} : Set E) ∩ {m, b} = {m} := by
        ext w
        simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
        aesop
      simp only [Finset.coe_pair] at h
      change z ∈ convexHull ℝ (({m, a} : Set E) ∩ {m, b}) at h
      simpa only [hpair, convexHull_singleton] using h
    · rintro z rfl
      exact ⟨left_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
  have aDQ := e3t hma.symm hmb (by
    simpa only [segment_symm (𝕜 := ℝ) a m] using hinter)
  have kUF : c8 ℝ (segment ℝ m a ∪ segment ℝ m b) {a, b} := by
    simpa only [segment_symm (𝕜 := ℝ) a m] using aDQ
  exact ⟨(kUF.ftW hI
    (union_subset (hsub t ht hst) (hsub u hu hsu)) hab).symm, hinter⟩
end Geometry.SimplicialComplex
end
section
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
private theorem q3e
    {E : Type*} [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {U V : Set E} {a b c : E} (hU : c8 ℝ U {a, b})
    (hV : c8 ℝ V {b, c}) (hab : a ≠ b) (hbc : b ≠ c)
    (hUV : U ∩ V = {b}) : c8 ℝ (U ∪ V) {a, c} := by
  obtain ⟨p, hp, hp0, hp1⟩ := hU.aDH hab
  obtain ⟨q, hq, hq0, hq1⟩ := hV.aDH hbc
  exact mSq p q hp hq hp0 hp1 hq0 hq1 hUV
theorem aa7O {S T : Set (ℝ × ℝ)}
    (hS : c8 (ℝ × ℝ) S (frontier S))
    (hSc : Qe S) (hSne : (interior S).Nonempty) (hTc : Qe T)
    (hST : S ⊆ interior T) :
    ∃ (a b x y : ℝ × ℝ) (L W R : Set (ℝ × ℝ)),
      a ∈ frontier S ∧ b ∈ frontier S ∧ a ≠ b ∧
      x ∈ frontier T ∧ y ∈ frontier T ∧ x ≠ y ∧
      c8 ℝ L {x, a} ∧ c8 ℝ W {a, b} ∧
      c8 ℝ R {b, y} ∧
      c8 ℝ ((L ∪ W) ∪ R) {x, y} ∧
      W ⊆ S ∧ W ∩ frontier S = {a, b} ∧
      W \ {a, b} ⊆ S \ frontier S ∧
      L ∩ S = {a} ∧ R ∩ S = {b} ∧ Disjoint L R ∧
      ((L ∪ W) ∪ R) ∩ S = W ∧
      ((L ∪ W) ∪ R) \ {x, y} ⊆ T \ frontier T := by
  obtain ⟨a, ha, b, hb, l, r, hl, hr, hab, hx, hy, aa7P, aa7Q,
    aa7R, iJc, hdis⟩ := aa7L hSc hSne hTc hST
  let x : ℝ × ℝ := (a.1 - l, a.2)
  let y : ℝ × ℝ := (b.1 + r, b.2)
  let FL : ℝ →ᴬ[ℝ] ℝ × ℝ :=
    ((ContinuousAffineMap.const ℝ ℝ a.1) - ContinuousAffineMap.id ℝ ℝ).prod
      (ContinuousAffineMap.const ℝ ℝ a.2)
  let FR : ℝ →ᴬ[ℝ] ℝ × ℝ :=
    ((ContinuousAffineMap.const ℝ ℝ b.1) + ContinuousAffineMap.id ℝ ℝ).prod
      (ContinuousAffineMap.const ℝ ℝ b.2)
  let L := FL '' Icc 0 l
  let R := FR '' Icc 0 r
  have hFL (t : ℝ) : FL t = (a.1 - t, a.2) := rfl
  have hFR (t : ℝ) : FR t = (b.1 + t, b.2) := rfl
  have iSa : FL 0 = a := by simp [hFL]
  have mSr : FR 0 = b := by simp [hFR]
  have haS := hSc.isClosed.frontier_subset ha
  have hbS := hSc.isClosed.frontier_subset hb
  have hab' : a ≠ b := fun heq ↦ (ne_of_lt hab) (congrArg Prod.fst heq)
  have hxa : x ≠ a := by
    intro heq
    have hh := congrArg Prod.fst heq
    dsimp [x] at hh
    linarith
  have hby : b ≠ y := by
    intro heq
    have hh := congrArg Prod.fst heq
    dsimp [y] at hh
    linarith
  have hxy : x ≠ y := by
    intro heq
    have hh := congrArg Prod.fst heq
    dsimp [x, y] at hh
    linarith
  have hL : c8 ℝ L {x, a} := by
    have hh := (aa2 hl).affine_image FL (by
      intro u _ v _ heq
      have hh := congrArg Prod.fst heq
      dsimp [FL] at hh
      linarith)
    simpa only [image_pair, iSa, show FL l = x from rfl, pair_comm] using hh
  have hR : c8 ℝ R {b, y} := by
    have hh := (aa2 hr).affine_image FR (by
      intro u _ v _ heq
      have hh := congrArg Prod.fst heq
      dsimp [FR] at hh
      linarith)
    simpa only [image_pair, mSr, show FR r = y from rfl] using hh
  have hLS : L ∩ S = {a} := by
    ext z
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, hz⟩
      have hu0 : u = 0 := le_antisymm (le_of_not_gt (fun hh ↦ aa7R u hh hz)) hu.1
      simp only [hu0, iSa, mem_singleton_iff]
    · rintro rfl
      exact ⟨⟨0, ⟨le_rfl, hl.le⟩, iSa⟩, haS⟩
  have hRS : R ∩ S = {b} := by
    ext z
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, hz⟩
      have hu0 : u = 0 := le_antisymm (le_of_not_gt (fun hh ↦ iJc u hh hz)) hu.1
      simp only [hu0, mSr, mem_singleton_iff]
    · rintro rfl
      exact ⟨⟨0, ⟨le_rfl, hr.le⟩, mSr⟩, hbS⟩
  obtain ⟨W, hW, hWS, cvq, eBD⟩ :=
    q3f hS ha hb hab'
  have hLW : L ∩ W = {a} := by
    apply Subset.antisymm ((inter_subset_inter_right _ hWS).trans hLS.subset)
    rintro z rfl
    exact ⟨hL.1 (Or.inr rfl), hW.1 (Or.inl rfl)⟩
  have mSs : (L ∪ W) ∩ R = {b} := by
    apply Subset.antisymm
    · rintro z ⟨hz | hz, hzR⟩
      · exact (Set.disjoint_left.mp hdis hz hzR).elim
      · exact hRS.subset ⟨hzR, hWS hz⟩
    · rintro z rfl
      exact ⟨Or.inr (hW.1 (Or.inr rfl)), hR.1 (Or.inl rfl)⟩
  have aF3 : x ≠ b := by
    intro heq
    exact (Set.disjoint_left.mp hdis (hL.1 (Or.inl rfl))
      (heq.symm ▸ hR.1 (Or.inl rfl)))
  have oL := q3e (q3e hL hW hxa hab' hLW) hR aF3 hby mSs
  refine ⟨a, b, x, y, L, W, R, ha, hb, hab', hx, hy, hxy, hL, hW, hR,
    oL, hWS, cvq, eBD, hLS, hRS, hdis, ?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨(hz | hz) | hz, hzS⟩
      · have heq : z = a := hLS.subset ⟨hz, hzS⟩
        exact heq ▸ hW.1 (Or.inl rfl)
      · exact hz
      · have heq : z = b := hRS.subset ⟨hz, hzS⟩
        exact heq ▸ hW.1 (Or.inr rfl)
    · exact fun hz ↦ ⟨Or.inl (Or.inr hz), hWS hz⟩
  · intro z hz
    have hzint : z ∈ interior T := by
      rcases hz.1 with (hzL | hzW) | hzR
      · obtain ⟨u, hu, rfl⟩ := hzL
        have hul : u < l := lt_of_le_of_ne hu.2 (by
          intro heq
          exact hz.2 (Or.inl (show FL u = x by rw [heq]; rfl)))
        exact aa7P u ⟨hu.1, hul⟩
      · exact hST (hWS hzW)
      · obtain ⟨u, hu, rfl⟩ := hzR
        have hur : u < r := lt_of_le_of_ne hu.2 (by
          intro heq
          exact hz.2 (Or.inr (show FR u = y by rw [heq]; rfl)))
        exact aa7Q u ⟨hu.1, hur⟩
    exact ⟨interior_subset hzint, fun cW ↦ cW.2 hzint⟩
end PoincareMT.aY.dO
end
section
open Set Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qf E]
theorem q3z
    (A L : SimplicialComplex ℝ E) [Fintype A.faces] [Fintype L.faces]
    (hLA : L ≤ A)
    (hpure : ∀ s ∈ A.faces, ∃ t ∈ A.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ s ∈ A.faces, s.card = 2 →
      {t : Finset E | t ∈ A.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (aIs : ∀ s ∈ L.faces, s.card ≤ 2)
    {p : E} (hp : p ∈ L.vertices) (ace : IsConnected (A.link p).space)
    (s : Bool → Finset E) (hs : ∀ j, s j ∈ L.faces)
    (hsc : ∀ j, (s j).card = 2) (hps : ∀ j, p ∈ s j)
    (hsne : s false ≠ s true)
    (aJ2 : ∀ t ∈ L.faces, p ∈ t → t.card = 2 → t = s false ∨ t = s true) :
    let V := (A.m6 {p}).space
    let W := (A.aaB.link p).space
    let Z := V ∩ L.space
    let c := fun j => (s j).centroid ℝ id
    c false ≠ c true ∧
      c8 (ℝ × ℝ) V W ∧
      c8 ℝ Z {c false, c true} ∧
      Z ∩ W = {c false, c true} ∧
      (∃ z : Icc (0 : ℝ) 1 ≃ₜ Z, z.f8 ∧
        (z ⟨0, le_rfl, zero_le_one⟩ : E) = c false ∧
        (z ⟨1, zero_le_one, le_rfl⟩ : E) = c true) ∧
      ∃ U₀ U₁ H₀ H₁ : Set E,
        c8 ℝ U₀ {c false, c true} ∧
        c8 ℝ U₁ {c false, c true} ∧
        U₀ ∪ U₁ = W ∧ U₀ ∩ U₁ = {c false, c true} ∧
        c8 (ℝ × ℝ) H₀ (U₀ ∪ Z) ∧
        c8 (ℝ × ℝ) H₁ (Z ∪ U₁) ∧
        H₀ ∪ H₁ = V ∧ H₀ ∩ H₁ = Z ∧
        H₀ ∩ W = U₀ ∧ H₁ ∩ W = U₁ := by
  classical
  have hpA : p ∈ A.vertices := hLA hp
  have hball := A.iQv hpure k9 hpA ace
  have hsub (j : Bool) : ({p} : Finset E) ⊆ s j :=
    Finset.singleton_subset_iff.mpr (hps j)
  have q3B (t : Finset E) (ht : t ∈ L.faces)
      (hpt : ({p} : Finset E) ⊆ t) (htc : t.card = 2) :
      t = s false ∨ t = s true :=
    aJ2 t ht (hpt (Finset.mem_singleton_self p)) htc
  have hbase := (L.dgQ
    (n := 1) aIs hp (hs false) (hs true) (Finset.card_singleton p)
    (hsc false) (hsc true) (hsub false) (hsub true) hsne q3B).1
  have b9l := A.aQO L hLA {p}
  have hinter : (L.m6 {p}).space ∩
      (A.aaB.link p).space =
      {(s false).centroid ℝ id, (s true).centroid ℝ id} := by
    have en9 : L.m6 {p} ≤ A.aaB :=
      (A.bG0 L hLA {p}).trans
        (A.bbp {p})
    have ab8 : (L.m6 {p}).jZ p =
        L.m6 {p} := by
      simpa only [Finset.centroid_singleton, id_eq] using
        L.bpt hp
    rw [← cEv _ _ en9 p ab8]
    simpa only [Finset.centroid_singleton, id_eq] using
      L.ef6 (n := 1) aIs hp
        (hs false) (hs true) (Finset.card_singleton p) (hsc false) (hsc true)
        (hsub false) (hsub true) q3B
  have hne : (s false).centroid ℝ id ≠ (s true).centroid ℝ id := by
    intro h
    exact hsne (congrArg Subtype.val (L.aGt
      (a₁ := ⟨s false, hs false⟩) (a₂ := ⟨s true, hs true⟩) h))
  have ha := (hinter.symm.subset (Or.inl rfl)).2
  have hb := (hinter.symm.subset (Or.inr rfl)).2
  obtain ⟨U₀, U₁, hU₀, hU₁, hU, hUi⟩ := hball.b3g ha hb hne
  have kZ : (L.m6 {p}).space \
        {(s false).centroid ℝ id, (s true).centroid ℝ id} ⊆
      (A.m6 {p}).space \ (A.aaB.link p).space := by
    intro x hx
    exact ⟨zV (A.bG0 L hLA {p}) hx.1,
      fun h => hx.2 (hinter.subset ⟨hx.1, h⟩)⟩
  obtain ⟨H₀, H₁, hH₀, hH₁, hH, hHi, hHW₀, hHW₁⟩ :=
    hball.ciP hU₀ hU₁ hbase hne hUi.subset hU kZ
  dsimp only
  rw [b9l]
  exact ⟨hne, hball, hbase, hinter, hbase.aDH hne,
    U₀, U₁, H₀, H₁, hU₀, hU₁, hU, hUi, hH₀, hH₁, hH, hHi, hHW₀, hHW₁⟩
end PoincareMT.aY.dO
end
section
open Set Metric Geometry Topology Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
open Classical in
theorem aa7J
    {R S : Set V3} (hR : Qe R)
    (he : j3 (fun _ : Unit => (Homeomorph.refl V3).toOpenPartialHomeomorph) R)
    (hS : S ⊆ frontier R) (gamma : Q2 ≃ₜ S) (kN : gamma.f8) :
    ∃ K A L : SimplicialComplex ℝ V3,
      K.faces.Finite ∧ A ≤ K ∧ L ≤ A ∧
      K.space = R ∧ A.space = frontier R ∧ L.space = S ∧
      (∀ t ∈ K.faces, (∀ v ∈ t, v ∈ A.vertices) → t ∈ A.faces) ∧
      (∀ t ∈ K.faces, (∀ v ∈ t, v ∈ L.vertices) → t ∈ L.faces) ∧
      (∀ p ∈ K.vertices, ∃ B : Qb V3 V3,
        B ∈ jz V3 ∧ (K.jZ p).space ⊆ B.source ∧
        (K.jZ p).n9 B ∧
        (B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
          ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y))) ∧
      (∀ p ∈ A.vertices, ∃ u : V3 → V2,
        (A.ags {p}).n9 u ∧
        InjOn u (A.ags {p}).space ∧
        u p ∈ interior (u '' (A.ags {p}).space)) ∧
      (∀ t ∈ A.faces, ∃ u ∈ A.faces, t ⊆ u ∧ u.card = 3) ∧
      (∀ t ∈ A.faces, t.card = 2 → (A.aaQ t).vertices.ncard = 2) ∧
      ∀ p ∈ A.vertices, IsConnected (A.aaQ {p}).space := by
  classical
  obtain ⟨K, A, L, hK, hAK, hLA, hKs, hAs, hLs, kcW, q3b, ac6⟩ :=
    aa7F hR he hS gamma kN
  let base : R := ⟨gamma ajf, he.closed.frontier_subset (hS (gamma ajf).property)⟩
  let g : V3 → R := fun z => if hz : z ∈ R then ⟨z, hz⟩ else base
  have hgv {z : V3} (hz : z ∈ K.space) : (g z : V3) = z := by
    have hzR := hKs ▸ hz
    simp only [g, dif_pos hzR]
  let H : R ≃ₜ K.space := Homeomorph.setCongr hKs.symm
  let HB : A.space ≃ₜ frontier R := Homeomorph.setCongr hAs
  have hg (z : K.space) : (g z : V3) = (H.symm z : V3) := hgv z.property
  have hHB (z : A.space) : (HB z : V3) = (g z : V3) :=
    (hgv (zV hAK z.property)).symm
  have fq (z : V3) (hz : z ∈ K.space) :
      (g z : V3) ∈ frontier R ↔ z ∈ A.space := by rw [hgv hz, hAs]
  have abp : ∀ p ∈ K.vertices, ∃ B : Qb V3 V3,
      MapsTo (fun z => (g z : V3)) (K.jZ p).space B.source ∧
      (K.jZ p).n9 (fun z => B (g z)) ∧
      (B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
        ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)) := by
    intro p hp
    obtain ⟨B, _, hsource, n8, wD⟩ := ac6 p hp
    have ab8 : (K.jZ p).space ⊆ K.space := zV
      (fun _ ht => ht.1)
    refine ⟨B, ?_, ?_, wD⟩
    · intro z hz
      change (g z : V3) ∈ B.source
      rw [hgv (ab8 hz)]
      exact hsource hz
    · apply n8.congr
      intro z hz
      change B z = B (g z)
      rw [hgv (ab8 hz)]
  have apm := qQx K A (hK.subset hAK) hAK g HB hHB abp
  obtain ⟨hpure, u6, ace⟩ := dtL K A hK hAK
    he.closed.frontier_subset H g hg fq abp
  exact ⟨K, A, L, hK, hAK, hLA, hKs, hAs, hLs, kcW, q3b,
    ac6, apm, hpure, u6, ace⟩
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem j3.mJL
    {X ι : Type*} [Qd X] [T2Space X]
    {e : ι → Qb X V3} {R A W : Set X}
    (hR : j3 e R) (hA : Qe A) (hAR : A ⊆ R)
    (hW : IsOpen W) (hAW : A ⊆ W) :
    ∃ K V : Set X, Qe K ∧ j3 e K ∧ A ⊆ K ∧ K ⊆ R ∩ W ∧
      IsOpen V ∧ A ⊆ V ∧ V ⊆ W ∧ K ∩ V = R ∩ V ∧
      frontier K ∩ V = frontier R ∩ V ∧
      (Subtype.val : R → X) ⁻¹' A ⊆ interior ((Subtype.val : R → X) ⁻¹' K) := by
  let := ChartedSpace.cwj e hR.cover
  let : Qj X := ChartedSpace.locallyCompactSpace V3 X
  obtain ⟨w, C, O, hC, hCW, hO, hAO, hw, _, hone, hzero, blT⟩ :=
    OpenPartialHomeomorph.gUe
      e hR.compatible hR.cover hA hW hAW
  obtain ⟨t, ht, _, hK, oW, aij⟩ :=
    OpenPartialHomeomorph.q20
      e hR.compatible hR.cover hw blT hC hzero hR.closed hR.halfspace
      (a := (1 / 3 : ℝ)) (b := (2 / 3 : ℝ)) (by norm_num) (by norm_num)
  have ht0 : 0 < t := lt_trans (by norm_num) ht.1
  have ht1 : t < 1 := lt_trans ht.2 (by norm_num)
  let K : Set X := {x | x ∈ R ∧ t ≤ w x}
  let V : Set X := O ∩ W
  have hV : IsOpen V := hO.inter hW
  have hAV : A ⊆ V := fun x hx => ⟨hAO hx, hAW hx⟩
  have hKV : K ∩ V = R ∩ V := by
    ext x
    constructor
    · exact fun hx => ⟨hx.1.1, hx.2⟩
    · intro hx
      exact ⟨⟨hx.1, (hone hx.2.1).symm ▸ ht1.le⟩, hx.2⟩
  have csC := OpenPartialHomeomorph.q21
    e hw hR.closed hR.halfspace oW (fun x hx hxt => by
      obtain ⟨psi, ell, u, v, B, hpu, _, _, hxB, hpx, _, hB, kF, _, _⟩ :=
        aij x hx hxt
      exact ⟨psi, u, B, hpu, hxB, hpx, hB, kF⟩)
  refine ⟨K, V, hK, ⟨hR.cover, hR.compatible, hK.isClosed, csC⟩,
    ?_, ?_, hV, hAV, inter_subset_right, hKV, ?_, ?_⟩
  · intro x hx
    exact ⟨hAR hx, (hone (hAO hx)).symm ▸ ht1.le⟩
  · intro x hx
    refine ⟨hx.1, hCW ?_⟩
    by_contra hxC
    have hxw : t ≤ w x := hx.2
    rw [hzero x hxC] at hxw
    exact (not_le_of_gt ht0) hxw
  · calc
      frontier K ∩ V = frontier (K ∩ V) ∩ V := (frontier_inter_open_inter hV).symm
      _ = frontier (R ∩ V) ∩ V := congrArg (fun S => frontier S ∩ V) hKV
      _ = frontier R ∩ V := frontier_inter_open_inter hV
  · have hpre : (Subtype.val : R → X) ⁻¹' V ⊆ (Subtype.val : R → X) ⁻¹' K := by
      intro x hx
      exact ((hKV.symm ▸ (show (x : X) ∈ R ∩ V from ⟨x.property, hx⟩))).1
    intro x hx
    exact interior_maximal hpre (hV.preimage continuous_subtype_val) (hAV hx)
end PoincareMT.aY
end
section
open Set
namespace aDv
theorem khR :
    c8 ℝ (segment ℝ ((0, 1) : ℝ × ℝ) (0, 0)) {(0, 1), (0, 0)} := by
  have h := bNe zero_lt_one
    (ContinuousAffineMap.lineMap ((0, 1) : ℝ × ℝ) (0, 0))
    (AffineMap.lineMap_injective ℝ (by norm_num)).injOn
  simpa only [ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply_zero,
    AffineMap.lineMap_apply_one, ← segment_eq_image_lineMap] using h
private theorem aa4i :
    segment ℝ ((0, 1) : ℝ × ℝ) (0, 0) ⊆
      frontier (convexHull ℝ (range atV)) := by
  rw [atV.dgk ciL]
  intro x hx
  apply mem_iUnion.mpr
  exact ⟨2, by simpa [Polygon.edgeSet, atV, affineSegment_eq_segment] using hx⟩
private theorem aa4j :
    segment ℝ ((0, 1) : ℝ × ℝ) (0, 0) ⊆
      frontier (convexHull ℝ (range aON)) := by
  rw [aON.dgk gTW]
  intro x hx
  apply mem_iUnion.mpr
  exact ⟨2, by
    simpa [Polygon.edgeSet, aON, affineSegment_eq_segment, segment_symm] using hx⟩
private theorem q1K :
    segment ℝ ((0, 1) : ℝ × ℝ) (0, 0) \ {(0, 1), (0, 0)} =
      openSegment ℝ (0, 1) (0, 0) := by
  ext x
  simp only [mem_sdiff, mLS, mQR, mem_insert_iff,
    mem_singleton_iff, Prod.ext_iff]
  constructor
  · rintro ⟨⟨hx, hy, hy'⟩, hne⟩
    refine ⟨hx, lt_of_le_of_ne hy ?_, lt_of_le_of_ne hy' ?_⟩
    · intro h
      exact hne (Or.inr ⟨hx, h.symm⟩)
    · intro h
      exact hne (Or.inl ⟨hx, h⟩)
  · rintro ⟨hx, hy, hy'⟩
    refine ⟨⟨hx, hy.le, hy'.le⟩, ?_⟩
    rintro (⟨_, h⟩ | ⟨_, h⟩)
    · exact (ne_of_lt hy') h
    · exact (ne_of_gt hy) h
theorem mQN :
    ∃ b c : Set (ℝ × ℝ),
      c8 (ℝ × ℝ) (convexHull ℝ (range atV))
        (b ∪ segment ℝ (0, 1) (0, 0)) ∧
      c8 (ℝ × ℝ) (convexHull ℝ (range aON))
        (c ∪ segment ℝ (0, 1) (0, 0)) ∧
      c8 ℝ b {(0, 1), (0, 0)} ∧
      c8 ℝ c {(0, 1), (0, 0)} ∧
      b ∩ segment ℝ (0, 1) (0, 0) = {(0, 1), (0, 0)} ∧
      c ∩ segment ℝ (0, 1) (0, 0) = {(0, 1), (0, 0)} ∧
      c8 (ℝ × ℝ)
        (convexHull ℝ (range atV) ∪ convexHull ℝ (range aON))
        (b ∪ c) := by
  have hR := atV.dgr ciL
  have hL := aON.dgr gTW
  have hW := bQ3.dgr khU
  obtain ⟨b, hb, hIb, hiIb⟩ := hR.bG2
    khR aa4i (by norm_num)
  obtain ⟨c, hc, hIc, hiIc⟩ := hL.bG2
    khR aa4j (by norm_num)
  have hbR : b ⊆ convexHull ℝ (range atV) :=
    fun _ hx => hR.1 (hIb ▸ Or.inr hx)
  have hcL : c ⊆ convexHull ℝ (range aON) :=
    fun _ hx => hL.1 (hIc ▸ Or.inr hx)
  have hbmem (x : ℝ × ℝ) (hx : x ∈ convexHull ℝ (range atV)) :
      x ∈ b ↔ x ∈ frontier (convexHull ℝ (range bQ3)) := by
    rw [gTX.1 x hx, ← hIb, ← q1K]
    have rP : x ∈ ({(0, 1), (0, 0)} : Set (ℝ × ℝ)) → x ∈ b := fun hx => hb.1 hx
    have nZ : x ∈ segment ℝ (0, 1) (0, 0) → x ∈ b →
        x ∈ ({(0, 1), (0, 0)} : Set (ℝ × ℝ)) :=
      fun hi hb' => hiIb.subset ⟨hi, hb'⟩
    simp only [mem_union, mem_sdiff]
    tauto
  have dwT (x : ℝ × ℝ) (hx : x ∈ convexHull ℝ (range aON)) :
      x ∈ c ↔ x ∈ frontier (convexHull ℝ (range bQ3)) := by
    rw [gTX.2 x hx, ← hIc, ← q1K]
    have rP : x ∈ ({(0, 1), (0, 0)} : Set (ℝ × ℝ)) → x ∈ c := fun hx => hc.1 hx
    have nZ : x ∈ segment ℝ (0, 1) (0, 0) → x ∈ c →
        x ∈ ({(0, 1), (0, 0)} : Set (ℝ × ℝ)) :=
      fun hi hc' => hiIc.subset ⟨hi, hc'⟩
    simp only [mem_union, mem_sdiff]
    tauto
  have fq : b ∪ c = frontier (convexHull ℝ (range bQ3)) := by
    apply Subset.antisymm
    · rintro x (hx | hx)
      · exact (hbmem x (hbR hx)).mp hx
      · exact (dwT x (hcL hx)).mp hx
    · intro x hx
      have o7 := hW.1 hx
      rw [← f8N] at o7
      rcases o7 with hxr | hxl
      · exact Or.inl ((hbmem x hxr).mpr hx)
      · exact Or.inr ((dwT x hxl).mpr hx)
  refine ⟨b, c, ?_, ?_, hb, hc, ?_, ?_, ?_⟩
  · rwa [union_comm, hIb]
  · rwa [union_comm, hIc]
  · rwa [inter_comm]
  · rwa [inter_comm]
  · rwa [f8N, fq]
end aDv
end
section
open Set
namespace PoincareMT.aY.dO
theorem bUP
    {X : Type*} [Qd X] {K A B W : Set X}
    (hK : IsPreconnected K) (hA : IsClosed A) (hB : IsClosed B)
    (hsub : K ⊆ A ∪ B) (hinter : A ∩ B = W) (hdisj : Disjoint K W) :
    K ⊆ A ∨ K ⊆ B := by
  classical
  by_contra h
  push Not at h
  obtain ⟨x, hxK, hxA⟩ := Set.not_subset.mp h.1
  obtain ⟨y, hyK, hyB⟩ := Set.not_subset.mp h.2
  obtain ⟨z, hzK, fLB⟩ := isPreconnected_closed_iff.mp hK A B hA hB hsub
    ⟨y, hyK, (hsub hyK).resolve_right hyB⟩
    ⟨x, hxK, (hsub hxK).resolve_left hxA⟩
  exact Set.disjoint_left.mp hdisj hzK (hinter.subset fLB)
private theorem q2d
    {E : Type*} [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {S Q W K : Set E} {a b : E}
    (hS : c8 (ℝ × ℝ) S Q)
    (hW : c8 ℝ W {a, b})
    (ha : a ∈ Q) (hb : b ∈ Q) (hab : a ≠ b)
    (kZ : W \ {a, b} ⊆ S \ Q)
    (hK : IsPreconnected K) (hKS : K ⊆ S) (hKW : Disjoint K W) :
    ∃ A B U V : Set E,
      c8 (ℝ × ℝ) A (U ∪ W) ∧
      c8 (ℝ × ℝ) B (W ∪ V) ∧
      A ∪ B = S ∧ A ∩ B = W ∧ A ∩ Q = U ∧ B ∩ Q = V ∧ K ⊆ B := by
  obtain ⟨U, V, hU, hV, hUV, cpE⟩ := hS.b3g ha hb hab
  obtain ⟨A, B, hA, hB, hAB, cpd, hAQ, hBQ⟩ :=
    hS.ciP hU hV hW hab cpE.subset hUV kZ
  rcases bUP hK hA.isCompact.isClosed hB.isCompact.isClosed
      (hKS.trans hAB.symm.subset) cpd hKW with hKA | hKB
  · refine ⟨B, A, V, U, ?_, ?_, ?_, ?_, hBQ, hAQ, hKA⟩
    · simpa only [union_comm] using hB
    · simpa only [union_comm] using hA
    · simpa only [union_comm] using hAB
    · simpa only [inter_comm] using cpd
  · exact ⟨A, B, U, V, hA, hB, hAB, cpd, hAQ, hBQ, hKB⟩
theorem aa5a
    {E : Type*} [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {S Q W Z : Set E} {a b c d : E}
    (hS : c8 (ℝ × ℝ) S Q)
    (hW : c8 ℝ W {a, b})
    (hZ : c8 ℝ Z {c, d})
    (ha : a ∈ Q) (hb : b ∈ Q) (hc : c ∈ Q) (hd : d ∈ Q)
    (hab : a ≠ b) (hcd : c ≠ d) (hdisj : Disjoint W Z)
    (bNl : W \ {a, b} ⊆ S \ Q)
    (ci0 : Z \ {c, d} ⊆ S \ Q) :
    ∃ A M C : Set E,
      c8 (ℝ × ℝ) A ((A ∩ Q) ∪ W) ∧
      c8 (ℝ × ℝ) M (((M ∩ Q) ∪ W) ∪ Z) ∧
      c8 (ℝ × ℝ) C ((C ∩ Q) ∪ Z) ∧
      (A ∪ M) ∪ C = S ∧ A ∩ M = W ∧ M ∩ C = Z ∧ Disjoint A C ∧
      c8 (ℝ × ℝ) (M ∪ C) (((M ∪ C) ∩ Q) ∪ W) := by
  have hZS : Z ⊆ S := by
    intro x hx
    by_cases hmem : x ∈ ({c, d} : Set E)
    · rcases hmem with rfl | rfl
      · exact hS.1 hc
      · exact hS.1 hd
    · exact (ci0 ⟨hx, hmem⟩).1
  obtain ⟨A, B, U, V, hA, hB, hAB, cpd, hAQ, hBQ, hZB⟩ :=
    q2d hS hW ha hb hab bNl
      hZ.isConnected.isPreconnected hZS hdisj.symm
  have hWB : W ⊆ B := cpd.symm.subset.trans inter_subset_right
  have hcV : c ∈ V := hBQ.subset ⟨hZB (hZ.1 (by simp)), hc⟩
  have hdV : d ∈ V := hBQ.subset ⟨hZB (hZ.1 (by simp)), hd⟩
  have aa5b : Z \ {c, d} ⊆ B \ (W ∪ V) := by
    intro x hx
    refine ⟨hZB hx.1, ?_⟩
    rintro (hxW | hxV)
    · exact Set.disjoint_left.mp hdisj hxW hx.1
    · exact (ci0 hx).2 (hBQ.symm.subset hxV).2
  obtain ⟨C, M, R, T, hC, hM, hCM, q2e, hCR, hMT, hWM⟩ :=
    q2d hB hZ (Or.inr hcV) (Or.inr hdV)
      hcd aa5b hW.isConnected.isPreconnected hWB hdisj
  have hMB : M ⊆ B := subset_union_right.trans hCM.subset
  have hCB : C ⊆ B := subset_union_left.trans hCM.subset
  have hAM : A ∩ M = W := by
    apply Subset.antisymm
    · exact fun x hx => cpd.subset ⟨hx.1, hMB hx.2⟩
    · exact fun x hx => ⟨(cpd.symm.subset hx).1, hWM hx⟩
  have hAC : Disjoint A C := by
    apply Set.disjoint_left.mpr
    intro x hxA hxC
    have hxW := cpd.subset ⟨hxA, hCB hxC⟩
    have hxZ := q2e.subset ⟨hxC, hWM hxW⟩
    exact Set.disjoint_left.mp hdisj hxW hxZ
  have hT : T = (M ∩ Q) ∪ W := by
    rw [← hMT]
    ext x
    constructor
    · rintro ⟨hxM, hxW | hxV⟩
      · exact Or.inr hxW
      · exact Or.inl ⟨hxM, (hBQ.symm.subset hxV).2⟩
    · rintro (⟨hxM, hxQ⟩ | hxW)
      · exact ⟨hxM, Or.inr (hBQ.subset ⟨hMB hxM, hxQ⟩)⟩
      · exact ⟨hWM hxW, Or.inl hxW⟩
  have hR : R = C ∩ Q := by
    rw [← hCR]
    ext x
    constructor
    · rintro ⟨hxC, hxW | hxV⟩
      · exact False.elim (Set.disjoint_left.mp hAC (cpd.symm.subset hxW).1 hxC)
      · exact ⟨hxC, (hBQ.symm.subset hxV).2⟩
    · rintro ⟨hxC, hxQ⟩
      exact ⟨hxC, Or.inr (hBQ.subset ⟨hCB hxC, hxQ⟩)⟩
  refine ⟨A, M, C, ?_, ?_, ?_, ?_, hAM, ?_, hAC, ?_⟩
  · rwa [hAQ]
  · simpa only [hT, union_comm] using hM
  · rwa [hR] at hC
  · rw [union_assoc, union_comm M C, hCM, hAB]
  · simpa only [inter_comm] using q2e
  · have hMC : M ∪ C = B := by rwa [union_comm]
    rw [hMC, hBQ]
    simpa only [union_comm] using hB
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO
local notation "P2" => (Fin 2 → ℝ)
theorem kk2
    {E X : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qd X]
    (C : Set X) (K : SimplicialComplex ℝ E)
    (F : X → E) (H : C ≃ₜ K.space) (g : E → C)
    (hH : ∀ x : C, (H x : E) = F x)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (hsep : ∀ x ∈ C, ∀ y : X, F x = F y → x = y)
    (P T : Fin 2 → SimplicialComplex ℝ P2)
    (M : Fin 2 → SimplicialComplex ℝ E)
    (f : Fin 2 → P2 → X)
    (hinj : ∀ i, InjOn (f i) (P i).space)
    (aKo : ∀ i, (T i).space = (P i).space ∩ (f i) ⁻¹' C)
    (hPL : ∀ i, fF (F ∘ f i) (T i).space)
    (himage : ∀ i, (F ∘ f i) '' (T i).space = (M i).space)
    (hMK : ∀ i, M i ≤ K) :
    ∃ u : ∀ i : Fin 2, (M i).space ≃ₜ (T i).space,
      (∀ i, (u i).f8 ∧ (u i).symm.f8) ∧
      (∀ i (z : (M i).space), f i (u i z) = (g z : X)) ∧
      (∀ i (z : (M i).space), F (f i (u i z)) = z) ∧
      (∀ i (x : (T i).space), ((u i).symm x : E) = F (f i x)) ∧
      ∀ i (z : (M i).space) (x : P2),
        x ∈ (P i).space → f i x = (g z : X) → x = (u i z : P2) := by
  have hFg (z : E) (hz : z ∈ K.space) : F (g z) = z := by
    rw [← hH (g z)]
    have he : g z = H.symm ⟨z, hz⟩ := Subtype.ext (hg ⟨z, hz⟩)
    rw [he, H.apply_symm_apply]
  have hfi (i : Fin 2) : InjOn (F ∘ f i) (T i).space := by
    intro x hx y hy hxy
    have hx' := (aKo i).subset hx
    have hy' := (aKo i).subset hy
    exact hinj i hx'.1 hy'.1 (hsep (f i x) hx'.2 (f i y) hxy)
  have hex (i : Fin 2) : ∃ q : (T i).space ≃ₜ (M i).space,
      q.f8 ∧ ∀ x : (T i).space, (q x : E) = F (f i x) := by
    obtain ⟨q, hq, hval⟩ := (hPL i).akI (hfi i)
    let q' := q.trans (Homeomorph.setCongr (himage i))
    refine ⟨q', ?_, hval⟩
    obtain ⟨a, ha, axv⟩ := hq
    exact ⟨a, ha, axv⟩
  choose q hq hval using hex
  let u (i : Fin 2) : (M i).space ≃ₜ (T i).space := (q i).symm
  have hvalue (i : Fin 2) (z : (M i).space) : F (f i (u i z)) = z := by
    rw [← hval i, Homeomorph.apply_symm_apply]
  have bon (i : Fin 2) (z : (M i).space) : f i (u i z) = (g z : X) := by
    apply (hsep (g z) (g z).property (f i (u i z)) ?_).symm
    exact (hFg z (SimplicialComplex.zV (hMK i) z.property)).trans
      (hvalue i z).symm
  refine ⟨u, fun i => ⟨(hq i).symm, hq i⟩, bon, hvalue, hval, ?_⟩
  intro i z x hx hfx
  exact hinj i hx ((aKo i).subset (u i z).property).1
    (hfx.trans (bon i z).symm)
end PoincareMT.aY.dO
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [Qf E] (K : SimplicialComplex ℝ E) [Fintype K.faces]
omit [Qf E] in
theorem aa2b :
    (⋃ p ∈ K.vertices, (K.m6 {p}).space) = K.space := by
  rw [← K.cVy K]
  apply Subset.antisymm
  · exact (zV (K.bJ4 K)).trans
      K.azA.aaN.subset
  · exact K.c4t (L := K) le_rfl
omit [Qf E] in
theorem q06
    {s : Finset E} (hs : s ∈ K.faces)
    (hmax : ∀ t ∈ K.faces, s ⊆ t → t = s) :
    (K.m6 s).space = {s.centroid ℝ id} := by
  simpa only [inter_self] using K.mP1
    K K le_rfl le_rfl hs hs (fun t ht _ hst => hmax t ht hst)
theorem c47 (p q : E) :
    (K.m6 {p}).space ∩ (K.m6 {q}).space =
      (K.m6 {p, q}).space := by
  simpa only [Finset.singleton_union] using K.bYL {p} {q}
theorem fuC {p q : E}
    (hp : p ∈ K.vertices) (hq : q ∈ K.vertices) (hpq : p ≠ q) :
    (K.m6 {p, q}).space ⊆
      (K.aaB.link p).space ∩
        (K.aaB.link q).space := by
  rw [← K.c47 p q,
    K.bNp hp,
    K.bNp hq]
  exact K.aa2c hp hq hpq
theorem mP2
    {p : E} (hp : p ∈ K.vertices) :
    (K.aaB.link p).space =
      ⋃ q ∈ {q : E | q ≠ p ∧ ({p, q} : Finset E) ∈ K.faces},
        (K.m6 {p, q}).space := by
  classical
  apply Subset.antisymm
  · intro x hx
    obtain ⟨f, hf, hxf⟩ := mem_space_iff.mp hx
    have ab8 : f ∈ (K.aaB.jZ p).faces :=
      ⟨hf.1, hf.2.2⟩
    have ays : f ∈ (K.m6 {p}).faces := by
      rwa [K.bNp hp]
    obtain ⟨a, ha, q7, hchain, hfa⟩ :=
      (K.bD8 f).mp hf.1
    have hpa (t : Finset E) (ht : t ∈ a) : p ∈ t := by
      have hct : t.centroid ℝ id ∈ f :=
        hfa.symm ▸ Finset.mem_image.mpr ⟨t, ht, rfl⟩
      obtain ⟨u, hu, hpu, hut⟩ := ays.2 _ hct
      have he : (⟨u, hu⟩ : K.faces) = ⟨t, q7 t ht⟩ :=
        K.aGt hut
      have hut' : u = t := congrArg Subtype.val he
      rw [← hut']
      exact hpu (Finset.mem_singleton_self p)
    obtain ⟨s, hs, hmin⟩ := a.exists_min_image Finset.card ha
    have hst (t : Finset E) (ht : t ∈ a) : s ⊆ t := by
      rcases hchain s hs t ht with h | h
      · exact h
      · exact (Finset.eq_of_subset_of_card_le h (hmin t ht)).symm.subset
    have eZp : ¬s ⊆ ({p} : Finset E) := by
      intro hsub
      have heq : s = {p} := Finset.Subset.antisymm hsub
        (Finset.singleton_subset_iff.mpr (hpa s hs))
      apply hf.2.1
      have hcs : s.centroid ℝ id ∈ f :=
        hfa.symm ▸ Finset.mem_image.mpr ⟨s, hs, rfl⟩
      simpa only [heq, Finset.centroid_singleton, id_eq] using hcs
    obtain ⟨q, hqs, hqp⟩ := Finset.not_subset.mp eZp
    have hqp' : q ≠ p := by simpa only [Finset.mem_singleton] using hqp
    have u6 : ({p, q} : Finset E) ∈ K.faces :=
      K.down_closed (q7 s hs)
        (Finset.insert_subset (hpa s hs) (Finset.singleton_subset_iff.mpr hqs))
        (Finset.insert_nonempty p {q})
    refine mem_iUnion₂.mpr ⟨q, ⟨hqp', u6⟩,
      (K.m6 {p, q}).convexHull_subset_space ⟨hf.1, ?_⟩ hxf⟩
    intro y hy
    obtain ⟨t, ht, hty⟩ := Finset.mem_image.mp (hfa ▸ hy)
    exact ⟨t, q7 t ht,
      Finset.insert_subset (hpa t ht) (Finset.singleton_subset_iff.mpr (hst t ht hqs)), hty⟩
  · intro x hx
    obtain ⟨q, hq, hx⟩ := mem_iUnion₂.mp hx
    have hqK : q ∈ K.vertices :=
      K.ala hq.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
    exact (K.fuC hp hqK (Ne.symm hq.1) hx).1
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace OpenPartialHomeomorph
variable {U M E ι : Type*} [Qa U] [Qc ℝ U]
  [FiniteDimensional ℝ U] [Qd M] [T2Space M]
  [Qj M] [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem aa05
    (e : ι → Qb M E)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz E)
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source)
    {R : Set M} (hR : IsClosed R)
    (fq : ∀ x ∈ frontier R,
      ∃ (ell : E →ᴬ[ℝ] ℝ) (v : E) (B : Qb M E),
        ell.contLinear v = 1 ∧ x ∈ B.source ∧ ell (B x) = 0 ∧
        (∀ i, (e i).symm.trans B ∈ jz E) ∧
        ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y))
    (S : SimplicialComplex ℝ U) (hS : S.faces.Finite) (v₀ : S.space)
    (f : C(S.space, R)) (B : Set S.space) (hB : Qe B)
    (F : Set M) (hF : F ⊆ frontier R)
    (aRc : IsOpen ((Subtype.val : frontier R → M) ⁻¹' F))
    (hBF : MapsTo (fun x : S.space => (f x : M)) B F) :
    ∃ (g : U → M) (a : C(S.space, R)),
      e5 e g S.space ∧
      (∀ x : S.space, g x = (a x : M)) ∧
      ∃ H : f.Homotopy a,
        ∀ (t : unitInterval) (x : S.space), x ∈ B → (H (t, x) : M) ∈ F := by
  classical
  let : CompactSpace S.space := isCompact_iff_compactSpace.mp (S.adC hS)
  let fM : C(S.space, M) := ⟨fun x => (f x : M), continuous_subtype_val.comp f.continuous⟩
  have himage : Qe (range fM) := isCompact_range fM.continuous
  have iQ3 : range fM ⊆ R := by
    rintro y ⟨x, rfl⟩
    exact (f x).property
  obtain ⟨s, G, C, P, Z, H, _, hAC, hP, hZP, _, _, _, _, hH,
      q0T, abp⟩ :=
    q0U e lV hcover hR himage iQ3 fq
  have hfC (x : S.space) : (f x : M) ∈ C := interior_subset (hAC ⟨x, rfl⟩)
  let fC : C(S.space, (C ∩ R : Set M)) :=
    ⟨fun x => ⟨(f x : M), hfC x, (f x).property⟩, fM.continuous.subtype_mk _⟩
  let fP : C(S.space, P.space) :=
    ⟨fun x => H (fC x), H.continuous.comp fC.continuous⟩
  let back : C(P.space, R) :=
    ⟨fun y => ⟨(H.symm y : M), (H.symm y).property.2⟩,
      (continuous_subtype_val.comp H.symm.continuous).subtype_mk _⟩
  have wL (y : P.space) : G (H.symm y) = (y : (s → ℝ × E) × ℝ) :=
    (hH (H.symm y)).symm.trans
      (congrArg Subtype.val (H.apply_symm_apply y))
  have aa1Q (y : P.space) :
      (y : (s → ℝ × E) × ℝ) ∈ Z.space ↔ (H.symm y : M) ∈ frontier R := by
    simpa only [Homeomorph.apply_symm_apply] using q0T (H.symm y)
  let u : ((s → ℝ × E) × ℝ) → M := Function.extend
    (Subtype.val : P.space → (s → ℝ × E) × ℝ)
    (fun y => (H.symm y : M)) (fun _ => (f v₀ : M))
  have hu (y : P.space) : u y = (H.symm y : M) :=
    Subtype.val_injective.extend_apply _ _ y
  let iZ : C(Z.space, P.space) :=
    ⟨fun z => ⟨z.val, SimplicialComplex.zV hZP z.property⟩,
      continuous_subtype_val.subtype_mk _⟩
  let q0V : C(Z.space, frontier R) :=
    ⟨fun z => ⟨(H.symm (iZ z) : M), (aa1Q (iZ z)).mp z.property⟩,
      (continuous_subtype_val.comp (H.symm.continuous.comp iZ.continuous)).subtype_mk _⟩
  let O : Set ((s → ℝ × E) × ℝ) := u ⁻¹' F
  have hO : IsOpen ((Subtype.val : Z.space → (s → ℝ × E) × ℝ) ⁻¹' O) := by
    have heq : (Subtype.val : Z.space → (s → ℝ × E) × ℝ) ⁻¹' O =
        q0V ⁻¹' ((Subtype.val : frontier R → M) ⁻¹' F) := by
      ext z
      change u (iZ z) ∈ F ↔ (H.symm (iZ z) : M) ∈ F
      rw [hu (iZ z)]
    rw [heq]
    exact aRc.preimage q0V.continuous
  have hBO : MapsTo (fun x : S.space => (fP x : (s → ℝ × E) × ℝ)) B (O ∩ Z.space) := by
    intro x hx
    refine ⟨?_, (q0T (fC x)).mpr (hF (hBF hx))⟩
    change u (fP x) ∈ F
    rw [hu]
    change (H.symm (H (fC x)) : M) ∈ F
    rw [H.symm_apply_apply]
    exact hBF hx
  obtain ⟨q, aP, hq, haP, eta, jh⟩ :=
    S.aa1R hS P Z hP hZP fP B hB O hO hBO
  let g : U → M := u ∘ q
  let a : C(S.space, R) := back.comp aP
  have hga (x : S.space) : g x = (a x : M) := by
    change u (q x) = (H.symm (aP x) : M)
    rw [← haP x, hu]
  have hgc : Qg g S.space := continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_subtype_val.comp a.continuous).congr (fun x => (hga x).symm))
  have hgC : MapsTo g S.space C := by
    intro x hx
    rw [hga ⟨x, hx⟩]
    exact (H.symm (aP ⟨x, hx⟩)).property.1
  have hGg : EqOn (G ∘ g) q S.space := by
    intro x hx
    change G (g x) = q x
    rw [hga ⟨x, hx⟩]
    exact (wL (aP ⟨x, hx⟩)).trans (haP ⟨x, hx⟩)
  have hg : e5 e g S.space :=
    fuR e G C abp S hS hgc hgC hq hGg
  have hstart : back.comp fP = f := by
    ext x
    change (H.symm (H (fC x)) : M) = (f x : M)
    rw [H.symm_apply_apply]
    rfl
  let mpQ : f.Homotopy a := ((ContinuousMap.Homotopy.refl back).comp eta).cast hstart rfl
  refine ⟨g, a, hg, hga, mpQ, ?_⟩
  intro t x hx
  have h := (jh t x hx).1
  change u (eta (t, x)) ∈ F at h
  rw [hu] at h
  exact h
end OpenPartialHomeomorph
end
section
universe u v w z
open Set Topology Geometry unitInterval
namespace Geometry.aaU
variable {U : Type u} {E : Type v} {M : Type w} {ι : Type z}
  [Qa U] [Qc ℝ U]
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qd M]
structure Stage (e : ι → Qb M E)
    (S : SimplicialComplex ℝ U) (f : U → M) (r : M → ℝ) (C : Set M) where
  Carrier : Type w
  [topology : Qd Carrier]
  [t2 : T2Space Carrier]
  [aa13 : Qj Carrier]
  [mPU : PathConnectedSpace Carrier]
  Index : Type (max w z)
  charts : Index → Qb Carrier E
  cover : ∀ x, ∃ k, x ∈ (charts k).source
  compatible : ∀ k l, (charts k).symm.trans (charts l) ∈ jz E
  projection : C(Carrier, M)
  e2f : IsLocalHomeomorph projection
  e2g : ∀ x, projection x ∈ C
  bbv : Index → ι
  cC9 : ∀ k, (charts k).target ⊆ (e (bbv k)).target
  ci8 : ∀ k, (charts k : Carrier → E) = e (bbv k) ∘ projection
  ctO : ∀ k,
    EqOn (projection ∘ (charts k).symm) (e (bbv k)).symm (charts k).target
  af8 : U → Carrier
  dYG : e5 charts af8 S.space
  source_eq : ∀ x ∈ S.space, projection (af8 x) = f x
  endpoint : C(Carrier, Carrier)
  deformation : (ContinuousMap.id Carrier).HomotopyRel endpoint (af8 '' S.space)
  ci6 : range endpoint = af8 '' S.space
  mPq : ∀ (t : I) (x : Carrier),
    0 ≤ r (projection x) → 0 ≤ r (projection (deformation (t, x)))
  mPr : ∀ (t : I) (x : Carrier),
    r (projection x) = 0 → r (projection (deformation (t, x))) = 0
attribute [instance] Stage.topology Stage.t2 Stage.aa13 Stage.mPU
variable {e : ι → Qb M E} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}
def Stage.source (s : Stage e S f r C) : C(S.space, s.Carrier) :=
  ⟨fun x => s.af8 x, s.dYG.continuousOn.domRestrict⟩
theorem Stage.eBG (s : Stage e S f r C) :
    range s.source = s.af8 '' S.space :=
  range_domRestrict s.af8 S.space
theorem Stage.bxG (s : Stage e S f r C) (k : s.Index) :
    MapsTo s.projection (s.charts k).source (e (s.bbv k)).source := by
  intro x hx
  have hz := (s.charts k).map_source hx
  have hi := s.ctO k hz
  have he := (e (s.bbv k)).map_target (s.cC9 k hz)
  change s.projection ((s.charts k).symm (s.charts k x)) =
    (e (s.bbv k)).symm (s.charts k x) at hi
  rw [(s.charts k).left_inv hx] at hi
  exact hi.symm ▸ he
theorem Stage.mPm (s : Stage e S f r C)
    (aYp : ∀ i, k7 (r ∘ (e i).symm) (e i).target) :
    ∀ k, k7
      ((r ∘ s.projection) ∘ (s.charts k).symm) (s.charts k).target := by
  intro k
  apply ((aYp (s.bbv k)).mono (s.charts k).open_target
    (s.cC9 k)).congr
  intro y hy
  exact congrArg r (s.ctO k hy).symm
theorem Stage.q0z (s : Stage e S f r C) {G : Type*}
    (q : M → G) (hq : InjOn q C) : IsLocallyInjective (q ∘ s.projection) := by
  intro x
  obtain ⟨V, hV, hx, hinj⟩ := s.e2f.isLocallyInjective x
  refine ⟨V, hV, hx, ?_⟩
  intro y hy z hz he
  exact hinj hy hz (hq (s.e2g y) (s.e2g z) he)
theorem Stage.bNu (s : Stage e S f r C) (R : Set M) :
    frontier (s.projection ⁻¹' R) = s.projection ⁻¹' frontier R :=
  (s.e2f.isOpenMap.preimage_frontier_eq_frontier_preimage
    s.projection.continuous R).symm
theorem Stage.khy (s : Stage e S f r C) {R : Set M}
    (fq : ∀ x ∈ frontier R,
      ∃ (ell : E →ᴬ[ℝ] ℝ) (v : E) (B : Qb M E),
        ell.contLinear v = 1 ∧ x ∈ B.source ∧ ell (B x) = 0 ∧
        (∀ i, (e i).symm.trans B ∈ jz E) ∧
        ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)) :
    ∀ x ∈ frontier (s.projection ⁻¹' R),
      ∃ (ell : E →ᴬ[ℝ] ℝ) (v : E) (B : Qb s.Carrier E),
        ell.contLinear v = 1 ∧ x ∈ B.source ∧ ell (B x) = 0 ∧
        (∀ k, (s.charts k).symm.trans B ∈ jz E) ∧
        ∀ y ∈ B.source, y ∈ s.projection ⁻¹' R ↔ 0 ≤ ell (B y) :=
  s.e2f.khz e s.charts s.bbv
    s.cC9 s.ctO fq
theorem aa1k [T2Space M] [Qj M]
    [FiniteDimensional ℝ U] [PathConnectedSpace S.space]
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz E)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (hS : S.faces.Finite) (hf : e5 e f S.space)
    (v0 : S.space) (hAC : f '' S.space ⊆ interior C)
    (hr : Qi r)
    (aYp : ∀ i, k7 (r ∘ (e i).symm) (e i).target) :
    ∃ s : Stage e S f r C, IsOpenEmbedding s.projection := by
  obtain ⟨z, _, _, _, _, _, _, _, oW⟩ :=
    OpenPartialHomeomorph.mPn e lV hcover
      S hS hf isOpen_interior (fun x hx => hAC (mem_image_of_mem f hx)) hr aYp
  obtain ⟨_, hO, hAO, hOP, hPC, a, H, ha, hpos, hzero, _⟩ :=
    oW (1 / 2) (by norm_num) (by norm_num)
  let O : Set M := {x | (1 : ℝ) / 2 < z x}
  have hA : IsPathConnected (f '' S.space) := by
    simpa only [range_domRestrict] using isPathConnected_range hf.continuousOn.domRestrict
  have abf : PathConnectedSpace O := by
    apply H.toHomotopy.mPo
    rw [ha]
    exact hA.preimage_coe hAO
  let : Qj O := hO.locallyCompactSpace
  let : PathConnectedSpace O := abf
  obtain ⟨d, g, ch3, c5a, bQl, aSG, bzI, hg, hgf, himage⟩ :=
    hf.mPp hcover lV S hS v0 hO
      (fun x hx => hAO (mem_image_of_mem f hx))
  let j : C(O, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let H' : (ContinuousMap.id O).HomotopyRel a (g '' S.space) :=
    { H.toHomotopy with prop' := fun t _ hx => H.eq_fst t (himage.subset hx) }
  let s : Stage e S f r C :=
    { Carrier := O
      Index := ι × O
      charts := d
      cover := ch3
      compatible := c5a
      projection := j
      e2f := hO.isOpenEmbedding_subtypeVal.isLocalHomeomorph
      e2g := fun x => interior_subset (hPC (hOP x.property))
      bbv := Prod.fst
      cC9 := bQl
      ci8 := aSG
      ctO := bzI
      af8 := g
      dYG := hg
      source_eq := fun _ hx => hgf hx
      endpoint := a
      deformation := H'
      ci6 := ha.trans himage.symm
      mPq := hpos
      mPr := hzero }
  exact ⟨s, hO.isOpenEmbedding_subtypeVal⟩
end Geometry.aaU
end
attribute [-instance] Geometry.aaU.Stage.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
section
open Set
namespace Path
variable {E : Type*} [Qd E]
def f7t (f : ℝ → E) (hc : Qg f (Icc (0 : ℝ) 1))
    (hclosed : f 1 = f 0) :
    Path (⟨f 0, mem_image_of_mem f (left_mem_Icc.mpr zero_le_one)⟩ :
      f '' Icc (0 : ℝ) 1) ⟨f 0, mem_image_of_mem f (left_mem_Icc.mpr zero_le_one)⟩ :=
  (gTR _ f hc (fun _ hx => mem_image_of_mem f hx)).cast rfl
    (Subtype.ext hclosed.symm)
end Path
namespace SimpleGraph.Walk
private theorem abk2 {V X : Type*} [Qd X] {G : SimpleGraph V}
    (a : V → X) (edge : ∀ {u v : V}, G.Adj u v → _root_.Path (a u) (a v))
    {u v u' v' : V} (w : G.Walk u v) (hu : u = u') (hv : v = v') :
    bpC a edge (w.copy hu hv) =
      (bpC a edge w).cast (congrArg a hu.symm) (congrArg a hv.symm) := by
  subst u'
  subst v'
  rfl
private theorem q94 {V X Y : Type*} [Qd X] [Qd Y]
    {G : SimpleGraph V} (a : V → X)
    (edge : ∀ {u v : V}, G.Adj u v → _root_.Path (a u) (a v))
    (F : C(X, Y)) {u v : V} (w : G.Walk u v) :
    (bpC a edge w).map F.continuous =
      bpC (F ∘ a) (fun h => (edge h).map F.continuous) w := by
  induction w with
  | nil => rfl
  | cons h w ih =>
    change ((edge h).trans (bpC a edge w)).map F.continuous = _
    rw [Path.map_trans, ih]
    rfl
end SimpleGraph.Walk
namespace Geometry
variable {E X : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qf E] [Qd X]
theorem fF.qVf
    {f : ℝ → E} (hf : fF f (Icc (0 : ℝ) 1))
    (hclosed : f 1 = f 0) (j : C(f '' Icc (0 : ℝ) 1, X)) {b : X}
    (p : Path b (j ⟨f 0, mem_image_of_mem f (left_mem_Icc.mpr zero_le_one)⟩))
    (J : Subgroup (FundamentalGroup X b))
    (abY : p.auX
      ((Path.f7t f hf.continuousOn hclosed).map j.continuous) ∉ J) :
    ∃ (K : SimplicialComplex ℝ E) (oD : K.space = f '' Icc (0 : ℝ) 1)
      (G : C(K.space, X)),
      (∀ x : K.space, G x = j (Homeomorph.setCongr oD x)) ∧
      K.faces.Finite ∧ (∀ s ∈ K.faces, s.card ≤ 2) ∧
      ∃ (v : K.vertices) (c : K.lJ.pZ.Walk v v)
        (q : Path b (G ⟨v, K.vertices_subset_space v.property⟩)),
        c.IsCycle ∧ q.auX
          ((K.bBq c).map G.continuous) ∉ J := by
  classical
  obtain ⟨K, hzero, hone, hm, hK, oD, hdim, w, hw⟩ := hf.aa3b
  let H := Homeomorph.setCongr oD
  let G : C(K.space, X) := j.comp ⟨H, H.continuous⟩
  let a : K.vertices → K.space := fun v => ⟨v, K.vertices_subset_space v.property⟩
  have j6 : (⟨f 1, hone⟩ : K.vertices) = ⟨f 0, hzero⟩ := Subtype.ext hclosed
  let W := w.copy rfl j6
  have hcopy : K.bBq W =
      (K.bBq w).cast rfl (congrArg a j6.symm) :=
    SimpleGraph.Walk.abk2 a (fun h => K.cVS h) w rfl j6
  have aM0 : (K.bBq W).Homotopic
      ((Path.gTR K.space f hf.continuousOn hm).cast rfl
        (congrArg a j6.symm)) := by
    rw [hcopy]
    exact hw.pathCast rfl (congrArg a j6.symm)
  have hmap := aM0.map G
  have aap :
      (((Path.gTR K.space f hf.continuousOn hm).cast rfl
        (congrArg a j6.symm)).map G.continuous) =
      (Path.f7t f hf.continuousOn hclosed).map j.continuous := by
    apply Path.ext
    funext z
    rfl
  rw [aap] at hmap
  have alR : p.auX ((K.bBq W).map G.continuous) =
      p.auX
        ((Path.f7t f hf.continuousOn hclosed).map j.continuous) :=
    Path.Homotopic.Quotient.eq.mpr
      (((Path.Homotopic.refl p).hcomp hmap).hcomp (Path.Homotopic.refl p.symm))
  have hW : p.auX
      (SimpleGraph.Walk.bpC (G ∘ a)
        (fun h => (K.cVS h).map G.continuous) W) ∉ J := by
    rw [← SimpleGraph.Walk.q94 a (fun h => K.cVS h) G W]
    exact alR.symm ▸ abY
  have ano {u v : K.vertices} (h : K.lJ.pZ.Adj u v) :
      ((K.cVS h.symm).map G.continuous).Homotopic
        ((K.cVS h).map G.continuous).symm := by
    rw [K.aa2r h, Path.map_symm]
  obtain ⟨v, c, q, hc, hout⟩ := SimpleGraph.Walk.abk3
    (G ∘ a) (fun h => (K.cVS h).map G.continuous) ano J W p hW
  refine ⟨K, oD, G, fun _ => rfl, hK, hdim, v, c, q, hc, ?_⟩
  rw [← SimpleGraph.Walk.q94 a (fun h => K.cVS h) G c] at hout
  exact hout
end Geometry
end
section
open Set Metric
namespace Geometry
local notation "V3" => (Fin 3 → ℝ)
theorem ftt :
    SimplyConnectedSpace (sphere (0 : V3) 1) ∧
      Qk (sphere (0 : V3) 1) := by
  let c : V3 ≃L[ℝ] Qh ℝ (Fin 3) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let H := PoincareMT.Proofs.M02.Topology.b8J c
  let : SimplyConnectedSpace (sphere (0 : Qh ℝ (Fin 3)) 1) :=
    PoincareMT.Proofs.M02.c2N (by simp)
  let : Qk (sphere (0 : Qh ℝ (Fin 3)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (H := Qh ℝ (Fin 2))
      (M := sphere (0 : Qh ℝ (Fin 3)) 1)
  exact ⟨H.toHomotopyEquiv.simplyConnectedSpace,
    H.isOpenEmbedding.locallyPathConnectedSpace⟩
namespace SimplicialComplex
theorem aa8W
    (K : SimplicialComplex ℝ V3) (hK : K.faces.Finite)
    {p : V3} (hp : p ∈ K.vertices) (hint : p ∈ interior K.space) :
    Nonempty ((K.aaQ {p}).space ≃ₜ sphere (0 : V3) 1) := by
  classical
  obtain ⟨lW, C, hC, hcv, hne, e, _, heb⟩ :=
    K.f8D hK hp hint (ContinuousLinearEquiv.refl ℝ V3)
  obtain ⟨_, hb, _⟩ := hC.gUs hcv hne
  let H := (e.aqz lW hC.isClosed.frontier_subset heb).trans hb
  rw [aYo]
  exact ⟨H⟩
end SimplicialComplex
end Geometry
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F]
  [FiniteDimensional ℝ F]
theorem abQM
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {Q C : Set E} (hQ : Qe Q) (hC : Qe C)
    (bNr : Convex ℝ Q) (a3t : Convex ℝ C)
    (hQ0 : (0 : E) ∈ interior Q) (hQC : Q ⊆ interior C) (oD : K.space = C)
    {ι : Type*} [Finite ι] (L : ι → E →ₗ[ℝ] ℝ)
    (hL : ∀ i, L i ≠ 0) (hrep : Q = {x | ∀ i, L i x ≤ 1})
    (nl6 : Module.finrank ℝ E = Module.finrank ℝ F) :
    c8 F
      (frontier (C ×ˢ Icc (-1 : ℝ) 1) \ interior Q ×ˢ {1})
      (frontier Q ×ˢ {(1 : ℝ)}) := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJs, _⟩, _⟩, _⟩ :=
    aa2 (by norm_num : (-1 : ℝ) < 1)
  obtain ⟨D, hD, hDs, _⟩ := K.bwJ J hK hJ
  have ad7 : D.space = C ×ˢ Icc (-1 : ℝ) 1 := by rw [hDs, oD, hJs]
  have hzero : (0 : E × ℝ) ∈ interior (C ×ˢ Icc (-1 : ℝ) 1) := by
    rw [interior_prod_eq, interior_Icc]
    exact ⟨hQC (interior_subset hQ0), by norm_num, by norm_num⟩
  let J := D.aVZ (C ×ˢ Icc (-1 : ℝ) 1)
  exact J.ac0Q
      (D.a8i _ hD) hQ hC bNr a3t hQ0 hQC
      (D.a8j (hC.isClosed.prod isClosed_Icc)
        (a3t.prod (convex_Icc _ _)) ⟨0, hzero⟩ ad7) L hL hrep nl6
end Geometry.SimplicialComplex
end
section
open Set Geometry cwG bc6
namespace bc6
private theorem kvX {i : Bool} {a x : ℝ}
    (ha : bHh i a) (hx : x ∈ uIcc 0 a) : bHh i x := by
  cases i
  · rw [uIcc_of_le ha] at hx
    exact hx.1
  · rw [uIcc_of_ge ha] at hx
    exact hx.2
end bc6
namespace Geometry
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
structure m6F (ψ : (ℝ × ℝ) → E)
    (e : E ≃L[ℝ] ((ℝ × ℝ) × ℝ)) (F : Set ((ℝ × ℝ) × ℝ))
    (p : E) (t z : ℝ) (i : Bool × Bool) : Prop where
  disk : c8 (ℝ × ℝ) (e '' (ψ '' (uIcc 0 t ×ˢ uIcc 0 z)))
    ((e '' (ψ '' aZg 0 t 0 z)) ∪ (e '' (ψ '' aZg t 0 z 0)))
  inner : c8 ℝ (e '' (ψ '' aZg 0 t 0 z))
    {e (ψ (0, z)), e (ψ (t, 0))}
  outer : c8 ℝ (e '' (ψ '' aZg t 0 z 0))
    {e (ψ (0, z)), e (ψ (t, 0))}
  vertical : c8 ℝ (e '' (ψ '' ({0} ×ˢ uIcc 0 z)))
    {e p, e (ψ (0, z))}
  horizontal : c8 ℝ (e '' (ψ '' (uIcc 0 t ×ˢ {0})))
    {e p, e (ψ (t, 0))}
  ac1Y : (e.toHomeomorph.image (ψ '' (uIcc 0 t ×ˢ uIcc 0 z))).f8
  mT6 : (e.toHomeomorph.image (ψ '' aZg 0 t 0 z)).f8
  mT5 : (e.toHomeomorph.image (ψ '' aZg t 0 z 0)).f8
  ac1Z : (e.toHomeomorph.image (ψ '' ({0} ×ˢ uIcc 0 z))).f8
  ac10 : (e.toHomeomorph.image (ψ '' (uIcc 0 t ×ˢ {0}))).f8
  dnt : e '' (ψ '' (uIcc 0 t ×ˢ uIcc 0 z)) ⊆ region F i
  rl3 : e '' (ψ '' ({0} ×ˢ uIcc 0 z)) ⊆ arc F (false, i.2)
  rl4 : e '' (ψ '' (uIcc 0 t ×ˢ {0})) ⊆ arc F (true, i.1)
  gXv : (e '' (ψ '' (uIcc 0 t ×ˢ uIcc 0 z))) ∩ graph F =
    e '' (ψ '' aZg 0 t 0 z)
  ac11 : e '' (ψ '' aZg 0 t 0 z) ⊆ arc F (false, i.2) ∪ arc F (true, i.1)
  ac12 : (e '' (ψ '' aZg t 0 z 0)) \ {e (ψ (0, z)), e (ψ (t, 0))} ⊆
    region F i \ (arc F (false, i.2) ∪ arc F (true, i.1))
theorem cjn.abPS
    {ψ : (ℝ × ℝ) → E} {F S g : Set E} {p q : E} {A : E →ₗ[ℝ] ℝ}
    {t z : ℝ} (h : cjn ψ F S g p q A t z)
    (e : E ≃L[ℝ] ((ℝ × ℝ) × ℝ)) (T : Set ((ℝ × ℝ) × ℝ))
    (fO : ∀ x : ℝ × ℝ, (e (ψ x)).1.1 = x.1)
    (hlast : ∀ x : ℝ × ℝ, (e (ψ x)).2 = x.2)
    (cW : e '' (ψ '' (uIcc 0 t ×ˢ uIcc 0 z)) ⊆ T)
    (i : Bool × Bool) (ht : bHh i.1 t) (hz : bHh i.2 z) :
    m6F ψ e T p t z i := by
  obtain ⟨hd, dXx, _, _, _⟩ := h.disk.dKG e
  obtain ⟨hu, cEn, _, _, _⟩ := h.inner.dKG e
  obtain ⟨hw, blT, _, _, _⟩ := h.outer.dKG e
  obtain ⟨hv, bY1, _, _, _⟩ := h.vertical.dKG e
  obtain ⟨hh, dZO, _, _, _⟩ := h.horizontal.dKG e
  have hF (x : ℝ × ℝ) (hx : x ∈ uIcc 0 t ×ˢ uIcc 0 z) : e (ψ x) ∈ T :=
    cW ⟨ψ x, ⟨x, hx, rfl⟩, rfl⟩
  have wD : e '' (ψ '' (uIcc 0 t ×ˢ uIcc 0 z)) ⊆ region T i := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨hF x hx, ?_, ?_⟩
    · change bHh i.1 (e (ψ x)).1.1
      rw [fO]
      exact kvX ht hx.1
    · change bHh i.2 (e (ψ x)).2
      rw [hlast]
      exact kvX hz hx.2
  have e3C : e '' (ψ '' ({0} ×ˢ uIcc 0 z)) ⊆ arc T (false, i.2) := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hxR : x ∈ uIcc 0 t ×ˢ uIcc 0 z := ⟨hx.1 ▸ left_mem_uIcc, hx.2⟩
    refine ⟨hF x hxR, (fO x).trans hx.1, ?_⟩
    change bHh i.2 (e (ψ x)).2
    rw [hlast]
    exact kvX hz hx.2
  have ac13 : e '' (ψ '' (uIcc 0 t ×ˢ {0})) ⊆ arc T (true, i.1) := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hxR : x ∈ uIcc 0 t ×ˢ uIcc 0 z := ⟨hx.1, hx.2 ▸ left_mem_uIcc⟩
    refine ⟨hF x hxR, (hlast x).trans hx.2, ?_⟩
    change bHh i.1 (e (ψ x)).1.1
    rw [fO]
    exact kvX ht hx.1
  have kS : (e '' (ψ '' (uIcc 0 t ×ˢ uIcc 0 z))) ∩ graph T =
      e '' (ψ '' aZg 0 t 0 z) := by
    apply Subset.antisymm
    · rintro _ ⟨⟨_, ⟨x, hx, rfl⟩, rfl⟩, hxg⟩
      refine ⟨ψ x, ⟨x, ?_, rfl⟩, rfl⟩
      rcases hxg.2 with amE | amE
      · exact Or.inl ⟨(fO x).symm.trans amE, hx.2⟩
      · exact Or.inr ⟨hx.1, (hlast x).symm.trans amE⟩
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      have hxR := i3J 0 t 0 z hx
      refine ⟨⟨ψ x, ⟨x, hxR, rfl⟩, rfl⟩, hF x hxR, ?_⟩
      rcases hx with hx | hx
      · exact Or.inl ((fO x).trans hx.1)
      · exact Or.inr ((hlast x).trans hx.2)
  have hwD : e '' (ψ '' aZg t 0 z 0) ⊆ e '' (ψ '' (uIcc 0 t ×ˢ uIcc 0 z)) :=
    image_mono (fun x hx => h.disk.1 (Or.inr hx))
  have huw : (e '' (ψ '' aZg 0 t 0 z)) ∩ (e '' (ψ '' aZg t 0 z 0)) =
      {e (ψ (0, z)), e (ψ (t, 0))} := by
    rw [← image_inter e.injective, h.kou, image_pair]
  refine {
    disk := by simpa only [image_union] using hd
    inner := by simpa only [image_pair] using hu
    outer := by simpa only [image_pair] using hw
    vertical := by simpa only [image_pair] using hv
    horizontal := by simpa only [image_pair] using hh
    ac1Y := dXx
    mT6 := cEn
    mT5 := blT
    ac1Z := bY1
    ac10 := dZO
    dnt := wD
    rl3 := e3C
    rl4 := ac13
    gXv := kS
    ac11 := ?_
    ac12 := ?_ }
  · intro x hx
    have j7y := kS.symm.subset hx
    exact (m7b T i).subset ⟨wD j7y.1, j7y.2⟩
  · intro x hx
    refine ⟨wD (hwD hx.1), ?_⟩
    intro aLw
    have hxg := ((m7b T i).symm.subset aLw).2
    exact hx.2 (huw.subset ⟨kS.subset ⟨hwD hx.1, hxg⟩, hx.1⟩)
end Geometry
end
section
open Set alF
namespace Polygon
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}
theorem abPU
    (P : Polygon E (n + 3)) (hP : P.vH)
    (hinj : Function.Injective P) (t : Fin (n + 3) → ℝ)
    (ht : ∀ i, t i ∈ Ioo (0 : ℝ) 1) (i : Fin (n + 3))
    (agu : P (finRotate (n + 3) i) = 0)
    (f : Bool → ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E)
    (hfzero : ∀ j, f j 0 = P.atc t (if j then finRotate (n + 3) i else i))
    {r : ℝ} (hr : 0 < r)
    (afn : ∀ j x, x ∈ box r →
      (f j x ∈ P.aT2 t (if j then finRotate (n + 3) i else i) ↔
        x.1.1 = 0 ∧ x.2 = 0 ∧ 0 ≤ x.1.2))
    (A : E →ₗ[ℝ] ℝ) (ju : ∀ j x, A (f j x) = x.1.1)
    (σ : Bool → ℝ) (bKs : σ false < 0) (a6u : 0 < σ true) :
    ∃ (k : Bool → ℝ) (L : Bool → E ≃L[ℝ] ((ℝ × ℝ) × ℝ)),
      f false 0 ≠ f true 0 ∧
      ∀ j, 0 < k j ∧ f j 0 ≠ 0 ∧
        k j = σ j / (-((f j).symm 0).1.2) ∧
        L j (f j 0) = ((0, σ j), 0) ∧
        (∀ x : (ℝ × ℝ) × ℝ,
          L j (f j x) = ((x.1.1, σ j + k j * x.1.2), x.2)) ∧
        (∀ x : (ℝ × ℝ) × ℝ,
          L j (f j x) = ((x.1.1, k j * (x.1.2 - ((f j).symm 0).1.2)), x.2)) ∧
        (∀ x : E, (L j x).1.1 = A x) ∧
        ∀ t z : ℝ, L j (f j ((t, 0), z)) = ((t, σ j), z) := by
  have hex (j : Bool) : ∃ (k : ℝ) (L : E ≃L[ℝ] ((ℝ × ℝ) × ℝ)),
      k = σ j / (-((f j).symm 0).1.2) ∧ 0 < k ∧
      L (f j 0) = ((0, σ j), 0) ∧
      (∀ x : (ℝ × ℝ) × ℝ,
        L (f j x) = ((x.1.1, k * (x.1.2 - ((f j).symm 0).1.2)), x.2)) ∧
      (∀ x : E, (L x).1.1 = A x) ∧
      ∀ t z : ℝ, L (f j ((t, 0), z)) = ((t, σ j), z) := by
    have kH :
        (P (if j then finRotate (n + 3) i else i) = 0 ∧ 0 < σ j) ∨
        (P (finRotate (n + 3) (if j then finRotate (n + 3) i else i)) = 0 ∧
          σ j < 0) := by
      cases j
      · exact Or.inr ⟨agu, bKs⟩
      · exact Or.inl ⟨agu, a6u⟩
    obtain ⟨k, L, hk, hkpos, hp, oA, hA, ahi⟩ :=
      P.ac0Z hinj t ht
        (if j then finRotate (n + 3) i else i) (f j) (hfzero j) hr (afn j)
        A (ju j) kH
    refine ⟨k, L, hk, hkpos, ?_, oA, hA, ahi⟩
    rw [hfzero j]
    exact hp
  choose k L hk hkpos hp oA hA ahi using hex
  have hmarks : f false 0 ≠ f true 0 := by
    rw [hfzero false, hfzero true]
    intro h
    have hind : i = finRotate (n + 3) i := P.gXc hP hinj t ht h
    exact P.c6i hinj i (congrArg P hind)
  have dPy (j : Bool) : σ j ≠ 0 := by
    cases j
    · exact bKs.ne
    · exact a6u.ne'
  refine ⟨k, L, hmarks, ?_⟩
  intro j
  have j8 : f j 0 ≠ 0 := by
    intro h
    have bdt := hp j
    rw [h, map_zero] at bdt
    have hzero : (0 : ℝ) = σ j :=
      congrArg (fun x : (ℝ × ℝ) × ℝ => x.1.2) bdt
    exact dPy j hzero.symm
  have afB7 : k j * (-((f j).symm 0).1.2) = σ j := by
    have h := congrArg (fun x : (ℝ × ℝ) × ℝ => x.1.2)
      ((oA j 0).symm.trans (hp j))
    change k j * (0 - ((f j).symm 0).1.2) = σ j at h
    simpa only [zero_sub] using h
  refine ⟨hkpos j, j8, hk j, hp j, ?_, oA j, hA j, ahi j⟩
  intro x
  have agG : k j * (x.1.2 - ((f j).symm 0).1.2) =
      σ j + k j * x.1.2 := by nlinarith
  rw [oA j x, agG]
end Polygon
end
section
open Set
namespace Set
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem c8.acZr
    {U s t : Set E} {a b : E} (hU : c8 ℝ U {a, b})
    (hab : a ≠ b) (hs : IsPreconnected s) (ht : IsPreconnected t)
    (has : a ∈ s) (hat : a ∈ t)
    (feO : ∃ x ∈ s, x ≠ a) (lbC : ∃ x ∈ t, x ≠ a)
    (hst : s ∩ t ⊆ {a}) : ¬ (s ⊆ U ∧ t ⊆ U) := by
  rintro ⟨hsU, htU⟩
  obtain ⟨e, _, hea, _⟩ := hU.aDH hab
  let f : U → ℝ := fun x => (e.symm x : ℝ)
  have hf : Qi f := continuous_subtype_val.comp e.symm.continuous
  have hzero (x : U) : f x = 0 ↔ (x : E) = a := by
    constructor
    · intro hx
      have hx0 : e.symm x = ⟨0, ⟨le_rfl, zero_le_one⟩⟩ := Subtype.ext hx
      have heq := congrArg (fun y : Icc (0 : ℝ) 1 => (e y : E)) hx0
      rw [e.apply_symm_apply] at heq
      exact heq.trans hea
    · intro hx
      have hxe : x = e ⟨0, ⟨le_rfl, zero_le_one⟩⟩ :=
        Subtype.ext (hx.trans hea.symm)
      simp only [f, hxe, e.symm_apply_apply]
  let fs : s → ℝ := fun x => f ⟨x, hsU x.property⟩
  let ft : t → ℝ := fun x => f ⟨x, htU x.property⟩
  have hfs : Qi fs :=
    hf.comp (continuous_subtype_val.subtype_mk fun x => hsU x.property)
  have hft : Qi ft :=
    hf.comp (continuous_subtype_val.subtype_mk fun x => htU x.property)
  let : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp hs
  let : PreconnectedSpace t := isPreconnected_iff_preconnectedSpace.mp ht
  have hs0 : (0 : ℝ) ∈ range fs :=
    ⟨⟨a, has⟩, (hzero ⟨a, hsU has⟩).mpr rfl⟩
  have ht0 : (0 : ℝ) ∈ range ft :=
    ⟨⟨a, hat⟩, (hzero ⟨a, htU hat⟩).mpr rfl⟩
  obtain ⟨x, hxs, hxa⟩ := feO
  obtain ⟨y, hyt, hya⟩ := lbC
  have hfx : 0 < fs ⟨x, hxs⟩ := lt_of_le_of_ne
    (e.symm ⟨x, hsU hxs⟩).property.1
    (fun heq => hxa ((hzero ⟨x, hsU hxs⟩).mp heq.symm))
  have hfy : 0 < ft ⟨y, hyt⟩ := lt_of_le_of_ne
    (e.symm ⟨y, htU hyt⟩).property.1
    (fun heq => hya ((hzero ⟨y, htU hyt⟩).mp heq.symm))
  let r : ℝ := min (fs ⟨x, hxs⟩) (ft ⟨y, hyt⟩) / 2
  have hr : 0 < r := half_pos (lt_min hfx hfy)
  have hrf : r ≤ fs ⟨x, hxs⟩ := by
    have := min_le_left (fs ⟨x, hxs⟩) (ft ⟨y, hyt⟩)
    dsimp only [r]
    linarith
  have hrg : r ≤ ft ⟨y, hyt⟩ := by
    have := min_le_right (fs ⟨x, hxs⟩) (ft ⟨y, hyt⟩)
    dsimp only [r]
    linarith
  obtain ⟨v, hv⟩ := (isPreconnected_range hfs).Icc_subset hs0
    (mem_range_self ⟨x, hxs⟩) ⟨hr.le, hrf⟩
  obtain ⟨w, hw⟩ := (isPreconnected_range hft).Icc_subset ht0
    (mem_range_self ⟨y, hyt⟩) ⟨hr.le, hrg⟩
  have aae : e.symm ⟨v, hsU v.property⟩ = e.symm ⟨w, htU w.property⟩ :=
    Subtype.ext (hv.trans hw.symm)
  have hvw : (v : E) = w := congrArg Subtype.val (e.symm.injective aae)
  have hva : (v : E) = a := hst ⟨v.property, hvw.symm ▸ w.property⟩
  have hv0 : fs v = 0 := (hzero ⟨v, hsU v.property⟩).mpr hva
  exact hr.ne' (hv.symm.trans hv0)
theorem q3E
    (arc d : Bool → Set E) {a b : E} (c : Bool → E)
    (aPM : ∀ i, c8 ℝ (arc i) {a, b})
    (hab : a ≠ b) (cxh : Pairwise (fun i j => arc i ∩ arc j = {a, b}))
    (hd : ∀ i, c8 ℝ (d i) {a, c i})
    (hc : ∀ i, c i ≠ a) (hcover : ∀ i, d i ⊆ ⋃ j, arc j)
    (aso : ∀ i, b ∉ d i) (hinter : d false ∩ d true = {a}) :
    ∃ i : Bool, d false ⊆ arc i ∧ d true ⊆ arc (!i) := by
  have hchoose (j : Bool) : ∃ i, d j ⊆ arc i := by
    have kO : Disjoint (d j \ {a, c j}) ({a, b} : Set E) := by
      apply disjoint_left.mpr
      intro x hx hxm
      rcases hxm with hxa | hxb
      · exact hx.2 (Or.inl hxa)
      · exact aso j (hxb ▸ hx.1)
    obtain ⟨i, hi⟩ := (hd j).bnp.eh6
      arc (fun i => (aPM i).isCompact.isClosed) (sdiff_subset.trans (hcover j))
      (fun i k hik => (cxh hik).subset) kO
    exact ⟨i, by rwa [(hd j).closure_sdiff] at hi⟩
  obtain ⟨i, hi⟩ := hchoose false
  obtain ⟨j, hj⟩ := hchoose true
  have hij : i ≠ j := by
    intro heq
    subst j
    exact (aPM i).acZr hab
      (hd false).isConnected.isPreconnected (hd true).isConnected.isPreconnected
      ((hd false).1 (Or.inl rfl)) ((hd true).1 (Or.inl rfl))
      ⟨c false, (hd false).1 (Or.inr rfl), hc false⟩
      ⟨c true, (hd true).1 (Or.inr rfl), hc true⟩ hinter.subset ⟨hi, hj⟩
  have ilw : j = !i := by
    cases i <;> cases j
    · exact (hij rfl).elim
    · rfl
    · rfl
    · exact (hij rfl).elim
  exact ⟨i, hi, ilw ▸ hj⟩
end Set
end
section
open Set Geometry
namespace Set
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem c8.fwb
    {f : ℝ → E} {a b α β : ℝ} {d : Set E}
    (hd : c8 ℝ d {f α, f β})
    (hf : fF f (Icc a b)) (hi : InjOn f (Icc a b))
    (hαβ : α < β) (hsub : Icc α β ⊆ Icc a b)
    (hds : d ⊆ f '' Icc a b) : d = f '' Icc α β := by
  obtain ⟨e, _, heval⟩ := hf.akI hi
  let g : d → ℝ := fun x => (e.symm ⟨x, hds x.property⟩ : ℝ)
  have hg : Qi g := continuous_subtype_val.comp
    (e.symm.continuous.comp (continuous_subtype_val.subtype_mk fun x => hds x.property))
  let : ConnectedSpace d := isConnected_iff_connectedSpace.mp hd.isConnected
  have jU (t : ℝ) (ht : t ∈ Icc a b) (hft : f t ∈ d) : t ∈ range g := by
    refine ⟨⟨f t, hft⟩, ?_⟩
    have heq : (⟨f t, hds hft⟩ : f '' Icc a b) = e ⟨t, ht⟩ :=
      Subtype.ext (heval ⟨t, ht⟩).symm
    change (e.symm ⟨f t, hds hft⟩ : ℝ) = t
    rw [heq, e.symm_apply_apply]
  have hα : α ∈ Icc a b := hsub ⟨le_rfl, hαβ.le⟩
  have hβ : β ∈ Icc a b := hsub ⟨hαβ.le, le_rfl⟩
  have aAb : Icc α β ⊆ range g :=
    (isPreconnected_range hg).Icc_subset
      (jU α hα (hd.1 (by simp))) (jU β hβ (hd.1 (by simp)))
  have himage : f '' Icc α β ⊆ d := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨x, hx⟩ := aAb ht
    have heq : e.symm ⟨x, hds x.property⟩ = ⟨t, hsub ht⟩ := Subtype.ext hx
    have hxt := congrArg (fun u : Icc a b => (e u : E)) heq
    rw [e.apply_symm_apply, heval] at hxt
    exact hxt ▸ x.property
  have hball : c8 ℝ (f '' Icc α β) {f α, f β} := by
    simpa only [image_pair] using
      (aa2 hαβ).aqT hf hsub hi
  have j6 : f α ≠ f β := fun h => hαβ.ne (hi hα hβ h)
  exact (hball.ftW hd himage j6).symm
theorem c8.rMj
    {s d₀ d₁ : Set E} {a b c₀ c₁ : E}
    (hs : c8 ℝ s {a, b})
    (hd₀ : c8 ℝ d₀ {a, c₀})
    (hd₁ : c8 ℝ d₁ {c₁, b})
    (h₀s : d₀ ⊆ s) (h₁s : d₁ ⊆ s)
    (hab : a ≠ b) (hac : a ≠ c₀) (hcb : c₁ ≠ b)
    (hdis : Disjoint d₀ d₁) :
    ∃ m : Set E, c8 ℝ m {c₀, c₁} ∧ c₀ ≠ c₁ ∧
      m ∪ (d₀ ∪ d₁) = s ∧ m ∩ d₀ = {c₀} ∧ m ∩ d₁ = {c₁} := by
  obtain ⟨e, he, hea, heb⟩ := hs.aDH hab
  obtain ⟨f, hf, heval⟩ := he
  have hi : InjOn f (Icc (0 : ℝ) 1) := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (e.injective (Subtype.ext
      ((heval ⟨x, hx⟩).trans (hxy.trans (heval ⟨y, hy⟩).symm))))
  have hfs : f '' Icc (0 : ℝ) 1 = s := by
    apply Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      exact heval ⟨t, ht⟩ ▸ (e ⟨t, ht⟩).property
    · intro x hx
      refine ⟨e.symm ⟨x, hx⟩, (e.symm ⟨x, hx⟩).property, ?_⟩
      exact (heval _).symm.trans (congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩))
  have hf0 : f 0 = a := (heval ⟨0, ⟨le_rfl, zero_le_one⟩⟩).symm.trans hea
  have hf1 : f 1 = b := (heval ⟨1, ⟨zero_le_one, le_rfl⟩⟩).symm.trans heb
  have hc₀ : c₀ ∈ s := h₀s (hd₀.1 (by simp))
  have hc₁ : c₁ ∈ s := h₁s (hd₁.1 (by simp))
  let α : ℝ := e.symm ⟨c₀, hc₀⟩
  let β : ℝ := e.symm ⟨c₁, hc₁⟩
  have hα : α ∈ Icc (0 : ℝ) 1 := (e.symm ⟨c₀, hc₀⟩).property
  have hβ : β ∈ Icc (0 : ℝ) 1 := (e.symm ⟨c₁, hc₁⟩).property
  have hfα : f α = c₀ :=
    (heval _).symm.trans (congrArg Subtype.val (e.apply_symm_apply ⟨c₀, hc₀⟩))
  have hfβ : f β = c₁ :=
    (heval _).symm.trans (congrArg Subtype.val (e.apply_symm_apply ⟨c₁, hc₁⟩))
  have h0α : 0 < α := by
    by_contra h
    have hα0 : α = 0 := le_antisymm (le_of_not_gt h) hα.1
    exact hac (hf0.symm.trans (hα0 ▸ hfα))
  have hβ1 : β < 1 := by
    by_contra h
    have e8T : β = 1 := le_antisymm hβ.2 (le_of_not_gt h)
    exact hcb (hfβ.symm.trans (e8T.symm ▸ hf1))
  have hleft : d₀ = f '' Icc 0 α := by
    have hp : c8 ℝ d₀ {f 0, f α} := by rwa [hf0, hfα]
    exact hp.fwb hf hi h0α
      (fun _ hx => ⟨hx.1, hx.2.trans hα.2⟩) (h₀s.trans hfs.symm.subset)
  have hright : d₁ = f '' Icc β 1 := by
    have hp : c8 ℝ d₁ {f β, f 1} := by rwa [hfβ, hf1]
    exact hp.fwb hf hi hβ1
      (fun _ hx => ⟨hβ.1.trans hx.1, hx.2⟩) (h₁s.trans hfs.symm.subset)
  have hαβ : α < β := by
    by_contra h
    have hβd₀ : f β ∈ d₀ := hleft.symm ▸
      (show f β ∈ f '' Icc 0 α from ⟨β, ⟨hβ.1, le_of_not_gt h⟩, rfl⟩)
    exact disjoint_left.mp hdis hβd₀
      (hfβ.symm ▸ hd₁.1 (show c₁ ∈ ({c₁, b} : Set E) from Or.inl rfl))
  have hm : Icc α β ⊆ Icc (0 : ℝ) 1 :=
    fun _ hx => ⟨hα.1.trans hx.1, hx.2.trans hβ.2⟩
  have hball : c8 ℝ (f '' Icc α β) {c₀, c₁} := by
    simpa only [image_pair, hfα, hfβ] using
      (aa2 hαβ).aqT hf hm hi
  have hcc : c₀ ≠ c₁ := by
    intro h
    exact hαβ.ne (hi hα hβ (hfα.trans (h.trans hfβ.symm)))
  refine ⟨f '' Icc α β, hball, hcc, ?_, ?_, ?_⟩
  · have hcover : Icc α β ∪ (Icc 0 α ∪ Icc β 1) = Icc (0 : ℝ) 1 := by
      ext t
      constructor
      · rintro (ht | ht | ht)
        · exact hm ht
        · exact ⟨ht.1, ht.2.trans hα.2⟩
        · exact ⟨hβ.1.trans ht.1, ht.2⟩
      · intro ht
        by_cases hta : t ≤ α
        · exact Or.inr (Or.inl ⟨ht.1, hta⟩)
        by_cases hbt : β ≤ t
        · exact Or.inr (Or.inr ⟨hbt, ht.2⟩)
        exact Or.inl ⟨(le_of_not_ge hta), le_of_not_ge hbt⟩
    rw [hleft, hright, ← image_union, ← image_union, hcover, hfs]
  · have ahM : Icc α β ∩ Icc 0 α = ({α} : Set ℝ) := by
      ext t
      constructor
      · intro ht
        exact le_antisymm ht.2.2 ht.1.1
      · rintro rfl
        exact ⟨⟨le_rfl, hαβ.le⟩, ⟨hα.1, le_rfl⟩⟩
    have hinter : f '' (Icc α β ∩ Icc 0 α) = f '' Icc α β ∩ f '' Icc 0 α :=
      image_inter_on fun x hx y hy hxy => hi ⟨hx.1, hx.2.trans hα.2⟩ (hm hy) hxy
    rw [hleft, ← hinter, ahM, image_singleton, hfα]
  · have ahM : Icc α β ∩ Icc β 1 = ({β} : Set ℝ) := by
      ext t
      constructor
      · intro ht
        exact le_antisymm ht.1.2 ht.2.1
      · rintro rfl
        exact ⟨⟨hαβ.le, le_rfl⟩, ⟨le_rfl, hβ.2⟩⟩
    have hinter : f '' (Icc α β ∩ Icc β 1) = f '' Icc α β ∩ f '' Icc β 1 :=
      image_inter_on fun x hx y hy hxy => hi ⟨hβ.1.trans hx.1, hx.2⟩ (hm hy) hxy
    rw [hright, ← hinter, ahM, image_singleton, hfβ]
end Set
end
section
open Set Geometry aoI
namespace Set
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem c8.acZs
    {d b : Set E} (hd : c8 (ℝ × ℝ) d b)
    {f : E → ℝ} (hf : fF f b)
    (q : b) (hzero : f q = 0) (hpos : ∀ x ∈ b, x ≠ q → 0 < f x) :
    ∃ η : ℝ, 0 < η ∧ ∀ c ∈ Ioo 0 η,
      c8 ℝ (b ∩ {x | f x ≤ c}) (b ∩ {x | f x = c}) ∧
      c8 ℝ (b ∩ {x | c ≤ f x}) (b ∩ {x | f x = c}) := by
  have hz : ((0, 0) : ℝ × ℝ) ∈ frontier base := by
    rw [cVA]
    norm_num [avx]
  obtain ⟨e, he, heb, heq⟩ :=
    hd.rI7 bNf q ⟨(0, 0), hz⟩
  have hcopy := hf
  obtain ⟨J, hJ, hJb, _⟩ := hcopy
  let eb := e.aqz hd.1 d0X.isClosed.frontier_subset heb
  have g0D : eb.f8 :=
    he.aqz hd.1 d0X.isClosed.frontier_subset heb J hJ hJb
  have heq' : eb q = ⟨(0, 0), hz⟩ := by
    apply Subtype.ext
    change (e ⟨q, hd.1 q.property⟩ : ℝ × ℝ) = (0, 0)
    exact congrArg (fun y : base => (y : ℝ × ℝ)) heq
  obtain ⟨g, hg, ag6⟩ := g0D.symm
  have aQG : MapsTo g (frontier base) b := fun x hx =>
    ag6 ⟨x, hx⟩ ▸ (eb.symm ⟨x, hx⟩).property
  have hginj : InjOn g (frontier base) := by
    intro x hx y hy hxy
    have h : eb.symm ⟨x, hx⟩ = eb.symm ⟨y, hy⟩ := by
      apply Subtype.ext
      simpa only [ag6] using hxy
    exact congrArg Subtype.val (eb.symm.injective h)
  have aLD : g (0, 0) = q := by
    rw [← ag6 ⟨(0, 0), hz⟩, ← heq', eb.symm_apply_apply]
  have hfg : fF (f ∘ g) (frontier base) := hf.comp hg aQG
  have acZL : (f ∘ g) (0, 0) = 0 := by
    change f (g (0, 0)) = 0
    rw [aLD, hzero]
  have acZM (p : ℝ × ℝ) (hp : p ∈ frontier base) (hp0 : p ≠ (0, 0)) :
      0 < (f ∘ g) p :=
    hpos _ (aQG hp) (fun h => hp0 (hginj hp hz (h.trans aLD.symm)))
  obtain ⟨η, hη, ao2⟩ := acY2 hfg acZL acZM
  have yI := g0D
  obtain ⟨k, _, aCY⟩ := yI
  have a29 (x : E) (hx : x ∈ b) : k x ∈ frontier base :=
    aCY ⟨x, hx⟩ ▸ (eb ⟨x, hx⟩).property
  have hgk (x : E) (hx : x ∈ b) : g (k x) = x := by
    rw [← aCY ⟨x, hx⟩, ← ag6 (eb ⟨x, hx⟩), eb.symm_apply_apply]
  have hpre (P : ℝ → Prop) :
      b ∩ k ⁻¹' (frontier base ∩ {p | P ((f ∘ g) p)}) = b ∩ {x | P (f x)} := by
    ext x
    constructor
    · intro hx
      refine ⟨hx.1, ?_⟩
      have h : P (f (g (k x))) := hx.2.2
      rwa [hgk x hx.1] at h
    · intro hx
      refine ⟨hx.1, a29 x hx.1, ?_⟩
      change P (f (g (k x)))
      rw [hgk x hx.1]
      exact hx.2
  refine ⟨η, hη, fun c hc => ?_⟩
  obtain ⟨hlo, hhi⟩ := ao2 c hc
  have hlo' := g0D.dHT hlo inter_subset_left aCY
  have bZX := g0D.dHT hhi inter_subset_left aCY
  rw [hpre (fun r => r ≤ c), hpre (fun r => r = c)] at hlo'
  rw [hpre (fun r => c ≤ r), hpre (fun r => r = c)] at bZX
  exact ⟨hlo', bZX⟩
end Set
end
section
open Set Geometry
namespace aoI
theorem acZN :
    c8 ℝ (frontier base ∩ {p | 1 ≤ aK6 p})
      (frontier base ∩ {p | aK6 p = 1}) := by
  obtain ⟨p, hp, hph⟩ := gfo
    (show (1 / 2 : ℝ) ∈ Ioo 0 2 from by constructor <;> norm_num)
  obtain ⟨q, hq, hqh⟩ := gfo
    (show (1 : ℝ) ∈ Ioo 0 2 from by constructor <;> norm_num)
  let A := aK6.toAffineMap - AffineMap.const ℝ (ℝ × ℝ) 1
  have hneg : ∃ p ∈ interior base, A p < 0 := by
    refine ⟨p, hp, ?_⟩
    change aK6 p - 1 < 0
    change aK6 p = 1 / 2 at hph
    linarith
  have adH : ∃ q ∈ interior base, A q = 0 :=
    ⟨q, hq, sub_eq_zero.mpr hqh⟩
  have hcopy := bNf
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, oD, _⟩, _⟩, _⟩ := hcopy
  have hcv : Convex ℝ base := by rw [bD3]; exact convex_convexHull ℝ _
  have h := K.ciR (F := ℝ) hK d0X
    hcv oD A hneg adH (by simp)
  have hcap : {p : ℝ × ℝ | 0 ≤ A p} = {p | 1 ≤ aK6 p} := by
    ext p
    change 0 ≤ aK6 p - 1 ↔ 1 ≤ aK6 p
    exact sub_nonneg
  have lW : {p : ℝ × ℝ | A p = 0} = {p | aK6 p = 1} := by
    ext p
    exact sub_eq_zero
  rwa [hcap, lW] at h
end aoI
namespace Set
open aoI
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem c8.aaE5 {a b q : Set E}
    (ha : c8 ℝ a q) (hb : c8 ℝ b q)
    (hinter : a ∩ b = q) :
    ∃ H : (a ∪ b : Set E) ≃ₜ frontier base, H.f8 := by
  let U := frontier base ∩ {p | 1 ≤ aK6 p}
  let D := frontier base ∩ {p | aK6 p ≤ 1}
  let Q := frontier base ∩ {p | aK6 p = 1}
  have hU : c8 ℝ U Q := acZN
  have hD : c8 ℝ D Q := rIO
    (show (1 : ℝ) ∈ Ioo 0 2 from by constructor <;> norm_num)
  have hUD : U ∩ D = Q := by
    ext p
    change ((p ∈ frontier base ∧ 1 ≤ aK6 p) ∧
      p ∈ frontier base ∧ aK6 p ≤ 1) ↔ p ∈ frontier base ∧ aK6 p = 1
    exact ⟨fun h => ⟨h.1.1, le_antisymm h.2.2 h.1.2⟩,
      fun h => ⟨⟨h.1, h.2.ge⟩, ⟨h.1, h.2.le⟩⟩⟩
  have hcover : U ∪ D = frontier base := by
    ext p
    change (p ∈ frontier base ∧ 1 ≤ aK6 p) ∨
      (p ∈ frontier base ∧ aK6 p ≤ 1) ↔ p ∈ frontier base
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hp
      rcases le_total 1 (aK6 p) with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
  obtain ⟨e, he, heq⟩ := hb.buh hD
  obtain ⟨H, hH, _⟩ := ha.dgR hU hinter hUD e he heq
  exact ⟨(Homeomorph.setCongr (rfl : a ∪ b = a ∪ b)).trans
    (H.trans (Homeomorph.setCongr hcover)), hH.setCongr rfl hcover⟩
end Set
end
section
open Set Geometry
namespace Set
variable {X : Type*} [Qa X] [Qc ℝ X]
  [FiniteDimensional ℝ X]
theorem c8.acSs
    {B s C b c d e q : Set X}
    (hB : c8 ((ℝ × ℝ) × ℝ) B (c ∪ d))
    (hs : c8 ((ℝ × ℝ) × ℝ) s (b ∪ d))
    (hC : c8 ((ℝ × ℝ) × ℝ) C (b ∪ e))
    (hb : c8 (ℝ × ℝ) b q)
    (hd : c8 (ℝ × ℝ) d q)
    (he : c8 (ℝ × ℝ) e q)
    (hbd : b ∩ d = q) (hbe : b ∩ e = q) (hsC : s ∩ C = b)
    (hsB : s ⊆ B) (hCB : C ⊆ B) (hPc : (s ∪ C) ∩ c ⊆ e)
    (hint : ∀ x : B, (x : X) ∈ (s ∪ C) \ e →
      x ∈ interior ((Subtype.val : B → X) ⁻¹' (s ∪ C))) :
    c8 ((ℝ × ℝ) × ℝ) (closure (B \ s)) (b ∪ c) := by
  let P := s ∪ C
  let R := closure (B \ P)
  have hPB : P ⊆ B := union_subset hsB hCB
  have hRB : R ⊆ B := closure_minimal sdiff_subset hB.isCompact.isClosed
  have hR : Qe R := hB.isCompact.of_isClosed_subset isClosed_closure hRB
  have oL : P ∪ R = B := by
    apply Subset.antisymm (union_subset hPB hRB)
    intro x hx
    by_cases hxP : x ∈ P
    · exact Or.inl hxP
    · exact Or.inr (subset_closure ⟨hx, hxP⟩)
  have hPR : P ∩ R ⊆ e := by
    rintro x ⟨hxP, hxR⟩
    by_contra hxe
    let z : B := ⟨x, hPB hxP⟩
    have hzint := hint z ⟨hxP, hxe⟩
    have bxJ : z ∈ closure ((Subtype.val : B → X) ⁻¹' (B \ P)) := by
      rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,
        image_preimage_eq_of_subset (by simp)]
      exact hxR
    obtain ⟨y, hyP, aoF⟩ := mem_closure_iff.mp bxJ
      (interior ((Subtype.val : B → X) ⁻¹' P)) isOpen_interior hzint
    have e1J : y ∈ (Subtype.val : B → X) ⁻¹' P := interior_subset hyP
    exact aoF.2 e1J
  obtain ⟨H, hH, hHe, hHd, _⟩ := hs.acSt hC hb hd he
    hbd hbe hsC
  have hfix (x : P) (hxR : (x : X) ∈ R) : (H x : X) = x :=
    hHe ⟨x, hPR ⟨x.property, hxR⟩⟩
  have hcopy := hB
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKB, _⟩, _⟩, _⟩ := hcopy
  obtain ⟨G, hG, hGP, hGR⟩ := H.acSu hH hR
    subset_union_right hfix K hK (hKB.trans oL.symm)
  have bmz : c ⊆ P ∪ R := fun _ hx => oL.symm.subset (hB.1 (Or.inl hx))
  have hGc (x : c) : (G ⟨x, bmz x.property⟩ : X) = x := by
    by_cases hxP : (x : X) ∈ P
    · exact (hGP ⟨x, hxP⟩).trans (hHe ⟨x, hPc ⟨hxP, x.property⟩⟩)
    · exact hGR ⟨x, (bmz x.property).resolve_left hxP⟩
  have bW4 : c ⊆ C ∪ R := by
    intro x hx
    have hval : (G ⟨x, bmz hx⟩ : X) = x := hGc ⟨x, hx⟩
    exact hval ▸ (G ⟨x, bmz hx⟩).property
  have acSv (x : (P ∪ R : Set X)) : (x : X) ∈ c ↔ (G x : X) ∈ c := by
    constructor
    · intro hx
      exact (hGc ⟨x, hx⟩).symm ▸ hx
    · intro hx
      have heq : G ⟨G x, bmz hx⟩ = G x := Subtype.ext (hGc ⟨G x, hx⟩)
      exact congrArg Subtype.val (G.injective heq) ▸ hx
  have hdiff (x : (P ∪ R : Set X)) : (x : X) ∈ d ↔ (G x : X) ∈ b := by
    constructor
    · intro hx
      have hxP : (x : X) ∈ P := Or.inl (hs.1 (Or.inr hx))
      rw [hGP ⟨x, hxP⟩]
      exact (hHd ⟨x, hxP⟩).mp hx
    · intro hx
      let y : C := ⟨G x, hC.1 (Or.inl hx)⟩
      let z : P := H.symm y
      have hz : (H z : X) = (G x : X) := congrArg Subtype.val (H.apply_symm_apply y)
      have hGz : G ⟨z, Or.inl z.property⟩ = G x := Subtype.ext ((hGP z).trans hz)
      have hzx : (z : X) = x := congrArg Subtype.val (G.injective hGz)
      exact hzx ▸ (hHd z).mpr (hz.symm ▸ hx)
  have hball : c8 ((ℝ × ℝ) × ℝ) (C ∪ R) (b ∪ c) := by
    have hB' : c8 ((ℝ × ℝ) × ℝ) (P ∪ R) (c ∪ d) := oL.symm ▸ hB
    apply hB'.bnm
      (union_subset (fun _ hx => Or.inl (hC.1 (Or.inl hx))) bW4) G.symm hG.symm
    intro y
    have hc' := acSv (G.symm y)
    have hd' := hdiff (G.symm y)
    have hGy : (G (G.symm y) : X) = y := congrArg Subtype.val (G.apply_symm_apply y)
    change (G.symm y : X) ∈ c ↔ (G (G.symm y) : X) ∈ c at hc'
    change (G.symm y : X) ∈ d ↔ (G (G.symm y) : X) ∈ b at hd'
    rw [hGy] at hc' hd'
    change ((y : X) ∈ b ∨ (y : X) ∈ c) ↔
      ((G.symm y : X) ∈ c ∨ (G.symm y : X) ∈ d)
    tauto
  have htarget : C ∪ R = closure (B \ s) := by
    apply Subset.antisymm
    · apply union_subset
      · have aBf : C \ b ⊆ B \ s := by
          rintro x ⟨hxC, hxb⟩
          exact ⟨hCB hxC, fun hxs => hxb (hsC.subset ⟨hxs, hxC⟩)⟩
        calc
          C = closure (C \ b) :=
            (hC.kfP subset_union_left).symm
          _ ⊆ closure (B \ s) := closure_mono aBf
      · exact closure_mono (sdiff_subset_sdiff_right subset_union_left)
    · apply closure_minimal _ (hC.isCompact.isClosed.union isClosed_closure)
      rintro x ⟨hxB, hxs⟩
      by_cases hxC : x ∈ C
      · exact Or.inl hxC
      · exact Or.inr (subset_closure ⟨hxB, fun hxP => hxP.elim hxs hxC⟩)
  exact htarget ▸ hball
end Set
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem acTd (K : SimplicialComplex ℝ E)
    (A : E →ᵃ[ℝ] ℝ) {q : E} (hqK : q ∈ K.vertices) (hAq : A q = 0)
    {β : ℝ} (hβ : 0 < β)
    (hreg : ∀ z ∈ K.vertices, z ≠ q → A z < 0 ∨ β < A z)
    {s : Finset E} (hs : s ∈ K.faces) (hsc : s.card = 3)
    (hnontriv : ∃ x ∈ convexHull ℝ (s : Set E) ∩ {x | A x = 0}, x ≠ q) :
    ∃ (S : Set (E × ℝ)) (T : Set E) (H : S ≃ₜ T), H.f8 ∧
      ((q ∉ s ∧ T = convexHull ℝ (s : Set E) ∩ {x | A x ∈ Icc 0 β}) ∨
        ∃ u v : E, (s : Set E) = insert q {u, v} ∧ A u < 0 ∧ β < A v ∧
          q ≠ A.aHA u v ∧ S = aKz.cdE q (A.aHA u v) β ∧
          T = convexHull ℝ (insert q ({A.aHA u v,
            A.as1 (A.aHA u v) v β} : Set E)) ∧
          ∀ p : S, (H p : E) = (p : E × ℝ).1 +
            (p : E × ℝ).2 • A.bBC (A.aHA u v) v) ∧
      ((q ∉ s ∧ S = (convexHull ℝ (s : Set E) ∩ {x | A x = 0}) ×ˢ Icc 0 β) ∨
        ∃ w : E, q ∈ s ∧ q ≠ w ∧ w ∈ convexHull ℝ ((s : Set E) \ {q}) ∧
          (convexHull ℝ (s : Set E) ∩ {x | A x = 0} = segment ℝ q w) ∧
          S = aKz.cdE q w β) ∧
      (S ⊆ (convexHull ℝ (s : Set E) ∩ {x | A x = 0}) ×ˢ Icc 0 β) ∧
      (∀ x ∈ convexHull ℝ (s : Set E) ∩ {x | A x = 0}, (x, (0 : ℝ)) ∈ S) ∧
      (∀ p ∈ S, ∀ t ∈ Icc 0 p.2, (p.1, t) ∈ S) ∧
      (T ⊆ convexHull ℝ (s : Set E)) ∧
      (∀ p, A (H p) = (p : E × ℝ).2) ∧
      (∀ p : S, (p : E × ℝ).2 = 0 → (H p : E) = (p : E × ℝ).1) ∧
      (∀ p : S, (p : E × ℝ).1 = q → (p : E × ℝ).2 = 0) ∧
      (∀ e : Finset E, e.card = 2 → e ⊆ s → ∀ p : S,
        (p : E × ℝ).1 ∈ convexHull ℝ (e : Set E) ↔
          (H p : E) ∈ convexHull ℝ (e : Set E)) ∧
      ∀ x ∈ convexHull ℝ (s : Set E) ∩ {x | A x = 0}, x ≠ q →
        ∃ t : ℝ, 0 < t ∧ (x, t) ∈ S := by
  classical
  have agu (z : E) (hz : z ∈ s) : z ∈ K.vertices :=
    K.down_closed hs (Finset.singleton_subset_iff.mpr hz) (Finset.singleton_nonempty z)
  by_cases hqs : q ∈ s
  · have hnezero (z : E) (hz : z ∈ s) (hzq : z ≠ q) : A z ≠ 0 := by
      rcases hreg z (agu z hz) hzq with h | h
      · exact h.ne
      · exact (hβ.trans h).ne'
    obtain ⟨u, v, ae0, hu, hv⟩ :=
      A.acTe hsc hqs hAq hnezero hnontriv
    have b0n : u ∈ s := by rw [ae0]; simp
    have bE0 : v ∈ s := by rw [ae0]; simp
    have hqu : q ≠ u := by intro h; exact hu.ne (h.symm ▸ hAq)
    have hqv : q ≠ v := by intro h; exact hv.ne' (h.symm ▸ hAq)
    have huv : u ≠ v := by intro h; exact hu.not_gt (h.symm ▸ hv)
    have hβv : β < A v := (hreg v (agu v bE0) hqv.symm).resolve_left hv.not_gt
    have hvec : Function.Injective ![q, u, v] := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    have hrange : range ![q, u, v] ⊆ (s : Set E) := by
      rintro z ⟨i, rfl⟩
      fin_cases i
      · exact hqs
      · exact b0n
      · exact bE0
    have hind : AffineIndependent ℝ ![q, u, v] :=
      ((K.indep hs).mono hrange).of_set_of_injective hvec
    obtain ⟨H, hH, oA, ju, acR, hsub, adi, u6⟩ :=
      A.acTf hind hAq hu hv hβ hβv
    let w := A.aHA u v
    have kva : A.aJR ({u, v} : Finset E) := ⟨u, v, hu, hv, by simp⟩
    have hef : ({u, v} : Finset E) ∈ K.faces :=
      K.down_closed hs (by rw [ae0]; simp) (by simp)
    have hsw : A.bum {u, v} kva = w :=
      A.gfd kva hu hv (by simp)
    have hqw : q ≠ w := by
      apply Ne.symm
      rw [← hsw]
      exact K.i4D A hef kva hqK
    have hset : (s : Set E) = insert q {u, v} := by rw [ae0]; simp
    have hsec : convexHull ℝ (s : Set E) ∩ {x | A x = 0} = segment ℝ q w := by
      rw [hset]
      exact adi
    refine ⟨aKz.cdE q w β, _, H, hH, ?_, ?_, ?_, ?_, ?_, ?_,
      ju, acR, ?_, ?_, ?_⟩
    · exact Or.inr ⟨u, v, hset, hu, hβv, hqw, rfl, rfl, oA⟩
    · refine Or.inr ⟨w, hqs, hqw, ?_, hsec, rfl⟩
      have bM5 : s.erase q = {u, v} := by
        rw [ae0]
        simp [hqu, hqv]
      rw [← Finset.coe_erase, bM5, ← hsw]
      exact (A.dix {u, v} kva).1
    · intro p hp
      have h := aKz.rIu hβ hp
      exact ⟨hsec.symm ▸ h.1, h.2⟩
    · intro x hx
      exact (aKz.rIv hβ).mpr (hsec ▸ hx)
    · intro p hp t ht
      obtain ⟨a, ha, hbase, htop⟩ := (aKz.e5T hβ).mp hp
      exact (aKz.e5T hβ).mpr
        ⟨a, ha, hbase, ht.1, ht.2.trans htop.2⟩
    · rw [hset]
      exact hsub
    · intro p hpq
      have anH : (p : E × ℝ) = (q, (p : E × ℝ).2) := Prod.ext hpq rfl
      exact (aKz.rIw hqw hβ).mp (anH ▸ p.property)
    · intro e he hes p
      rw [ae0] at hes
      exact u6 e he hes p
    · intro x hx hxq
      have aPP : x ∈ segment ℝ q w := hsec ▸ hx
      rw [segment_eq_image_lineMap] at aPP
      obtain ⟨a, ha, hax⟩ := aPP
      have ha0 : a ≠ 0 := by
        intro hazero
        apply hxq
        simpa only [hazero, AffineMap.lineMap_apply_zero] using hax.symm
      have hapos : 0 < a := lt_of_le_of_ne ha.1 ha0.symm
      exact ⟨β * a, mul_pos hβ hapos, (aKz.e5T hβ).mpr
        ⟨a, ha, hax.symm, mul_nonneg hβ.le ha.1, le_rfl⟩⟩
  · have hlocal (z : E) (hz : z ∈ s) : A z < 0 ∨ β < A z :=
      hreg z (agu z hz) (fun h => hqs (h ▸ hz))
    have nZ : (convexHull ℝ (s : Set E) ∩ {x | A x ∈ Icc 0 β}).Nonempty := by
      obtain ⟨x, hx, _⟩ := hnontriv
      exact ⟨x, hx.1, by change A x ∈ Icc 0 β; rw [hx.2]; exact ⟨le_rfl, hβ.le⟩⟩
    obtain ⟨H, hH, ju, acR, u6⟩ :=
      A.acTg (K.indep hs) hsc hβ hlocal nZ
    refine ⟨_, _, H, hH, Or.inl ⟨hqs, rfl⟩, Or.inl ⟨hqs, rfl⟩, Subset.rfl, ?_, ?_,
      inter_subset_left,
      ju, ?_, ?_, u6, ?_⟩
    · intro x hx
      exact ⟨hx, le_rfl, hβ.le⟩
    · intro p hp t ht
      exact ⟨hp.1, ht.1, ht.2.trans hp.2.2⟩
    · intro p hp
      have a5m : p = ⟨((p : E × ℝ).1, 0), p.property.1, le_rfl, hβ.le⟩ :=
        Subtype.ext (Prod.ext rfl hp)
      rw [a5m]
      exact acR _ p.property.1
    · intro p hpq
      have hqmem : q ∈ convexHull ℝ (s : Set E) := hpq ▸ p.property.1.1
      exact (hqs ((K.vertex_mem_convexHull_iff hqK hs).mp hqmem)).elim
    · intro x hx _
      exact ⟨β, hβ, hx, hβ.le, le_rfl⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry alF cwG
namespace Homeomorph
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem f8.abHn
    {S P surface : Set E} {D : Set ((ℝ × ℝ) × ℝ)}
    {H : frontier S ≃ₜ frontier D} (hH : H.f8)
    (hS : Qe S) (b3H : Convex ℝ S) (bSS : (0 : E) ∈ interior S)
    (brQ : Convex ℝ D) (asP : (0 : (ℝ × ℝ) × ℝ) ∈ interior D)
    (hdim : Module.finrank ℝ E = 3) (A : E →ₗ[ℝ] ℝ)
    (hpos : ∀ x : frontier S, 0 ≤ A x ↔ 0 ≤ (H x : (ℝ × ℝ) × ℝ).1.1)
    (hneg : ∀ x : frontier S, A x ≤ 0 ↔ (H x : (ℝ × ℝ) × ℝ).1.1 ≤ 0)
    (hPS : P ⊆ frontier S) (bIh : P.Nonempty)
    (adH : ∀ x : frontier S, (x : E) ∈ P ↔ (H x : (ℝ × ℝ) × ℝ).2 = 0)
    (ψ : Bool → (ℝ × ℝ) → E) (r : Bool → ℝ) (hr : ∀ j, 0 < r j)
    (p : Bool → E) (L : Bool → E ≃L[ℝ] ((ℝ × ℝ) × ℝ))
    (afR : ∀ (j : Bool) (i : Bool × Bool),
      cjn (ψ j) (frontier S) surface
        (frontier S ∩ (surface ∪ {x | A x = 0})) (p j) (p (!j)) A
        (if i.1 then -r j else r j) (if i.2 then -r j else r j))
    (hHL : ∀ (j : Bool) (i : Bool × Bool) (x : frontier S),
      (x : E) ∈ ψ j '' c5P (r j) i → (H x : (ℝ × ℝ) × ℝ) = L j x)
    (cow : ∀ j x, (L j x).1.1 = A x)
    (f : Bool → ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E) (a : Bool → E)
    (hfzero : ∀ j, f j 0 = a j) (hp : ∀ j, p j ∈ frontier S)
    (ρ : Bool → ℝ) (hρ : ∀ j, 1 < ρ j) (hpa : ∀ j, p j = ρ j • a j)
    (O : Bool → Set E) (hO : ∀ j, IsOpen (O j)) (hpO : ∀ j, p j ∈ O j)
    (hOP : ∀ j, frontier S ∩ O j ⊆ ψ j '' base (r j))
    (σ : Bool → ℝ) (ahi : ∀ j t z, L j (f j ((t, 0), z)) = ((t, σ j), z))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (T : SimplicialComplex ℝ ((ℝ × ℝ) × ℝ)) (e : S ≃ₜ T.space) (δ : ℝ),
      δ ∈ Ioo 0 ε ∧ T.faces.Finite ∧ e.f8 ∧
      (0 : (ℝ × ℝ) × ℝ) ∈ interior T.space ∧
      (e ⟨0, interior_subset bSS⟩ : (ℝ × ℝ) × ℝ) = 0 ∧
      (∀ x : S, (e x : (ℝ × ℝ) × ℝ).1.1 = A x) ∧
      (∀ x : S, (e x : (ℝ × ℝ) × ℝ).2 = 0 ↔ (x : E) ∈ convexJoin ℝ {0} P) ∧
      (∀ (j : Bool) (i : Bool × Bool) (x : S),
        (x : E) ∈ convexJoin ℝ {0} (ψ j '' c5P (r j) i) →
          (e x : (ℝ × ℝ) × ℝ) = L j x) ∧
      (∀ j, f j '' box δ ⊆ interior S) ∧
      (∀ j (x : S), (x : E) ∈ f j '' box δ → (e x : (ℝ × ℝ) × ℝ) = L j x) ∧
      ∀ j t z, t ∈ Icc (-δ) δ → z ∈ Icc (-δ) δ →
        ∃ x : S, (x : E) = f j ((t, 0), z) ∧
          (e x : (ℝ × ℝ) × ℝ) = ((t, σ j), z) := by
  classical
  let B : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let C : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ := LinearMap.snd ℝ (ℝ × ℝ) ℝ
  let Q : Bool × (Bool × Bool) → Set E := fun k => ψ k.1 '' c5P (r k.1) k.2
  let q : Bool × (Bool × Bool) → Set E := fun k =>
    (ψ k.1 '' aZg 0 (if k.2.1 then -r k.1 else r k.1)
      0 (if k.2.2 then -r k.1 else r k.1)) ∪
    (ψ k.1 '' aZg (if k.2.1 then -r k.1 else r k.1) 0
      (if k.2.2 then -r k.1 else r k.1) 0)
  have hQ (k : Bool × (Bool × Bool)) : c8 (ℝ × ℝ) (Q k) (q k) :=
    (afR k.1 k.2).disk
  have hQS (k : Bool × (Bool × Bool)) : Q k ⊆ frontier S :=
    (afR k.1 k.2).c1g
  have ci4 : Module.finrank ℝ ((ℝ × ℝ) × ℝ) = 3 := by
    simp [Module.finrank_prod]
  obtain ⟨T, e, hT, he, aGz, as4, a5D, e4o, aas⟩ :=
    hH.ac0h hS b3H bSS brQ asP
      (hdim.trans ci4.symm) A B C hpos hneg hPS bIh adH Q q hQ hQS
      (fun k => L k.1) (fun k => hHL k.1 k.2) (fun k x _ => cow k.1 x)
  have hlocal := fun j : Bool =>
    (f j).acWb b3H bSS
      (hfzero j) (hp j) (hρ j) (hpa j) (ψ j) (hr j).le
      (hO j) (hpO j) (hOP j) (fun x : S => (e x : (ℝ × ℝ) × ℝ))
      (L j).toLinearMap (fun i => aas (j, i))
  choose δ₀ hδ₀ ac0i ac0j using hlocal
  obtain ⟨δ, hδ, cQ⟩ :=
    (Set.toFinite (univ : Set Bool)).eit δ₀ hε
  have rMD (j : Bool) : box δ ⊆ box (δ₀ j) := by
    rw [bUT, bUT]
    exact Metric.closedBall_subset_closedBall (cQ j (mem_univ j) (hδ₀ j)).le
  have agg (j : Bool) : f j '' box δ ⊆ interior S :=
    (image_mono (rMD j)).trans (ac0i j)
  have knv (j : Bool) (x : S) (hx : (x : E) ∈ f j '' box δ) :
      (e x : (ℝ × ℝ) × ℝ) = L j x :=
    ac0j j x (image_mono (rMD j) hx)
  refine ⟨T, e, δ, hδ, hT, he, aGz, as4, a5D, e4o,
    fun j i => aas (j, i), agg, knv, ?_⟩
  intro j t z ht hz
  have fzj : ((t, 0), z) ∈ box δ :=
    ⟨⟨ht, neg_nonpos.mpr hδ.1.le, hδ.1.le⟩, hz⟩
  have aIa : f j ((t, 0), z) ∈ f j '' box δ := ⟨((t, 0), z), fzj, rfl⟩
  let x : S := ⟨f j ((t, 0), z), interior_subset (agg j aIa)⟩
  exact ⟨x, rfl, (knv j x aIa).trans (ahi j t z)⟩
end Homeomorph
end
section
open Set Geometry unitInterval
namespace IsCoveringMap
theorem aa1z
    {D E M X ι : Type*} [Qa D] [Qc ℝ D]
    [FiniteDimensional ℝ D] [Qa E] [Qc ℝ E]
    [Qd M] [Qd X]
    {p : X → M} (hp : IsCoveringMap p)
    {c : ι → Qb M E}
    (d : ι × X → Qb X E)
    (hcenter : ∀ i x, p x ∈ (c i).source → x ∈ (d (i, x)).source)
    (hval : ∀ k, EqOn (d k) ((c k.1) ∘ p) (d k).source)
    (S : SimplicialComplex ℝ D) (hS : S.faces.Finite)
    [SimplyConnectedSpace S.space] [Qk S.space]
    {f : D → M} (hf : e5 c f S.space)
    (v0 : S.space) (x0 : X) (hx0 : p x0 = f v0) :
    ∃ g : D → X, g v0 = x0 ∧ EqOn (p ∘ g) f S.space ∧
      e5 d g S.space := by
  classical
  let F : C(S.space, M) := ⟨fun x => f x, hf.continuousOn.domRestrict⟩
  obtain ⟨G, ⟨hG0, hpG⟩, _⟩ := hp.existsUnique_continuousMap_lifts F v0 x0 hx0
  let g : D → X := fun x => if hx : x ∈ S.space then G ⟨x, hx⟩ else x0
  have hg (x : S.space) : g x = G x := by simp only [g, dif_pos x.property]
  have hgc : Qg g S.space := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact G.continuous.congr (fun x => (hg x).symm)
  have hpg : EqOn (p ∘ g) f S.space := by
    intro x hx
    change p (g x) = f x
    rw [hg ⟨x, hx⟩]
    exact congrFun hpG ⟨x, hx⟩
  exact ⟨g, (hg v0).trans hG0, hpg, hf.lift d hcenter hval S hS hgc hpg⟩
end IsCoveringMap
end
section
open Set Geometry
namespace Set
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem c8.nkv
    {s q D U V W : Set E} {a b : E}
    (hs : c8 (ℝ × ℝ) s q)
    (hD : c8 (ℝ × ℝ) D (U ∪ W)) (hDs : D ⊆ s)
    (hU : c8 ℝ U {a, b})
    (hV : c8 ℝ V {a, b})
    (hW : c8 ℝ W {a, b}) (hab : a ≠ b)
    (hUV : U ∩ V ⊆ {a, b}) (lW : U ∪ V = q)
    (kZ : W \ {a, b} ⊆ s \ q) :
    c8 (ℝ × ℝ) (s \ (D \ W)) (W ∪ V) ∧
      D ∪ (s \ (D \ W)) = s ∧ D ∩ (s \ (D \ W)) = W ∧
      D ∩ q = U ∧ (s \ (D \ W)) ∩ q = V := by
  obtain ⟨d₀, d₁, hd₀, hd₁, oL, agh, bjM, bKd⟩ :=
    hs.ciP hU hV hW hab hUV lW kZ
  have hD₀ : D = d₀ := hs.qXy hD hd₀ hDs
    (subset_union_left.trans oL.subset)
  subst d₀
  have adD : d₁ = s \ (D \ W) := by
    ext x
    have hc : (x ∈ D ∨ x ∈ d₁) ↔ x ∈ s := Set.ext_iff.mp oL x
    have hi : (x ∈ D ∧ x ∈ d₁) ↔ x ∈ W := Set.ext_iff.mp agh x
    change x ∈ d₁ ↔ x ∈ s ∧ ¬ (x ∈ D ∧ x ∉ W)
    tauto
  rw [adD] at hd₁ oL agh bKd
  exact ⟨hd₁, oL, agh, bjM, bKd⟩
theorem c8.dua
    {s q D U W : Set E} {a b : E}
    (hs : c8 (ℝ × ℝ) s q)
    (hD : c8 (ℝ × ℝ) D (U ∪ W)) (hDs : D ⊆ s)
    (hU : c8 ℝ U {a, b}) (hUq : U ⊆ q)
    (hW : c8 ℝ W {a, b}) (hab : a ≠ b)
    (kZ : W \ {a, b} ⊆ s \ q) :
    ∃ V : Set E, c8 ℝ V {a, b} ∧
      U ∪ V = q ∧ U ∩ V = {a, b} ∧
      c8 (ℝ × ℝ) (s \ (D \ W)) (W ∪ V) ∧
      D ∪ (s \ (D \ W)) = s ∧ D ∩ (s \ (D \ W)) = W ∧
      D ∩ q = U ∧ (s \ (D \ W)) ∩ q = V := by
  obtain ⟨V, hV, lW, hUV⟩ := hs.bG2 hU hUq hab
  exact ⟨V, hV, lW, hUV,
    hs.nkv hD hDs hU hV hW hab hUV.subset lW kZ⟩
end Set
end
section
open Set
namespace Set
variable {E X : Type*} [Qa E] [Qc ℝ E]
  [Qa X] [Qc ℝ X]
theorem c8.eiE
    {d q : Set X} (hd : c8 E d q)
    (f : X → ℝ) (hf : Qg f d)
    (hzero : d ∩ {x | f x = 0} ⊆ q)
    (hneg : ∃ x ∈ d, f x < 0) : MapsTo f d (Iic 0) := by
  have hnonzero : ∀ x ∈ d \ q, f x ≠ 0 :=
    fun x hx hz => hx.2 (hzero ⟨hx.1, hz⟩)
  have hfc : Qg f (closure (d \ q)) := by
    rw [hd.closure_sdiff]
    exact hf
  rcases hd.bnp.isPreconnected.mapsTo_Ioi_or_Iio
      (hf.mono sdiff_subset) hnonzero with hpos | abH
  · have aaj := hpos.closure_of_continuousOn hfc
    rw [hd.closure_sdiff, closure_Ioi] at aaj
    obtain ⟨x, hx, hfx⟩ := hneg
    exact (not_lt_of_ge (aaj hx) hfx).elim
  · have aaj := abH.closure_of_continuousOn hfc
    rwa [hd.closure_sdiff, closure_Iio] at aaj
theorem c8.eDH
    {d q : Set X} (hd : c8 E d q)
    (f : X → ℝ) (hf : Qg f d)
    (hzero : d ∩ {x | f x = 0} ⊆ q)
    (hpos : ∃ x ∈ d, 0 < f x) : MapsTo f d (Ici 0) := by
  have hneg : ∃ x ∈ d, -f x < 0 := by
    obtain ⟨x, hx, hfx⟩ := hpos
    exact ⟨x, hx, neg_neg_of_pos hfx⟩
  have hzero' : d ∩ {x | -f x = 0} ⊆ q :=
    fun x hx => hzero ⟨hx.1, neg_eq_zero.mp hx.2⟩
  have h := hd.eiE (fun x => -f x)
    hf.neg hzero' hneg
  intro x hx
  change 0 ≤ f x
  exact neg_nonpos.mp (show -f x ≤ 0 from h hx)
variable [FiniteDimensional ℝ X]
theorem c8.mSK
    {s q W : Set X} {a b : X}
    (hs : c8 (ℝ × ℝ) s q)
    (f : X → ℝ) (hf : Qg f s)
    (hW : c8 ℝ W {a, b}) (hab : a ≠ b)
    (aRb : s ∩ {x | f x = 0} = W)
    (ajO : q ∩ {x | f x = 0} = {a, b})
    (hU : c8 ℝ (q ∩ {x | f x ≤ 0}) {a, b})
    (hV : c8 ℝ (q ∩ {x | 0 ≤ f x}) {a, b})
    (hneg : ∃ x ∈ q, f x < 0) (hpos : ∃ x ∈ q, 0 < f x) :
    c8 (ℝ × ℝ) (s ∩ {x | f x ≤ 0})
        ((q ∩ {x | f x ≤ 0}) ∪ W) ∧
      c8 (ℝ × ℝ) (s ∩ {x | 0 ≤ f x})
        (W ∪ (q ∩ {x | 0 ≤ f x})) := by
  let U := q ∩ {x | f x ≤ 0}
  let V := q ∩ {x | 0 ≤ f x}
  have hUV : U ∩ V ⊆ ({a, b} : Set X) :=
    fun x hx => ajO.subset ⟨hx.1.1, le_antisymm hx.1.2 hx.2.2⟩
  have lW : U ∪ V = q := by
    ext x
    constructor
    · exact fun hx => hx.elim And.left And.left
    · intro hx
      exact (le_total (f x) 0).elim
        (fun h => Or.inl ⟨hx, h⟩) (fun h => Or.inr ⟨hx, h⟩)
  have kZ : W \ {a, b} ⊆ s \ q := by
    intro x hx
    have hz := aRb.symm.subset hx.1
    exact ⟨hz.1, fun hxq => hx.2 (ajO.subset ⟨hxq, hz.2⟩)⟩
  obtain ⟨d₀, d₁, hd₀, hd₁, oL, agh, _, _⟩ :=
    hs.ciP hU hV hW hab hUV lW kZ
  have nkx : d₀ ⊆ s := subset_union_left.trans oL.subset
  have nky : d₁ ⊆ s := subset_union_right.trans oL.subset
  have atw : MapsTo f d₀ (Iic 0) := by
    apply hd₀.eiE f (hf.mono nkx)
    · exact fun x hx => Or.inr (aRb.subset ⟨nkx hx.1, hx.2⟩)
    · obtain ⟨x, hxq, hfx⟩ := hneg
      exact ⟨x, hd₀.1 (Or.inl ⟨hxq, hfx.le⟩), hfx⟩
  have hnonneg : MapsTo f d₁ (Ici 0) := by
    apply hd₁.eDH f (hf.mono nky)
    · exact fun x hx => Or.inl (aRb.subset ⟨nky hx.1, hx.2⟩)
    · obtain ⟨x, hxq, hfx⟩ := hpos
      exact ⟨x, hd₁.1 (Or.inr ⟨hxq, hfx.le⟩), hfx⟩
  have m3p : d₀ = s ∩ {x | f x ≤ 0} := by
    apply Subset.antisymm
    · intro x hx
      exact ⟨nkx hx, atw hx⟩
    intro x hx
    rcases oL.symm.subset hx.1 with hx₀ | hx₁
    · exact hx₀
    · have hfx : f x = 0 := le_antisymm hx.2 (show 0 ≤ f x from hnonneg hx₁)
      have hxW : x ∈ W := aRb.subset ⟨hx.1, hfx⟩
      exact (agh.symm.subset hxW).1
  have m3r : d₁ = s ∩ {x | 0 ≤ f x} := by
    apply Subset.antisymm
    · intro x hx
      exact ⟨nky hx, hnonneg hx⟩
    intro x hx
    rcases oL.symm.subset hx.1 with hx₀ | hx₁
    · have hfx : f x = 0 := le_antisymm (show f x ≤ 0 from atw hx₀) hx.2
      have hxW : x ∈ W := aRb.subset ⟨hx.1, hfx⟩
      exact (agh.symm.subset hxW).2
    · exact hx₁
  exact ⟨m3p ▸ hd₀, m3r ▸ hd₁⟩
theorem c8.eiy
    {s q W : Set X} {a b : X}
    (hs : c8 (ℝ × ℝ) s q)
    (f : X → ℝ) (hf : Qg f s)
    (hW : c8 ℝ W {a, b}) (hab : a ≠ b)
    (aRb : s ∩ {x | f x = 0} = W)
    (ajO : q ∩ {x | f x = 0} = {a, b})
    (hneg : ∃ x ∈ q, f x < 0) (hpos : ∃ x ∈ q, 0 < f x) :
    c8 (ℝ × ℝ) (s ∩ {x | f x ≤ 0})
        ((q ∩ {x | f x ≤ 0}) ∪ W) ∧
      c8 (ℝ × ℝ) (s ∩ {x | 0 ≤ f x})
        (W ∪ (q ∩ {x | 0 ≤ f x})) := by
  have ha : a ∈ q := (ajO.symm.subset (by simp)).1
  have hb : b ∈ q := (ajO.symm.subset (by simp)).1
  obtain ⟨U, V, hU, hV, hUV, _⟩ := hs.b3g ha hb hab
  have awT := gUm hU hV hUV f
    (hf.mono hs.1) ajO hneg hpos
  exact hs.mSK f hf hW hab aRb
    ajO awT.1 awT.2 hneg hpos
end Set
end
section
open Set Geometry alF gVE
namespace ContinuousAffineEquiv
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem acPH
    (f : ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E) {r c : ℝ} (hr : 0 < r)
    (A : E →ᵃ[ℝ] ℝ) (hA : A.linear ≠ 0) (hdim : Module.finrank ℝ E = 3)
    (ju : ∀ x, A (f x) = c + x.1.1)
    {S d : Set E} (awY : ∀ x ∈ box r, f x ∈ S ↔ x.2 = 0)
    (hd : c8 (ℝ × ℝ) d (S ∩ {x | A x = c}))
    (aiW : d ⊆ {x | A x = c}) :
    ∃ g : ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E,
      (g = f ∨ g = cjC.toContinuousAffineEquiv.trans f) ∧
      g 0 = f 0 ∧ (∀ a, g '' box a = f '' box a) ∧
      (∀ x, A (g x) = c + x.1.1) ∧
      (∀ x ∈ box r, g x ∈ S ↔ x.2 = 0) ∧
      ∀ x ∈ box r, x.1.1 = 0 → (g x ∈ d ↔ 0 ≤ x.2) := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := ei1 hr
  have hf : fF f (box r) :=
    ⟨K, hK, hKs, K.wY f.toContinuousAffineMap⟩
  have kH := acPI hr hf f.injective.injOn
    (show (0 : ℝ) ∈ Icc (-r) r from ⟨neg_nonpos.mpr hr.le, hr.le⟩)
    A hA hdim (fun x _ => ju x) awY
    (by simpa only [add_zero] using hd) (by simpa only [add_zero] using aiW)
  have hpoint {a b : ℝ}
      (heq : d ∩ (f '' slice r (-r) r 0) = f '' slice r a b 0)
      (x : (ℝ × ℝ) × ℝ) (hx : x ∈ box r) (hx0 : x.1.1 = 0) :
      f x ∈ d ↔ x.2 ∈ Icc a b := by
    have hxsl : x ∈ slice r (-r) r 0 := ⟨⟨hx0, hx.1.2⟩, hx.2⟩
    constructor
    · intro hxd
      obtain ⟨y, hy, hfy⟩ := heq.subset ⟨hxd, mem_image_of_mem f hxsl⟩
      have hyx : y = x := f.injective hfy
      exact hyx ▸ hy.2
    · intro byb
      exact (heq.symm.subset ⟨x, ⟨⟨hx0, hx.1.2⟩, byb⟩, rfl⟩).1
  rcases kH with aec | aeB
  · let g := cjC.toContinuousAffineEquiv.trans f
    have rI6 (x : (ℝ × ℝ) × ℝ) (hx : x ∈ box r) :
        cjC x ∈ box r := (kt0 r x).mpr hx
    refine ⟨g, Or.inr rfl, ?_, acIh f, ?_, ?_, ?_⟩
    · change f (cjC 0) = f 0
      rw [acIf]
    · intro x
      exact ju (cjC x)
    · intro x hx
      change f (cjC x) ∈ S ↔ x.2 = 0
      simpa only [ktZ, neg_eq_zero] using
        awY (cjC x) (rI6 x hx)
    · intro x hx hx0
      change f (cjC x) ∈ d ↔ 0 ≤ x.2
      rw [hpoint aec (cjC x) (rI6 x hx) hx0]
      change (-r ≤ -x.2 ∧ -x.2 ≤ 0) ↔ 0 ≤ x.2
      constructor
      · intro h
        linarith [h.2]
      · intro h
        exact ⟨neg_le_neg hx.2.2, neg_nonpos.mpr h⟩
  · refine ⟨f, Or.inl rfl, rfl, fun _ => rfl, ju, awY, ?_⟩
    intro x hx hx0
    rw [hpoint aeB x hx hx0]
    exact ⟨fun h => h.1, fun h => ⟨h, hx.2.2⟩⟩
end ContinuousAffineEquiv
end
section
open Set Geometry aoI
namespace Set
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem c8.acPK {d b : Set E}
    (hd : c8 (ℝ × ℝ) d b) (q : b) :
    ∃ r : E → ℝ, fF r d ∧
      (∀ x ∈ d, r x ∈ Icc 0 2 ∧ (r x = 0 ↔ x = q)) ∧
      (∃ p ∈ b, r p = 2 ∧ ∀ x ∈ d, r x = 2 ↔ x = p) ∧
      (∀ x ∈ d,
        (0 < r x → x ∈ closure (d ∩ {y | r y < r x})) ∧
          (r x < 2 → x ∈ closure (d ∩ {y | r x < r y}))) ∧
      (∀ t : ℝ, t ∈ Ioo 0 2 →
        c8 ℝ (d ∩ {x | r x = t}) (b ∩ {x | r x = t})) ∧
      (∀ t : ℝ, t ∈ Ioo 0 2 →
        c8 ℝ (b ∩ {x | r x ≤ t}) (b ∩ {x | r x = t})) ∧
      ∀ t : ℝ, t ∈ Ioo 0 2 →
        c8 ℝ (b ∩ {x | t ≤ r x}) (b ∩ {x | r x = t}) := by
  have hzero : ((0, 0) : ℝ × ℝ) ∈ frontier base := by
    rw [cVA]
    norm_num [avx]
  obtain ⟨e, he, heb, heq⟩ :=
    hd.rI7 bNf q ⟨(0, 0), hzero⟩
  obtain ⟨f, hf, aeh⟩ := he
  have cdb : e.f8 := ⟨f, hf, aeh⟩
  have hmap (x : E) (hx : x ∈ d) : f x ∈ base := by
    rw [← aeh ⟨x, hx⟩]
    exact (e ⟨x, hx⟩).property
  have fq (x : E) (hx : x ∈ d) : f x ∈ frontier base ↔ x ∈ b := by
    rw [← aeh ⟨x, hx⟩]
    exact (heb ⟨x, hx⟩).symm
  have hfinj : InjOn f d := by
    intro x hx y hy hxy
    have h : e ⟨x, hx⟩ = e ⟨y, hy⟩ := Subtype.ext (by simpa only [aeh] using hxy)
    exact congrArg Subtype.val (e.injective h)
  have hfq : f q = (0, 0) := (aeh ⟨q, hd.1 q.property⟩).symm.trans
    (congrArg Subtype.val heq)
  let r : E → ℝ := aK6 ∘ f
  have hr : fF r d :=
    hf.postcomp (LinearMap.toContinuousLinearMap aK6).toContinuousAffineMap
  have hmin (x : E) (hx : x ∈ d) : r x = 0 ↔ x = q := by
    change aK6 (f x) = 0 ↔ x = q
    rw [acPL (hmap x hx), ← hfq]
    exact ⟨hfinj hx (hd.1 q.property), fun h => congrArg f h⟩
  have htop : ((0, 1) : ℝ × ℝ) ∈ base := by
    rw [bD3, aDv.b7C]
    norm_num
  let p : d := e.symm ⟨(0, 1), htop⟩
  have hfp : f p = (0, 1) := by
    rw [← aeh p]
    exact congrArg Subtype.val (e.apply_symm_apply _)
  have hp : r p = 2 := by
    change aK6 (f p) = 2
    rw [hfp, eE1]
    norm_num
  have hcv : Convex ℝ base := by
    rw [bD3]
    exact convex_convexHull ℝ _
  have acPM : aK6 (0, 0) = 0 := by norm_num [eE1]
  have acPN : aK6 (0, 1) = 2 := by norm_num [eE1]
  have wL (y : base) : r (e.symm y) = aK6 y := by
    change aK6 (f (e.symm y)) = aK6 y
    rw [← aeh (e.symm y)]
    exact congrArg aK6 (congrArg Subtype.val (e.apply_symm_apply y))
  have ajv (x : E) (hx : x ∈ d) :
      (0 < r x → x ∈ closure (d ∩ {y | r y < r x})) ∧
        (r x < 2 → x ∈ closure (d ∩ {y | r x < r y})) := by
    let z : base := e ⟨x, hx⟩
    have hz : (e.symm z : E) = x := congrArg Subtype.val (e.symm_apply_apply _)
    have c3b : aK6 z = r x := congrArg aK6 (aeh ⟨x, hx⟩)
    constructor
    · intro hpos
      have hlo : aK6 (0, 0) < aK6 z := by
        rw [acPM, c3b]
        exact hpos
      have oq := hcv.egv aK6.toAffineMap
        z.property (d0X.isClosed.frontier_subset hzero) hlo
      have h := e.symm.rI8 aK6 r wL z oq
      simpa only [hz] using h
    · intro hlt
      have hhi : aK6 z < aK6 (0, 1) := by
        rw [acPN, c3b]
        exact hlt
      have oq := hcv.eB0 aK6.toAffineMap
        z.property htop hhi
      have h := e.symm.acPO aK6 r wL z oq
      simpa only [hz] using h
  refine ⟨r, hr, fun x hx => ⟨acPP (hmap x hx), hmin x hx⟩,
    ⟨p, ?_, hp, ?_⟩, ajv, ?_, ?_, ?_⟩
  · apply (fq p p.property).mp
    rw [hfp, cVA]
    norm_num [avx]
  · intro x hx
    change aK6 (f x) = 2 ↔ x = p
    rw [acPQ (hmap x hx), ← hfp]
    exact ⟨hfinj hx p.property, fun h => congrArg f h⟩
  · intro t ht
    have h := cdb.dHT (acPR ht)
      inter_subset_left aeh
    have hsource : d ∩ f ⁻¹' (base ∩ {z | aK6 z = t}) =
        d ∩ {x | r x = t} := by
      ext x
      exact ⟨fun hx => ⟨hx.1, hx.2.2⟩,
        fun hx => ⟨hx.1, hmap x hx.1, hx.2⟩⟩
    have lW : d ∩ f ⁻¹' (frontier base ∩ {z | aK6 z = t}) =
        b ∩ {x | r x = t} := by
      ext x
      exact ⟨fun hx => ⟨(fq x hx.1).mp hx.2.1, hx.2.2⟩,
        fun hx => ⟨hd.1 hx.1, (fq x (hd.1 hx.1)).mpr hx.1, hx.2⟩⟩
    rwa [hsource, lW] at h
  · intro t ht
    have h := cdb.dHT (rIO ht)
      (fun x hx => d0X.isClosed.frontier_subset hx.1) aeh
    have hsource : d ∩ f ⁻¹' (frontier base ∩ {z | aK6 z ≤ t}) =
        b ∩ {x | r x ≤ t} := by
      ext x
      exact ⟨fun hx => ⟨(fq x hx.1).mp hx.2.1, hx.2.2⟩,
        fun hx => ⟨hd.1 hx.1, (fq x (hd.1 hx.1)).mpr hx.1, hx.2⟩⟩
    have lW : d ∩ f ⁻¹' (frontier base ∩ {z | aK6 z = t}) =
        b ∩ {x | r x = t} := by
      ext x
      exact ⟨fun hx => ⟨(fq x hx.1).mp hx.2.1, hx.2.2⟩,
        fun hx => ⟨hd.1 hx.1, (fq x (hd.1 hx.1)).mpr hx.1, hx.2⟩⟩
    rwa [hsource, lW] at h
  · intro t ht
    have h := cdb.dHT (acPb ht)
      (fun x hx => d0X.isClosed.frontier_subset hx.1) aeh
    have hsource : d ∩ f ⁻¹' (frontier base ∩ {z | t ≤ aK6 z}) =
        b ∩ {x | t ≤ r x} := by
      ext x
      exact ⟨fun hx => ⟨(fq x hx.1).mp hx.2.1, hx.2.2⟩,
        fun hx => ⟨hd.1 hx.1, (fq x (hd.1 hx.1)).mpr hx.1, hx.2⟩⟩
    have lW : d ∩ f ⁻¹' (frontier base ∩ {z | aK6 z = t}) =
        b ∩ {x | r x = t} := by
      ext x
      exact ⟨fun hx => ⟨(fq x hx.1).mp hx.2.1, hx.2.2⟩,
        fun hx => ⟨hd.1 hx.1, (fq x (hd.1 hx.1)).mpr hx.1, hx.2⟩⟩
    rwa [hsource, lW] at h
end Set
end
section
open Set Geometry
namespace Set
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem c8.acPn {d b : Set E}
    (hd : c8 (ℝ × ℝ) d b) :
    ∃ r : E → ℝ, fF r d ∧
      (∀ x ∈ d, r x ∈ Icc (2 / 3) 1 ∧ (r x = 1 ↔ x ∈ b)) ∧
      (∃ p ∈ d \ b, r p = 2 / 3 ∧ ∀ x ∈ d, r x = 2 / 3 ↔ x = p) ∧
      ∀ a : ℝ, a ∈ Ioc (2 / 3) 1 →
        c8 (ℝ × ℝ) (d ∩ {x | r x ≤ a}) (d ∩ {x | r x = a}) := by
  obtain ⟨f, hf, hfzero, ⟨p, hp, hfp, rIV⟩, ao2⟩ := hd.acPo
  let r : E → ℝ := fun x => 1 - f x
  let a : ℝ →ᴬ[ℝ] ℝ := ContinuousAffineMap.const ℝ ℝ 1 - ContinuousAffineMap.id ℝ ℝ
  have hr : fF r d := hf.postcomp a
  have hpmin : r p = 2 / 3 := by dsimp [r]; rw [hfp]; norm_num
  refine ⟨r, hr, ?_, ⟨p, hp, hpmin, ?_⟩, ?_⟩
  · intro x hx
    have hlo := (hfzero x hx).1
    have hhi := (rIV x hx).1
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change 2 / 3 ≤ 1 - f x
      linarith
    · change 1 - f x ≤ 1
      linarith
    · have heq : r x = 1 ↔ f x = 0 := by
        dsimp [r]
        constructor <;> intro h <;> linarith
      exact heq.trans (hfzero x hx).2
  · intro x hx
    have heq : r x = 2 / 3 ↔ f x = 1 / 3 := by
      dsimp [r]
      constructor <;> intro h <;> linarith
    exact heq.trans (rIV x hx).2
  · intro t ht
    have h := ao2 (1 - t) (by linarith [ht.2]) (by linarith [ht.1])
    have hsub : {x : E | 1 - t ≤ f x} = {x | r x ≤ t} := by
      ext x
      change 1 - t ≤ f x ↔ 1 - f x ≤ t
      constructor <;> intro hx <;> linarith
    have heq : {x : E | f x = 1 - t} = {x | r x = t} := by
      ext x
      change f x = 1 - t ↔ 1 - f x = t
      constructor <;> intro hx <;> linarith
    rwa [hsub, heq] at h
end Set
end
section
open Set
namespace Geometry
variable {E : Type*} [Qa E] [Qc ℝ E]
theorem aml.acNg
    {S s d b : Set E} {A : E →ᵃ[ℝ] ℝ} {q : E} {β t : ℝ}
    (M : aml S A q β)
    (hb : b ⊆ S ∩ {x | A x = 0}) (hqb : q ∉ b)
    (H : E ≃ₜ E)
    (aeG : ∀ p : {p : E × ℝ | p.1 ∈ S ∩ {x | A x = 0} ∧
        p.2 ∈ Icc 0 (M.upper p.1)},
      (p : E × ℝ).1 ∈ b → (M.chart p : E) ∈ s)
    (hstrict : ∀ p : {p : E × ℝ | p.1 ∈ S ∩ {x | A x = 0} ∧
        p.2 ∈ Icc 0 (M.upper p.1)},
      (p : E × ℝ).1 ∈ b → 0 < (p : E × ℝ).2 → t < A (H (M.chart p))) :
    ∀ x ∈ H '' b, x ∈ closure ((H '' (s ∪ d)) ∩ {y | t < A y}) := by
  rintro x ⟨y, hy, rfl⟩
  apply M.chart.acNh M.bottom (hb hy)
    (M.bVb y (hb hy) (fun heq => hqb (heq ▸ hy))) H H.continuous
  intro p hp hpos
  have hpb : (p : E × ℝ).1 ∈ b := hp.symm ▸ hy
  exact ⟨mem_image_of_mem H (Or.inl (aeG p hpb)), hstrict p hpb hpos⟩
variable {V : Type*} [Qa V] [Qc ℝ V]
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ E]
theorem aml.njT
    {S s d b : Set E} {A : E →ᵃ[ℝ] ℝ} {q : E} {β t : ℝ}
    (M : aml S A q β)
    (hb : b ⊆ S ∩ {x | A x = 0}) (hqb : q ∉ b)
    (H : E ≃ₜ E) (ht : 0 < t)
    (aeG : ∀ p : {p : E × ℝ | p.1 ∈ S ∩ {x | A x = 0} ∧
        p.2 ∈ Icc 0 (M.upper p.1)},
      (p : E × ℝ).1 ∈ b → (M.chart p : E) ∈ s)
    (hstrict : ∀ p : {p : E × ℝ | p.1 ∈ S ∩ {x | A x = 0} ∧
        p.2 ∈ Icc 0 (M.upper p.1)},
      (p : E × ℝ).1 ∈ b → 0 < (p : E × ℝ).2 → t < A (H (M.chart p)))
    (hcap : c8 V (H '' d) (H '' b))
    (hempty : ∀ c : ℝ, c < t * (2 / 3) ∨ t < c →
      (H '' d) ∩ {x | A x = c} = ∅)
    (ao2 : ∀ a : ℝ, a ∈ Ioc (2 / 3) 1 →
      c8 V ((H '' d) ∩ {x | A x ≤ t * a})
        ((H '' d) ∩ {x | A x = t * a})) :
    ∀ x ∈ H '' d, A x ≠ t * (2 / 3) →
      x ∈ closure ((H '' (s ∪ d)) ∩ {y | A y < A x}) ∧
        x ∈ closure ((H '' (s ∪ d)) ∩ {y | A x < A y}) := by
  exact fun _ hx hne => acNi A ht
    hcap (image_mono subset_union_right) hempty ao2
    (M.acNg hb hqb H aeG hstrict) hx hne
end Geometry
end
section
open Set
namespace Geometry.aIv
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem rG5 (P : aIv E)
    {s₀ s₁ T₀ T₁ : Set E} (hs₀ : IsClosed s₀) (hs₁ : IsClosed s₁)
    (o7 : s₀ ∪ s₁ = P.carrier)
    (j8 : s₀ ∩ s₁ ⊆ {x | P.height x = 0})
    (ao2 : ∀ c : ℝ, c ≠ 0 →
      (aP9 (T₀ ∩ {x | P.height x = c}) 0 ∧
        aP9 (T₁ ∩ {x | P.height x = c}) 0) ∨
      ((∃ F : (s₀ ∩ {x | P.height x = c} : Set E) ≃ₜ
          (T₀ ∩ {x | P.height x = c} : Set E), F.f8) ∧
        (∃ F : (s₁ ∩ {x | P.height x = c} : Set E) ≃ₜ
          (T₁ ∩ {x | P.height x = c} : Set E), F.f8)))
    {a₀ a₁ : ℕ} (cAQ : aP9 (T₀ ∩ {x | P.height x = 0}) a₀)
    (bIb : aP9 (T₁ ∩ {x | P.height x = 0}) a₁)
    (hzero : a₀ + a₁ < P.aDx 0) :
    ∃ L R : aIv E,
      L.carrier = T₀ ∧ R.carrier = T₁ ∧ L.height = P.height ∧ R.height = P.height ∧
        L.complexity + R.complexity < P.complexity ∧
        L.aDx 0 = a₀ ∧ R.aDx 0 = a₁ ∧
        (∀ c, L.aDx c + R.aDx c ≤ P.aDx c) ∧
        Function.support L.aDx ⊆ Function.support P.aDx ∧
        Function.support R.aDx ⊆ Function.support P.aDx := by
  classical
  have hpres := P.presentation
  choose m n Q r hQ hr hcover hpair hcount using hpres
  let k : ℝ → ℕ := fun c => aJW (fun i => (Q c i).boundary ℝ)
  have hk : k = P.aDx := funext hcount
  have hfinite : (Function.support k).Finite := hk.symm ▸ P.finite_support
  have asK (c : ℝ) : (s₀ ∪ s₁) ∩ {x | P.height x = c} =
      r c ∪ ⋃ i, (Q c i).boundary ℝ := by
    rw [o7]
    exact hcover c
  have hsum : (∑ c ∈ hfinite.toFinset, k c) = P.complexity := by
    have hsupport : hfinite.toFinset = P.finite_support.toFinset := by
      ext c
      simp only [Set.Finite.mem_toFinset, hk]
    rw [hsupport]
    exact Finset.sum_congr rfl (fun c _ => hcount c)
  obtain ⟨a, b, hpa, hpb, ha, hb, hlt, _, _, ha₀, hb₀, hbound⟩ :=
    acKC hs₀ hs₁
      P.height j8 m n Q r hQ hr asK hpair hfinite ao2 a₀ a₁ cAQ bIb
      (by rwa [hcount 0])
  let L : aIv E :=
    ⟨T₀, P.height, a, hpa, ha⟩
  let R : aIv E :=
    ⟨T₁, P.height, b, hpb, hb⟩
  have hpoint (c : ℝ) : L.aDx c + R.aDx c ≤ P.aDx c :=
    (hbound c).trans_eq (hcount c)
  refine ⟨L, R, rfl, rfl, rfl, rfl, ?_, ha₀, hb₀, hpoint, ?_, ?_⟩
  · change (∑ c ∈ ha.toFinset, a c) + (∑ c ∈ hb.toFinset, b c) < P.complexity
    exact hlt.trans_eq hsum
  · intro c hc hz
    have h := hpoint c
    rw [hz] at h
    exact hc (by omega)
  · intro c hc hz
    have h := hpoint c
    rw [hz] at h
    exact hc (by omega)
end Geometry.aIv
end
section
open Set
namespace Geometry
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem aml.acJE {S : Set E}
    {A : E →ᵃ[ℝ] ℝ} {q : E} {β : ℝ} (M : aml S (-A) q β)
    {n : ℕ} (P : Polygon E (n + 3))
    (hPe : P.vH) (hPi : Function.Injective P) (hqP : q ∈ P.boundary ℝ)
    {d s s' : Set E} (hd : c8 (ℝ × ℝ) d (P.boundary ℝ))
    (hs : c8 (ℝ × ℝ) s (P.boundary ℝ))
    (hs' : c8 (ℝ × ℝ) s' (P.boundary ℝ))
    (hunion : s ∪ s' = S) (hinter : s ∩ s' = P.boundary ℝ)
    (aiW : d ⊆ {x | A x = 0}) (hcap : d ∩ S = P.boundary ℝ)
    (N : SimplicialComplex ℝ E) (hN : N.faces.Finite)
    (adi : S ∩ {x | A x = 0} = P.boundary ℝ ∪ N.space)
    (hdN : d ∩ N.space ⊆ {q})
    (kH : d ∩ closure ((s ∪ d) ∩ {x | A x < 0}) ⊆ {q})
    (H : E ≃ₜ E) (aD3 : ∀ x, A x ≤ A (H x))
    (hneg : ∀ x ∈ (s ∪ d) ∩ {x | A x < 0}, H x = x)
    (hzero : (H '' (s ∪ d)) ∩ {x | A x = 0} =
      (((s ∪ d) ∩ {x | A x = 0}) \ d) ∪ (d ∩ {q})) :
    Nonempty (aml (H '' (s ∪ d)) (-A) q β) := by
  have cmm : d ⊆ {x | (-A) x = 0} := by
    simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_eq_zero] using aiW
  have ekl : S ∩ {x | (-A) x = 0} = P.boundary ℝ ∪ N.space := by
    simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_eq_zero] using adi
  have kO : d ∩ closure ((s ∪ d) ∩ {x | 0 < (-A) x}) ⊆ {q} := by
    simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_pos] using kH
  have hP : P.boundary ℝ ⊆ S ∩ {x | (-A) x = 0} :=
    subset_union_left.trans ekl.symm.subset
  have abZ := M.rGn P hPe hPi hd hs hs'
    hunion hinter hP kO
  have dit := hs
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨Ks, hKs, blV, _⟩, _⟩, _⟩ := dit
  have ehu : (H '' (s ∪ d)) ∩ {x | (-A) x = 0} =
      (((s ∪ d) ∩ {x | (-A) x = 0}) \ d) ∪ (d ∩ {q}) := by
    simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_eq_zero] using hzero
  have gZ5 := ehu.trans (M.rGo
    (subset_union_left.trans hunion.subset) ekl hcap hd.1 hdN (hd.1 hqP))
  exact M.rGp hs.isCompact.isClosed hs'.isCompact.isClosed
    hunion hinter.subset (hs.1 hqP) N Ks hN hKs blV ekl
    (fun x hx => hdN ⟨hd.1 hx.1, hx.2⟩) (fun p hp => (abZ p hp).2)
    cmm H (fun x => by
      simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_le_neg_iff] using aD3 x)
    (fun x hx hxA => hneg x ⟨Or.inl hx, by
      change A x < 0
      simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_pos] using hxA⟩) gZ5
end Geometry
end
section
open Set
namespace Geometry
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem aml.acL0 {S : Set E}
    {A : E →ᵃ[ℝ] ℝ} {q : E} {β : ℝ} (M : aml S (-A) q β)
    {n : ℕ} (P : Polygon E (n + 3))
    (hPe : P.vH) (hPi : Function.Injective P)
    {d s s' : Set E} (hd : c8 (ℝ × ℝ) d (P.boundary ℝ))
    (hs : c8 (ℝ × ℝ) s (P.boundary ℝ))
    (hs' : c8 (ℝ × ℝ) s' (P.boundary ℝ))
    (hunion : s ∪ s' = S) (hinter : s ∩ s' = P.boundary ℝ)
    (hqs : q ∈ s) (hqd : q ∉ d) (aiW : d ⊆ {x | A x = 0})
    (N : SimplicialComplex ℝ E) (hN : N.faces.Finite)
    (adi : S ∩ {x | A x = 0} = P.boundary ℝ ∪ N.space)
    (hdN : d ∩ N.space ⊆ {q})
    (kH : d ∩ closure ((s ∪ d) ∩ {x | A x < 0}) ⊆ {q})
    (H : E ≃ₜ E) (aD3 : ∀ x, A x ≤ A (H x))
    (hneg : ∀ x ∈ (s ∪ d) ∩ {x | A x < 0}, H x = x)
    (hzero : (H '' (s ∪ d)) ∩ {x | A x = 0} =
      (((s ∪ d) ∩ {x | A x = 0}) \ d)) :
    Nonempty (aml (H '' (s ∪ d)) (-A) q β) := by
  have cmm : d ⊆ {x | (-A) x = 0} := by
    simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_eq_zero] using aiW
  have ekl : S ∩ {x | (-A) x = 0} = P.boundary ℝ ∪ N.space := by
    simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_eq_zero] using adi
  have kO : d ∩ closure ((s ∪ d) ∩ {x | 0 < (-A) x}) ⊆ {q} := by
    simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_pos] using kH
  have hP : P.boundary ℝ ⊆ S ∩ {x | (-A) x = 0} :=
    subset_union_left.trans ekl.symm.subset
  have abZ := M.rGn P hPe hPi hd hs hs'
    hunion hinter hP kO
  have dit := hs
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨Ks, hKs, blV, _⟩, _⟩, _⟩ := dit
  have ehu : (H '' (s ∪ d)) ∩ {x | (-A) x = 0} =
      (((s ∪ d) ∩ {x | (-A) x = 0}) \ d) := by
    simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_eq_zero] using hzero
  have gZ5 := ehu.trans (M.rHr
    (subset_union_left.trans hunion.subset) hqs ekl hd.1 hdN hqd)
  exact M.rGp hs.isCompact.isClosed hs'.isCompact.isClosed
    hunion hinter.subset hqs N Ks hN hKs blV ekl
    (fun x hx => hdN ⟨hd.1 hx.1, hx.2⟩) (fun p hp => (abZ p hp).2)
    cmm H (fun x => by
      simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_le_neg_iff] using aD3 x)
    (fun x hx hxA => hneg x ⟨Or.inl hx, by
      change A x < 0
      simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_pos] using hxA⟩) gZ5
end Geometry
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem acKY (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) (A : E →ᵃ[ℝ] ℝ) {q : E}
    (hqK : q ∈ K.vertices) (hAq : A q = 0) {β : ℝ} (hβ : 0 < β)
    (hreg : ∀ z ∈ K.vertices, A z ∈ Icc 0 β → z = q)
    {ι : Type*} [Finite ι] (T : ι → Finset E)
    (hT : ∀ i, T i ∈ K.faces) (hTc : ∀ i, (T i).card = 3)
    (hTi : Function.Injective T) (S : ι → Set (E × ℝ))
    (hcover : (⋃ i, convexHull ℝ (T i : Set E) ∩ {x | A x = 0}) =
      K.space ∩ {x | A x = 0})
    (hsource : ∀ i, (q ∉ T i ∧
        S i = (convexHull ℝ (T i : Set E) ∩ {x | A x = 0}) ×ˢ Icc 0 β) ∨
      ∃ w : E, q ∈ T i ∧ q ≠ w ∧ w ∈ convexHull ℝ ((T i : Set E) \ {q}) ∧
        (convexHull ℝ (T i : Set E) ∩ {x | A x = 0} = segment ℝ q w) ∧
        S i = aKz.cdE q w β) :
    ∃ upper : E → ℝ, fF upper (K.space ∩ {x | A x = 0}) ∧
      (∀ x ∈ K.space ∩ {x | A x = 0}, upper x ∈ Icc 0 β) ∧
      ((⋃ i, S i) = {p : E × ℝ | p.1 ∈ K.space ∩ {x | A x = 0} ∧
        p.2 ∈ Icc 0 (upper p.1)}) ∧
      ∀ i, ∃ a : E →ᴬ[ℝ] ℝ,
        (∀ x ∈ convexHull ℝ (T i : Set E) ∩ {x | A x = 0}, a x ∈ Icc 0 β) ∧
        S i = {p : E × ℝ | p.1 ∈ convexHull ℝ (T i : Set E) ∩ {x | A x = 0} ∧
          p.2 ∈ Icc 0 (a p.1)} ∧
        EqOn upper a (convexHull ℝ (T i : Set E) ∩ {x | A x = 0}) := by
  classical
  choose a aHQ dG7 rG3 using fun i => A.acKZ hβ (hsource i)
  have hagree (i j : ι) (x : E)
      (hi : x ∈ convexHull ℝ (T i : Set E) ∩ {x | A x = 0})
      (hj : x ∈ convexHull ℝ (T j : Set E) ∩ {x | A x = 0}) : a i x = a j x := by
    by_cases hij : i = j
    · subst j
      rfl
    · have hneq := fun h => hij (hTi h)
      exact (K.rGy A hqK hAq hβ.le hreg
        (hT i) (hT j) (hTc i) (hTc j) hneq (a i) (rG3 i) hi hj).trans
        (K.rGy A hqK hAq hβ.le hreg
          (hT j) (hT i) (hTc j) (hTc i) (Ne.symm hneq) (a j) (rG3 j) hj hi).symm
  obtain ⟨upper, hPL, hval⟩ := K.acK0 hK A 0 T
    (fun i => K.indep (hT i)) hcover a hagree
  refine ⟨upper, hPL, ?_, ?_, fun i => ⟨a i, aHQ i, dG7 i, hval i⟩⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover.symm ▸ hx)
    rw [hval i hi]
    exact aHQ i x hi
  · ext p
    constructor
    · intro hp
      obtain ⟨i, hi⟩ := mem_iUnion.mp hp
      rw [dG7 i] at hi
      refine ⟨hcover ▸ mem_iUnion.mpr ⟨i, hi.1⟩, ?_⟩
      rw [hval i hi.1]
      exact hi.2
    · intro hp
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover.symm ▸ hp.1)
      apply mem_iUnion.mpr
      refine ⟨i, ?_⟩
      rw [dG7 i]
      exact ⟨hi, (hval i hi) ▸ hp.2⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Polygon
variable {E ι : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Finite ι] [Nonempty ι]
theorem abOR
    (hdim : Module.finrank ℝ E = 3) (A : E →ᵃ[ℝ] ℝ) (hA : A.linear ≠ 0)
    (n : ι → ℕ) (P : ∀ i, Polygon E (n i + 3))
    (hP : ∀ i, Function.Injective (P i) ∧ (P i).vH)
    (q : E) (hpair : Pairwise (fun i j =>
      (P i).boundary ℝ ∩ (P j).boundary ℝ ⊆ {q}))
    (S : Set E) (adi : S ∩ {x | A x = 0} = ⋃ i, (P i).boundary ℝ) :
    ∃ (j : ι) (d : Set E) (N : SimplicialComplex ℝ E),
      c8 (ℝ × ℝ) d ((P j).boundary ℝ) ∧
      d ⊆ {x | A x = 0} ∧ d ∩ S = (P j).boundary ℝ ∧
      N.faces.Finite ∧ S ∩ {x | A x = 0} = (P j).boundary ℝ ∪ N.space ∧
      d ∩ N.space ⊆ {q} ∧
      N.space = ⋃ i : {i : ι // i ≠ j}, (P i.val).boundary ℝ := by
  classical
  obtain ⟨a, r, hleft, hright, ha⟩ := A.ccX hA
    (F := ℝ × ℝ) (by simp [hdim, Module.finrank_prod])
  have adH (i : ι) : (P i).boundary ℝ ⊆ {x | A x = 0} :=
    fun _ hx => (adi.symm.subset (mem_iUnion.mpr ⟨i, hx⟩)).2
  let Q := fun i => (P i).aUZ r.toAffineMap
  have hQ (i : ι) : Function.Injective (Q i) ∧ (Q i).vH ∧
      a '' (Q i).boundary ℝ = (P i).boundary ℝ :=
    (P i).cLE (hP i).2 (hP i).1 r.toAffineMap a.toAffineMap
      (fun x hx => hright (adH i hx))
  have acPf : a ⁻¹' S = ⋃ i, (Q i).boundary ℝ := by
    ext y
    constructor
    · intro hy
      obtain ⟨i, hi⟩ := mem_iUnion.mp (adi.subset ⟨hy, ha y⟩)
      rw [← (hQ i).2.2] at hi
      obtain ⟨z, hz, hzy⟩ := hi
      exact mem_iUnion.mpr ⟨i, hleft.injective hzy ▸ hz⟩
    · intro hy
      obtain ⟨i, hi⟩ := mem_iUnion.mp hy
      have hai : a y ∈ (P i).boundary ℝ := (hQ i).2.2.subset ⟨y, hi, rfl⟩
      exact (adi.symm.subset (mem_iUnion.mpr ⟨i, hai⟩)).1
  have acPg : Pairwise (fun i j =>
      (Q i).boundary ℝ ∩ (Q j).boundary ℝ ⊆ {r q}) := by
    intro i j hij y hy
    have hayq : a y = q := hpair hij
      ⟨(hQ i).2.2.subset ⟨y, hy.1, rfl⟩, (hQ j).2.2.subset ⟨y, hy.2, rfl⟩⟩
    change y = r q
    rw [← hleft y, hayq]
  obtain ⟨j, _, hd, _, _, nZ, _⟩ :=
    acPi n Q
      (fun i => (hQ i).2.1) (fun i => (hQ i).1) (r q) acPg
      a hleft.injective S acPf
  rw [(hQ j).2.2] at hd nZ
  obtain ⟨N, hN, e03, _⟩ := SimplicialComplex.bcW
    (fun i : {i : ι // i ≠ j} => (P i.val).aSn (hP i.val).2)
    (fun i => (P i.val).bew (hP i.val).2)
  simp only [Polygon.a69] at e03
  refine ⟨j, a '' closure (Q j).inside, N, hd, ?_, nZ, hN, ?_, ?_, e03⟩
  · rintro _ ⟨y, _, rfl⟩
    exact ha y
  · rw [adi, e03]
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      by_cases hij : i = j
      · exact Or.inl (hij ▸ hi)
      · exact Or.inr (mem_iUnion.mpr ⟨⟨i, hij⟩, hi⟩)
    · rintro (hx | hx)
      · exact mem_iUnion.mpr ⟨j, hx⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨i.val, hi⟩
  · rintro x ⟨hxd, hxN⟩
    rw [e03] at hxN
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxN
    have hxS : x ∈ S := (adi.symm.subset (mem_iUnion.mpr ⟨i.val, hi⟩)).1
    exact hpair (Ne.symm i.property) ⟨nZ.subset ⟨hxd, hxS⟩, hi⟩
end Polygon
end
section
open Set Geometry
namespace Set
variable {E : Type*} [Qa E] [Qc ℝ E]
theorem asa.qT5
    {S : Set E} (h : asa S)
    {m : ℕ} (Q : Polygon E (m + 3)) (hQi : Function.Injective Q)
    (hQe : Q.vH) (hsep : Disjoint (Q.boundary ℝ) S) :
    asa (Q.boundary ℝ ∪ S) := by
  obtain ⟨k, n, P, hP, hcover, hpair⟩ := h
  let N : Option (Fin k) → ℕ
    | none => m
    | some i => n i
  let R : ∀ i, Polygon E (N i + 3)
    | none => Q
    | some i => P i
  have hPs (i : Fin k) : (P i).boundary ℝ ⊆ S :=
    (subset_iUnion (fun j => (P j).boundary ℝ) i).trans hcover.symm.subset
  apply egz N R
  · intro i
    cases i with
    | none => exact ⟨hQi, hQe⟩
    | some i => exact hP i
  · rw [iUnion_option, hcover]
  · intro i j hij
    cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some j => exact hsep.mono_right (hPs j)
    | some i =>
      cases j with
      | none => exact (hsep.mono_right (hPs i)).symm
      | some j => exact hpair (fun h => hij (congrArg some h))
variable [FiniteDimensional ℝ E]
theorem asa.rH3
    {S cap : Set E} (h : asa S)
    (hcap : cap = ∅ ∨ ∃ d : Set E, c8 (ℝ × ℝ) d cap)
    (hsep : Disjoint cap S) : asa (cap ∪ S) := by
  rcases hcap with rfl | ⟨d, hd⟩
  · simpa only [empty_union] using h
  · obtain ⟨m, Q, hQi, hQe, hQb⟩ := hd.bIv
    rw [← hQb] at hsep ⊢
    exact h.qT5 Q hQi hQe hsep
theorem asa.nj2
    {S s s' : Set E} {A : E → ℝ} {c : ℝ}
    (h : asa (S ∩ {x | A x = c}))
    (hs : IsClosed s) (hs' : IsClosed s') (hA : Qi A)
    (hunion : s ∪ s' = S) (hinter : s ∩ s' ⊆ {x | A x = 0}) (hc : c ≠ 0) :
    asa (s ∩ {x | A x = c}) ∧
      asa (s' ∩ {x | A x = c}) := by
  have oW : IsClosed {x | A x = c} := isClosed_eq hA continuous_const
  have hsep : Disjoint (s ∩ {x | A x = c}) (s' ∩ {x | A x = c}) := by
    apply disjoint_left.mpr
    intro x hx hx'
    exact hc (hx.2.symm.trans (hinter ⟨hx.1, hx'.1⟩))
  have oL : asa
      ((s ∩ {x | A x = c}) ∪ (s' ∩ {x | A x = c})) := by
    rwa [← union_inter_distrib_right, hunion]
  exact oL.iOm (hs.inter oW) (hs'.inter oW) hsep
end Set
end
section
open Set Geometry
namespace wZ
theorem cpr {L d : ℝ}
    (hd : 0 < d) (oT : 4 * d < L) :
    fF (aRz L) (rectangle (4 * L) d) := by
  obtain ⟨e, ⟨f, hf, he⟩, heval⟩ := rIm hd oT
  have aa9 : fF (aZk L) (rectangle L d) :=
    hf.congr fun p hp => (he ⟨p, hp⟩).symm.trans (heval ⟨p, hp⟩)
  let a (i : Fin 4) : (ℝ × ℝ) ≃ᴬ[ℝ] (ℝ × ℝ) :=
    ContinuousAffineEquiv.constVAdd ℝ (ℝ × ℝ) ((i.val : ℝ) * L, 0)
  have hi (i : Fin 4) :
      fF (aRz L) (a i '' rectangle L d) := by
    have h := (aa9.postcomp (bNI L i)).b72 (a i).symm
    rw [ContinuousAffineEquiv.symm_symm] at h
    apply h.congr
    rintro _ ⟨p, hp, rfl⟩
    simp only [Function.comp_apply, ContinuousAffineEquiv.symm_apply_apply]
    have ht : 4 * |p.2| < L :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr hp.2) (by norm_num)) oT
    change bNI L i (aZk L p) =
      aRz L ((i.val : ℝ) * L + p.1, 0 + p.2)
    simpa only [zero_add, add_zero, add_comm] using (dZo ht hp.1 i).symm
  have hcover : (⋃ i, a i '' rectangle L d) = rectangle (4 * L) d := by
    ext p
    constructor
    · intro hp
      obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.mp hp
      change ((i.val : ℝ) * L + q.1 ∈ Icc 0 (4 * L)) ∧
        0 + q.2 ∈ Icc (-d) d
      refine ⟨?_, by simpa only [zero_add] using hq.2⟩
      fin_cases i <;> norm_num <;> constructor <;> linarith [hq.1.1, hq.1.2]
    · intro hp
      obtain ⟨i, s, hs, he⟩ := i37 hp.1
      apply mem_iUnion.mpr
      refine ⟨i, (s, p.2), ⟨hs, hp.2⟩, ?_⟩
      change ((i.val : ℝ) * L + s, 0 + p.2) = p
      exact Prod.ext (by linarith) (zero_add _)
  rw [← hcover]
  exact fF.iUnion hi
end wZ
end
section
open Set
namespace wZ
theorem mN1 {L d : ℝ} (hd : 0 ≤ d) (oT : 4 * d < L) :
    aRz L '' rectangle (4 * L) d = m9 L d := by
  rw [← gaj hd (show 2 * d < L by linarith)]
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨i, s, hs, he⟩ := i37 hp.1
    have ht : 4 * |p.2| < L :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr hp.2) (by norm_num)) oT
    have hbase : aZk L (s, p.2) ∈ trapezoid L d := by
      rw [← i1w oT]
      exact mem_image_of_mem _ (show (s, p.2) ∈ rectangle L d from ⟨hs, hp.2⟩)
    have hmem : bNI L i (aZk L (s, p.2)) ∈ bnF L d i := by
      rw [← i1v]
      exact mem_image_of_mem _ hbase
    have hval : aRz L p = bNI L i (aZk L (s, p.2)) := by
      calc
        aRz L p = aRz L (p.1, p.2) := rfl
        _ = aRz L (s + (i.val : ℝ) * L, p.2) := by rw [he]
        _ = _ := dZo ht hs i
    rw [hval]
    fin_cases i
    · exact Or.inl (Or.inl (Or.inl hmem))
    · exact Or.inl (Or.inl (Or.inr hmem))
    · exact Or.inl (Or.inr hmem)
    · exact Or.inr hmem
  · intro hx
    have hi : ∃ i : Fin 4, x ∈ bnF L d i := by
      rcases hx with (((hx | hx) | hx) | hx)
      · exact ⟨0, hx⟩
      · exact ⟨1, hx⟩
      · exact ⟨2, hx⟩
      · exact ⟨3, hx⟩
    obtain ⟨i, hi⟩ := hi
    have hpre : x ∈ (bNI L i ∘ aZk L) '' rectangle L d := by
      rw [image_comp, i1w oT, i1v]
      exact hi
    obtain ⟨p, hp, hval⟩ := hpre
    have ht : 4 * |p.2| < L :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr hp.2) (by norm_num)) oT
    refine ⟨(p.1 + (i.val : ℝ) * L, p.2), ⟨?_, hp.2⟩,
      (dZo ht hp.1 i).trans hval⟩
    have hlo : 0 ≤ p.1 := hp.1.1
    have hhi : p.1 ≤ L := hp.1.2
    fin_cases i <;> dsimp <;> norm_num <;> constructor <;> linarith
theorem gXs {L d : ℝ} (hL : 0 < L) (hd : 0 ≤ d) (oT : 4 * d < L) :
    range (fun p : AddCircle (4 * L) × Icc (-d) d => aen L hL (p.1, p.2)) =
      m9 L d := by
  let : Fact (0 < 4 * L) := ⟨by linarith⟩
  ext x
  constructor
  · rintro ⟨⟨z, t⟩, rfl⟩
    let s : ℝ := AddCircle.equivIco (4 * L) 0 z
    have hs : s ∈ Icc 0 (4 * L) := by
      have h := (AddCircle.equivIco (4 * L) 0 z).property
      exact ⟨h.1, by simpa only [zero_add] using h.2.le⟩
    have hcoe : (s : AddCircle (4 * L)) = z := AddCircle.coe_equivIco
    have ht : 4 * |(t : ℝ)| < L :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr t.property) (by norm_num)) oT
    change aen L hL (z, t) ∈ m9 L d
    rw [← hcoe, bBr hL ht hs, ← mN1 hd oT]
    exact mem_image_of_mem _ (show (s, (t : ℝ)) ∈ rectangle (4 * L) d from ⟨hs, t.property⟩)
  · intro hx
    rw [← mN1 hd oT] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    have ht : 4 * |p.2| < L :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr hp.2) (by norm_num)) oT
    exact ⟨((p.1 : AddCircle (4 * L)), ⟨p.2, hp.2⟩), bBr hL ht hp.1⟩
end wZ
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qf E]
theorem rlb
    {ι : Type*} [Finite ι] [Nonempty ι]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (abz : ∀ p ∈ K.vertices, IsConnected (K.link p).space)
    {p : E} (hp : p ∈ K.space) (e : E ≃ᴬ[ℝ] E) (hep : e p = 0)
    {U : Set E} (hU : IsOpen U) (hpU : p ∈ U) (c : E ≃L[ℝ] (ι → ℝ)) :
    let K0 := (K.wY e.toContinuousAffineMap).afc e.injective.injOn
    ∃ (M : SimplicialComplex ℝ E) (C : Set E)
      (L : (ι ⊕ ι) → E →ₗ[ℝ] ℝ) (J : SimplicialComplex ℝ E),
      K0.faces.Finite ∧ K0.space = e '' K.space ∧
      (∀ s ∈ K0.faces, s.card ≤ 3) ∧
      M.faces.Finite ∧ M.space = K0.space ∧ (0 : E) ∈ M.vertices ∧
      (∀ s ∈ M.faces, ∃ t ∈ M.faces, t.card = 3 ∧ s ⊆ t) ∧
      (∀ s ∈ M.faces, s.card = 2 →
        {t : Finset E | t ∈ M.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2) ∧
      (M.link 0).lJ.pZ.Connected ∧
      IsCompact C ∧ Convex ℝ C ∧ (0 : E) ∈ interior C ∧ C ⊆ e '' U ∧
      Disjoint C (M.link 0).space ∧
      M.space ∩ C = (M.jZ 0).space ∩ C ∧
      (∀ s ∈ K0.faces, (convexHull ℝ (s : Set E) ∩ C).Nonempty →
        (0 : E) ∈ convexHull ℝ (s : Set E)) ∧
      (∀ i, L i ≠ 0) ∧ C = {x | ∀ i, L i x ≤ 1} ∧
      J.faces.Finite ∧ J.space = frontier C ∧
      IsCompact (e.symm '' C) ∧ Convex ℝ (e.symm '' C) ∧
      p ∈ interior (e.symm '' C) ∧ e.symm '' C ⊆ U ∧
      ∀ s ∈ K.faces, (convexHull ℝ (s : Set E) ∩ (e.symm '' C)).Nonempty →
        p ∈ convexHull ℝ (s : Set E) := by
  classical
  let hf := K.wY e.toContinuousAffineMap
  let K0 := hf.afc e.injective.injOn
  have hK0 : K0.faces.Finite := hf.apx e.injective.injOn hK
  have fxD : K0.space = e '' K.space := hf.akX e.injective.injOn
  have i3O : ∀ s ∈ K0.faces, ∃ t ∈ K0.faces, t.card = 3 ∧ s ⊆ t := by
    intro s hs
    obtain ⟨t, ht, hst, hcard⟩ := hf.koK e.injective.injOn
      (fun s hs => (hpure s hs).imp fun _ h => ⟨h.1, h.2.2, h.2.1⟩) s hs
    exact ⟨t, ht, hcard, hst⟩
  have iNO : ∀ s ∈ K0.faces, s.card = 2 →
      {t : Finset E | t ∈ K0.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2 :=
    hf.ni5 e.injective.injOn k9
  have nja : ∀ q ∈ K0.vertices, IsConnected (K0.link q).space := by
    intro q hq
    rw [hf.aTS e.injective.injOn] at hq
    obtain ⟨v, hv, rfl⟩ := hq
    rw [hf.blI e.injective.injOn hv]
    exact (abz v hv).image e e.continuous.continuousOn
  have acMP : (0 : E) ∈ K0.space := fxD.symm.subset ⟨p, hp, hep⟩
  obtain ⟨M, C, L, J, hM, gXa, dZ0, b3d, cWH, njb,
      hC, hcv, cac, hCU, hdisj, hlocal, dZ7, hL, hrep, hJ, hJC⟩ :=
    K0.acK6 hK0 i3O iNO nja acMP
      (e.toHomeomorph.isOpenMap U hU) ⟨p, hpU, hep⟩ c
  have aYE (s : Finset E) (hs : s ∈ K0.faces) : s.card ≤ 3 := by
    obtain ⟨t, _, htc, hst⟩ := i3O s hs
    exact (Finset.card_le_card hst).trans_eq htc
  have acMQ : e.symm 0 = p := by
    rw [← hep, e.symm_apply_apply]
  have acMR : p ∈ interior (e.symm '' C) := by
    exact (e.symm.toHomeomorph.image_interior C).subset ⟨0, cac, acMQ⟩
  have i3P : e.symm '' C ⊆ U := by
    rintro x ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hzy⟩ := hCU hy
    change e z = y at hzy
    rwa [← hzy, e.symm_apply_apply]
  refine ⟨M, C, L, J, hK0, fxD, aYE, hM, gXa, dZ0, b3d,
    cWH, njb, hC, hcv, cac, hCU, hdisj, hlocal, dZ7, hL,
    hrep, hJ, hJC, hC.image e.symm.continuous,
    hcv.affine_image e.symm.toAffineEquiv.toAffineMap, acMR, i3P, ?_⟩
  intro s hs nZ
  obtain ⟨x, hxs, y, hy, hyx⟩ := nZ
  have hexy : e x = y := by rw [← hyx, e.apply_symm_apply]
  have hs0 : s.image e ∈ K0.faces := by
    rw [hf.aq0 e.injective.injOn]
    exact mem_image_of_mem _ hs
  have h7t : e x ∈ convexHull ℝ ((s.image e : Finset E) : Set E) := by
    have aJQ : e '' convexHull ℝ (s : Set E) = convexHull ℝ (e '' (s : Set E)) :=
      hf.image_convexHull hs
    rw [Finset.coe_image, ← aJQ]
    exact mem_image_of_mem e hxs
  have hz := dZ7 (s.image e) hs0 ⟨e x, h7t, hexy.symm ▸ hy⟩
  have aJQ : e '' convexHull ℝ (s : Set E) = convexHull ℝ (e '' (s : Set E)) :=
    hf.image_convexHull hs
  rw [Finset.coe_image, ← aJQ] at hz
  obtain ⟨z, hzs, hze⟩ := hz
  exact (e.injective (hze.trans hep.symm)) ▸ hzs
end Geometry.SimplicialComplex
end
section
open Set
namespace Set
variable {E : Type*} [Qa E] [Qc ℝ E]
theorem aP9.abPi
    {S : Set E} (h : aP9 S 0)
    (hacc : ∀ x ∈ S, x ∈ closure (S \ {x})) :
    asa S := by
  obtain ⟨m, n, P, r, hP, hr, hcover, _, hcount⟩ := h
  have hpair := (gbP (fun i => (P i).boundary ℝ)).mp hcount
  have hclosed : IsClosed (⋃ i, (P i).boundary ℝ) :=
    isClosed_iUnion_of_finite (fun i => (P i).isClosed_boundary)
  refine ⟨m, n, P, hP, ?_, hpair⟩
  apply Subset.antisymm
  · intro x hx
    by_contra hnot
    have hxr : x ∈ r := (hcover.subset hx).resolve_right hnot
    have hrx : r = {x} := hr.eq_singleton_of_mem hxr
    have hsub : S \ {x} ⊆ ⋃ i, (P i).boundary ℝ := by
      intro y hy
      rcases hcover.subset hy.1 with hyr | hyP
      · exact (hy.2 (hrx ▸ hyr)).elim
      · exact hyP
    exact hnot (closure_minimal hsub hclosed (hacc x hx))
  · exact fun x hx => hcover.symm.subset (Or.inr hx)
end Set
end
section
open Set Filter
open scoped Topology
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qf E]
theorem acJL
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (hzero : (0 : E) ∈ K.vertices)
    (hconn : (K.link 0).lJ.pZ.Connected)
    (L : E →ₗ[ℝ] ℝ)
    (hpres : aP9 (K.space ∩ {x | L x = 0}) 0)
    (ajv : (0 : E) ∈ closure ((K.space ∩ {x | L x = 0}) \ {0}) →
      (0 : E) ∈ closure (K.space ∩ {x | L x < 0}) ∧
        (0 : E) ∈ closure (K.space ∩ {x | 0 < L x})) :
    IsPreconnected ((K.link 0).space ∩ {x | L x < 0}) ∧
      IsPreconnected ((K.link 0).space ∩ {x | 0 < L x}) ∧
      ∀ x ∈ (K.link 0).space, L x = 0 →
        x ∈ closure ((K.link 0).space ∩ {y | L y < 0}) ∧
          x ∈ closure ((K.link 0).space ∩ {y | 0 < L y}) := by
  by_cases hacc : (0 : E) ∈ closure ((K.space ∩ {x | L x = 0}) \ {0})
  · obtain ⟨hneg, hpos⟩ := ajv hacc
    obtain ⟨n, P, hPi, hPe, ccS⟩ := K.iRq hK hpure k9 0 hconn
    have hcard := K.acK5 hK hzero L hpres hacc
    obtain ⟨gW8, gW7⟩ :=
      K.f8f hK hzero L hpos hneg
    rw [← ccS] at hcard gW8 gW7
    obtain ⟨hn, hp, hz⟩ := P.mHf hPe hPi L
      L.continuous_of_finiteDimensional.continuousOn hcard gW7 gW8
    rw [ccS] at hn hp hz
    exact ⟨hn.isPreconnected, hp.isPreconnected, hz⟩
  · have hlocal : ∀ᶠ x in 𝓝 (0 : E), x ∈ K.space ∩ {y | L y = 0} → x = 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hacc] with x hx bEx
      by_contra amE
      exact hx (subset_closure ⟨bEx, amE⟩)
    have rHm := ((K.link 0).f8K hconn).isConnected
    obtain ⟨η, hη, ⟨hpos, _⟩ | ⟨hneg, _⟩⟩ :=
      K.rHn hK L hconn hlocal
    · have hn : (K.link 0).space ∩ {x | L x < 0} = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact (hη.trans_le (hpos x hx.1)).not_ge (show L x < 0 from hx.2).le
      have hp : (K.link 0).space ∩ {x | 0 < L x} = (K.link 0).space := by
        apply Subset.antisymm inter_subset_left
        exact fun x hx => ⟨hx, hη.trans_le (hpos x hx)⟩
      refine ⟨hn.symm ▸ isPreconnected_empty, hp.symm ▸ rHm.isPreconnected, ?_⟩
      intro x hx hxL
      exact ((hη.trans_le (hpos x hx)).ne' hxL).elim
    · have hn : (K.link 0).space ∩ {x | L x < 0} = (K.link 0).space := by
        apply Subset.antisymm inter_subset_left
        exact fun x hx => ⟨hx, (hneg x hx).trans_lt (neg_neg_of_pos hη)⟩
      have hp : (K.link 0).space ∩ {x | 0 < L x} = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact (show 0 < L x from hx.2).not_ge ((hneg x hx.1).trans (neg_nonpos.mpr hη.le))
      refine ⟨hn.symm ▸ rHm.isPreconnected, hp.symm ▸ isPreconnected_empty, ?_⟩
      intro x hx hxL
      exact (((hneg x hx).trans_lt (neg_neg_of_pos hη)).ne hxL).elim
end Geometry.SimplicialComplex
end
section
open Set Geometry alF
namespace Polygon
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}
theorem abHU
    (P : Polygon E (n + 3)) (hP : P.vH)
    (amM : Function.Injective P) (t : Fin (n + 3) → ℝ)
    (ht : ∀ i, t i ∈ Ioo (0 : ℝ) 1)
    (R : Fin (n + 3) → ℝ) (hR : ∀ i, 0 < R i)
    (F : Fin (n + 3) → ((ℝ × ℝ) × ℝ) → E)
    (H : Fin (n + 3) → Qb E ((ℝ × ℝ) × ℝ))
    (σ k : Fin (n + 3) → Bool → ℝ)
    (hσ : ∀ i, σ i false < σ i true) (hk : ∀ i j, 0 < k i j)
    (zF : ∀ i, F i = (H i).symm ∘
      aYr (R i) (σ i false) (σ i true))
    (hsource : ∀ i, F i '' box (R i) ⊆ (H i).source)
    (yI : ∀ i x, x ∈ box (R i) →
      H i (F i x) = aYr (R i) (σ i false) (σ i true) x)
    (hF : ∀ i, fF (F i) (box (R i)))
    (acQZ : ∀ i, InjOn (F i) (box (R i)))
    (lP : ∀ i, F i '' (({0} ×ˢ Icc (-R i) (R i)) ×ˢ {0}) = P.aT2 t i)
    (A : E → ℝ) (c : ℝ)
    (ju : ∀ i x, x ∈ box (R i) → A (F i x) = c + x.1.1)
    {S : Set E} (adH : ∀ i x, x ∈ box (R i) → (F i x ∈ S ↔ x.2 = 0))
    (f : Fin (n + 3) → ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E)
    (hfzero : ∀ i, f i 0 = P.atc t i)
    (e4p : ∀ i (j : Bool),
      f (if j then finRotate (n + 3) i else i) '' box (R i) ⊆ (H i).source)
    (gb8 : ∀ i (j : Bool) x, x ∈ box (R i) →
      H i (f (if j then finRotate (n + 3) i else i) x) =
        ((x.1.1, σ i j + k i j * x.1.2), x.2))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℝ) (G : Fin (n + 3) → ((ℝ × ℝ) × ℝ) → E),
      r ∈ Ioo 0 ε ∧ (∀ i, r < R i) ∧
      (∀ i,
        G i = F i ∘ aYr r (-R i) (R i) ∧
        G i = (H i).symm ∘ aYr r (σ i false) (σ i true) ∧
        fF (G i) (box r) ∧ InjOn (G i) (box r) ∧
        G i '' box r = F i '' ((Icc (-r) r ×ˢ Icc (-R i) (R i)) ×ˢ Icc (-r) r) ∧
        G i '' box r ⊆ F i '' box (R i) ∧
        c8 ((ℝ × ℝ) × ℝ) (G i '' box r) (G i '' cpZ r) ∧
        (∀ x ∈ box r, A (G i x) = c + x.1.1) ∧
        (∀ x ∈ box r, G i x ∈ S ↔ x.2 = 0) ∧
        G i '' (({0} ×ˢ Icc (-r) r) ×ˢ {0}) = P.aT2 t i ∧
        (∀ x ∈ box r, H i (G i x) =
          aYr r (σ i false) (σ i true) x) ∧
        ∀ (j : Bool) u z, u ∈ Icc (-r) r → z ∈ Icc (-r) r →
          G i ((u, if j then r else -r), z) =
            f (if j then finRotate (n + 3) i else i) ((u, 0), z)) ∧
      (∀ i, (G i '' box r) ∩ (G (finRotate (n + 3) i) '' box r) =
        f (finRotate (n + 3) i) '' ((Icc (-r) r ×ˢ {0}) ×ˢ Icc (-r) r)) ∧
      ∀ i j, i ≠ j → finRotate (n + 3) i ≠ j → finRotate (n + 3) j ≠ i →
        Disjoint (G i '' box r) (G j '' box r) := by
  classical
  have ahi (i : Fin (n + 3)) (j : Bool) (u z : ℝ)
      (hu : u ∈ Icc (-R i) (R i)) (hz : z ∈ Icc (-R i) (R i)) :
      F i ((u, if j then R i else -R i), z) =
        f (if j then finRotate (n + 3) i else i) ((u, 0), z) := by
    have hx : ((u, 0), z) ∈ box (R i) :=
      ⟨⟨hu, neg_nonpos.mpr (hR i).le, (hR i).le⟩, hz⟩
    have ax7 := e4p i j (mem_image_of_mem _ hx)
    have d6t := gb8 i j ((u, 0), z) hx
    simp only [mul_zero, add_zero] at d6t
    rw [zF i, Function.comp_apply]
    cases j
    · change (H i).symm
        (aYr (R i) (σ i false) (σ i true) ((u, -R i), z)) =
          f i ((u, 0), z)
      rw [(e4q (hR i) (hσ i)).2.2.1]
      rw [← d6t]
      exact (H i).left_inv ax7
    · change (H i).symm
        (aYr (R i) (σ i false) (σ i true) ((u, R i), z)) =
          f (finRotate (n + 3) i) ((u, 0), z)
      rw [(e4q (hR i) (hσ i)).2.2.2]
      rw [← d6t]
      exact (H i).left_inv ax7
  obtain ⟨q, hq, bj8⟩ :=
    (Set.toFinite (univ : Set (Fin (n + 3)))).eit R hε
  have hqR (i : Fin (n + 3)) : q < R i := bj8 i (mem_univ i) (hR i)
  obtain ⟨ρ, hρ, _, _, rJA⟩ :=
    P.acQ0 hP amM t ht R hR F
      (fun i => (hF i).continuousOn) lP f hfzero (q := q) (ε := q) hq.1 hq.1
  obtain ⟨r, G, hr, hrR, acg⟩ :=
    acKO R hR F hF acQZ A c ju adH
      (fun i j x => f (if j then finRotate (n + 3) i else i) x) ahi hρ.1
  simp only [forall_and] at acg
  rcases acg with ⟨d79, anu, bqU, a15, cgl, cvO, bgb,
    acQ1, acQ2⟩
  have hrq : r < q := hr.2.trans hρ.2
  have cFZ (i : Fin (n + 3)) :=
    (H i).acQ3 hr.1 (hR i) (hrR i).le (hσ i)
      (F i) (zF i) (hsource i) (yI i)
  have acQ4 (i : Fin (n + 3)) :
      G i = (H i).symm ∘ aYr r (σ i false) (σ i true) := by
    rw [d79 i]
    exact (cFZ i).1
  have gWU (i : Fin (n + 3)) : G i '' box r =
      (H i).symm '' ((Icc (-r) r ×ˢ Icc (σ i false) (σ i true)) ×ˢ Icc (-r) r) := by
    rw [d79 i]
    exact (cFZ i).2.2.1
  have htarget (i : Fin (n + 3)) :
      (Icc (-r) r ×ˢ Icc (σ i false) (σ i true)) ×ˢ Icc (-r) r ⊆ (H i).target :=
    (cFZ i).2.2.2.2.1
  have gLO (i : Fin (n + 3)) : ∀ x ∈ box r,
      H i (G i x) = aYr r (σ i false) (σ i true) x := by
    rw [d79 i]
    exact (cFZ i).2.2.2.2.2
  have cUC (i : Fin (n + 3)) :
      G i '' (({0} ×ˢ Icc (-r) r) ×ˢ {0}) = P.aT2 t i := by
    rw [d79 i]
    calc
      (F i ∘ aYr r (-R i) (R i)) ''
          (({0} ×ˢ Icc (-r) r) ×ˢ {0}) =
        F i '' (aYr r (-R i) (R i) ''
          (({0} ×ˢ Icc (-r) r) ×ˢ {0})) :=
        (image_image (F i) (aYr r (-R i) (R i))
          (({0} ×ˢ Icc (-r) r) ×ˢ {0})).symm
      _ = F i '' (({0} ×ˢ Icc (-R i) (R i)) ×ˢ {0}) := by
        rw [ri2 hr.1 (show -R i < R i by linarith [hR i])]
      _ = _ := lP i
  have ku0 (i : Fin (n + 3)) : box q ⊆ box (R i) := by
    have hI : Icc (-q) q ⊆ Icc (-R i) (R i) := by
      intro x hx
      exact ⟨(neg_le_neg (hqR i).le).trans hx.1, hx.2.trans (hqR i).le⟩
    intro x hx
    exact ⟨⟨hI hx.1.1, hI hx.1.2⟩, hI hx.2⟩
  refine ⟨r, G, ⟨hr.1, hrq.trans hq.2⟩, hrR, ?_, ?_, ?_⟩
  · intro i
    exact ⟨d79 i, acQ4 i, anu i, bqU i, a15 i, cgl i,
      cvO i, bgb i, acQ1 i, cUC i, gLO i, acQ2 i⟩
  · intro i
    let j := finRotate (n + 3) i
    have gaU : f j '' box q ⊆ (H i).source := by
      rintro _ ⟨x, hx, rfl⟩
      exact e4p i true ⟨x, ku0 i hx, rfl⟩
    have gaV : f j '' box q ⊆ (H j).source := by
      rintro _ ⟨x, hx, rfl⟩
      exact e4p j false ⟨x, ku0 j hx, rfl⟩
    have nkg : ∀ x ∈ box q,
        H i (f j x) = ((x.1.1, σ i true + k i true * x.1.2), x.2) :=
      fun x hx => gb8 i true x (ku0 i hx)
    have dYy : ∀ x ∈ box q,
        H j (f j x) = ((x.1.1, σ j false + k j false * x.1.2), x.2) :=
      fun x hx => gb8 j false x (ku0 j hx)
    have eq7 :
        ((H i).symm '' ((Icc (-r) r ×ˢ Icc (σ i false) (σ i true)) ×ˢ Icc (-r) r)) ∩
          ((H j).symm '' ((Icc (-r) r ×ˢ Icc (σ j false) (σ j true)) ×ˢ Icc (-r) r)) ⊆
            f j '' box q := by
      rw [← gWU i, ← gWU j, a15 i, a15 j]
      exact ((rJA r hr.2.le).1 i).trans (image_mono interior_subset)
    have kS := (H i).acQ5 (H j) (f j)
      hr.1 hrq.le (hσ i).le (hσ j).le (hk i true) (hk j false)
      (htarget i) (htarget j) gaU gaV nkg dYy eq7
    rw [← gWU i, ← gWU j] at kS
    exact kS
  · intro i j hij hi hj
    rw [a15 i, a15 j]
    exact (rJA r hr.2.le).2 i j hij hi hj
end Polygon
end
section
open Set unitInterval
namespace Geometry.SimplicialComplex
variable {E X κ : Type*} [Qa E] [Qc ℝ E]
  [Qd X] [Finite κ]
theorem acIW
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (J : κ → SimplicialComplex ℝ E) (hJK : ∀ i, J i ≤ K)
    (hcover : K.space ⊆ ⋃ i, (J i).space)
    (H : ∀ i, C(I × (J i).space, X))
    (hagree : ∀ i j (t : I) (x : E) (hi : x ∈ (J i).space) (hj : x ∈ (J j).space),
      H i (t, ⟨x, hi⟩) = H j (t, ⟨x, hj⟩)) :
    ∃ G : C(I × K.space, X), ∀ i (t : I) (x : (J i).space),
      G (t, ⟨x, zV (hJK i) x.property⟩) = H i (t, x) := by
  classical
  let S : κ → Set (I × K.space) := fun i => {z | (z.2 : E) ∈ (J i).space}
  let p (i : κ) : C(S i, I × (J i).space) :=
    ⟨fun z => (z.val.1, ⟨z.val.2, z.property⟩),
      (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)⟩
  let F (i : κ) : C(S i, X) := (H i).comp (p i)
  have hF : ∀ i j (z : I × K.space) (hi : z ∈ S i) (hj : z ∈ S j),
      F i ⟨z, hi⟩ = F j ⟨z, hj⟩ := by
    intro i j z hi hj
    exact hagree i j z.1 z.2 hi hj
  have hS : ⋃ i, S i = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro z
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover z.2.property)
    exact ⟨i, hi⟩
  let g := Set.liftCover S (fun i => F i) hF hS
  have hval (i : κ) (z : S i) : g z = F i z := Set.liftCover_coe z
  have hg : Qi g := by
    apply (locallyFinite_of_finite S).continuous hS
    · intro i
      exact ((J i).adC (hK.subset (hJK i))).isClosed.preimage
        (continuous_subtype_val.comp continuous_snd)
    · intro i
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : (S i).domRestrict g = F i := funext (hval i)
      rw [heq]
      exact (F i).continuous
  refine ⟨⟨g, hg⟩, ?_⟩
  intro i t x
  exact hval i ⟨(t, ⟨x, zV (hJK i) x.property⟩), x.property⟩
theorem rgu
    [FiniteDimensional ℝ E] {V ι : Type*} [Qa V] [Qc ℝ V]
    [FiniteDimensional ℝ V] [Nonempty X]
    (e : ι → Qb X V)
    (ejG : ∀ x : X, ∃ i, x ∈ (e i).source)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (J : κ → SimplicialComplex ℝ E) (hJK : ∀ i, J i ≤ K)
    (hcover : K.space ⊆ ⋃ i, (J i).space)
    (H : ∀ i, C(I × (J i).space, X))
    (hagree : ∀ i j (t : I) (x : E) (hi : x ∈ (J i).space) (hj : x ∈ (J j).space),
      H i (t, ⟨x, hi⟩) = H j (t, ⟨x, hj⟩))
    (f : κ → E → X) (hf : ∀ i, e5 e (f i) (J i).space)
    (hfinal : ∀ i (x : (J i).space), H i (1, x) = f i x) :
    ∃ (G : C(I × K.space, X)) (q : E → X),
      (∀ i (t : I) (x : (J i).space),
        G (t, ⟨x, zV (hJK i) x.property⟩) = H i (t, x)) ∧
      (∀ x : K.space, G (1, x) = q x) ∧
      (∀ i, EqOn q (f i) (J i).space) ∧ e5 e q K.space := by
  classical
  obtain ⟨G, hG⟩ := K.acIW hK J hJK hcover H hagree
  let q : E → X := fun x => if hx : x ∈ K.space then G (1, ⟨x, hx⟩) else Classical.ofNonempty
  have hq (x : K.space) : q x = G (1, x) := by simp only [q, dif_pos x.property]
  have hqi (i : κ) : EqOn q (f i) (J i).space := by
    intro x hx
    exact (hq ⟨x, zV (hJK i) hx⟩).trans
      ((hG i 1 ⟨x, hx⟩).trans (hfinal i ⟨x, hx⟩))
  have hqc : Qg q K.space := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : K.space.domRestrict q = fun x : K.space => G (1, x) := funext hq
    rw [heq]
    exact G.continuous.comp (continuous_const.prodMk continuous_id)
  refine ⟨G, q, hG, fun x => (hq x).symm, hqi, ?_⟩
  exact dJD ejG lV K hK J
    (fun i => hK.subset (hJK i)) hqc (fun i => (hf i).congr (hqi i).symm) hcover
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace aJT
theorem rFW {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (i : Fin 4) : ∃ A : ab0 a b ≃ₜ cNc a b i,
      A.f8 ∧ ∀ p, (A p : ℝ × ℝ) = rotation i p := by
  obtain ⟨e, he, _⟩ := niV ha hab
  obtain ⟨_, ⟨K, hK, hKS, _⟩, _⟩ := he.symm
  have hPL : fF (rotation i) (ab0 a b) :=
    ⟨K, hK, hKS, K.wY (rotation i)⟩
  have hex := hPL.akI (rotation_injective i).injOn
  rw [rFX] at hex
  exact hex
theorem iQh {a b c d : ℝ}
    (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hcd : c < d) :
    ∃ H : shell a b ≃ₜ shell c d, H.f8 ∧
      ∀ x : shell a b,
        ‖(H x : ℝ × ℝ)‖ = aZl a b c d ‖(x : ℝ × ℝ)‖ ∧
        (‖(x : ℝ × ℝ)‖ = a → (H x : ℝ × ℝ) = (c / a) • (x : ℝ × ℝ)) ∧
        (‖(x : ℝ × ℝ)‖ = b → (H x : ℝ × ℝ) = (d / b) • (x : ℝ × ℝ)) := by
  obtain ⟨e, he, heval⟩ := rFM ha hab hc hcd
  choose A hA a53 using rFW ha hab
  choose B hB a2K using rFW hc hcd
  let F (i : Fin 4) := (A i).symm.trans (e.trans (B i))
  have hF (i : Fin 4) : (F i).f8 := (hA i).symm.trans (he.trans (hB i))
  have acIX (i : Fin 4) (p : ab0 a b) :
      (F i (A i p) : ℝ × ℝ) = rotation i (e p) := by
    change (B i (e ((A i).symm (A i p))) : ℝ × ℝ) = _
    rw [(A i).symm_apply_apply, a2K]
  have hpoint (i : Fin 4) (x : cNc a b i) :
      (x : ℝ × ℝ) = rotation i ((A i).symm x) :=
    (congrArg Subtype.val ((A i).apply_symm_apply x)).symm.trans (a53 i _)
  have bkx (i : Fin 4) (x : cNc a b i) :
      (F i x : ℝ × ℝ) = rotation i (e ((A i).symm x)) := by
    have h := acIX i ((A i).symm x)
    simpa only [(A i).apply_symm_apply] using h
  have adq (i j : Fin 4) (x : cNc a b i) :
      (x : ℝ × ℝ) ∈ cNc a b j ↔ (F i x : ℝ × ℝ) ∈ cNc c d j := by
    rw [hpoint i x, bkx]
    exact acIY ha hc ((A i).symm x).property
      (e ((A i).symm x)).property (heval _).2.1 (heval _).2.2.1 i j
  have hagree (i j : Fin 4) (x : ℝ × ℝ)
      (hi : x ∈ cNc a b i) (hj : x ∈ cNc a b j) :
      (F i ⟨x, hi⟩ : ℝ × ℝ) = F j ⟨x, hj⟩ := by
    rw [bkx, bkx]
    apply acIZ ha (fun p => (e p : ℝ × ℝ)) (aZl a b c d)
      (fun p => ⟨(heval p).1, (heval p).2.1.mp, (heval p).2.2.1.mp⟩)
    exact (hpoint i ⟨x, hi⟩).symm.trans (hpoint j ⟨x, hj⟩)
  obtain ⟨G, hG, axV⟩ := Homeomorph.cwF
    (cNc a b) (cNc c d) F hF adq hagree
  let H := (Homeomorph.setCongr (i3D a b).symm).trans
    (G.trans (Homeomorph.setCongr (i3D c d)))
  have anh (i : Fin 4) (x : cNc a b i) :
      (H ⟨x, rFY a b i x.property⟩ : ℝ × ℝ) = F i x :=
    axV i x
  refine ⟨H, hG.setCongr (i3D a b) (i3D c d), ?_⟩
  intro x
  have cRE : (x : ℝ × ℝ) ∈ ⋃ i, cNc a b i := by
    rw [i3D]
    exact x.property
  obtain ⟨i, hi⟩ := mem_iUnion.mp cRE
  let p := (A i).symm ⟨x, hi⟩
  have hxval : (x : ℝ × ℝ) = rotation i p := hpoint i ⟨x, hi⟩
  have gX8 : (H x : ℝ × ℝ) = rotation i (e p) :=
    (anh i ⟨x, hi⟩).trans (bkx i ⟨x, hi⟩)
  have hnorm : ‖(x : ℝ × ℝ)‖ = (p : ℝ × ℝ).2 := by
    rw [hxval, i3E, i3F p.property]
  refine ⟨?_, ?_, ?_⟩
  · rw [gX8, i3E, i3F (e p).property, (heval p).1, hnorm]
  · intro hx
    rw [hnorm] at hx
    rw [gX8, (heval p).2.2.2.1 hx, rFZ, ← hxval]
  · intro hx
    rw [hnorm] at hx
    rw [gX8, (heval p).2.2.2.2 hx, rFZ, ← hxval]
end aJT
end
section
open Set
namespace Polygon
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}
theorem acUM (P : Polygon E (n + 3))
    (hP : P.vH) (hinj : Function.Injective P)
    (A : E → ℝ) (hA : Qg A (P.boundary ℝ))
    (hneg : ∃ x ∈ P.boundary ℝ, A x < 0)
    (hpos : ∃ x ∈ P.boundary ℝ, 0 < A x) :
    ∃ a b : E, a ≠ b ∧ a ∈ P.boundary ℝ ∧ A a = 0 ∧
      b ∈ P.boundary ℝ ∧ A b = 0 := by
  obtain ⟨u, hu, huA⟩ := hneg
  obtain ⟨v, hv, hvA⟩ := hpos
  have huv : u ≠ v := by
    intro h
    exact lt_asymm (h ▸ huA) hvA
  obtain ⟨U, V, hU, hV, hcover, hinter⟩ := P.e1m hP hinj hu hv huv
  have hUs : U ⊆ P.boundary ℝ := subset_union_left.trans hcover.subset
  have hVs : V ⊆ P.boundary ℝ := subset_union_right.trans hcover.subset
  obtain ⟨a, ha, haA⟩ := hU.isConnected.isPreconnected.intermediate_value
    (hU.1 (by simp : u ∈ ({u, v} : Set E)))
    (hU.1 (by simp : v ∈ ({u, v} : Set E))) (hA.mono hUs) ⟨huA.le, hvA.le⟩
  obtain ⟨b, hb, hbA⟩ := hV.isConnected.isPreconnected.intermediate_value
    (hV.1 (by simp : u ∈ ({u, v} : Set E)))
    (hV.1 (by simp : v ∈ ({u, v} : Set E))) (hA.mono hVs) ⟨huA.le, hvA.le⟩
  refine ⟨a, b, ?_, hUs ha, haA, hVs hb, hbA⟩
  intro hab
  have hmark := hinter.subset ⟨ha, hab.symm ▸ hb⟩
  have heq : a = u ∨ a = v := by
    simpa only [mem_insert_iff, mem_singleton_iff] using hmark
  rcases heq with rfl | rfl
  · exact huA.ne haA
  · exact hvA.ne' haA
theorem acUN (P : Polygon E (n + 3))
    (hP : P.vH) (hinj : Function.Injective P) (A : E → ℝ)
    (hneg : IsPreconnected (P.boundary ℝ ∩ {x | A x < 0}))
    (hpos : IsPreconnected (P.boundary ℝ ∩ {x | 0 < A x}))
    (ajv : ∀ x ∈ P.boundary ℝ, A x = 0 →
      x ∈ closure (P.boundary ℝ ∩ {y | A y < 0}) ∧
        x ∈ closure (P.boundary ℝ ∩ {y | 0 < A y}))
    {a b : E} (hab : a ≠ b) (ha : a ∈ P.boundary ℝ) (haA : A a = 0)
    (hb : b ∈ P.boundary ℝ) (hbA : A b = 0) :
    P.boundary ℝ ∩ {x | A x = 0} = {a, b} := by
  obtain ⟨U, V, hU, hV, hcover, hinter⟩ := P.e1m hP hinj ha hb hab
  have hUs : U ⊆ P.boundary ℝ := subset_union_left.trans hcover.subset
  have hVs : V ⊆ P.boundary ℝ := subset_union_right.trans hcover.subset
  have hUc := hU.isCompact.isClosed
  have hVc := hV.isCompact.isClosed
  have rKF (x : E) (hx : x ∈ ({a, b} : Set E)) : A x = 0 := by
    have heq : x = a ∨ x = b := by
      simpa only [mem_insert_iff, mem_singleton_iff] using hx
    rcases heq with rfl | rfl
    · exact haA
    · exact hbA
  have hsplit {W : Set E} (hW : IsPreconnected W) (hWs : W ⊆ P.boundary ℝ)
      (hnz : ∀ x ∈ W, A x ≠ 0) : W ⊆ U ∨ W ⊆ V := by
    apply isPreconnected_iff_subset_of_disjoint_closed.mp hW U V hUc hVc
      (hWs.trans hcover.symm.subset)
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx, hxU, hxV⟩
    exact hnz x hx (rKF x (hinter.subset ⟨hxU, hxV⟩))
  have m6z := hsplit hneg inter_subset_left (fun x hx => (show A x < 0 from hx.2).ne)
  have c5S := hsplit hpos inter_subset_left (fun x hx => (show 0 < A x from hx.2).ne')
  have eB8 : ¬ P.boundary ℝ ⊆ U := by
    obtain ⟨x, hxV, cD9⟩ := hV.sdiff_nonempty
    exact fun h => cD9 (hinter.subset ⟨h (hVs hxV), hxV⟩)
  have fu6 : ¬ P.boundary ℝ ⊆ V := by
    obtain ⟨x, hxU, cD9⟩ := hU.sdiff_nonempty
    exact fun h => cD9 (hinter.subset ⟨hxU, h (hUs hxU)⟩)
  have oL {Z : Set E} (hZ : IsClosed Z)
      (hnZ : P.boundary ℝ ∩ {x | A x < 0} ⊆ Z)
      (hpZ : P.boundary ℝ ∩ {x | 0 < A x} ⊆ Z) : P.boundary ℝ ⊆ Z := by
    intro x hx
    rcases lt_trichotomy (A x) 0 with hn | hz | hp
    · exact hnZ ⟨hx, hn⟩
    · exact (closure_minimal hpZ hZ) (ajv x hx hz).2
    · exact hpZ ⟨hx, hp⟩
  have l9D : P.boundary ℝ ∩ {x | A x = 0} ⊆ {a, b} := by
    rcases m6z with hnU | hnV
    · rcases c5S with hpU | hpV
      · exact (eB8 (oL hUc hnU hpU)).elim
      · intro x hx
        obtain ⟨hxn, hxp⟩ := ajv x hx.1 hx.2
        exact hinter.subset ⟨closure_minimal hnU hUc hxn, closure_minimal hpV hVc hxp⟩
    · rcases c5S with hpU | hpV
      · intro x hx
        obtain ⟨hxn, hxp⟩ := ajv x hx.1 hx.2
        exact hinter.subset ⟨closure_minimal hpU hUc hxp, closure_minimal hnV hVc hxn⟩
      · exact (fu6 (oL hVc hnV hpV)).elim
  refine Subset.antisymm l9D ?_
  intro x hx
  exact ⟨hUs (hU.1 hx), rKF x hx⟩
theorem qU1 (P : Polygon E (n + 3))
    (hP : P.vH) (hinj : Function.Injective P)
    (A : E → ℝ) (hA : Qg A (P.boundary ℝ))
    (hneg : IsPreconnected (P.boundary ℝ ∩ {x | A x < 0}))
    (hpos : IsPreconnected (P.boundary ℝ ∩ {x | 0 < A x}))
    (ajv : ∀ x ∈ P.boundary ℝ, A x = 0 →
      x ∈ closure (P.boundary ℝ ∩ {y | A y < 0}) ∧
        x ∈ closure (P.boundary ℝ ∩ {y | 0 < A y}))
    (dYj : ∃ x ∈ P.boundary ℝ, A x < 0)
    (dYk : ∃ x ∈ P.boundary ℝ, 0 < A x) :
    (P.boundary ℝ ∩ {x | A x = 0}).ncard = 2 := by
  obtain ⟨a, b, hab, ha, haA, hb, hbA⟩ :=
    P.acUM hP hinj A hA dYj dYk
  exact ncard_eq_two.mpr ⟨a, b, hab,
    P.acUN hP hinj A hneg hpos ajv hab ha haA hb hbA⟩
end Polygon
end
section
open Set
namespace Set
variable {E : Type*} [Qa E] [Qc ℝ E]
theorem Subsingleton.dIe {s : Set E} (hs : s.Subsingleton) :
    aP9 s 0 := by
  apply kus
    (fun i : Empty => i.elim) (fun i : Empty => i.elim)
    (fun i => i.elim) (fun i => i.elim) hs
  simp only [iUnion_of_empty, union_empty]
end Set
namespace Polygon
variable {E : Type*} [Qa E] [Qc ℝ E] {n : ℕ}
theorem qVI (P : Polygon E (n + 3))
    (hinj : Function.Injective P) (hP : P.vH) :
    asa (P.boundary ℝ) := by
  apply egz (fun _ : Unit => n) (fun _ => P)
    (fun _ => ⟨hinj, hP⟩)
  · simp only [iUnion_const]
  · intro i j hij
    exact (hij (Subsingleton.elim i j)).elim
theorem dIe (P : Polygon E (n + 3))
    (hinj : Function.Injective P) (hP : P.vH) :
    aP9 (P.boundary ℝ) 0 :=
  (P.qVI hinj hP).dIe
end Polygon
end
section
open Set Filter
open scoped Topology
variable {E : Type*} [Qa E] [Qc ℝ E]
theorem Continuous.acVw
    {u v : ℝ → E} (hu : Qi u) (hv : Qi v)
    {U : Set E} (hU : IsOpen U) (acW : segment ℝ (u 0) (v 0) ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℝ, |z| < δ → segment ℝ (u z) (v z) ⊆ U := by
  let F : ℝ × ℝ → E := fun w => (1 - w.2) • u w.1 + w.2 • v w.1
  have hF : Qi F :=
    ((continuous_const.sub continuous_snd).smul (hu.comp continuous_fst)).add
      (continuous_snd.smul (hv.comp continuous_fst))
  have hzero (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : F (0, t) ∈ U := by
    apply acW
    rw [segment_eq_image]
    exact ⟨t, ht, rfl⟩
  have ae3 : ∀ᶠ z : ℝ in 𝓝 0, ∀ t ∈ Icc (0 : ℝ) 1, F (z, t) ∈ U :=
    isCompact_Icc.eventually_forall_of_forall_eventually
      (fun t ht => (hU.preimage hF).mem_nhds (hzero t ht))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ae3
  refine ⟨δ, hδ, ?_⟩
  intro z hz
  have aYy : z ∈ Metric.ball (0 : ℝ) δ := by
    simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hz
  rw [segment_eq_image]
  rintro _ ⟨t, ht, rfl⟩
  exact hball aYy t ht
namespace Geometry.SimplicialComplex
theorem acVx
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hbound : ∀ t ∈ K.faces, t.card ≤ 3)
    {s : Finset E} (hs : s ∈ K.faces) (hcard : s.card = 3)
    {a p : E} (ha : a ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    (hp : p ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    (C : E →ₗ[ℝ] ℝ)
    (adH : ∀ x : E, x ∈ affineSpan ℝ (s : Set E) ↔ C x = 0) :
    ∃ U : Set E, IsOpen U ∧ segment ℝ a p ⊆ U ∧
      ∀ x ∈ U, x ∈ K.space ↔ C x = 0 := by
  have acW : segment ℝ a p ⊆ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) :=
    (convex_convexHull ℝ (s : Set E)).intrinsicInterior.segment_subset ha hp
  have hlocal (x : segment ℝ a p) :=
    K.fta hK hbound hs hcard (acW x.property)
  choose U hU hxU hKU using hlocal
  refine ⟨⋃ x, U x, isOpen_iUnion hU, ?_, ?_⟩
  · intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  · intro x hx
    obtain ⟨y, hxy⟩ := mem_iUnion.mp hx
    exact (show x ∈ K.space ↔ x ∈ affineSpan ℝ (s : Set E) from
      ⟨fun h => ((hKU y).subset ⟨h, hxy⟩).1,
        fun h => ((hKU y).symm.subset ⟨h, hxy⟩).1⟩).trans (adH x)
theorem acVy
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hbound : ∀ t ∈ K.faces, t.card ≤ 3)
    {s : Finset E} (hs : s ∈ K.faces) (hcard : s.card = 3)
    (u v : ℝ → E) (hu : Qi u) (hv : Qi v)
    (hu0 : u 0 ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    (hv0 : v 0 ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    (C : E →ₗ[ℝ] ℝ)
    (adH : ∀ x : E, x ∈ affineSpan ℝ (s : Set E) ↔ C x = 0)
    (huC : ∀ z, C (u z) = z) (hvC : ∀ z, C (v z) = z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℝ, |z| < δ → z ≠ 0 →
      Disjoint (segment ℝ (u z) (v z)) K.space := by
  obtain ⟨U, hU, acW, hKU⟩ :=
    K.acVx hK hbound hs hcard hu0 hv0 C adH
  obtain ⟨δ, hδ, aDQ⟩ := hu.acVw hv hU acW
  refine ⟨δ, hδ, ?_⟩
  intro z hz hz0
  apply disjoint_left.mpr
  intro x hx hxK
  have hxC : C x = 0 := (hKU x (aDQ z hz hx)).mp hxK
  obtain ⟨a, b, _, _, hab, rfl⟩ := hx
  have heq : C (a • u z + b • v z) = z := by
    rw [map_add, map_smul, map_smul, huC, hvC, smul_eq_mul, smul_eq_mul,
      ← add_mul, hab, one_mul]
  exact hz0 (heq.symm.trans hxC)
variable [FiniteDimensional ℝ E]
theorem acQC
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hbound : ∀ t ∈ K.faces, t.card ≤ 3)
    {s : Finset E} (hs : s ∈ K.faces) (hcard : s.card = 3)
    (u v : ℝ → E) (hu : Qi u) (hv : Qi v)
    (hu0 : u 0 ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    (hv0 : v 0 ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    (C : E →ₗ[ℝ] ℝ)
    (adH : ∀ x : E, x ∈ affineSpan ℝ (s : Set E) ↔ C x = 0)
    (huC : ∀ z, C (u z) = z) (hvC : ∀ z, C (v z) = z)
    {d q : Set E} (hd : c8 (ℝ × ℝ) d q)
    (A : E →ᵃ[ℝ] ℝ) (hA : A.linear ≠ 0) (hdim : Module.finrank ℝ E = 3)
    (aiW : d ⊆ {x | A x = 0}) (hqK : q ⊆ K.space)
    (huA : ∀ z, A (u z) = 0) (hvA : ∀ z, A (v z) = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℝ, |z| < δ → z ≠ 0 → (u z ∈ d ↔ v z ∈ d) := by
  obtain ⟨δ, hδ, kO⟩ :=
    K.acVy hK hbound hs hcard
      u v hu hv hu0 hv0 C adH huC hvC
  refine ⟨δ, hδ, ?_⟩
  intro z hz hz0
  apply hd.rK2 A hA hdim aiW
    (convex_segment (𝕜 := ℝ) (u z) (v z)).isPreconnected
    (((convex_singleton (0 : ℝ)).affine_preimage A).segment_subset (huA z) (hvA z))
    ((kO z hz hz0).mono_right hqK)
    (left_mem_segment ℝ (u z) (v z)) (right_mem_segment ℝ (u z) (v z))
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Set
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem c8.m3z
    {s : Set E} {a b : E} (hs : c8 ℝ s {a, b}) (hab : a ≠ b)
    {α β : ℝ} (hαβ : α < β) (j : Bool) :
    let t := if j then β else α
    let u := if j then α else β
    c8 ℝ (s ×ˢ {t}) {(a, t), (b, t)} ∧
      c8 ℝ (({a, b} ×ˢ Icc α β) ∪ (s ×ˢ {u})) {(a, t), (b, t)} ∧
      (s ×ˢ {t}) ∪ (({a, b} ×ˢ Icc α β) ∪ (s ×ˢ {u})) =
        ({a, b} ×ˢ Icc α β) ∪ (s ×ˢ {α, β}) ∧
      (s ×ˢ {t}) ∩ (({a, b} ×ˢ Icc α β) ∪ (s ×ˢ {u})) =
        {(a, t), (b, t)} := by
  let t := if j then β else α
  let u := if j then α else β
  let A := s ×ˢ {t}
  let W := ({a, b} ×ˢ Icc α β) ∪ (s ×ˢ {u})
  let Q := ({a, b} ×ˢ Icc α β) ∪ (s ×ˢ {α, β})
  let Z := ({(a, t), (b, t)} : Set (E × ℝ))
  have htm : t ∈ Icc α β := by cases j <;> simp [t, hαβ.le]
  have htu : t ≠ u := by cases j <;> simp [t, u, hαβ.ne, hαβ.ne']
  have kH : c8 ℝ A Z := by
    have h := hs.prod_singleton t
    have he : ({a, b} : Set E) ×ˢ {t} = Z := by
      ext x
      simp only [Z, mem_prod, mem_insert_iff, mem_singleton_iff, Prod.ext_iff]
      tauto
    rw [he] at h
    exact h
  have afm : c8 (ℝ × ℝ) (s ×ˢ Icc α β) Q :=
    hs.prod (aa2 hαβ)
  have hcover : A ∪ W = Q := by
    ext x
    cases j <;> simp only [A, W, Q, t, u, Bool.false_eq_true, ite_false, ite_true,
      mem_union, mem_prod, mem_insert_iff, mem_singleton_iff] <;> tauto
  have hinter : A ∩ W = Z := by
    ext x
    constructor
    · rintro ⟨hxA, hxW | hxW⟩
      · rcases hxW.1 with ha | hb
        · exact Or.inl (Prod.ext ha hxA.2)
        · exact Or.inr (Prod.ext hb hxA.2)
      · exact False.elim (htu (hxA.2.symm.trans hxW.2))
    · rintro (rfl | rfl)
      · exact ⟨⟨hs.1 (Or.inl rfl), rfl⟩, Or.inl ⟨Or.inl rfl, htm⟩⟩
      · exact ⟨⟨hs.1 (Or.inr rfl), rfl⟩, Or.inl ⟨Or.inr rfl, htm⟩⟩
  have hne : (a, t) ≠ (b, t) := fun he => hab (congrArg Prod.fst he)
  obtain ⟨V, hV, hAV, hIV⟩ := afm.bG2 kH
    (subset_union_left.trans hcover.subset) hne
  have hVW : V = W := by
    ext x
    have hc := Set.ext_iff.mp hcover x
    have hi := Set.ext_iff.mp hinter x
    have hcV := Set.ext_iff.mp hAV x
    have hiV := Set.ext_iff.mp hIV x
    change (x ∈ A ∨ x ∈ W) ↔ x ∈ Q at hc
    change (x ∈ A ∧ x ∈ W) ↔ x ∈ Z at hi
    change (x ∈ A ∨ x ∈ V) ↔ x ∈ Q at hcV
    change (x ∈ A ∧ x ∈ V) ↔ x ∈ Z at hiV
    by_cases hxA : x ∈ A
    · constructor
      · exact fun hx => (hi.mpr (hiV.mp ⟨hxA, hx⟩)).2
      · exact fun hx => (hiV.mpr (hi.mp ⟨hxA, hx⟩)).2
    · constructor
      · exact fun hx => (hc.mpr (hcV.mp (Or.inr hx))).resolve_left hxA
      · exact fun hx => (hcV.mpr (hc.mp (Or.inr hx))).resolve_left hxA
  have hW : c8 ℝ W Z := by
    rw [← hVW]
    exact hV
  exact ⟨kH, hW, hcover, hinter⟩
end Set
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [Qf E]
  {ι : Type*} [Finite ι] [Nonempty ι]
theorem kuU
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hz : (0 : E) ∈ K.vertices) (hint : (0 : E) ∈ interior K.space)
    (c : E ≃L[ℝ] (ι → ℝ)) :
    ∃ (C : Set E) (L : (ι ⊕ ι) → E →ₗ[ℝ] ℝ)
      (H : (K.jZ 0).space ≃ₜ C),
      Qe C ∧ Convex ℝ C ∧ (0 : E) ∈ interior C ∧
      (∀ i, L i ≠ 0) ∧ C = {x | ∀ i, L i x ≤ 1} ∧ H.f8 ∧
      (∀ x : (K.jZ 0).space,
        (x : E) ∈ (K.link 0).space ↔ (H x : E) ∈ frontier C) ∧
      ∀ A : E →ₗ[ℝ] ℝ, (K.link 0).aTV A.toAffineMap →
        ∀ x : (K.jZ 0).space,
          (A (H x : E) = 0 ↔ A (x : E) = 0) ∧
          (0 ≤ A (H x : E) ↔ 0 ≤ A (x : E)) := by
  obtain ⟨C, L, _, hC, hcv, hC0, hCU, hdisj, hlocal, hL, hrep, _, _⟩ :=
    K.fuz hK hz isOpen_interior hint c
  have oL : (K.jZ 0).space ∩ frontier C = frontier C := by
    apply inter_eq_right.mpr
    intro x hx
    have hxC := hC.isClosed.frontier_subset hx
    exact (hlocal.subset ⟨interior_subset (hCU hxC), hxC⟩).1
  obtain ⟨e, he, heA⟩ := K.qQv
    hK hC hcv hC0 hdisj L hL hrep
  let d := e.trans (Homeomorph.setCongr oL)
  have hd : d.f8 := he.setCongr rfl oL
  obtain ⟨x, hx⟩ := nonempty_frontier_iff.mpr
    ⟨⟨0, interior_subset hC0⟩, hC.ne_univ⟩
  have hne : (K.link 0).space.Nonempty := ⟨d.symm ⟨x, hx⟩, (d.symm ⟨x, hx⟩).property⟩
  obtain ⟨g, H, hH, hHg, hg0, hbase, acX⟩ :=
    hd.mY7 K hK hz hne hC hcv hC0
  have hsub := zV (K.c4x 0)
  have aas (y : (K.link 0).space) :
      H ⟨y, hsub y.property⟩ = ⟨d y, hC.isClosed.frontier_subset (d y).property⟩ := by
    apply Subtype.ext
    exact (hHg ⟨y, hsub y.property⟩).trans (hbase y)
  refine ⟨C, L, H, hC, hcv, hC0, hL, hrep, hH,
    H.aH0 d hsub hC.isClosed.frontier_subset aas, ?_⟩
  intro A hA y
  by_cases hy0 : (y : E) = 0
  · have hHy : (H y : E) = 0 := (hHg y).trans (by rw [hy0, hg0])
    constructor <;> rw [hHy, hy0]
  · obtain ⟨z, bps, r, hr, hyr⟩ := dts y.property hy0
    have hval : (H y : E) = r • (d ⟨z, bps⟩ : E) := by
      rw [hHg y, hyr]
      exact acX ⟨z, bps⟩ r ⟨hr.1.le, hr.2⟩
    have hmarks := heA A hA ⟨z, bps⟩
    change (A (d ⟨z, bps⟩ : E) = 0 ↔ A z = 0) ∧
      (0 ≤ A (d ⟨z, bps⟩ : E) ↔ 0 ≤ A z) at hmarks
    rw [hval, hyr, map_smul, map_smul]
    simpa only [smul_eq_mul, mul_eq_zero, hr.1.ne', false_or,
      mul_nonneg_iff_of_pos_left hr.1] using hmarks
end Geometry.SimplicialComplex
end
section
open Set Geometry unitInterval
namespace OpenPartialHomeomorph
theorem acWN
    {M E G ι : Type*} [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    (e : ι → OpenPartialHomeomorph M E)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz E)
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source)
    {C A R : Set M} (hC : IsCompact C) (fzh : A ⊆ interior C) (hAR : A ⊆ R)
    (K J : SimplicialComplex ℝ G) (hK : K.faces.Finite) (hJ : J.faces.Finite)
    (H : C ≃ₜ K.space) (F : M → G) (hF : Continuous F)
    (akw : ∀ i, k7 (F ∘ (e i).symm) (e i).target)
    (hHF : ∀ x : C, (H x : G) = F x) (hJA : J.space = F '' A)
    (ell : G →ᵃ[ℝ] ℝ) (aRQ : K.aTV ell)
    (hR : IsClosed R)
    (j8 : ∀ x ∈ C, x ∈ R ↔ 0 ≤ ell (F x))
    (hzero : ∀ x ∈ C, x ∈ frontier R ↔ ell (F x) = 0)
    (fq : ∀ x ∈ frontier R,
      ∃ (psi : E →ᴬ[ℝ] ℝ) (v : E) (B : OpenPartialHomeomorph M E),
        psi.contLinear v = 1 ∧ x ∈ B.source ∧ psi (B x) = 0 ∧
        (∀ i, (e i).symm.trans B ∈ jz E) ∧
        ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ psi (B y)) :
    ∃ (z : M → ℝ) (t : ℝ), t ∈ Ioo (1 / 3 : ℝ) (2 / 3 : ℝ) ∧
      Continuous z ∧ (∀ x ∈ A, z x = 1) ∧
      let P : Set M := {x | t ≤ z x}
      let N : Set M := {x | x ∈ R ∧ t ≤ z x}
      IsCompact P ∧ IsCompact N ∧ A ⊆ interior P ∧ A ⊆ N ∧ N ⊆ interior C ∧
        (∃ T : C(I × N, M), (∀ p, T p ∈ N) ∧
          (∀ x : N, T (0, x) = (x : M)) ∧
          (∀ x : N, T (1, x) ∈ A) ∧
          (∀ (tau : I) (x : N), (x : M) ∈ A → T (tau, x) = (x : M)) ∧
          ∀ (tau : I) (x : N), (x : M) ∈ frontier R → T (tau, x) ∈ frontier R) ∧
        (∀ x ∈ frontier N,
          ∃ (psi : E →ᴬ[ℝ] ℝ) (v : E) (B : OpenPartialHomeomorph M E),
            psi.contLinear v = 1 ∧ x ∈ B.source ∧ psi (B x) = 0 ∧
            (∀ i, (e i).symm.trans B ∈ jz E) ∧
            ∀ y ∈ B.source, y ∈ N ↔ 0 ≤ psi (B y)) ∧
        ∀ x ∈ frontier R, z x = t →
          ∃ (psi eta : E →ᴬ[ℝ] ℝ) (u v : E) (B : OpenPartialHomeomorph M E),
            psi.contLinear u = 1 ∧ psi.contLinear v = 0 ∧ eta.contLinear v = 1 ∧
            x ∈ B.source ∧ psi (B x) = 0 ∧ eta (B x) = 0 ∧
            (∀ i, (e i).symm.trans B ∈ jz E) ∧
            (∀ y ∈ B.source, y ∈ N ↔ 0 ≤ psi (B y)) ∧
            (∀ y ∈ B.source,
              (y ∈ frontier R ∧ t ≤ z y) ↔ (psi (B y) = 0 ∧ 0 ≤ eta (B y))) ∧
            ∀ y ∈ B.source,
              (z y = t ∧ y ∈ R) ↔ (psi (B y) = 0 ∧ eta (B y) ≤ 0) := by
  obtain ⟨z, Q, hQ, _, hz, cv8, ejL, hzA, dIJ⟩ :=
    acQO e hC fzh K J hK hJ
      H F hF akw hHF hJA ell aRQ
  obtain ⟨t, ht, hP, hN, oW, aCa⟩ :=
    q20 e lV hcover hz ejL
      hQ cv8 hR fq
      (a := (1 / 3 : ℝ)) (b := (2 / 3 : ℝ)) (by norm_num) (by norm_num)
  have ht0 : 0 < t := lt_trans (by norm_num) ht.1
  have ht1 : t < 1 := lt_trans ht.2 (by norm_num)
  obtain ⟨_, hAP, hPC, D, hDP, hD0, hD1, aUU, aNG, asP⟩ := dIJ t ht0 ht1
  let P : Set M := {x | t ≤ z x}
  let N : Set M := {x | x ∈ R ∧ t ≤ z x}
  have hNP : N ⊆ P := fun _ hx => hx.2
  have hNC : N ⊆ interior C := hNP.trans hPC
  let j : N → P := fun x => ⟨x, x.property.2⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  let T : C(I × N, M) := ⟨fun p => D (p.1, j p.2),
    D.continuous.comp (continuous_fst.prodMk (hj.comp continuous_snd))⟩
  have hTC (tau : I) (x : N) : T (tau, x) ∈ C :=
    interior_subset (hPC (hDP (tau, j x)))
  have hxC (x : N) : (x : M) ∈ C := interior_subset (hNC x.property)
  have hTN (p : I × N) : T p ∈ N := by
    refine ⟨(j8 _ (hTC p.1 p.2)).mpr ?_, hDP (p.1, j p.2)⟩
    exact aNG p.1 (j p.2) ((j8 _ (hxC p.2)).mp p.2.property.1)
  have aGz (tau : I) (x : N) (hx : (x : M) ∈ frontier R) :
      T (tau, x) ∈ frontier R := by
    apply (hzero _ (hTC tau x)).mpr
    exact asP tau (j x) ((hzero _ (hxC x)).mp hx)
  have aij : ∀ x ∈ frontier R, z x = t →
      ∃ (psi : E →ᴬ[ℝ] ℝ) (v : E) (B : OpenPartialHomeomorph M E),
        psi.contLinear v = 1 ∧ x ∈ B.source ∧ psi (B x) = 0 ∧
        (∀ i, (e i).symm.trans B ∈ jz E) ∧
        ∀ y ∈ B.source, (y ∈ R ∧ t ≤ z y) ↔ 0 ≤ psi (B y) := by
    intro x hx hxt
    obtain ⟨psi, eta, u, v, B, aad, _, _, hxB, gby, _, aXD, hBR, _, _⟩ :=
      aCa x hx hxt
    exact ⟨psi, u, B, aad, hxB, gby, aXD, hBR⟩
  exact ⟨z, t, ht, hz, hzA, hP, hN, hAP,
    fun x hx => ⟨hAR hx, (show x ∈ P from interior_subset (hAP hx))⟩, hNC,
    ⟨T, hTN, fun x => hD0 (j x), fun x => hD1 (j x),
      fun tau x hx => aUU tau (j x) hx, aGz⟩,
    q21 e hz hR fq oW aij, aCa⟩
end OpenPartialHomeomorph
end
section
open Set Geometry
open scoped Topology
namespace Polygon
local notation "V" => (ℝ × ℝ)
local notation "Z" => (Set.preimage (Prod.snd : (ℝ × ℝ) → ℝ) ({0} : Set ℝ))
theorem ef3 {u v : V} (hu : u.2 = 0) (hv : v.2 = 0)
    (huv : u.1 ≤ v.1) :
    segment ℝ u v = Icc u.1 v.1 ×ˢ ({0} : Set ℝ) := by
  let f : ℝ →ᵃ[ℝ] V := (AffineMap.id ℝ ℝ).prod (AffineMap.const ℝ ℝ (0 : ℝ))
  have hfu : f u.1 = u := Prod.ext rfl hu.symm
  have hfv : f v.1 = v := Prod.ext rfl hv.symm
  have h := image_segment ℝ f u.1 v.1
  rw [hfu, hfv, segment_eq_Icc huv] at h
  rw [← h]
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, rfl⟩
  · rintro ⟨hz, hz0⟩
    exact ⟨z.1, hz, Prod.ext rfl hz0.symm⟩
theorem qQk {n : ℕ} (P : Polygon V (n + 3))
    (hP : P.vH) (hi : Function.Injective P)
    (hup : ∀ i, 0 ≤ (P i).2) {A : Set V} {u v q : V}
    (fq : P.boundary ℝ = A ∪ segment ℝ u v)
    (hA : IsClosed A) (hu : u.2 = 0) (hv : v.2 = 0)
    (hq0 : q.2 = 0) (hq : q.1 ∈ Ioo u.1 v.1) (hqA : q ∉ A) :
    ∃ δ : ℝ, 0 < δ ∧
      Ioo (q.1 - δ) (q.1 + δ) ×ˢ Ioo 0 δ ⊆ P.inside := by
  have huv : u.1 ≤ v.1 := (hq.1.trans hq.2).le
  have acW := ef3 hu hv huv
  have hqP : q ∈ P.boundary ℝ := by
    rw [fq, acW]
    exact Or.inr ⟨⟨hq.1.le, hq.2.le⟩, hq0⟩
  have hopen : IsOpen (Aᶜ ∩ Prod.fst ⁻¹' Ioo u.1 v.1) :=
    hA.isOpen_compl.inter (isOpen_Ioo.preimage continuous_fst)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen q ⟨hqA, hq⟩
  let J := Ioo (q.1 - δ) (q.1 + δ)
  let U := J ×ˢ Ioo (-δ) δ
  let L := J ×ˢ Ioo (-δ) 0
  let R := J ×ˢ Ioo 0 δ
  have bCl : U = Metric.ball q δ := by
    rw [← Prod.eta q, ← ball_prod_same, Real.ball_eq_Ioo, Real.ball_eq_Ioo, hq0]
    simp only [zero_sub, zero_add]
    rfl
  have oq (z : V) (hz : z ∈ U) : z ∈ P.boundary ℝ ↔ z.2 = 0 := by
    have hz' := hball (bCl ▸ hz)
    rw [fq, acW]
    constructor
    · rintro (h | h)
      · exact (hz'.1 h).elim
      · exact h.2
    · intro h
      exact Or.inr ⟨⟨hz'.2.1.le, hz'.2.2.le⟩, h⟩
  have hcover : U \ P.boundary ℝ = L ∪ R := by
    ext z
    constructor
    · rintro ⟨hz, hn⟩
      rcases lt_or_gt_of_ne (fun h => hn ((oq z hz).mpr h)) with hl | hr
      · exact Or.inl ⟨hz.1, hz.2.1, hl⟩
      · exact Or.inr ⟨hz.1, hr, hz.2.2⟩
    · rintro (hl | hr)
      · have hz : z ∈ U := ⟨hl.1, hl.2.1, hl.2.2.trans hδ⟩
        exact ⟨hz, fun h => hl.2.2.ne ((oq z hz).mp h)⟩
      · have hz : z ∈ U := ⟨hr.1, (neg_lt_zero.mpr hδ).trans hr.2.1, hr.2.2⟩
        exact ⟨hz, fun h => hr.2.1.ne' ((oq z hz).mp h)⟩
  have hqU : q ∈ U := by
    exact ⟨⟨by linarith, by linarith⟩,
      by rw [hq0]; exact ⟨neg_lt_zero.mpr hδ, hδ⟩⟩
  have ao6 := P.qQl hP hi hqP
    (isOpen_Ioo.prod isOpen_Ioo) hqU
    (isPreconnected_Ioo.prod isPreconnected_Ioo)
    (isPreconnected_Ioo.prod isPreconnected_Ioo) hcover
  have aayr : closure P.inside ⊆ (univ : Set ℝ) ×ˢ Ici (0 : ℝ) := by
    apply P.c4B hP hi
      ((convex_univ : Convex ℝ (univ : Set ℝ)).prod (convex_Ici (0 : ℝ)))
    rintro _ ⟨i, rfl⟩
    exact ⟨mem_univ _, hup i⟩
  refine ⟨δ, hδ, ?_⟩
  rcases ao6 with ⟨hL, _⟩ | ⟨hR, _⟩
  · have hneg : (q.1, -δ / 2) ∈ L := by
      exact ⟨⟨by dsimp [J]; linarith, by dsimp [J]; linarith⟩,
        by constructor <;> linarith⟩
    have := (aayr (subset_closure (hL hneg))).2
    change 0 ≤ -δ / 2 at this
    linarith
  · exact hR
theorem aays {n : ℕ} (P : Polygon V (n + 3))
    (hP : P.vH) (hi : Function.Injective P)
    (hup : ∀ i, 0 ≤ (P i).2) {A B : Set V} {u v a b : V}
    (fq : P.boundary ℝ = A ∪ segment ℝ u v)
    (hA : IsClosed A) (hAz : A ∩ Z = {u, v})
    (hB : c8 ℝ B {a, b}) (hBz : B ∩ Z = {a, b})
    (mHn : ∀ z ∈ B, 0 ≤ z.2) (hAB : Disjoint A B)
    (huv : u.1 < v.1) (hau : a.1 < u.1) (hub : u.1 < b.1) :
    v.1 < b.1 := by
  have hu : u ∈ A ∩ Z := hAz.symm.subset (by simp)
  have hv : v ∈ A ∩ Z := hAz.symm.subset (by simp)
  have ha : a ∈ B ∩ Z := hBz.symm.subset (by simp)
  have hb : b ∈ B ∩ Z := hBz.symm.subset (by simp)
  have hbA : b ∉ A := fun h => disjoint_left.mp hAB h hb.1
  have hbne : b.1 ≠ v.1 := by
    intro h
    have heq : b = v := Prod.ext h (hb.2.trans hv.2.symm)
    exact hbA (heq.symm ▸ hv.1)
  by_contra hn
  have hbv : b.1 < v.1 := lt_of_le_of_ne (not_lt.mp hn) hbne
  obtain ⟨δ, hδ, afm⟩ := P.qQk hP hi hup
    fq hA hu.2 hv.2 hb.2 ⟨hub, hbv⟩ hbA
  let U : Set V := Ioo (b.1 - δ) (b.1 + δ) ×ˢ Ioo (-δ) δ
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hbU : b ∈ U := by
    exact ⟨⟨by linarith, by linarith⟩,
      by rw [show b.2 = 0 from hb.2]; exact ⟨neg_lt_zero.mpr hδ, hδ⟩⟩
  have hbcl : b ∈ closure (B \ {a, b}) := by
    rw [hB.closure_sdiff]
    exact hb.1
  obtain ⟨z, hzU, hzB⟩ := mem_closure_iff.mp hbcl U hU hbU
  have hzpos : 0 < z.2 := lt_of_le_of_ne (mHn z hzB.1) (by
    intro heq
    exact hzB.2 (hBz.subset ⟨hzB.1, heq.symm⟩))
  have hzI : z ∈ P.inside := afm ⟨hzU.1, hzpos, hzU.2.2⟩
  have kO : Disjoint (frontier P.inside) (B \ {a, b}) := by
    rw [P.aDc hP hi]
    apply disjoint_left.mpr
    intro x hxP hxB
    rcases fq ▸ hxP with hxA | aPP
    · exact disjoint_left.mp hAB hxA hxB.1
    · exact hxB.2 (hBz.subset ⟨hxB.1,
        coQ hu.2 hv.2 aPP⟩)
  have lU : B \ {a, b} ⊆ P.inside :=
    hB.bnp.isPreconnected.aTT
      (P.aP6 hP hi) kO ⟨z, hzB, hzI⟩
  have bLN : B ⊆ closure P.inside := by
    rw [← hB.closure_sdiff]
    exact closure_mono lU
  have qQm : a ∈ segment ℝ u v :=
    (P.kcf hP hi hup fq hAz).subset ⟨bLN ha.1, ha.2⟩
  rw [ef3 hu.2 hv.2 huv.le] at qQm
  exact hau.not_ge qQm.1.1
theorem aayu {η : ℝ} (hη : 0 < η)
    {f g : ℝ → ℝ} (hf : Qg f (Icc (-η) η))
    (hfi : InjOn f (Icc (-η) η)) (hg : Qg g (Icc (-η) η))
    (hfg : f 0 < g 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, c ∈ Ioo (-η) η ∧ |c| < ε ∧ c ≠ 0 ∧ f c < f 0 ∧ f 0 < g c := by
  have hg0 : ContinuousAt g 0 :=
    hg.continuousAt (Icc_mem_nhds (neg_lt_zero.mpr hη) hη)
  have iJ : ∀ᶠ c in 𝓝 (0 : ℝ), f 0 < g c :=
    hg0.eventually (lt_mem_nhds hfg)
  obtain ⟨δ, hδ, iJ⟩ := Metric.eventually_nhds_iff.mp iJ
  let ρ := min (min η δ) ε / 2
  have hρ : 0 < ρ := div_pos (lt_min (lt_min hη hδ) hε) (by norm_num)
  have hρη : ρ < η := by
    dsimp [ρ]
    linarith [min_le_left (min η δ) ε, min_le_left η δ]
  have hρδ : ρ < δ := by
    dsimp [ρ]
    linarith [min_le_left (min η δ) ε, min_le_right η δ]
  have hρε : ρ < ε := by dsimp [ρ]; linarith [min_le_right (min η δ) ε]
  have h0 : (0 : ℝ) ∈ Icc (-η) η := ⟨(neg_lt_zero.mpr hη).le, hη.le⟩
  have hp : ρ ∈ Icc (-η) η := ⟨by linarith, hρη.le⟩
  have hn : -ρ ∈ Icc (-η) η := ⟨by linarith, by linarith⟩
  rcases hf.strictMonoOn_of_injOn_Icc' (by linarith) hfi with hmono | hanti
  · refine ⟨-ρ, ⟨by linarith, by linarith⟩,
      by simpa [abs_of_pos hρ] using hρε, (neg_lt_zero.mpr hρ).ne,
      hmono hn h0 (neg_lt_zero.mpr hρ), ?_⟩
    apply iJ
    simpa [Real.dist_eq, abs_of_pos hρ] using hρδ
  · refine ⟨ρ, ⟨by linarith, hρη⟩,
      by simpa [abs_of_pos hρ] using hρε, hρ.ne', hanti h0 hp hρ, ?_⟩
    apply iJ
    simpa [Real.dist_eq, abs_of_pos hρ] using hρδ
theorem aayq {n : ℕ} (P : Polygon V (n + 3))
    (hP : P.vH) (hi : Function.Injective P)
    (hup : ∀ i, 0 ≤ (P i).2) {A : Set V} {u v : V}
    (fq : P.boundary ℝ = A ∪ segment ℝ u v)
    (hA : IsClosed A) (hAz : A ∩ Z = {u, v})
    {η : ℝ} (hη : 0 < η) (B : ℝ → Set V) (a b : ℝ → V)
    (ha : Qg (fun c => (a c).1) (Icc (-η) η))
    (hai : InjOn (fun c => (a c).1) (Icc (-η) η))
    (hb : Qg (fun c => (b c).1) (Icc (-η) η))
    (ha0 : a 0 = u) (hb0 : b 0 = v) (huv : u.1 < v.1)
    (acg : ∀ c ∈ Ioo (-η) η, c ≠ 0 →
      c8 ℝ (B c) {a c, b c} ∧
      B c ∩ Z = {a c, b c} ∧ (∀ z ∈ B c, 0 ≤ z.2) ∧ Disjoint A (B c))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, c ∈ Ioo (-η) η ∧ |c| < ε ∧ c ≠ 0 ∧
      (a c).1 < u.1 ∧ u.1 < v.1 ∧ v.1 < (b c).1 ∧
      c8 ℝ (B c) {a c, b c} ∧ Disjoint A (B c) := by
  obtain ⟨c, hc, hcε, hc0, hac, hbc⟩ :=
    aayu hη ha hai hb (by simpa [ha0, hb0] using huv) hε
  rw [ha0] at hac hbc
  obtain ⟨hball, mJ, j4, hdis⟩ := acg c hc hc0
  have horder := P.aays hP hi hup fq hA hAz
    hball mJ j4 hdis huv hac hbc
  exact ⟨c, hc, hcε, hc0, hac, huv, horder, hball, hdis⟩
end Polygon
end
section
open Set Geometry
namespace Geometry.dgc
variable {E ι : Type*} [Qa E] [Qc ℝ E]
  [Qf ι]
def lift (x : E) : E × (ι → ℝ) := (x, 0)
def apex (i : ι) : E × (ι → ℝ) := (0, Pi.single i 1)
def cap (i : ι) (S : Set E) : Set (E × (ι → ℝ)) :=
  convexJoin ℝ {apex i} (lift '' S)
theorem mKW (i : ι) (S : Set E) (z : E × (ι → ℝ)) :
    z ∈ cap i S ↔ ∃ x ∈ S, ∃ t ∈ Icc (0 : ℝ) 1,
      z = ((1 - t) • x, t • Pi.single i 1) := by
  rw [cap, mem_convexJoin]
  constructor
  · rintro ⟨p, hp, y, ⟨x, hx, rfl⟩, a, b, ha, hb, hab, he⟩
    have hp' : p = apex i := mem_singleton_iff.mp hp
    subst p
    refine ⟨x, hx, a, ⟨ha, by linarith⟩, ?_⟩
    have hb' : b = 1 - a := by linarith
    simpa [apex, lift, hb'] using he.symm
  · rintro ⟨x, hx, t, ht, rfl⟩
    refine ⟨apex i, mem_singleton _, lift x, mem_image_of_mem lift hx,
      t, 1 - t, ht.1, sub_nonneg.mpr ht.2, by ring, ?_⟩
    simp [apex, lift]
theorem aaKM (i : ι) {S R : Set E} (hSR : S ⊆ R) :
    cap i S ∩ lift '' R = lift '' S := by
  ext z
  constructor
  · rintro ⟨hc, y, hy, rfl⟩
    obtain ⟨x, hx, t, ht, he⟩ := (mKW i S (lift y)).mp hc
    have ht0 : t = 0 := by
      have h := congrArg (fun w : E × (ι → ℝ) => w.2 i) he
      simpa [lift] using h.symm
    have hyx : y = x := by simpa [lift, ht0] using congrArg Prod.fst he
    exact ⟨x, hx, by rw [hyx]⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨subset_convexJoin_right (singleton_nonempty _) (mem_image_of_mem lift hx),
      mem_image_of_mem lift (hSR hx)⟩
theorem aaKN {i j : ι} (hij : i ≠ j) {S T : Set E}
    (hST : Disjoint S T) : Disjoint (cap i S) (cap j T) := by
  apply disjoint_left.mpr
  intro z hzS hzT
  obtain ⟨x, hx, a, ha, hza⟩ := (mKW i S z).mp hzS
  obtain ⟨y, hy, b, hb, hzb⟩ := (mKW j T z).mp hzT
  have he := hza.symm.trans hzb
  have ha0 : a = 0 := by
    simpa [Pi.single_apply, hij] using congrArg (fun w : E × (ι → ℝ) => w.2 i) he
  have hb0 : b = 0 := by
    simpa [Pi.single_apply, hij.symm] using
      (congrArg (fun w : E × (ι → ℝ) => w.2 j) he).symm
  have hxy : x = y := by simpa [ha0, hb0] using congrArg Prod.fst he
  exact disjoint_left.mp hST hx (hxy ▸ hy)
variable [FiniteDimensional ℝ E] [Fintype ι]
theorem dtJ {F : Type*} [Qa F]
    [Qc ℝ F] [FiniteDimensional ℝ F]
    (i : ι) {S : Set E} {T : Set F} {e : S ≃ₜ frontier T}
    (he : e.f8) (hne : S.Nonempty) (hT : Qe T)
    (hcv : Convex ℝ T) (hTi : (interior T).Nonempty) :
    c8 F (cap i S) (lift '' S) := by
  let b : E × ℝ →L[ℝ] E × (ι → ℝ) :=
    (ContinuousLinearMap.fst ℝ E ℝ).prod
      ((ContinuousLinearMap.snd ℝ E ℝ).smulRight (Pi.single i 1))
  have hbi : Function.Injective b := by
    intro x y h
    apply Prod.ext
    · simpa [b] using congrArg Prod.fst h
    · simpa [b] using congrArg (fun w : E × (ι → ℝ) => w.2 i) h
  have hbase : b '' ((fun x : E => (x, (0 : ℝ))) '' S) = lift '' S := by
    rw [image_image]
    apply image_congr
    intro x hx
    simp [b, lift]
  have hcone : b '' convexJoin ℝ {((0 : E), (1 : ℝ))}
      ((fun x : E => (x, (0 : ℝ))) '' S) = cap i S := by
    change (b.toContinuousAffineMap : E × ℝ →ᵃ[ℝ] E × (ι → ℝ)) '' _ = _
    rw [AffineMap.gQU, image_singleton]
    change convexJoin ℝ {b (0, 1)} (b '' ((fun x : E => (x, (0 : ℝ))) '' S)) = _
    rw [hbase]
    simp [b, cap, apex]
  have hball := (he.aaKB hne hT hcv hTi).affine_image
    b.toContinuousAffineMap hbi.injOn
  change c8 F (b '' _) (b '' _) at hball
  rwa [hcone, hbase] at hball
theorem aaKO {F : Type*} [Qa F]
    [Qc ℝ F] [FiniteDimensional ℝ F]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (S : ι → Set E) (hSK : ∀ i, S i ⊆ K.space)
    (hdisj : Pairwise (fun i j => Disjoint (S i) (S j)))
    {T : Set F} (e : ∀ i, S i ≃ₜ frontier T)
    (he : ∀ i, (e i).f8) (hne : ∀ i, (S i).Nonempty)
    (hT : Qe T) (hcv : Convex ℝ T) (hTi : (interior T).Nonempty) :
    (∀ i, c8 F (cap i (S i)) (lift '' S i)) ∧
    (∀ i, cap i (S i) ∩ lift '' K.space = lift '' S i) ∧
    Pairwise (fun i j => Disjoint (cap i (S i)) (cap j (S j))) ∧
    ∃ L : SimplicialComplex ℝ (E × (ι → ℝ)), L.faces.Finite ∧
      L.space = lift '' K.space ∪ ⋃ i, cap i (S i) := by
  classical
  have hball (i : ι) := dtJ i (he i) (hne i) hT hcv hTi
  refine ⟨hball, fun i => aaKM i (hSK i),
    fun i j hij => aaKN hij (hdisj hij), ?_⟩
  have htri (i : ι) : ∃ J : SimplicialComplex ℝ (E × (ι → ℝ)),
      J.faces.Finite ∧ J.space = cap i (S i) := by
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJs, _⟩, _⟩, _⟩ := hball i
    exact ⟨J, hJ, hJs⟩
  choose J hJ hJs using htri
  obtain ⟨Q, hQ, hQs, _⟩ := SimplicialComplex.bcW J hJ
  let u : E →ᴬ[ℝ] E × (ι → ℝ) :=
    (ContinuousAffineMap.id ℝ E).prod (ContinuousAffineMap.const ℝ E 0)
  have hu : Function.Injective u := fun x y h => congrArg Prod.fst h
  let A := (K.wY u).afc hu.injOn
  have hA : A.faces.Finite := (K.wY u).apx hu.injOn hK
  have hAs : A.space = lift '' K.space := by
    rw [SimplicialComplex.n9.akX]
    rfl
  obtain ⟨L, hL, hLs⟩ := A.a8k Q hA hQ
  refine ⟨L, hL, hLs.trans ?_⟩
  rw [hAs, hQs]
  simp only [hJs]
end Geometry.dgc
end
section
open Set Metric Geometry
open scoped BigOperators
namespace Geometry.aSp
abbrev sphere : Set (Fin 4 → ℝ) := frontier (closedBall 0 1)
def lower : Set (Fin 4 → ℝ) := sphere ∩ {x | ∑ i, x i ≤ 0}
def upper : Set (Fin 4 → ℝ) := sphere ∩ {x | 0 ≤ ∑ i, x i}
def aAh : Set (Fin 4 → ℝ) := sphere ∩ {x | ∑ i, x i = 0}
theorem dXA : c8 (Fin 3 → ℝ) lower aAh := by
  exact qZY (by norm_num) (by norm_num) (by simp)
private theorem kgY (x : Fin 4 → ℝ) : -x ∈ sphere ↔ x ∈ sphere := by
  simp [sphere, frontier_closedBall (0 : Fin 4 → ℝ) one_ne_zero]
theorem gQR : c8 (Fin 3 → ℝ) upper aAh := by
  let a : (Fin 4 → ℝ) →ᴬ[ℝ] (Fin 4 → ℝ) :=
    -(ContinuousAffineMap.id ℝ (Fin 4 → ℝ))
  have ha : Function.Injective a := neg_injective
  have hl : a '' lower = upper := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change -y ∈ upper
      exact ⟨(kgY y).mpr hy.1, by simpa using hy.2⟩
    · intro hx
      refine ⟨-x, ⟨(kgY x).mpr hx.1, ?_⟩, ?_⟩
      · simpa using hx.2
      · change - -x = x
        exact neg_neg x
  have hs : a '' aAh = aAh := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change -y ∈ aAh
      exact ⟨(kgY y).mpr hy.1, by simpa using hy.2⟩
    · intro hx
      refine ⟨-x, ⟨(kgY x).mpr hx.1, ?_⟩, ?_⟩
      · simpa using hx.2
      · change - -x = x
        exact neg_neg x
  simpa only [hl, hs] using dXA.affine_image a ha.injOn
theorem gQQ : lower ∩ upper = aAh := by
  ext x
  simp only [lower, upper, aAh, mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hx, hlo⟩, _, hhi⟩
    exact ⟨hx, le_antisymm hlo hhi⟩
  · rintro ⟨hx, hsum⟩
    exact ⟨⟨hx, hsum.le⟩, hx, hsum.ge⟩
theorem e0c : lower ∪ upper = sphere := by
  ext x
  constructor
  · rintro (hx | hx) <;> exact hx.1
  · intro hx
    rcases le_total (∑ i, x i) 0 with h | h
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩
end Geometry.aSp
namespace Set
open Geometry.aSp
end Set
end
section
open Set
namespace PoincareMT.aY
theorem aayC
    {V : Type*} [Qa V] [Qc ℝ V]
    (F : (ℝ × ℝ) →ᴬ[ℝ] V) (R : V →ᴬ[ℝ] (ℝ × ℝ))
    (hRF : Function.LeftInverse R F)
    {triangle base : Set V}
    (hFR : EqOn (F ∘ R) id triangle)
    (hbase : F '' (Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ)) = base)
    (f : (ℝ × ℝ) → ℝ × ℝ) (c : ℝ)
    (hinterior : ∀ t ∈ Ioo (0 : ℝ) 1, f (c, t) ∈ interior (R '' triangle))
    (rP : ∀ t ∈ ({0, 1} : Set ℝ),
      (f (c, t)).1 ∈ Ioo (0 : ℝ) 1 ∧ (f (c, t)).2 = 0) :
    MapsTo F ((fun t : ℝ => f (c, t)) '' Icc (0 : ℝ) 1)
      (intrinsicInterior ℝ triangle ∪ intrinsicInterior ℝ base) := by
  have adp : F '' (R '' triangle) = triangle := by
    rw [image_image]
    exact EqOn.image_eq_self hFR
  have hFi := hRF.injective
  rintro _ ⟨t, ht, rfl⟩
  by_cases aFL : t ∈ ({0, 1} : Set ℝ)
  · right
    have hh := rP t aFL
    rw [← hbase]
    change F (f (c, t)) ∈ intrinsicInterior ℝ (F.toAffineMap '' _)
    rw [F.toAffineMap.eBJ _ hFi.injOn]
    refine mem_image_of_mem F ?_
    rw [intrinsicInterior_prod_eq, intrinsicInterior_singleton]
    exact ⟨interior_subset_intrinsicInterior (by simpa only [interior_Icc] using hh.1), hh.2⟩
  · left
    have ht' : t ∈ Ioo (0 : ℝ) 1 := by
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at aFL
      exact ⟨lt_of_le_of_ne ht.1 (Ne.symm aFL.1), lt_of_le_of_ne ht.2 aFL.2⟩
    rw [← adp]
    change F (f (c, t)) ∈ intrinsicInterior ℝ (F.toAffineMap '' _)
    rw [F.toAffineMap.eBJ _ hFi.injOn]
    exact mem_image_of_mem F (interior_subset_intrinsicInterior (hinterior t ht'))
theorem aawn
    {E X : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qd X]
    (K : Geometry.SimplicialComplex ℝ E) (g : E → X) (hgi : InjOn g K.space)
    {s a : Finset E} (hs : s ∈ K.faces) (has : a ⊆ s)
    (Q : Qb X (Fin 3 → ℝ)) (A : E →ᴬ[ℝ] (Fin 3 → ℝ))
    (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E)))
    (F : (ℝ × ℝ) →ᴬ[ℝ] (Fin 3 → ℝ)) (R : (Fin 3 → ℝ) →ᴬ[ℝ] (ℝ × ℝ))
    (hRF : Function.LeftInverse R F)
    (hFR : EqOn (F ∘ R) id (convexHull ℝ (A '' (s : Set E))))
    (hbase : F '' (Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ)) =
      convexHull ℝ (A '' (a : Set E)))
    (f : (ℝ × ℝ) → ℝ × ℝ) (c : ℝ)
    (hinterior : ∀ t ∈ Ioo (0 : ℝ) 1,
      f (c, t) ∈ interior (R '' convexHull ℝ (A '' (s : Set E))))
    (rP : ∀ t ∈ ({0, 1} : Set ℝ),
      (f (c, t)).1 ∈ Ioo (0 : ℝ) 1 ∧ (f (c, t)).2 = 0) :
    MapsTo F ((fun t : ℝ => f (c, t)) '' Icc (0 : ℝ) 1)
      (A '' (intrinsicInterior ℝ (convexHull ℝ (s : Set E)) ∪
        intrinsicInterior ℝ (convexHull ℝ (a : Set E)))) := by
  have hAi : InjOn A (convexHull ℝ (s : Set E)) := by
    intro x hx y hy hxy
    exact hgi (K.convexHull_subset_space hs hx) (K.convexHull_subset_space hs hy)
      (Q.injOn (hmap hx) (hmap hy) ((hA hx).trans (hxy.trans (hA hy).symm)))
  have cLJ := A.toAffineMap.bYI
    (convex_convexHull ℝ _) (K.nonempty_of_mem_faces hs).to_set.convexHull hAi
  have mGH := cLJ.mono (affineSpan_mono ℝ (convexHull_mono has))
  have aeF (b : Finset E)
      (hb : InjOn A (affineSpan ℝ (convexHull ℝ (b : Set E)))) :
      intrinsicInterior ℝ (convexHull ℝ (A '' (b : Set E))) =
        A '' intrinsicInterior ℝ (convexHull ℝ (b : Set E)) := by
    change intrinsicInterior ℝ (convexHull ℝ (A.toAffineMap '' (b : Set E))) =
      A.toAffineMap '' intrinsicInterior ℝ (convexHull ℝ (b : Set E))
    rw [← A.toAffineMap.image_convexHull]
    exact A.toAffineMap.eBJ _ hb
  have h := aayC F R hRF hFR hbase f c hinterior rP
  rw [aeF s cLJ, aeF a mGH, ← image_union] at h
  exact h
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
theorem aazh
    {E F X : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F]
    [FiniteDimensional ℝ F] [Qd X]
    (K : SimplicialComplex ℝ E) (g : E → X) (hgi : InjOn g K.space)
    {s : Finset E} (hs : s ∈ K.faces)
    (Q : Qb X F) (A : E →ᴬ[ℝ] F)
    (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E))) :
    ∃ B : F →ᴬ[ℝ] E,
      LeftInvOn B A (convexHull ℝ (s : Set E)) ∧
      RightInvOn B A (convexHull ℝ (A '' (s : Set E))) ∧
      MapsTo B (convexHull ℝ (A '' (s : Set E))) (convexHull ℝ (s : Set E)) ∧
      EqOn (g ∘ B) Q.symm (convexHull ℝ (A '' (s : Set E))) := by
  classical
  have hAi : InjOn A (convexHull ℝ (s : Set E)) := by
    intro x hx y hy hxy
    exact hgi (K.convexHull_subset_space hs hx) (K.convexHull_subset_space hs hy)
      (Q.injOn (hmap hx) (hmap hy) ((hA hx).trans (hxy.trans (hA hy).symm)))
  let inv := Function.invFunOn A (convexHull ℝ (s : Set E))
  have hinv : LeftInvOn inv A (convexHull ℝ (s : Set E)) := hAi.leftInvOn_invFunOn
  obtain ⟨B, hB⟩ := AffineIndependent.eBT
    (gRh K g hgi hs Q A hmap hA) inv
  have am4 : EqOn (B.toAffineMap.comp A.toAffineMap) (AffineMap.id ℝ E) (s : Set E) := by
    intro x hx
    exact (hB (mem_image_of_mem A hx)).trans (hinv (subset_convexHull ℝ _ hx))
  have hleft : LeftInvOn B A (convexHull ℝ (s : Set E)) := by
    intro x hx
    exact (AffineMap.eqOn_affineSpan am4) (convexHull_subset_affineSpan _ hx)
  have hpre : ∀ y ∈ convexHull ℝ (A '' (s : Set E)),
      ∃ x ∈ convexHull ℝ (s : Set E), A x = y := by
    intro y hy
    exact (A.toAffineMap.image_convexHull (s : Set E)).symm.subset hy
  refine ⟨B, hleft, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hpre y hy
    rw [hleft hx]
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hpre y hy
    rw [hleft hx]
    exact hx
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hpre y hy
    change g (B (A x)) = Q.symm (A x)
    rw [hleft hx, ← show Q (g x) = A x from hA hx, Q.left_inv (hmap hx)]
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aawy
    {E X : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qd X]
    (K : SimplicialComplex ℝ E) (g : E → X) (hgi : InjOn g K.space)
    {s : Finset E} (hs : s ∈ K.faces) (hs3 : s.card = 3)
    (Q : Qb X V3) (A : E →ᴬ[ℝ] V3)
    (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E)))
    {x : V3} (hx : x ∈ convexHull ℝ (A '' (s : Set E)))
    (iNR : Q.symm x ∈ ⋃ a ∈ K.faces, ⋃ (_ : a.card ≤ 2),
      g '' convexHull ℝ (a : Set E)) :
    x ∈ intrinsicFrontier ℝ (convexHull ℝ (A '' (s : Set E))) := by
  have hAi : InjOn A (convexHull ℝ (s : Set E)) := by
    intro u hu v hv heq
    exact hgi (K.convexHull_subset_space hs hu) (K.convexHull_subset_space hs hv)
      (Q.injOn (hmap hu) (hmap hv) ((hA hu).trans (heq.trans (hA hv).symm)))
  obtain ⟨u, hu, rfl⟩ := (A.toAffineMap.image_convexHull (s : Set E)).symm.subset hx
  have hQu : Q.symm (A u) = g u := by rw [← hA hu]; exact Q.left_inv (hmap hu)
  change Q.symm (A u) ∈ _ at iNR
  rw [hQu] at iNR
  obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp iNR
  obtain ⟨ha2, v, hv, heq⟩ := mem_iUnion.mp hxa
  have hvu : v = u := hgi (K.convexHull_subset_space ha hv) (K.convexHull_subset_space hs hu) heq
  have huint : u ∉ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) := by
    intro hint
    have hsub := K.aIr hs ha hint (hvu ▸ hv)
    have hcard := Finset.card_le_card hsub
    omega
  have etN : u ∈ intrinsicFrontier ℝ (convexHull ℝ (s : Set E)) := by
    rw [← intrinsicClosure_sdiff_intrinsicInterior]
    exact ⟨subset_intrinsicClosure hu, huint⟩
  have cLJ := A.toAffineMap.bYI
    (convex_convexHull ℝ _) (K.nonempty_of_mem_faces hs).to_set.convexHull hAi
  change A.toAffineMap u ∈ intrinsicFrontier ℝ (convexHull ℝ (A.toAffineMap '' (s : Set E)))
  rw [← A.toAffineMap.image_convexHull]
  rw [A.toAffineMap.dtp _ cLJ]
  exact mem_image_of_mem A etN
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qd X] [T2Space X]
theorem qMJ
    {e : ι → Qb X V3} {R D : Set X}
    (hR : Qe R) (he : j3 e R) (hDR : D ⊆ R)
    (b : adW e D (frontier D)) :
    ∃ (s : Finset R) (F : X → (s → ℝ × V3))
      (K : SimplicialComplex ℝ (s → ℝ × V3))
      (A : Fin 3 → SimplicialComplex ℝ (s → ℝ × V3))
      (H : R ≃ₜ K.space) (g : (s → ℝ × V3) → R),
      Qi F ∧
      (∀ i, k7 (F ∘ (e i).symm) (e i).target) ∧
      K.faces.Finite ∧
      (∀ a, A a ≤ K ∧ (A a).faces.Finite ∧
        ∀ t ∈ K.faces, (∀ v ∈ t, v ∈ (A a).vertices) → t ∈ (A a).faces) ∧
      K.space = F '' R ∧ (A 0).space = F '' frontier R ∧
      (A 1).space = F '' D ∧ (A 2).space = F '' frontier D ∧
      (∀ x : R, (H x : s → ℝ × V3) = F x) ∧
      Qg g K.space ∧
      (∀ z : K.space, (g z : X) = (H.symm z : X)) ∧
      e5 e (fun z => (g z : X)) K.space ∧
      ∀ p ∈ K.vertices, ∃ B : Qb X V3,
        MapsTo (fun z => (g z : X)) (K.jZ p).space B.source ∧
        (∀ i, (e i).symm.trans B ∈ jz V3) ∧
        (K.jZ p).n9 (fun z => B (g z)) ∧
        (B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
          ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)) := by
  classical
  obtain ⟨s, F, K0, A0, H0, hFc, hF, hK0, hA0, aGr, bQJ,
    mHF, kdM, hH0, _, r8⟩ :=
    aaoE hR he hDR b
  let z0 : Metric.closedBall (0 : V3) 1 :=
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  let x0 : R := ⟨b.parametrization z0, hDR (b.parametrization z0).property⟩
  obtain ⟨g, hgc, ag6, abw⟩ :=
    c4w e K0 hK0 H0 F (subset_refl R) x0 hH0 r8
  choose G c9N dXR aay3 using
    fun q : K0.space => he.f6L (g q)
  obtain ⟨K, A, hK, asp, hA, ac6⟩ :=
    abw.egu K0 hK0 G dXR c9N A0
      (fun a => (hA0 a).2.1)
      (fun a => SimplicialComplex.zV (hA0 a).1)
  let H : R ≃ₜ K.space := H0.trans (Homeomorph.setCongr asp.aaN.symm)
  have hHF (x : R) : (H x : s → ℝ × V3) = F x := hH0 x
  have kdN (z : K.space) : (g z : X) = (H.symm z : X) :=
    ag6 ⟨z, asp.aaN.subset z.property⟩
  have hgc' : Qg g K.space := asp.aaN.symm ▸ hgc
  have mHG : e5 e (fun z => (g z : X)) K.space :=
    asp.aaN.symm ▸ abw
  refine ⟨s, F, K, A, H, g, hFc, hF, hK, ?_, asp.aaN.trans aGr,
    (hA 0).2.1.trans bQJ, (hA 1).2.1.trans mHF, (hA 2).2.1.trans kdM,
    hHF, hgc', kdN, mHG, ?_⟩
  · exact fun a => ⟨(hA a).1, hK.subset (hA a).1, (hA a).2.2⟩
  · intro p hp
    obtain ⟨q, hmap, n8⟩ := ac6 p hp
    refine ⟨G q, hmap, dXR q, n8, ?_⟩
    rcases aay3 q with hint | ⟨ell, v, hv, _, kF⟩
    · exact Or.inl hint
    · exact Or.inr ⟨ell, v, hv, kF⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qf E]
  (K L : SimplicialComplex ℝ E) [Fintype K.faces] [Fintype L.faces]
theorem qM0
    (hLK : L ≤ K) (aIs : ∀ t ∈ L.faces, t.card ≤ 3)
    {s : Finset E} (hs : s ∈ L.faces) (hscard : s.card = 2)
    (rP : (L.aaQ s).vertices.ncard = 2)
    (hI : c8 ℝ (K.aaQ s).space (L.aaQ s).space) :
    ∃ t u : Finset E, t ∈ L.faces ∧ u ∈ L.faces ∧
      t.card = 3 ∧ u.card = 3 ∧ s ⊆ t ∧ s ⊆ u ∧ t ≠ u ∧
      (∀ v ∈ L.faces, s ⊆ v → v.card = 3 → v = t ∨ v = u) ∧
      ((L.m6 s).link (s.centroid ℝ id)).space =
        {t.centroid ℝ id, u.centroid ℝ id} ∧
      c8 ℝ ((K.m6 s).link (s.centroid ℝ id)).space
        {t.centroid ℝ id, u.centroid ℝ id} := by
  classical
  obtain ⟨a, b, hab, am4⟩ := Set.ncard_eq_two.mp rP
  have ha : a ∈ (L.aaQ s).vertices := am4.symm.subset (by simp)
  have hb : b ∈ (L.aaQ s).vertices := am4.symm.subset (by simp)
  have iMy : L.aaQ s ≤ K.aaQ s :=
    fun _ ht => ⟨hLK ht.1, ht.2.1, hLK ht.2.2⟩
  have bQL : (L.aaQ s).space = {a, b} := by
    apply subset_antisymm
    · intro x hx
      obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx
      have hc := aIs _ ht.2.2
      rw [Finset.card_union_of_disjoint ht.2.1, hscard] at hc
      have hpos := Finset.card_pos.mpr (L.nonempty_of_mem_faces ht.1)
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (show t.card = 1 by omega)
      have hxv : x = v := by
        simpa only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] using hxt
      subst x
      exact am4.subset ht
    · exact am4.symm.subset.trans (L.aaQ s).vertices_subset_space
  let t := s ∪ {a}
  let u := s ∪ {b}
  have ht : t ∈ L.faces := ha.2.2
  have hu : u ∈ L.faces := hb.2.2
  have hta : a ∉ s := (L.cwm s ha).2
  have hub : b ∉ s := (L.cwm s hb).2
  have htc : t.card = 3 := by
    change (s ∪ {a}).card = 3
    rw [Finset.union_singleton, Finset.card_insert_of_notMem hta, hscard]
  have huc : u.card = 3 := by
    change (s ∪ {b}).card = 3
    rw [Finset.union_singleton, Finset.card_insert_of_notMem hub, hscard]
  have k9 (v : Finset E) (hv : v ∈ L.faces) (hsv : s ⊆ v)
      (hvc : v.card = 3) : v = t ∨ v = u := by
    have hc : (v \ s).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsv, hvc, hscard]
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hc
    have bps : v \ s ∈ (L.aaQ s).faces := by
      refine ⟨L.down_closed hv Finset.sdiff_subset (Finset.card_pos.mp (by omega)), ?_, ?_⟩
      · exact Finset.disjoint_left.mpr (fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx)
      · simpa only [Finset.union_sdiff_of_subset hsv] using hv
    have aapx : z ∈ (L.aaQ s).vertices := by
      change {z} ∈ (L.aaQ s).faces
      rwa [hz] at bps
    have hzv : s ∪ {z} = v := by rw [← hz, Finset.union_sdiff_of_subset hsv]
    rcases am4.subset aapx with he | he
    · exact Or.inl (hzv.symm.trans (congrArg (fun w => s ∪ {w}) he))
    · exact Or.inr (hzv.symm.trans (congrArg (fun w => s ∪ {w}) he))
  have cVc := L.ef6 aIs
    hs ht hu hscard htc huc Finset.subset_union_left Finset.subset_union_left k9
  let ak : (K.aaQ s).vertices := ⟨a, iMy ha⟩
  let bk : (K.aaQ s).vertices := ⟨b, iMy hb⟩
  have eBE := K.aapy (hLK hs) ak bk
    (by simpa only [bQL] using hI)
  refine ⟨t, u, ht, hu, htc, huc, Finset.subset_union_left,
    Finset.subset_union_left, ?_, k9, cVc, eBE⟩
  intro he
  have cJu : a ∈ u := he ▸ (show a ∈ t from Finset.mem_union_right _ (by simp))
  rcases Finset.mem_union.mp cJu with has | hab'
  · exact hta has
  · exact hab (Finset.mem_singleton.mp hab')
theorem aapz
    (hLK : L ≤ K) (aIs : ∀ t ∈ L.faces, t.card ≤ 3)
    {s : Finset E} (hs : s ∈ L.faces) (hscard : s.card = 2)
    (rP : (L.aaQ s).vertices.ncard = 2)
    (hI : c8 ℝ (K.aaQ s).space (L.aaQ s).space) :
    c8 (ℝ × ℝ) (K.m6 s).space
      (((K.m6 s).link (s.centroid ℝ id)).space ∪
        (L.m6 s).space) := by
  obtain ⟨t, u, _, _, _, _, _, _, _, _, cVc, eBE⟩ :=
    K.qM0 L hLK aIs hs hscard rP hI
  have dOj : ((L.m6 s).link (s.centroid ℝ id)).space.Nonempty := by
    rw [cVc]
    simp
  have qM1 := (L.m6 s).qMy
    (L.blJ hs) dOj
  rw [L.bpt hs, cVc] at qM1
  have hball := (K.m6 s).aapA
    (K.cwl s) (K.blJ (hLK hs))
    eBE
  change c8 (ℝ × ℝ)
    ((K.m6 s).jZ (s.centroid ℝ id)).space
    (((K.m6 s).link (s.centroid ℝ id)).space ∪
      convexJoin ℝ {s.centroid ℝ id} {t.centroid ℝ id, u.centroid ℝ id}) at hball
  simpa only [K.bpt (hLK hs),
    ← qM1] using hball
end Geometry.SimplicialComplex
end
section
open Set
namespace Polygon
local notation "V" => (ℝ × ℝ)
local notation "Z" => (Set.preimage (Prod.snd : (ℝ × ℝ) → ℝ) ({0} : Set ℝ))
theorem aapc {ι : Type*} [Finite ι] [Nonempty ι]
    (n : ι → ℕ) (P : ∀ i, Polygon V (n i + 3))
    (hP : ∀ i, (P i).vH) (hi : ∀ i, Function.Injective (P i))
    (hup : ∀ i j, 0 ≤ (P i j).2)
    (A : ι → Set V) (u v : ι → V)
    (hA : ∀ i, c8 ℝ (A i) {u i, v i})
    (fq : ∀ i, (P i).boundary ℝ = A i ∪ segment ℝ (u i) (v i))
    (mJ : ∀ i, A i ∩ Z = {u i, v i})
    (hdis : Pairwise fun i j => Disjoint (A i) (A j)) :
    ∃ i, c8 V (closure (P i).inside) ((P i).boundary ℝ) ∧
      closure (P i).inside ∩ Z = segment ℝ (u i) (v i) ∧
      closure (P i).inside ∩ (⋃ j, (P j).boundary ℝ) = (P i).boundary ℝ ∧
      Disjoint (P i).inside (⋃ j, (P j).boundary ℝ) := by
  obtain ⟨s, hs⟩ := (finite_range (fun i => (P i).inside)).isPWO.exists_minimal
    (range_nonempty (fun i => (P i).inside))
  obtain ⟨i, rfl⟩ := hs.1
  have kO (j : ι) : Disjoint (P i).inside ((P j).boundary ℝ) := by
    by_cases hij : i = j
    · subst j
      exact disjoint_left.mpr fun _ hx hb => hx.1 hb
    rcases (P i).qMQ (P j) (hP i) (hi i)
        (hP j) (hi j) (hup i) (fq i) (fq j)
        (mJ i) (mJ j) (hA j) (hdis hij) with hsub | hd
    · have heq : (P i).inside = (P j).inside :=
        Subset.antisymm (hs.2 (mem_range_self j) hsub) hsub
      have hbound : (P i).boundary ℝ = (P j).boundary ℝ := by
        rw [← (P i).aDc (hP i) (hi i),
          ← (P j).aDc (hP j) (hi j), heq]
      obtain ⟨x, hxA, b29⟩ := (hA j).sdiff_nonempty
      have hxP : x ∈ (P i).boundary ℝ := by
        rw [hbound, fq j]
        exact Or.inl hxA
      rcases (fq i) ▸ hxP with eBC | aPP
      · exact (disjoint_left.mp (hdis hij) eBC hxA).elim
      · have hu : u i ∈ Z := ((mJ i).symm.subset (by simp)).2
        have hv : v i ∈ Z := ((mJ i).symm.subset (by simp)).2
        exact (b29 ((mJ j).subset
          ⟨hxA, coQ hu hv aPP⟩)).elim
    · exact hd
  have hd : Disjoint (P i).inside (⋃ j, (P j).boundary ℝ) :=
    disjoint_iUnion_right.mpr kO
  refine ⟨i, (P i).aK1 (hP i) (hi i),
    (P i).kcf (hP i) (hi i) (hup i) (fq i) (mJ i),
    ?_, hd⟩
  apply Subset.antisymm
  · rintro x ⟨hx, hxB⟩
    rw [closure_eq_self_union_frontier, (P i).aDc (hP i) (hi i)] at hx
    exact hx.elim (fun hxi => (disjoint_left.mp hd hxi hxB).elim) id
  · intro x hx
    exact ⟨frontier_subset_closure ((P i).aDc (hP i) (hi i) ▸ hx),
      mem_iUnion.mpr ⟨i, hx⟩⟩
end Polygon
end
section
open Set Geometry
namespace PoincareMT.aY
theorem aasv
    {X κ : Type*} [Qf κ]
    (S : κ → Set X) (i : κ) (new : Bool → Set X) (b : Bool) {T : Set X}
    (kL : (⋃ j, aS0 S i new j) ∩ T ⊆ (⋃ j, S j) ∩ T) :
    (⋃ j, bui S i new b j) ∩ T ⊆ (⋃ j, S j) ∩ T :=
  (inter_subset_inter_left T (kfo S i new b)).trans kL
end PoincareMT.aY
namespace Geometry.SimplicialComplex
theorem aasu
    {E : Type*} [Qa E] [Qc ℝ E] [Qf E]
    (G : SimplicialComplex ℝ E) (hG : G.faces.Finite)
    (C : G.lJ.pZ.ConnectedComponent)
    (H : SimplicialComplex ℝ E) (hH : H ≤ G.buj C) :
    H.faces.Finite ∧ H.faces.ncard < G.faces.ncard := by
  have blA := G.qUN C hG
  exact ⟨blA.subset hH,
    lt_of_le_of_lt (ncard_le_ncard hH blA) (G.qUU C hG)⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Set
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem c8.aakX
    {s q : Set E} (hs : c8 (ℝ × ℝ) s q)
    (e : s ≃ₜ s) (he : e.f8)
    (hfix : ∀ x : s, (x : E) ∈ q → e x = x)
    {r : ℝ} (hr : 0 < r) :
    ∃ H : (s ×ˢ Icc (-r) r : Set (E × ℝ)) ≃ₜ (s ×ˢ Icc (-r) r),
      H.f8 ∧
      (∀ x : s, (H ⟨((x : E), 0), x.property, by linarith, hr.le⟩ : E × ℝ) =
        ((e x : E), 0)) ∧
      (∀ x : (s ×ˢ Icc (-r) r : Set (E × ℝ)),
        (x : E × ℝ).1 ∈ q ∨ (x : E × ℝ).2 = -r ∨ (x : E × ℝ).2 = r → H x = x) ∧
      ∀ x : (s ×ˢ Icc (-r) r : Set (E × ℝ)),
        (H x : E × ℝ).2 = 0 ↔ (x : E × ℝ).2 = 0 := by
  obtain ⟨H0, hH0, aakY, aakZ, aak0⟩ :=
    hs.aakU e he hfix
  let j : E × ℝ →ᴬ[ℝ] E × ℝ :=
    (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap.prod
      (r • ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap
  have hball := hs.prod (aa2 (show (-1 : ℝ) < 1 by norm_num))
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hball
  have hj : fF j (s ×ˢ Icc (-1 : ℝ) 1) :=
    ⟨K, hK, hKs, K.wY j⟩
  have hji : InjOn j (s ×ˢ Icc (-1 : ℝ) 1) := by
    intro x _ y _ h
    change (x.1, r * x.2) = (y.1, r * y.2) at h
    have ht := congrArg (fun z : E × ℝ => z.2) h
    have hf := congrArg (fun z : E × ℝ => z.1) h
    exact Prod.ext hf (mul_left_cancel₀ hr.ne' ht)
  have brG : j '' (s ×ˢ Icc (-1 : ℝ) 1) = s ×ˢ Icc (-r) r := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨hy.1, ?_⟩
      change -r ≤ r * y.2 ∧ r * y.2 ≤ r
      constructor <;> nlinarith [hy.2.1, hy.2.2]
    · rintro ⟨hx, ht⟩
      refine ⟨(x.1, x.2 / r), ⟨hx, ?_⟩, ?_⟩
      · constructor
        · apply (le_div_iff₀ hr).2
          nlinarith [ht.1]
        · apply (div_le_iff₀ hr).2
          simpa only [one_mul] using ht.2
      · change (x.1, r * (x.2 / r)) = x
        simp only [mul_div_cancel₀ _ hr.ne', Prod.mk.eta]
  have dsY := hj.akI hji
  rw [brG] at dsY
  obtain ⟨J, hJ, aPL⟩ := dsY
  have cU0 (x : (s ×ˢ Icc (-r) r : Set (E × ℝ))) :
      (J.symm x : E × ℝ) = ((x : E × ℝ).1, (x : E × ℝ).2 / r) := by
    have h := aPL (J.symm x)
    rw [J.apply_symm_apply] at h
    change (x : E × ℝ) = ((J.symm x : E × ℝ).1, r * (J.symm x : E × ℝ).2) at h
    refine Prod.ext (congrArg (fun z : E × ℝ => z.1) h).symm ?_
    have ht := congrArg (fun z : E × ℝ => z.2) h
    dsimp only at ht
    apply (eq_div_iff hr.ne').2
    nlinarith
  let H := J.symm.trans (H0.trans J)
  have hH : H.f8 := hJ.symm.trans (hH0.trans hJ)
  have anh (x : (s ×ˢ Icc (-r) r : Set (E × ℝ))) :
      (H x : E × ℝ) = ((H0 (J.symm x) : E × ℝ).1,
        r * (H0 (J.symm x) : E × ℝ).2) := aPL (H0 (J.symm x))
  refine ⟨H, hH, ?_, ?_, ?_⟩
  · intro x
    have hz : J.symm ⟨((x : E), 0), x.property, by linarith, hr.le⟩ =
        ⟨((x : E), 0), x.property, by norm_num, zero_le_one⟩ := by
      apply Subtype.ext
      rw [cU0]
      simp only [zero_div]
    rw [anh, hz, aakY]
    simp only [mul_zero]
  · intro x hx
    have hy : (J.symm x : E × ℝ).1 ∈ q ∨
        (J.symm x : E × ℝ).2 = -1 ∨ (J.symm x : E × ℝ).2 = 1 := by
      rw [cU0]
      rcases hx with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (by dsimp only; rw [h]; simp [hr.ne']))
      · exact Or.inr (Or.inr (by dsimp only; rw [h]; simp [hr.ne']))
    change J (H0 (J.symm x)) = x
    rw [aakZ _ hy, J.apply_symm_apply]
  · intro x
    rw [anh]
    change r * (H0 (J.symm x) : E × ℝ).2 = 0 ↔ (x : E × ℝ).2 = 0
    simp only [mul_eq_zero, false_or, aak0, cU0, div_eq_zero_iff,
      hr.ne', or_false]
end Set
end
section
open Set Geometry AffineMap
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  (K L : SimplicialComplex ℝ E)
  [Fintype K.faces] [Finite L.faces]
theorem aaxa (hLK : L ≤ K)
    {n : ℕ} (ciH : ∀ u ∈ K.faces, u.card ≤ n + 1)
    (aIs : ∀ u ∈ L.faces, u.card ≤ n)
    {s t : Finset E} (hs : s ∈ L.faces) (hscard : s.card = n)
    (ht : t ∈ K.faces) (htcard : t.card = n + 1) (hst : s ⊆ t)
    (hunique : ∀ u ∈ K.faces, u.card = n + 1 → s ⊆ u → u = t) :
    ∃ F : Icc (0 : ℝ) 1 ≃ₜ (K.m6 s).space,
      F.f8 ∧
      (∀ u, (F u : E) = lineMap (s.centroid ℝ id) (t.centroid ℝ id) (u : ℝ)) ∧
      ∀ u, (F u : E) ∈ L.space ↔ (u : ℝ) = 0 := by
  obtain ⟨o7, kS, hne⟩ := K.aaxb
    L hLK ciH aIs hs hscard ht htcard hst hunique
  have hI := aa2 (show (0 : ℝ) < 1 from zero_lt_one)
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJs, _⟩, _⟩, _⟩ := hI
  let f : ℝ →ᴬ[ℝ] E := ContinuousAffineMap.lineMap (s.centroid ℝ id) (t.centroid ℝ id)
  have hf : fF f (Icc (0 : ℝ) 1) :=
    ⟨J, hJ, hJs, J.wY f⟩
  have himage : f '' Icc (0 : ℝ) 1 = (K.m6 s).space := by
    rw [o7]
    exact (segment_eq_image_lineMap ℝ _ _).symm
  have hex := hf.akI (lineMap_injective ℝ hne).injOn
  rw [himage] at hex
  obtain ⟨F, hF, hvalue⟩ := hex
  refine ⟨F, hF, hvalue, ?_⟩
  intro u
  constructor
  · intro hu
    have hz : (F u : E) = s.centroid ℝ id := kS.subset ⟨(F u).property, hu⟩
    have heq : lineMap (s.centroid ℝ id) (t.centroid ℝ id) (u : ℝ) =
        lineMap (s.centroid ℝ id) (t.centroid ℝ id) (0 : ℝ) := by
      change f (u : ℝ) = f 0
      rw [← hvalue]
      change (F u : E) = lineMap (s.centroid ℝ id) (t.centroid ℝ id) (0 : ℝ)
      rw [lineMap_apply_zero]
      exact hz
    exact lineMap_injective ℝ hne heq
  · intro hu
    have hz : (F u : E) = s.centroid ℝ id := by
      rw [hvalue]
      change lineMap (s.centroid ℝ id) (t.centroid ℝ id) (u : ℝ) = _
      rw [hu, lineMap_apply_zero]
    exact (kS.symm.subset hz).2
theorem qPN (hLK : L ≤ K)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 4)
    (fq : ∀ s ∈ L.faces, ∃ t ∈ L.faces, s ⊆ t ∧ t.card = 3)
    (bGX : ∀ s ∈ L.faces, s.card = 3 →
      {t | t ∈ K.faces ∧ t.card = 4 ∧ s ⊆ t}.ncard = 1)
    {s : Finset E} (hs : s ∈ L.faces) (hscard : s.card = 3) :
    ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 4 ∧
      ∃ F : Icc (0 : ℝ) 1 ≃ₜ (K.m6 s).space,
        F.f8 ∧
        (∀ u, (F u : E) = lineMap (s.centroid ℝ id) (t.centroid ℝ id) (u : ℝ)) ∧
        ∀ u, (F u : E) ∈ L.space ↔ (u : ℝ) = 0 := by
  obtain ⟨t, ht⟩ := ncard_eq_one.mp (bGX s hs hscard)
  have htmem : t ∈ {u | u ∈ K.faces ∧ u.card = 4 ∧ s ⊆ u} :=
    ht.symm.subset (mem_singleton t)
  obtain ⟨F, hF⟩ := K.aaxa L hLK
    (n := 3) (fun u hu => by
      obtain ⟨v, _, huv, hvcard⟩ := hpure u hu
      simpa [hvcard] using Finset.card_le_card huv)
    (fun u hu => by
      obtain ⟨v, _, huv, hvcard⟩ := fq u hu
      simpa [hvcard] using Finset.card_le_card huv)
    hs hscard htmem.1 htmem.2.1 htmem.2.2 (fun u hu hucard hsu =>
      ht.subset ⟨hu, hucard, hsu⟩)
  exact ⟨t, htmem.1, htmem.2.2, htmem.2.1, F, hF⟩
end Geometry.SimplicialComplex
end
section
open Set
namespace Polygon
local notation "V" => (ℝ × ℝ)
local notation "Z" => (Set.preimage (Prod.snd : (ℝ × ℝ) → ℝ) ({0} : Set ℝ))
theorem qPM {n : ℕ} (p : Fin (n + 2) → V)
    (hp : Function.Injective p)
    (hinter : ∀ i j : Fin (n + 1),
      segment ℝ (p i.castSucc) (p i.succ) ∩ segment ℝ (p j.castSucc) (p j.succ) ⊆
        convexHull ℝ (({p i.castSucc, p i.succ} : Set V) ∩ {p j.castSucc, p j.succ}))
    (mJ : auJ p ∩ Z = {p 0, p (Fin.last (n + 1))})
    (hup : ∀ i, 0 ≤ (p i).2) :
    ∃ P : Polygon V (n + 3), P.vH ∧ Function.Injective P ∧
      (∀ i, 0 ≤ (P i).2) ∧
      P.boundary ℝ = auJ p ∪ segment ℝ (p 0) (p (Fin.last (n + 1))) := by
  have hab : p 0 ≠ p (Fin.last (n + 1)) := by
    intro h
    have hv := congrArg Fin.val (hp h)
    change 0 = n + 1 at hv
    omega
  have haZ : p 0 ∈ Z := (mJ.symm.subset (Or.inl rfl)).2
  have hbZ : p (Fin.last (n + 1)) ∈ Z := (mJ.symm.subset (Or.inr rfl)).2
  obtain ⟨q, hq, hq0, hq2, hqc, hqi⟩ :=
    aao6 (p (Fin.last (n + 1))) (p 0) hab.symm
  have hqZ : auJ q ⊆ Z := by
    rw [hqc]
    exact coQ hbZ haZ
  have aPp (i : Fin (n + 1)) (j : Fin 2) :
      segment ℝ (p i.castSucc) (p i.succ) ∩ segment ℝ (q j.castSucc) (q j.succ) ⊆
        convexHull ℝ (({p i.castSucc, p i.succ} : Set V) ∩ {q j.castSucc, q j.succ}) := by
    intro x hx
    have rP := mJ.subset
      ⟨mem_iUnion.mpr ⟨i, hx.1⟩, hqZ (mem_iUnion.mpr ⟨j, hx.2⟩)⟩
    apply subset_convexHull ℝ _
    constructor
    · rcases rP with rfl | rfl
      · exact (kce p hp hinter 0 i).mp hx.1
      · exact (kce p hp hinter (Fin.last (n + 1)) i).mp hx.1
    · rcases rP with rfl | rfl
      · have he := kce q hq hqi 2 j
        rw [hq2] at he
        exact he.mp hx.2
      · have he := kce q hq hqi 0 j
        rw [hq0] at he
        exact he.mp hx.2
  let P : Polygon V (n + 3) := bcV (m := n + 1) (n := 2) p q
  have hP : P.vH :=
    aapk p q hq0.symm hq2 hinter hqi aPp
  have hrange : range p ∩ range q ⊆ {p 0, q 0} := by
    rintro x ⟨⟨i, rfl⟩, ⟨j, hj⟩⟩
    have hqmem : p i ∈ auJ q := hj ▸ dtn q j
    have rP := mJ.subset ⟨dtn p i, hqZ hqmem⟩
    exact rP.elim Or.inl (fun h => Or.inr (h.trans hq0.symm))
  have hPi : Function.Injective P := iNV p q hp hq hq0.symm hq2 hrange
  have fq : P.boundary ℝ = auJ p ∪
      segment ℝ (p 0) (p (Fin.last (n + 1))) := by
    rw [fs6 p q hq0.symm hq2, hqc, segment_symm]
  have kF : Convex ℝ {x : V | 0 ≤ x.2} := by
    intro x hx y hy a b ha hb _
    change 0 ≤ a * x.2 + b * y.2
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have qO0 : auJ p ⊆ {x : V | 0 ≤ x.2} := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact kF.segment_subset (hup i.castSucc) (hup i.succ) hi
  refine ⟨P, hP, hPi, ?_, fq⟩
  intro i
  rcases fq.subset (P.aWK i) with hi | hi
  · exact qO0 hi
  · exact kF.segment_subset (hup 0) (hup (Fin.last (n + 1))) hi
end Polygon
end
section
open Set Geometry Metric
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem adW.ftK
    {X α : Type*} [Qd X] [T2Space X]
    {e : α → Qb X V3} {D R : Set X}
    (b : adW e D (frontier D)) (hDR : D ⊆ R) :
    frontier D ∩ frontier R = D ∩ frontier R := by
  apply Subset.antisymm
  · exact inter_subset_inter_left _ b.aoY
  · rintro x ⟨hxD, hxR⟩
    refine ⟨?_, hxR⟩
    change x ∈ closure D ∧ x ∉ interior D
    refine ⟨subset_closure hxD, ?_⟩
    exact fun hx => hxR.2 (interior_mono hDR hx)
end PoincareMT.aY
end
section
open Set Geometry
namespace Set
theorem asa.aaO2
    {E : Type*} [Qa E] [Qc ℝ E]
    {S : Set E} (h : asa S) :
    ∃ G : SimplicialComplex ℝ E, G.faces.Finite ∧ G.space = S := by
  classical
  obtain ⟨m,n,P,hP,hcover,hpair⟩ := h
  let C (i : Fin m) := (P i).aSn (hP i).2
  have hCs (i : Fin m) : (C i).space = (P i).boundary ℝ :=
    (P i).a69 (hP i).2
  have mD : ∀ i j, ∀ s ∈ (C i).faces, ∀ t ∈ (C j).faces,
      convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
        convexHull ℝ ((s : Set E) ∩ t) := by
    intro i j s hs t ht
    by_cases hij : i = j
    · subst j
      exact (C i).inter_subset_convexHull hs ht
    · rintro x ⟨hxs,hxt⟩
      exact (disjoint_left.mp (hpair hij)
        ((hCs i).subset ((C i).convexHull_subset_space hs hxs))
        ((hCs j).subset ((C j).convexHull_subset_space ht hxt))).elim
  refine ⟨SimplicialComplex.c4y C mD,
    SimplicialComplex.kc3 C mD
      (fun i => (P i).bew (hP i).2),?_⟩
  rw [SimplicialComplex.eBK]
  exact (iUnion_congr hCs).trans hcover.symm
end Set
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aaBI
    {E κ : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Finite κ]
    {P A : Set E} (hA : IsClosed A) (hrest : IsClosed (P \ A)) (hAP : A ⊆ P)
    (C B : κ → Set E) (hC : ∀ i, c8 V3 (C i) (B i))
    (hdis : Pairwise fun i j => Disjoint (C i) (C j))
    (kS : ∀ i, P ∩ C i = B i) (t : Finset κ)
    (aeG : ∀ i ∈ t, B i ⊆ A)
    (cD8 : ∀ i, i ∉ t → Disjoint (B i) A) :
    IsClopen ((Subtype.val : (P ∪ ⋃ i, C i : Set E) → E) ⁻¹'
      (A ∪ ⋃ i : t, C i)) := by
  classical
  let T := A ∪ ⋃ i : t, C i
  let U := (P \ A) ∪ ⋃ i : {i // i ∉ t}, C i
  have hT : IsClosed T := hA.union
    (isClosed_iUnion_of_finite fun i : t => (hC i).isCompact.isClosed)
  have hU : IsClosed U := hrest.union
    (isClosed_iUnion_of_finite fun i : {i // i ∉ t} => (hC i).isCompact.isClosed)
  have hTU : Disjoint T U := by
    apply disjoint_left.mpr
    intro x hxT hxU
    rcases hxT with hxA | hxC
    · rcases hxU with hxP | hxC
      · exact hxP.2 hxA
      · obtain ⟨i,hxi⟩ := mem_iUnion.mp hxC
        exact disjoint_left.mp (cD8 i i.property)
          ((kS i).subset ⟨hAP hxA,hxi⟩) hxA
    · obtain ⟨i,hxi⟩ := mem_iUnion.mp hxC
      rcases hxU with hxP | hxC
      · exact hxP.2 (aeG i i.property ((kS i).subset ⟨hxP.1,hxi⟩))
      · obtain ⟨j,hxj⟩ := mem_iUnion.mp hxC
        exact disjoint_left.mp (hdis (show (i : κ) ≠ j from
          fun hij => j.property (hij ▸ i.property))) hxi hxj
  have hcov : T ∪ U = P ∪ ⋃ i, C i := by
    apply Subset.antisymm
    · rintro x ((hx | hx) | (hx | hx))
      · exact Or.inl (hAP hx)
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
        exact Or.inr (mem_iUnion.mpr ⟨i,hi⟩)
      · exact Or.inl hx.1
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
        exact Or.inr (mem_iUnion.mpr ⟨i,hi⟩)
    · rintro x (hx | hx)
      · by_cases hxA : x ∈ A
        · exact Or.inl (Or.inl hxA)
        · exact Or.inr (Or.inl ⟨hx,hxA⟩)
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
        by_cases hit : i ∈ t
        · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨i,hit⟩,hi⟩))
        · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨i,hit⟩,hi⟩))
  refine ⟨hT.preimage continuous_subtype_val,?_⟩
  have heq : (Subtype.val : (P ∪ ⋃ i, C i : Set E) → E) ⁻¹' T =
      ((Subtype.val : (P ∪ ⋃ i, C i : Set E) → E) ⁻¹' U)ᶜ := by
    ext x
    constructor
    · exact fun hx hu => disjoint_left.mp hTU hx hu
    · intro hx
      exact (hcov.symm.subset x.property).resolve_right hx
  rw [heq]
  exact (hU.preimage continuous_subtype_val).isOpen_compl
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aaBS
    {X E ι κ : Type*} [Qd X]
    [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {W : Set E} (M : Qb X W)
    (e : ι → Qb X V3)
    (atlas : κ → Qb W V3) (F : X → E)
    (hF : ∀ i, k7 (F ∘ (e i).symm) (e i).target)
    (hrep : ∀ j, ∃ (A : Set E) (f : E → V3), fF f A ∧
      ∀ x ∈ (atlas j).source, (x : E) ∈ A ∧ atlas j x = f x)
    {O : Set X} (hO : IsOpen O)
    (hMF : ∀ x ∈ M.source ∩ O, (M x : E) = F x) :
    ∀ i j, ((e i).restrOpen O hO).symm.trans (M.trans (atlas j)) ∈
      jz V3 := by
  intro i j
  let Q := (e i).restrOpen O hO
  let q := M.symm.trans Q
  have hq : k7 (fun z => (q.symm z : E)) q.target := by
    apply ((hF i).mono q.open_target (fun z hz => hz.1.1)).congr
    intro z hz
    exact (hMF ((e i).symm z) ⟨hz.2,hz.1.2⟩).symm
  obtain ⟨A,f,hf,hval⟩ := hrep j
  have ht := q.qRq (atlas j) hq hf
    (fun x hx => (hval x hx).1) (fun x hx => (hval x hx).2)
  simpa only [q,OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
    OpenPartialHomeomorph.symm_symm,OpenPartialHomeomorph.trans_assoc] using ht
theorem aaBT
    {X Y : Type*} [Qd X] [Qd Y]
    (M : Qb X Y) (a b : Qb Y V3)
    (hab : a.symm.trans b ∈ jz V3) :
    (M.trans a).symm.trans (M.trans b) ∈ jz V3 := by
  let T := (M.trans a).symm.trans (M.trans b)
  apply (amL T).mpr
  have hsub : T.source ⊆ (a.symm.trans b).source := by
    intro z hz
    refine ⟨hz.1.1,?_⟩
    have h : M (M.symm (a.symm z)) ∈ b.source := hz.2.2
    rwa [M.right_inv hz.1.2] at h
  apply (hab.1.mono T.open_source hsub).congr
  intro z hz
  change b (a.symm z) = b (M (M.symm (a.symm z)))
  rw [M.right_inv hz.1.2]
theorem qND
    {X E ι κ : Type*} [Qd X]
    [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {W : Set E} (M : Qb X W)
    (e : ι → Qb X V3) {R : Set X} (he : j3 e R)
    (atlas : κ → Qb W V3) (ha : j3 atlas univ)
    (F : X → E)
    (hF : ∀ i, k7 (F ∘ (e i).symm) (e i).target)
    (hrep : ∀ j, ∃ (A : Set E) (f : E → V3), fF f A ∧
      ∀ x ∈ (atlas j).source, (x : E) ∈ A ∧ atlas j x = f x)
    {O : Set X} (hO : IsOpen O) (hcover : M.source ∪ O = univ)
    (cW : frontier R ⊆ O) (hMF : ∀ x ∈ M.source ∩ O, (M x : E) = F x) :
    ∃ a : (ι ⊕ κ) → Qb X V3,
      (∀ i, a (Sum.inl i) = (e i).restrOpen O hO) ∧
      (∀ j, a (Sum.inr j) = M.trans (atlas j)) ∧ j3 a R ∧
      aIT e a (ContinuousMap.id R) ((Subtype.val : R → X) ⁻¹' O) ∧
      aIT a e (ContinuousMap.id R) ((Subtype.val : R → X) ⁻¹' O) := by
  let old := fun i => (e i).restrOpen O hO
  let new := fun j => M.trans (atlas j)
  let a : (ι ⊕ κ) → Qb X V3 := Sum.elim old new
  have arT (c d : Qb X V3)
      (h : c.symm.trans d ∈ jz V3) :
      (c.restrOpen O hO).symm.trans (d.restrOpen O hO) ∈ jz V3 := by
    apply (amL _).mpr
    exact h.1.mono ((c.restrOpen O hO).symm.trans (d.restrOpen O hO)).open_source
      (fun _ hx => ⟨hx.1.1,hx.2.1⟩)
  have mD := aaBS M e atlas F hF hrep hO hMF
  have lV (i j : ι ⊕ κ) : (a i).symm.trans (a j) ∈ jz V3 := by
    rcases i with i | i <;> rcases j with j | j
    · exact arT _ _ (he.compatible i j)
    · exact mD i j
    · change (M.trans (atlas i)).symm.trans ((e j).restrOpen O hO) ∈ _
      simpa only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        OpenPartialHomeomorph.symm_symm] using (jz V3).symm (mD j i)
    · change (M.trans (atlas i)).symm.trans (M.trans (atlas j)) ∈ _
      exact aaBT M _ _ (ha.compatible i j)
  have hdomain : j3 a R := by
    refine ⟨?_,lV,he.closed,?_⟩
    · intro x
      have hx : x ∈ M.source ∪ O := hcover.symm ▸ mem_univ x
      rcases hx with hx | hx
      · obtain ⟨j,hj⟩ := ha.cover (M x)
        exact ⟨Sum.inr j,hx,hj⟩
      · obtain ⟨i,hi⟩ := he.cover x
        exact ⟨Sum.inl i,hi,hx⟩
    · intro x hx
      obtain ⟨ell,v,B,hv,hxB,hzero,hB,kF⟩ := he.halfspace x hx
      refine ⟨ell,v,B.restrOpen O hO,hv,⟨hxB,cW hx⟩,hzero,?_,?_⟩
      · intro i
        apply iOk old
        · intro y hy
          obtain ⟨j,hj⟩ := he.cover y
          exact ⟨j,hj,hy.2.2⟩
        · intro j
          exact lV (Sum.inl j) i
        · intro j
          exact arT _ _ (hB j)
      · intro y hy
        exact kF y hy.1
  obtain ⟨yI,ano⟩ :=
    ked e a he hdomain hO
      (fun i j => lV (Sum.inl i) j)
  exact ⟨a,fun _ => rfl,fun _ => rfl,hdomain,yI,ano⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "C3" => ((ℝ × ℝ) × ℝ)
theorem aaHh
    {X : Type*} [Qd X] {E W : Set X}
    (hW : IsClosed W) (hreg : closure (interior W) = W)
    (H : Qb X C3) (hcv : Convex ℝ H.target)
    {x₀ : X} (hx₀ : x₀ ∈ H.source) (hzero : H x₀ = 0)
    (hE : ∀ x ∈ H.source,x ∈ E ↔ 0 ≤ (H x).1.2)
    (cW : ∀ x ∈ H.source,x ∈ frontier W ∩ E ↔
      (H x).1.1 = 0 ∧ 0 ≤ (H x).1.2) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ x ∈ H.source,x ∈ E → (x ∈ W ↔ 0 ≤ ε * (H x).1.1) := by
  let ell : C3 →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let height : C3 →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
  have e97 : (0 : C3) ∈ H.target := hzero ▸ H.map_source hx₀
  obtain ⟨r,hr,hrH⟩ := Metric.isOpen_iff.mp H.open_target 0 e97
  let δ := r / 2
  have hδ : 0 < δ := half_pos hr
  have hδr : δ < r := half_lt_self hr
  have hq : ((0,δ),0) ∈ H.target := by
    apply hrH
    rw [mem_ball_zero_iff]
    simpa [Prod.norm_def,Real.norm_eq_abs,abs_of_pos hδ] using And.intro hr hδr
  have hqP : ((δ,δ),0) ∈ H.target := by
    apply hrH
    rw [mem_ball_zero_iff]
    simpa [Prod.norm_def,Real.norm_eq_abs,abs_of_pos hδ] using And.intro hδr hr
  have hqN : ((-δ,δ),0) ∈ H.target := by
    apply hrH
    rw [mem_ball_zero_iff]
    simpa [Prod.norm_def,Real.norm_eq_abs,abs_of_pos hδ] using And.intro hδr hr
  let T := (H.symm.restrOpen (height ⁻¹' Ioi 0)
    (isOpen_Ioi.preimage height.continuous)).symm
  have dRu : T.target = H.target ∩ height ⁻¹' Ioi 0 := rfl
  have bdQ (x : X) : x ∈ T.source ↔ x ∈ H.source ∧ 0 < (H x).1.2 := Iff.rfl
  have bmv (x : X) : T x = H x := rfl
  have hqS : H.symm ((0,δ),0) ∈ T.source := by
    rw [bdQ]
    exact ⟨H.map_target hq,by rw [H.right_inv hq]; exact hδ⟩
  have aCe : H.symm ((0,δ),0) ∈ frontier W := by
    apply ((cW _ (H.map_target hq)).mpr ?_).1
    rw [H.right_inv hq]
    exact ⟨rfl,hδ.le⟩
  have hTf : ∀ x ∈ T.source,x ∈ frontier W ↔ ell (T x) = 0 := by
    intro x hx
    have hx' := (bdQ x).mp hx
    have hxE := (hE x hx'.1).mpr hx'.2.le
    change x ∈ frontier W ↔ (H x).1.1 = 0
    exact ⟨fun hw => ((cW x hx'.1).mp ⟨hw,hxE⟩).1,
      fun hz => ((cW x hx'.1).mpr ⟨hz,hx'.2.le⟩).1⟩
  have bun : Convex ℝ T.target := by
    rw [dRu]
    exact hcv.inter ((convex_Ioi (0 : ℝ)).linear_preimage height.toLinearMap)
  let P := H.symm '' ((H.target ∩ height ⁻¹' Ici 0) ∩ ell ⁻¹' Ioi 0)
  let N := H.symm '' ((H.target ∩ height ⁻¹' Ici 0) ∩ ell ⁻¹' Iio 0)
  have hP : IsPreconnected P :=
    ((hcv.inter ((convex_Ici (0 : ℝ)).linear_preimage height.toLinearMap)).inter
      ((convex_Ioi (0 : ℝ)).linear_preimage ell.toLinearMap)).isPreconnected.image H.symm
        (H.continuousOn_symm.mono (inter_subset_left.trans inter_subset_left))
  have hN : IsPreconnected N :=
    ((hcv.inter ((convex_Ici (0 : ℝ)).linear_preimage height.toLinearMap)).inter
      ((convex_Iio (0 : ℝ)).linear_preimage ell.toLinearMap)).isPreconnected.image H.symm
        (H.continuousOn_symm.mono (inter_subset_left.trans inter_subset_left))
  have bWL : Disjoint P (frontier W) := by
    apply disjoint_left.mpr
    rintro x ⟨z,⟨⟨hz,hy⟩,hpos⟩,rfl⟩ hxf
    have hxE : H.symm z ∈ E := (hE _ (H.map_target hz)).mpr (by rwa [H.right_inv hz])
    have hh := ((cW _ (H.map_target hz)).mp ⟨hxf,hxE⟩).1
    rw [H.right_inv hz] at hh
    exact (ne_of_gt hpos) hh
  have dFE : Disjoint N (frontier W) := by
    apply disjoint_left.mpr
    rintro x ⟨z,⟨⟨hz,hy⟩,hneg⟩,rfl⟩ hxf
    have hxE : H.symm z ∈ E := (hE _ (H.map_target hz)).mpr (by rwa [H.right_inv hz])
    have hh := ((cW _ (H.map_target hz)).mp ⟨hxf,hxE⟩).1
    rw [H.right_inv hz] at hh
    exact (ne_of_lt hneg) hh
  have hpP : H.symm ((δ,δ),0) ∈ P := ⟨((δ,δ),0),⟨⟨hqP,hδ.le⟩,hδ⟩,rfl⟩
  have hnN : H.symm ((-δ,δ),0) ∈ N := ⟨((-δ,δ),0),⟨⟨hqN,hδ.le⟩,neg_neg_of_pos hδ⟩,rfl⟩
  have hpT : H.symm ((δ,δ),0) ∈ T.source := by
    rw [bdQ]
    exact ⟨H.map_target hqP,by rw [H.right_inv hqP]; exact hδ⟩
  have hnT : H.symm ((-δ,δ),0) ∈ T.source := by
    rw [bdQ]
    exact ⟨H.map_target hqN,by rw [H.right_inv hqN]; exact hδ⟩
  have qTd (x : X) (hx : x ∈ H.source) (hy : 0 ≤ (H x).1.2)
      (hpos : 0 < (H x).1.1) : x ∈ W ↔ H.symm ((δ,δ),0) ∈ W :=
    hP.e1s bWL
      ⟨H x,⟨⟨H.map_source hx,hy⟩,hpos⟩,H.left_inv hx⟩ hpP
  have qTe (x : X) (hx : x ∈ H.source) (hy : 0 ≤ (H x).1.2)
      (hneg : (H x).1.1 < 0) : x ∈ W ↔ H.symm ((-δ,δ),0) ∈ W :=
    hN.e1s dFE
      ⟨H x,⟨⟨H.map_source hx,hy⟩,hneg⟩,H.left_inv hx⟩ hnN
  have aTp (x : X) (hx : x ∈ H.source) (hy : 0 ≤ (H x).1.2)
      (hz : (H x).1.1 = 0) : x ∈ W :=
    hW.frontier_subset (((cW x hx).mpr ⟨hz,hy⟩).1)
  rcases dXw hW hreg aCe T hqS ell bun hTf with hp | hn
  · have hpW : H.symm ((δ,δ),0) ∈ W := (hp _ hpT).mpr (by
      change 0 ≤ (H (H.symm ((δ,δ),0))).1.1
      rw [H.right_inv hqP]
      exact hδ.le)
    have hnW : H.symm ((-δ,δ),0) ∉ W := by
      intro hw
      have hh := (hp _ hnT).mp hw
      change 0 ≤ (H (H.symm ((-δ,δ),0))).1.1 at hh
      rw [H.right_inv hqN] at hh
      linarith
    refine ⟨1,Or.inl rfl,?_⟩
    intro x hx hxE
    have hy := (hE x hx).mp hxE
    simp only [one_mul]
    rcases lt_trichotomy (H x).1.1 0 with hn | hz | hp
    · exact ⟨fun hw => (hnW ((qTe x hx hy hn).mp hw)).elim,fun h => (not_le_of_gt hn h).elim⟩
    · exact iff_of_true (aTp x hx hy hz) hz.symm.le
    · exact iff_of_true ((qTd x hx hy hp).mpr hpW) hp.le
  · have hpW : H.symm ((δ,δ),0) ∉ W := by
      intro hw
      have hh := (hn _ hpT).mp hw
      change (H (H.symm ((δ,δ),0))).1.1 ≤ 0 at hh
      rw [H.right_inv hqP] at hh
      linarith
    have hnW : H.symm ((-δ,δ),0) ∈ W := (hn _ hnT).mpr (by
      change (H (H.symm ((-δ,δ),0))).1.1 ≤ 0
      rw [H.right_inv hqN]
      linarith)
    refine ⟨-1,Or.inr rfl,?_⟩
    intro x hx hxE
    have hy := (hE x hx).mp hxE
    simp only [neg_one_mul,neg_nonneg]
    rcases lt_trichotomy (H x).1.1 0 with hn | hz | hp
    · exact iff_of_true ((qTe x hx hy hn).mpr hnW) hn.le
    · exact iff_of_true (aTp x hx hy hz) hz.le
    · exact ⟨fun hw => (hpW ((qTd x hx hy hp).mp hw)).elim,fun h => (not_le_of_gt hp h).elim⟩
theorem aaHi
    {X : Type*} [Qd X] {E W : Set X}
    (H : Qb X C3) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hE : ∀ x ∈ H.source,x ∈ E ↔ 0 ≤ (H x).1.2)
    (hW : ∀ x ∈ H.source,x ∈ E → (x ∈ W ↔ 0 ≤ ε * (H x).1.1)) :
    ∀ x ∈ H.source,x ∈ frontier (E ∩ W) ↔
      ((H x).1.2 = 0 ∧ 0 ≤ ε * (H x).1.1) ∨
        ((H x).1.1 = 0 ∧ 0 ≤ (H x).1.2) := by
  let Q : Set C3 := {z | 0 ≤ z.1.2 ∧ 0 ≤ ε * z.1.1}
  have hQ : H.IsImage (E ∩ W) Q := by
    intro x hx
    constructor
    · intro h
      have hxE := (hE x hx).mpr h.1
      exact ⟨hxE,(hW x hx hxE).mpr h.2⟩
    · intro h
      exact ⟨(hE x hx).mp h.1,(hW x hx h.1).mp h.2⟩
  have bd0 : ∀ z : C3,z ∈ frontier Q ↔
      (z.1.2 = 0 ∧ 0 ≤ ε * z.1.1) ∨ (z.1.1 = 0 ∧ 0 ≤ z.1.2) := by
    intro z
    rcases hε with rfl | rfl
    · have hq : Q = (Ici (0 : ℝ) ×ˢ Ici 0) ×ˢ (univ : Set ℝ) := by
        ext z
        simp only [Q,one_mul,mem_ofPred_eq,mem_prod,mem_Ici,mem_univ,and_true]
        exact and_comm
      rw [hq,frontier_prod_univ_eq,frontier_prod_eq]
      simp only [frontier_Ici,closure_Ici,mem_prod,mem_union,mem_singleton_iff,
        mem_Ici,mem_univ,and_true,one_mul]
      tauto
    · have hq : Q = (Iic (0 : ℝ) ×ˢ Ici 0) ×ˢ (univ : Set ℝ) := by
        ext z
        simp only [Q,neg_one_mul,neg_nonneg,mem_ofPred_eq,mem_prod,mem_Ici,mem_Iic,
          mem_univ,and_true]
        exact and_comm
      rw [hq,frontier_prod_univ_eq,frontier_prod_eq]
      simp only [frontier_Iic,closure_Iic,frontier_Ici,closure_Ici,mem_prod,mem_union,
        mem_singleton_iff,mem_Ici,mem_Iic,mem_univ,and_true,neg_one_mul,neg_nonneg]
      tauto
  intro x hx
  exact (hQ.frontier.apply_mem_iff hx).symm.trans (bd0 (H x))
theorem aaHj
    {X : Type*} [Qd X] {E W : Set X}
    (hW : IsClosed W) (hreg : closure (interior W) = W)
    (H : Qb X C3) (hcv : Convex ℝ H.target)
    {x₀ : X} (hx₀ : x₀ ∈ H.source) (hzero : H x₀ = 0)
    (hE : ∀ x ∈ H.source,x ∈ E ↔ 0 ≤ (H x).1.2)
    (cW : ∀ x ∈ H.source,x ∈ frontier W ∩ E ↔
      (H x).1.1 = 0 ∧ 0 ≤ (H x).1.2) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      (∀ x ∈ H.source,x ∈ E → (x ∈ W ↔ 0 ≤ ε * (H x).1.1)) ∧
      ∀ x ∈ H.source,x ∈ frontier (E ∩ W) ↔
        ((H x).1.2 = 0 ∧ 0 ≤ ε * (H x).1.1) ∨
          ((H x).1.1 = 0 ∧ 0 ≤ (H x).1.2) := by
  obtain ⟨ε,hε,kH⟩ := aaHh hW hreg H hcv hx₀ hzero hE cW
  exact ⟨ε,hε,kH,aaHi H hε hE kH⟩
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
local notation "ClosedCube" => Set.prod (Set.prod (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1)) (Icc (-1 : ℝ) 1)
local notation "OpenCube" => Set.prod (Set.prod (Ioo (-1 : ℝ) 1) (Ioo (-1 : ℝ) 1)) (Ioo (-1 : ℝ) 1)
noncomputable def bbq : V3 ≃ᴬ[ℝ] P3 :=
  (LinearEquiv.toContinuousLinearEquiv
    ({ toFun := fun x => ((x 0,x 1),x 2)
       invFun := fun x => ![x.1.1,x.1.2,x.2]
       left_inv := by intro x; funext i; fin_cases i <;> rfl
       right_inv := by intro x; rfl
       map_add' := by intros; rfl
       map_smul' := by intros; rfl } : V3 ≃ₗ[ℝ] P3)).toContinuousAffineEquiv
theorem kef :
    bbq ⁻¹' ClosedCube = closedBall (0 : V3) 1 := by
  ext x
  rw [mem_closedBall_zero_iff,pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
  change ((-1 ≤ x 0 ∧ x 0 ≤ 1) ∧ (-1 ≤ x 1 ∧ x 1 ≤ 1)) ∧
    (-1 ≤ x 2 ∧ x 2 ≤ 1) ↔ ∀ i, ‖x i‖ ≤ 1
  simp only [Real.norm_eq_abs,abs_le]
  constructor
  · rintro ⟨⟨h0,h1⟩,h2⟩ i
    fin_cases i <;> assumption
  · intro h
    exact ⟨⟨h 0,h 1⟩,h 2⟩
theorem qRz :
    bbq ⁻¹' OpenCube = ball (0 : V3) 1 := by
  have hint : interior ClosedCube = OpenCube := by
    change interior ((Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ×ˢ Icc (-1 : ℝ) 1) = _
    simp only [interior_prod_eq,interior_Icc]
    rfl
  rw [← hint]
  change bbq.toHomeomorph ⁻¹' interior ClosedCube = _
  rw [bbq.toHomeomorph.preimage_interior]
  change interior (bbq ⁻¹' ClosedCube) = _
  rw [kef,interior_closedBall _ one_ne_zero]
theorem mIz
    {X α : Type*} [Qd X] [T2Space X]
    {e : α → Qb X V3} {D : Set X}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (p : P3 → X) (hp : e5 e p ClosedCube)
    (hpi : InjOn p ClosedCube) (himage : p '' ClosedCube = D)
    (fq : ∀ z ∈ ClosedCube, p z ∈ frontier D ↔ z ∈ frontier ClosedCube) :
    ∃ Q : Qb X V3,
      Q.source = interior D ∧ Q.target = bbq ⁻¹' OpenCube ∧
      (∀ y, Q.symm y = p (bbq y)) ∧
      ∀ i, (e i).symm.trans Q ∈ jz V3 := by
  classical
  let a := bbq
  have ha : MapsTo a (closedBall (0 : V3) 1) ClosedCube :=
    kef.symm.subset
  have hai : InjOn (p ∘ a) (closedBall (0 : V3) 1) := hpi.comp a.injective.injOn ha
  have aM5 : a '' closedBall (0 : V3) 1 = ClosedCube := by
    rw [← kef]
    exact a.surjective.image_preimage _
  have aSN : (p ∘ a) '' closedBall (0 : V3) 1 = D := by
    rw [image_comp,aM5,himage]
  have hPL : e5 e (p ∘ a) (closedBall (0 : V3) 1) := by
    obtain ⟨_,_,_,_,_,_,⟨_,⟨K,hK,hKs,_⟩,_⟩,_⟩ :=
      arl (ι := Fin 3)
    rw [← hKs]
    exact hp.afH K hK
      ⟨K,hK,rfl,K.wY a.toContinuousAffineMap⟩
      (fun x hx => ha (hKs.subset hx))
  let C : closedBall (0 : V3) 1 ≃ₜ D :=
    (Continuous.homeoOfEquivCompactToT2
      (f := Equiv.Set.imageOfInjOn (p ∘ a) _ hai)
      (hPL.continuousOn.domRestrict.subtype_mk _)).trans (Homeomorph.setCongr aSN)
  have dWw : IsClosed D := by
    rw [← himage]
    exact (((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).image_of_continuousOn
      hp.continuousOn).isClosed
  have cW : a ⁻¹' frontier ClosedCube = sphere (0 : V3) 1 := by
    change a.toHomeomorph ⁻¹' frontier ClosedCube = _
    rw [a.toHomeomorph.preimage_frontier]
    change frontier (bbq ⁻¹' ClosedCube) = _
    rw [kef,frontier_closedBall _ one_ne_zero]
  let b : adW e D (frontier D) := {
    aoY := dWw.frontier_subset
    parametrization := C
    map := p ∘ a
    map_eq := fun _ => rfl
    afd := hPL
    aBy := fun x => (fq (a x) (ha x.property)).trans
      (show a x ∈ frontier ClosedCube ↔ (x : V3) ∈ sphere (0 : V3) 1 from
        Set.ext_iff.mp cW x) }
  obtain ⟨Q,hQs,hQt,bs3,_,kdm⟩ := b.qRA he
  exact ⟨Q,hQs,hQt.trans qRz.symm,bs3,kdm⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {X ι κ : Type*} [Qd X]
  {e : ι → Qb X V3}
  {a : κ → Qb X V3} {R N D : Set X}
theorem aIT.qRr
    (h : aIT e a (ContinuousMap.id R) ((Subtype.val : R → X) ⁻¹' N))
    (F : X ≃ₜ X) (hFR : F '' R = R) (hN : IsOpen N) :
    aIT (fun i => F.transOpenPartialHomeomorph (e i))
      (fun j => F.transOpenPartialHomeomorph (a j))
      (ContinuousMap.id R) ((Subtype.val : R → X) ⁻¹' (F ⁻¹' N)) := by
  have hpre : F ⁻¹' R = R := by
    rw [← hFR, F.injective.preimage_image]
    exact hFR.symm
  let q : R ≃ₜ R := F.subtype (fun x => by
    change x ∈ R ↔ x ∈ F ⁻¹' R
    rw [hpre])
  refine ⟨?_, ?_, (hN.preimage F.continuous).preimage continuous_subtype_val, ?_⟩
  · simpa only [hpre] using h.bh2.df5 F
  · simpa only [hpre] using h.ciT.df5 F
  intro x hx
  obtain ⟨i,j,K,V,G,hK,hV,hxV,hVU,hVe,hVK,hKt,hKU,hG,aae⟩ :=
    h.coordinates (q x) hx
  refine ⟨i,j,K,q ⁻¹' V,G,hK,hV.preimage q.continuous,hxV,?_,?_,?_,hKt,?_,hG,?_⟩
  · intro y hy
    exact hVU hy
  · intro y hy
    exact hVe hy
  · rintro z ⟨y,hy,rfl⟩
    exact hVK ⟨q y,hy,rfl⟩
  · intro z hz
    obtain ⟨y,hyN,hy⟩ := hKU hz
    refine ⟨q.symm y,?_,?_⟩
    · change F (F.symm (y : X)) ∈ N
      rw [F.apply_symm_apply]
      exact hyN
    · change F.symm (y : X) = F.symm ((e i).symm z)
      rw [hy]
  · intro y hy hyK
    exact aae (q y) hy hyK
theorem aaqT
    (he : j3 e R) (hI : alo a R)
    (hN : IsOpen N) (cW : frontier R ⊆ N)
    (yI : aIT e a (ContinuousMap.id R) ((Subtype.val : R → X) ⁻¹' N))
    (ano : aIT a e (ContinuousMap.id R) ((Subtype.val : R → X) ⁻¹' N))
    (F : X ≃ₜ X) (hFR : F '' R = R)
    (hF : ∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
      jz V3)
    (hFD : F '' D ⊆ N) :
    let b := fun j => F.transOpenPartialHomeomorph (a j)
    IsOpen (F ⁻¹' N) ∧ D ∪ frontier R ⊆ F ⁻¹' N ∧ alo b R ∧
      aIT e b (ContinuousMap.id R) ((Subtype.val : R → X) ⁻¹' (F ⁻¹' N)) ∧
      aIT b e (ContinuousMap.id R) ((Subtype.val : R → X) ⁻¹' (F ⁻¹' N)) := by
  have hpre : F ⁻¹' R = R := by
    rw [← hFR, F.injective.preimage_image]
    exact hFR.symm
  let ep := fun i => F.transOpenPartialHomeomorph (e i)
  have hep : j3 ep R := by
    simpa only [hpre] using he.df5 F
  have iOl (i : ι) : (e i).restrOpen univ isOpen_univ = e i := by
    apply OpenPartialHomeomorph.ext
    · intro x; rfl
    · intro x; rfl
    · exact inter_univ _
  have ht : ∀ i j, ((e i).restrOpen univ isOpen_univ).symm.trans (ep j) ∈
      jz V3 := by
    intro i j
    rw [iOl]
    simpa only [ep, Homeomorph.transOpenPartialHomeomorph_eq_trans] using hF i j
  obtain ⟨hff,hfr⟩ := ked
    e ep he hep isOpen_univ ht
  have hp := yI.qRr F hFR hN
  have hq := ano.qRr F hFR hN
  refine ⟨hN.preimage F.continuous,?_,?_,?_,?_⟩
  · rintro x (hx | hx)
    · exact hFD (mem_image_of_mem F hx)
    · apply cW
      have := mem_image_of_mem F hx
      rwa [F.image_frontier, hFR] at this
  · simpa only [hpre] using hI.df5 F
  · simpa only [ContinuousMap.id_comp, ContinuousMap.coe_id, preimage_id,
      preimage_univ, univ_inter] using hp.comp hff
  · simpa only [ContinuousMap.id_comp, ContinuousMap.coe_id, preimage_id,
      preimage_univ, inter_univ] using hfr.comp hq
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V" => (ℝ × ℝ)
theorem qZk
    {E : Type*} [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {C rim w U : Set E} {a b : E}
    (hC : c8 V C rim) (hw : c8 ℝ w {a, b})
    (hab : a ≠ b) (hwr : w ⊆ rim) (hU : IsOpen U) (hwU : w ⊆ U) :
    ∃ f : E → E, fF f C ∧ InjOn f C ∧
      MapsTo f C (C ∩ U) ∧ EqOn f id w := by
  classical
  let I := Icc (0 : ℝ) 1
  let B : Set V := I ×ˢ I
  let q : Set V := ({0, 1} ×ˢ I) ∪ (I ×ˢ {0, 1})
  let base : Set V := I ×ˢ {0}
  let line : ℝ →ᴬ[ℝ] V :=
    (ContinuousAffineMap.id ℝ ℝ).prod (ContinuousAffineMap.const ℝ ℝ 0)
  have w8 : line '' I = base := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨ht, rfl⟩
    · rintro ⟨hx, hy⟩
      exact ⟨z.1, hx, Prod.ext rfl hy.symm⟩
  have hbase : c8 ℝ base {((0 : ℝ), 0), (1, 0)} := by
    have hh := bNe (show (0 : ℝ) < 1 by norm_num)
      line (fun _ _ _ _ h => congrArg Prod.fst h)
    change c8 ℝ (line '' I) {(0, 0), (1, 0)} at hh
    rwa [w8] at hh
  have hB : c8 V B q :=
    (aa2 (show (0 : ℝ) < 1 by norm_num)).prod
      (aa2 (show (0 : ℝ) < 1 by norm_num))
  have fLg : base ⊆ q := fun z hz => Or.inr ⟨hz.1, Or.inl hz.2⟩
  have h01 : ((0, 0) : V) ≠ (1, 0) := by norm_num
  obtain ⟨v, hv, oL, hinter⟩ := hC.bG2 hw hwr hab
  obtain ⟨top, htop, dHZ, eYl⟩ :=
    hB.bG2 hbase fLg h01
  obtain ⟨e, he, hea, heb⟩ := hw.e0f hbase hab h01
  have rP (x : w) : (x : E) ∈ ({a, b} : Set E) ↔
      (e x : V) ∈ ({(0, 0), (1, 0)} : Set V) := by
    simp only [mem_insert_iff, mem_singleton_iff, hea, heb]
  have hC' : c8 V C (v ∪ w) := by rwa [union_comm, oL]
  have hB' : c8 V B (top ∪ base) := by rwa [union_comm, dHZ]
  obtain ⟨H, hH, _, _, bfD⟩ := hC'.c42 hB'
    hv htop ((inter_comm _ _).trans hinter) ((inter_comm _ _).trans eYl) e he rP
  let scale (t : ℝ) : V →ᴬ[ℝ] V :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap.prod
      (t • (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap)
  have jg (t : ℝ) (x : V) : scale t x = (x.1, t * x.2) := rfl
  have gTj (t : ℝ) (ht : t ∈ I) : MapsTo (scale t) B B := by
    rintro x ⟨hx, hy⟩
    exact ⟨hx, mul_nonneg ht.1 hy.1,
      (mul_le_mul_of_nonneg_left hy.2 ht.1).trans (by simpa using ht.2)⟩
  let clamp : ℝ → ℝ := fun t => max 0 (min 1 t)
  have bqd (t : ℝ) : clamp t ∈ I :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have aaXf : clamp 0 = 0 := by norm_num [clamp]
  let shrink : B × ℝ → B := fun z =>
    ⟨scale (clamp z.2) z.1, gTj _ (bqd _) z.1.property⟩
  have cri : Qi shrink := by
    apply Continuous.subtype_mk
    change Continuous (fun z : B × ℝ =>
      (((z.1 : V).1), max 0 (min 1 z.2) * (z.1 : V).2))
    fun_prop
  let family : B × ℝ → E := fun z => H.symm (shrink z)
  have acg : Qi family := continuous_subtype_val.comp
    (H.symm.continuous.comp cri)
  let : CompactSpace B := isCompact_iff_compactSpace.mp hB.isCompact
  have mNq (x : B) : family (x, 0) ∈ U := by
    apply hwU
    apply (bfD (H.symm (shrink (x, 0)))).mpr
    rw [H.apply_symm_apply]
    exact ⟨x.property.1, by change clamp 0 * (x : V).2 = 0; rw [aaXf, zero_mul]⟩
  obtain ⟨δ, hδ, cQ⟩ := acg.kgF
    isCompact_univ hU (fun x _ => mNq x)
  let t := min δ (1 / 2)
  have ht : 0 < t := lt_min hδ (by norm_num)
  have htI : t ∈ I := ⟨ht.le, (min_le_right _ _).trans (by norm_num)⟩
  have hct : clamp t = t := by
    dsimp only [clamp]
    rw [min_eq_right htI.2, max_eq_right ht.le]
  have htd : t ∈ Metric.closedBall (0 : ℝ) δ := by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos ht]
    exact min_le_left _ _
  have hval (x : B) : family (x, t) =
      (H.symm ⟨scale t x, gTj t htI x.property⟩ : E) := by
    simp only [family, shrink, hct]
  obtain ⟨f₀, hf₀, aeh⟩ := hH
  have hH' : H.f8 := ⟨f₀, hf₀, aeh⟩
  obtain ⟨g, hg, ag6⟩ := hH'.symm
  have hfB : MapsTo f₀ C B := fun x hx => aeh ⟨x, hx⟩ ▸ (H ⟨x, hx⟩).property
  have hgC : MapsTo g B C := fun x hx => ag6 ⟨x, hx⟩ ▸ (H.symm ⟨x, hx⟩).property
  have hfgi : LeftInvOn g f₀ C := by
    intro x hx
    rw [← aeh ⟨x, hx⟩, ← ag6, H.symm_apply_apply]
  have mNr : LeftInvOn f₀ g B := by
    intro x hx
    rw [← ag6 ⟨x, hx⟩, ← aeh, H.apply_symm_apply]
  let f := g ∘ scale t ∘ f₀
  have hf : fF f C :=
    hg.comp (hf₀.postcomp (scale t)) (fun x hx => gTj t htI (hfB hx))
  have hfi : InjOn f C := by
    intro x hx y hy hxy
    apply hfgi.injOn hx hy
    have hh := mNr.injOn (gTj t htI (hfB hx)) (gTj t htI (hfB hy)) hxy
    rw [jg, jg] at hh
    apply Prod.ext
    · simpa only [Prod.fst] using congrArg (fun z : V => z.1) hh
    · exact mul_left_cancel₀ ht.ne' (congrArg (fun z : V => z.2) hh)
  refine ⟨f, hf, hfi, ?_, ?_⟩
  · intro x hx
    refine ⟨hgC (gTj t htI (hfB hx)), ?_⟩
    have h := cQ (show (H ⟨x, hx⟩, t) ∈ (univ : Set B) ×ˢ Metric.closedBall 0 δ from
      ⟨mem_univ _, htd⟩)
    rw [hval, ag6] at h
    change g (scale t (H ⟨x, hx⟩)) ∈ U at h
    rw [aeh] at h
    exact h
  · intro x hx
    have hxC := hC.1 (hwr hx)
    have brx := (bfD ⟨x, hxC⟩).mp hx
    rw [aeh] at brx
    have hs : scale t (f₀ x) = f₀ x := by
      rw [jg]
      apply Prod.ext
      · rfl
      · change t * (f₀ x).2 = (f₀ x).2
        rw [show (f₀ x).2 = 0 from brx.2, mul_zero]
    change g (scale t (f₀ x)) = x
    rw [hs, hfgi hxC]
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qf E]
  {ι : Type*} [Finite ι] [Nonempty ι]
theorem aaXj
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hz : (0 : E) ∈ K.vertices) (A : E →ₗ[ℝ] ℝ)
    (v : E) (hv : 0 < A v)
    (kH : K.space ⊆ {x | 0 ≤ A x})
    {U : Set E} (hU : IsOpen U) (h0U : (0 : E) ∈ U)
    (kF : U ∩ {x | 0 ≤ A x} ⊆ K.space)
    (c : E ≃L[ℝ] (ι → ℝ)) :
    ∃ (C : Set E)
      (H : (K.jZ 0).space ≃ₜ (C ∩ {x | 0 ≤ A x} : Set E)),
      Qe C ∧ Convex ℝ C ∧ (0 : E) ∈ interior C ∧
      (∃ J : SimplicialComplex ℝ E, J.faces.Finite ∧ J.space = C) ∧
      c8 E (K.jZ 0).space
        ((K.link 0).space ∪ ((K.jZ 0).space ∩ {x | A x = 0})) ∧
      H.f8 ∧
      (∀ x : (K.jZ 0).space,
        (x : E) ∈ (K.link 0).space ↔ (H x : E) ∈ frontier C) ∧
      ∀ x : (K.jZ 0).space, A (H x : E) = 0 ↔ A (x : E) = 0 := by
  classical
  obtain ⟨C, L, _, hC, hcv, hC0, hCU, hdisj, hlocal, hL, hrep, _, _⟩ :=
    K.fuz hK hz hU h0U c
  let : Fintype (ι ⊕ ι) := Fintype.ofFinite (ι ⊕ ι)
  let forms : Finset (E →ᵃ[ℝ] ℝ) :=
    Finset.univ.image (fun i => (L i).toAffineMap - AffineMap.const ℝ E 1)
  have cmr : C = {x | ∀ a ∈ forms, a x ≤ 0} := by
    rw [hrep]
    ext x
    constructor
    · intro hx a ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      exact sub_nonpos.mpr (hx i)
    · intro hx i
      exact sub_nonpos.mp (hx _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
  have am5 := hC.b3f forms cmr
  have cMg : (K.jZ 0).space ⊆ K.space :=
    zV (show K.jZ 0 ≤ K from fun _ hs => hs.1)
  have oL : (K.jZ 0).space ∩ C = C ∩ {x | 0 ≤ A x} := by
    apply Subset.antisymm
    · exact fun _ hx => ⟨hx.2, kH (cMg hx.1)⟩
    · intro x hx
      exact hlocal.subset ⟨kF ⟨hCU hx.1, hx.2⟩, hx.1⟩
  have hA : A ≠ 0 := by
    intro he
    simp only [he, LinearMap.zero_apply, lt_self_iff_false] at hv
  let Q : Set E := {x | 0 ≤ A x}
  have fpG : IsClosed Q :=
    isClosed_le continuous_const A.continuous_of_finiteDimensional
  have bNr : Convex ℝ Q := (convex_Ici (0 : ℝ)).linear_preimage A
  have bCh : interior Q = {x | 0 < A x} := by
    have h := (-A.toAffineMap).gTm (by simpa using hA)
    simpa only [Q, AffineMap.coe_neg, Pi.neg_apply,
      LinearMap.coe_toAffineMap, neg_nonpos, neg_lt_zero] using h
  let T := C ∩ Q
  have hT : Qe T := hC.inter_right fpG
  have bO7 : interior T = interior C ∩ {x | 0 < A x} := by
    change interior (C ∩ Q) = _
    rw [interior_inter, bCh]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 hC0
  let r := ε / (‖v‖ + 1)
  have hr : 0 < r := div_pos hε (by positivity)
  have hrv : r * ‖v‖ < ε := by
    change ε / (‖v‖ + 1) * ‖v‖ < ε
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg v]
  have hwC : r • v ∈ interior C := by
    apply hball
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact hrv
  have hwA : 0 < A (r • v) := by
    simpa only [map_smul, smul_eq_mul] using mul_pos hr hv
  have hTi : (interior T).Nonempty :=
    ⟨r • v, bO7.symm.subset ⟨hwC, hwA⟩⟩
  have aaXD : r • v ∈ (K.jZ 0).space :=
    (oL.symm.subset ⟨interior_subset hwC, hwA.le⟩).1
  have ara : r • v ≠ (0 : E) := by
    intro he
    simp only [he, map_zero, lt_self_iff_false] at hwA
  obtain ⟨z, bps, _, _, _⟩ := dts aaXD ara
  have hne : (K.link 0).space.Nonempty := ⟨z, bps⟩
  obtain ⟨H, hH, fq, hmarks⟩ := K.aayM
    hK hz hne hC hcv hC0 hdisj L hL hrep
  have aRQ : (K.link 0).aTV A.toAffineMap := by
    intro s hs
    right
    intro x hx
    exact kH (cMg (zV (K.c4x 0)
      ((K.link 0).convexHull_subset_space hs hx)))
  let G := H.trans (Homeomorph.setCongr oL)
  have hG : G.f8 := hH.setCongr rfl oL
  have hGb (x : (K.jZ 0).space) :
      (x : E) ∈ (K.link 0).space ↔ (G x : E) ∈ frontier C := fq x
  have aoQ (x : (K.jZ 0).space) :
      A (G x : E) = 0 ↔ A (x : E) = 0 := (hmarks A aRQ x).1
  have cW (x : E) : x ∈ frontier T ↔
      x ∈ T ∧ (x ∈ frontier C ∨ A x = 0) := by
    rw [frontier, hT.isClosed.closure_eq, bO7]
    change (x ∈ T ∧ ¬(x ∈ interior C ∧ 0 < A x)) ↔ _
    constructor
    · rintro ⟨hx, hn⟩
      refine ⟨hx, ?_⟩
      by_cases hi : x ∈ interior C
      · exact Or.inr (le_antisymm (not_lt.mp (fun hp => hn ⟨hi, hp⟩)) hx.2)
      · exact Or.inl ⟨hC.isClosed.closure_eq.symm ▸ hx.1, hi⟩
    · rintro ⟨hx, hb | hzA⟩
      · exact ⟨hx, fun hi => hb.2 hi.1⟩
      · exact ⟨hx, fun hi => (ne_of_gt hi.2) hzA⟩
  have hpair : c8 E (K.jZ 0).space
      ((K.link 0).space ∪ ((K.jZ 0).space ∩ {x | A x = 0})) := by
    refine ⟨union_subset (zV (K.c4x 0))
      inter_subset_left, T, hT, hcv.inter bNr, hTi, G, hG, ?_⟩
    intro x
    rw [cW]
    constructor
    · intro hx
      refine ⟨(G x).property, ?_⟩
      rcases hx with hb | amE
      · exact Or.inl ((hGb x).mp hb)
      · exact Or.inr ((aoQ x).mpr amE.2)
    · rintro ⟨_, hb | amE⟩
      · exact Or.inl ((hGb x).mpr hb)
      · exact Or.inr ⟨x.property, (aoQ x).mp amE⟩
  exact ⟨C, G, hC, hcv, hC0, am5, hpair, hG, hGb, aoQ⟩
end Geometry.SimplicialComplex
end
section
open Set Filter Geometry
open scoped Topology
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qf E]
theorem aax5
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {p u v : E} (hp : p ∈ K.vertices) (A : E →ᵃ[ℝ] ℝ)
    (hu : u ≠ p) (hv : v ≠ p)
    (hinter : segment ℝ p u ∩ segment ℝ p v ⊆ {p})
    (hlocal : ∀ᶠ x in 𝓝 p,
      x ∈ K.space ∩ {y | A y = 0} ↔ x ∈ segment ℝ p u ∪ segment ℝ p v) :
    ((K.link p).space ∩ {x | A x = 0}).ncard = 2 := by
  have hpA : A p = 0 :=
    ((mem_of_mem_nhds hlocal).mpr (Or.inl (left_mem_segment ℝ p u))).2
  let e : E ≃ᴬ[ℝ] E := ContinuousAffineEquiv.constVAdd ℝ E (-p)
  have hep : e p = 0 := by change -p + p = 0; exact neg_add_cancel p
  have ju (x : E) : A.linear (e x) = A x := by
    change A.linear (-p + x) = A x
    have h : A.linear (-p + x) = A x - A p := by
      simpa only [vsub_eq_sub, sub_eq_add_neg, add_comm] using A.linearMap_vsub x p
    simpa only [hpA, sub_zero] using h
  let hf := K.wY e.toContinuousAffineMap
  let R := hf.afc e.injective.injOn
  have hR : R.faces.Finite := hf.apx e.injective.injOn hK
  have hRs : R.space = e '' K.space := hf.akX e.injective.injOn
  have aFu : (0 : E) ∈ R.vertices := by
    rw [hf.aTS e.injective.injOn]
    exact ⟨p, hp, hep⟩
  have mHe : (R.link 0).space = e '' (K.link p).space := by
    have h := hf.blI e.injective.injOn hp
    change (R.link (e p)).space = e '' (K.link p).space at h
    simpa only [hep] using h
  have acW (w : E) : e '' segment ℝ p w = segment ℝ 0 (e w) := by
    have h := image_segment ℝ e.toAffineEquiv.toAffineMap p w
    change e '' segment ℝ p w = segment ℝ (e p) (e w) at h
    simpa only [hep] using h
  have aax6 : segment ℝ 0 (e u) ∩ segment ℝ 0 (e v) ⊆ {0} := by
    intro x hx
    have hu' : e.symm x ∈ segment ℝ p u := by
      obtain ⟨z, hz, hzx⟩ := (acW u).symm.subset hx.1
      simpa only [← hzx, e.symm_apply_apply] using hz
    have hv' : e.symm x ∈ segment ℝ p v := by
      obtain ⟨z, hz, hzx⟩ := (acW v).symm.subset hx.2
      simpa only [← hzx, e.symm_apply_apply] using hz
    have hxp : e.symm x = p := hinter ⟨hu', hv'⟩
    have h := congrArg e hxp
    simpa only [e.apply_symm_apply, hep, mem_singleton_iff] using h
  have hmem (S : Set E) (x : E) : x ∈ e '' S ↔ e.symm x ∈ S := by
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa only [e.symm_apply_apply] using hz
    · intro hx
      exact ⟨e.symm x, hx, e.apply_symm_apply x⟩
  have hcont : Tendsto e.symm (𝓝 0) (𝓝 p) := by
    have h := e.symm.continuous.tendsto (0 : E)
    have hzero : e.symm 0 = p := by rw [← hep, e.symm_apply_apply]
    simpa only [hzero] using h
  have egs : ∀ᶠ x in 𝓝 (0 : E),
      x ∈ R.space ∩ {y | A.linear y = 0} ↔
        x ∈ segment ℝ 0 (e u) ∪ segment ℝ 0 (e v) := by
    filter_upwards [hcont.eventually hlocal] with x hx
    have hh : A.linear x = A (e.symm x) := by
      simpa only [e.apply_symm_apply] using ju (e.symm x)
    rw [hRs, ← acW u, ← acW v, mem_union, hmem, hmem,
      mem_inter_iff, hmem, mem_ofPred_eq, hh]
    exact hx
  have hcount := R.ftd hR aFu A.linear
    (fun h => hu (e.injective (h.trans hep.symm)))
    (fun h => hv (e.injective (h.trans hep.symm))) aax6 egs
  have adi : (R.link 0).space ∩ {x | A.linear x = 0} =
      e '' ((K.link p).space ∩ {x | A x = 0}) := by
    rw [mHe]
    ext x
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hzA⟩
      change A.linear (e z) = 0 at hzA
      exact ⟨z, ⟨hz, (ju z).symm.trans hzA⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hzA⟩, rfl⟩
      refine ⟨⟨z, hz, rfl⟩, ?_⟩
      change A.linear (e z) = 0
      rw [ju]
      exact hzA
  rw [adi, Set.ncard_image_of_injective _ e.injective] at hcount
  exact hcount
omit [FiniteDimensional ℝ E] in
theorem qP6
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {p : E} (hp : p ∈ K.vertices) (A : E →ᵃ[ℝ] ℝ) (hpA : A p = 0)
    (hpos : p ∈ closure (K.space ∩ {x | 0 < A x})) :
    ∃ v ∈ (K.link p).vertices, 0 < A v := by
  obtain ⟨v, hpv, hvA⟩ :=
    K.kdz hK A ⟨p, hp⟩ hpA hpos
  have c4G : p ≠ (v : E) := fun h => hpv.1 (Subtype.ext h)
  have n8 : ({p, (v : E)} : Finset E) ∈ K.faces := by
    have h := hpv.2
    change ({(⟨p, hp⟩ : K.vertices), v} : Finset K.vertices).map
      (Function.Embedding.subtype _) ∈ K.faces at h
    simpa only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype] using h
  exact ⟨v, ⟨v.property, by simpa only [Finset.mem_singleton] using c4G, n8⟩, hvA⟩
omit [FiniteDimensional ℝ E] in
theorem aax7
    (K : SimplicialComplex ℝ E) (A : E →ᵃ[ℝ] ℝ)
    (hfinite : (K.space ∩ {x | A x = 0}).Finite)
    {s : Finset E} (hs : s ∈ K.faces) (hs2 : s.card = 2) :
    ∃ v ∈ s, A v ≠ 0 := by
  by_contra! hz
  have hsub : convexHull ℝ (s : Set E) ⊆ K.space ∩ {x | A x = 0} := by
    intro x hx
    refine ⟨K.convexHull_subset_space hs hx, ?_⟩
    exact convexHull_min (fun v hv => hz v hv) ((convex_singleton (0 : ℝ)).affine_preimage A) hx
  have af9 : (convexHull ℝ (s : Set E)).Subsingleton :=
    (convex_convexHull ℝ _).isPreconnected.isDiscrete_iff_subsingleton.mp
      (hfinite.subset hsub).isDiscrete
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hs2
  exact huv (af9 (subset_convexHull ℝ _ (by simp))
    (subset_convexHull ℝ _ (by simp)))
theorem qP7
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hbound : ∀ s ∈ K.faces, s.card ≤ 3)
    {p u v : E} (hp : p ∈ K.vertices) {d rim : Set E}
    (hd : c8 (Fin 2 → ℝ) d rim) (hdK : d ⊆ K.space)
    (hpd : p ∈ d \ rim)
    (hopen : IsOpen (Subtype.val ⁻¹' (d \ rim) : Set K.space))
    (A : E →ᵃ[ℝ] ℝ) (hu : u ≠ p) (hv : v ≠ p)
    (hinter : segment ℝ p u ∩ segment ℝ p v ⊆ {p})
    (hlocal : ∀ᶠ x in 𝓝 p,
      x ∈ K.space ∩ {y | A y = 0} ↔ x ∈ segment ℝ p u ∪ segment ℝ p v)
    (hneg : p ∈ closure (K.space ∩ {x | A x < 0}))
    (hpos : p ∈ closure (K.space ∩ {x | 0 < A x})) :
    ∃ (n : ℕ) (Q : Polygon E (n + 3)), Function.Injective Q ∧
      Q.vH ∧ Q.boundary ℝ = (K.link p).space ∧
      ((K.link p).space ∩ {x | A x = 0}).ncard = 2 ∧
      IsConnected ((K.link p).space ∩ {x | A x < 0}) ∧
      IsConnected ((K.link p).space ∩ {x | 0 < A x}) ∧
      (∀ x ∈ (K.link p).space, A x = 0 →
        x ∈ closure ((K.link p).space ∩ {y | A y < 0}) ∧
          x ∈ closure ((K.link p).space ∩ {y | 0 < A y})) ∧
      (∀ s ∈ (K.link p).faces, s.card = 2 → ∃ v ∈ s, A v ≠ 0) ∧
      (∃ v ∈ (K.link p).vertices, A v < 0) ∧
      (∃ v ∈ (K.link p).vertices, 0 < A v) := by
  obtain ⟨n, Q, hQi, hQ, hQs⟩ :=
    K.aaxr hK hbound hp hd hdK hpd hopen
  have hpA : A p = 0 :=
    ((mem_of_mem_nhds hlocal).mpr (Or.inl (left_mem_segment ℝ p u))).2
  have hcount := K.aax5 hK hp A hu hv hinter hlocal
  have hpv := K.qP6 hK hp A hpA hpos
  have hnv : ∃ v ∈ (K.link p).vertices, A v < 0 := by
    simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_pos] using
      K.qP6 hK hp (-A)
        (by simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_eq_zero] using hpA)
        (by simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_pos] using hneg)
  have hnb : ∃ x ∈ Q.boundary ℝ, A x < 0 := by
    obtain ⟨x, hx, hxA⟩ := hnv
    exact ⟨x, hQs.symm.subset ((K.link p).vertices_subset_space hx), hxA⟩
  have hpb : ∃ x ∈ Q.boundary ℝ, 0 < A x := by
    obtain ⟨x, hx, hxA⟩ := hpv
    exact ⟨x, hQs.symm.subset ((K.link p).vertices_subset_space hx), hxA⟩
  obtain ⟨hn, hpos', hz⟩ := Q.mHf hQ hQi A
    A.continuous_of_finiteDimensional.continuousOn (by simpa only [hQs] using hcount) hnb hpb
  rw [hQs] at hn hpos' hz
  refine ⟨n, Q, hQi, hQ, hQs, hcount, hn, hpos', hz, ?_, hnv, hpv⟩
  intro s hs hs2
  exact (K.link p).aax7 A
    (Set.finite_of_ncard_ne_zero (by rw [hcount]; norm_num)) hs hs2
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aaRa
    {E : Type*} [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {B Q d r : Set E} (hB : c8 V3 B Q)
    (hd : c8 (ℝ × ℝ) d r) (hdQ : d ⊆ Q)
    (M : SimplicialComplex ℝ E) (hM : M.faces.Finite) (hMB : M.space ⊆ B)
    (kS : d ∩ M.space = r) :
    ∃ k : E → E, fF k d ∧ InjOn k d ∧ MapsTo k d B ∧
      EqOn k id r ∧ c8 (ℝ × ℝ) (k '' d) r ∧
      (k '' d) ∩ M.space = r ∧ (k '' d) ∩ Q = r := by
  obtain ⟨C, hC, hCi, bvz, hbase, cW⟩ := aaQS hB
  obtain ⟨K, _, hK, hKB, _, _⟩ := hB.aN8
  obtain ⟨L, _, hL, hLd, _, _⟩ := hd.aN8
  obtain ⟨J, _, hJ, hJI, _, _⟩ :=
    (aa2 (show (0 : ℝ) < 1 by norm_num)).aN8
  obtain ⟨T, hT, hTs, _⟩ := L.bwJ J hL hJ
  have hTd : T.space = d ×ˢ Icc (0 : ℝ) 1 := by simpa only [hLd, hJI] using hTs
  have hsub : d ×ˢ Icc (0 : ℝ) 1 ⊆ Q ×ˢ Icc (0 : ℝ) 1 := prod_mono hdQ subset_rfl
  have hCd : fF C (d ×ˢ Icc (0 : ℝ) 1) :=
    hTd ▸ hC.restrict T hT (hTd.subset.trans hsub)
  have aaRl (x : E) (hx : x ∈ d) : C (x, 0) ∈ M.space ↔ x ∈ r := by
    rw [hbase x (hdQ hx), ← kS]
    exact ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩
  obtain ⟨k, hk, hki, a29, hkr, hball, hinter, fq⟩ :=
    aaQx hd K M hK hM (hMB.trans hKB.symm.subset)
      C hCd (hCi.mono hsub) (fun x hx => hKB.symm.subset (bvz (hsub hx)))
      aaRl (fun z hz => cW z (hsub hz))
  have jZn : EqOn (fun x => C (x, 0)) id r := fun x hx => hbase x (hdQ (hd.1 hx))
  have hri : (fun x => C (x, 0)) '' r = r := (image_congr jZn).trans (image_id r)
  refine ⟨k, hk, hki, fun x hx => hKB.subset (a29 hx), hkr.trans jZn, ?_, ?_, ?_⟩
  · exact hri ▸ hball
  · exact hinter.trans hri
  · exact fq.trans hri
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.aeQ
theorem qX2
    {E F : Type*} [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
    (K : SimplicialComplex ℝ E) {t : Finset E} (ht : t ∈ K.faces) (ht4 : t.card = 4)
    {B R : Set F} (hB : c8 (Fin 3 → ℝ) B R)
    (L : SimplicialComplex ℝ F) (hL : L.faces.Finite) (hLR : L.space = R) :
    (∀ a ∈ L.faces, a.card ≤ 3) ∧ L.aiu = 2 := by
  classical
  have hT := dgI t (K.indep ht) ht4
  obtain ⟨J,hJ,hJr,f7Q,eg5⟩ := aaUh K ht ht4
  obtain ⟨H,hH,hHr⟩ := hT.buh hB
  let e := H.aqz hT.1 hB.1 hHr
  have he : e.f8 := hH.aqz hT.1 hB.1 hHr J hJ hJr
  obtain ⟨f,hf,hfe⟩ := he
  have hfJ : fF f J.space := hJr.symm ▸ hf
  have hfi : InjOn f J.space := by
    intro x hx y hy heq
    exact congrArg Subtype.val (e.injective (Subtype.ext
      ((hfe ⟨x,hJr.subset hx⟩).trans (heq.trans (hfe ⟨y,hJr.subset hy⟩).symm))))
  have himage : f '' J.space = L.space := by
    rw [hLR]
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (hfe ⟨x,hJr.subset hx⟩) ▸ (e ⟨x,hJr.subset hx⟩).property
    · intro hy
      let x := e.symm ⟨y,hy⟩
      exact ⟨x,hJr.symm.subset x.property,(hfe x).symm.trans
        (congrArg Subtype.val (e.apply_symm_apply _))⟩
  have dw5 := hfJ.f7O hJ f7Q L himage.symm.subset
  exact ⟨dw5,(hfJ.e1V hJ hL f7Q dw5 hfi himage).symm.trans
    eg5⟩
end PoincareMT.aY.aeQ
end
section
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
theorem aaUM
    {E ι : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Finite ι]
    (M : ι → Set E) (A : E → ℝ) (G : ∀ i, Square ≃ₜ M i)
    (hG : ∀ i, (G i).f8)
    (ju : ∀ i p, A (G i p) = (p : ℝ × ℝ).2)
    (hover : ∀ i k, i ≠ k → (M i ∩ M k).Nonempty →
      ∃ d : I ≃ₜ (M i ∩ M k : Set E), ∀ t, A (d t) = (t : ℝ))
    (fq : ∀ i k, i ≠ k → ∀ p, (G i p : E) ∈ M k →
      (p : ℝ × ℝ).1 = 0 ∨ (p : ℝ × ℝ).1 = 1) :
    ∃ H : (((⋃ i, M i) ∩ {x | A x = 0}) ×ˢ I : Set (E × ℝ)) ≃ₜ (⋃ i, M i),
      H.f8 ∧ (∀ p, A (H p) = (p : E × ℝ).2) ∧
      (∀ (x : E) (hx : x ∈ (⋃ i, M i) ∩ {x | A x = 0}),
        (H ⟨(x,0),hx,le_rfl,zero_le_one⟩ : E) = x) ∧
      (∀ i p, (H p : E) ∈ M i ↔ (p : E × ℝ).1 ∈ M i) ∧
      ∀ i (p : ((M i ∩ {x | A x = 0}) ×ˢ I : Set (E × ℝ))) (u : I),
        (G i ⟨(u,0),u.property,le_rfl,zero_le_one⟩ : E) = (p : E × ℝ).1 →
        (H ⟨p,⟨mem_iUnion.mpr ⟨i,p.property.1.1⟩,p.property.1.2⟩,p.property.2⟩ : E) =
          G i ⟨(u,(p : E × ℝ).2),u.property,p.property.2⟩ := by
  classical
  choose J hJ hJA hJb hJm eRm using fun i =>
    aaUL M A G hG ju hover fq i
  have hsub (i : ι) : (M i ∩ {x | A x = 0}) ×ˢ I ⊆
      ((⋃ i, M i) ∩ {x | A x = 0}) ×ˢ I := by
    exact fun z hz => ⟨⟨mem_iUnion.mpr ⟨i,hz.1.1⟩,hz.1.2⟩,hz.2⟩
  have hMi (i : ι) : M i ⊆ ⋃ i, M i := subset_iUnion M i
  have hmem (i : ι) (z : (((⋃ i, M i) ∩ {x | A x = 0}) ×ˢ I : Set (E × ℝ))) :
      (z : E × ℝ) ∈ (M i ∩ {x | A x = 0}) ×ˢ I ↔ (J i z : E) ∈ M i := by
    exact ((and_iff_left z.property.2).trans (and_iff_left z.property.1.2)).trans (hJm i i z).symm
  let C (i : ι) := (J i).aqz (hsub i) (hMi i) (hmem i)
  have hC (i : ι) : (C i).f8 := by
    obtain ⟨_,⟨K,hK,hKs,_⟩,_⟩ := (hG i).symm
    exact (hJ i).eBy (hsub i) (hMi i) (hmem i) K hK hKs
  have hCA (i : ι) (p : ((M i ∩ {x | A x = 0}) ×ˢ I : Set (E × ℝ))) :
      A (C i p) = (p : E × ℝ).2 := hJA i _
  have hCb (i : ι) (x : E) (hx : x ∈ M i ∩ {x | A x = 0}) :
      (C i ⟨(x,0),hx,le_rfl,zero_le_one⟩ : E) = x :=
    hJb i x ⟨mem_iUnion.mpr ⟨i,hx.1⟩,hx.2⟩
  have hCm (i k : ι) (p : ((M i ∩ {x | A x = 0}) ×ˢ I : Set (E × ℝ))) :
      (C i p : E) ∈ M k ↔ (p : E × ℝ).1 ∈ M k := hJm i k _
  have hinj (i k : ι) (hik : i ≠ k) : InjOn A (M i ∩ M k) := by
    intro x hx y hy hxy
    obtain ⟨d,hd⟩ := hover i k hik ⟨x,hx⟩
    have hx' : A x = (d.symm ⟨x,hx⟩ : ℝ) := by
      simpa only [d.apply_symm_apply] using hd (d.symm ⟨x,hx⟩)
    have hy' : A y = (d.symm ⟨y,hy⟩ : ℝ) := by
      simpa only [d.apply_symm_apply] using hd (d.symm ⟨y,hy⟩)
    exact congrArg Subtype.val (d.symm.injective (Subtype.ext (hx'.symm.trans (hxy.trans hy'))))
  obtain ⟨H,hH,hHA,hHb,hres⟩ :=
    Homeomorph.qYd M A zero_le_one C hC hCA hCb hCm hinj
  refine ⟨H,hH,hHA,hHb,?_,?_⟩
  · intro i p
    constructor
    · intro hp
      let q := (C i).symm ⟨H p,hp⟩
      let q' : (((⋃ i, M i) ∩ {x | A x = 0}) ×ˢ I : Set (E × ℝ)) :=
        ⟨q,⟨mem_iUnion.mpr ⟨i,q.property.1.1⟩,q.property.1.2⟩,q.property.2⟩
      have he : H q' = H p := Subtype.ext ((hres i q).trans
        (congrArg Subtype.val ((C i).apply_symm_apply _)))
      have hv := congrArg (fun z : (((⋃ i, M i) ∩ {x | A x = 0}) ×ˢ I : Set (E × ℝ)) =>
        (z : E × ℝ).1) (H.injective he)
      exact hv ▸ q.property.1.1
    · intro hp
      let q : ((M i ∩ {x | A x = 0}) ×ˢ I : Set (E × ℝ)) :=
        ⟨p,⟨hp,p.property.1.2⟩,p.property.2⟩
      exact (hres i q).symm ▸ (C i q).property
  · intro i p u hu
    exact (hres i p).trans (eRm i p u hu)
end PoincareMT.aY.aeQ
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem aaSq
    {X E F G ι : Type*} [Qd X] [T2Space X]
    [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
    [Qa G] [Qc ℝ G] [FiniteDimensional ℝ G]
    {e : ι → Qb X V3}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    {D r : Set E} {A a : Set F} {B b : Set G}
    (hD : c8 P2 D r)
    (hA : c8 P2 A a) (hB : c8 P2 B b)
    {f : E → X} {p : F → X} {q : G → X}
    (hf : e5 e f D) (hfi : InjOn f D)
    (hp : e5 e p A) (hpi : InjOn p A)
    (hq : e5 e q B) (hqi : InjOn q B)
    (hpD : p '' A ⊆ f '' D) (hqD : q '' B ⊆ f '' D)
    (lW : p '' a = q '' b) : p '' A = q '' B := by
  classical
  let : CompactSpace D := isCompact_iff_compactSpace.mp hD.isCompact
  have hfe : Topology.IsEmbedding (fun x : D => f x) :=
    (hf.continuousOn.domRestrict.isClosedEmbedding
      (fun x y h => Subtype.ext (hfi x.property y.property h))).isEmbedding
  obtain ⟨k,hkc,hleft,hright,hkD⟩ := hfe.dth
  have hkp : MapsTo (k ∘ p) A D := fun x hx => hkD (hpD ⟨x,hx,rfl⟩)
  have hkq : MapsTo (k ∘ q) B D := fun x hx => hkD (hqD ⟨x,hx,rfl⟩)
  have hpk (x : F) (hx : x ∈ A) : f (k (p x)) = p x := hright _ (hpD ⟨x,hx,rfl⟩)
  have hqk (x : G) (hx : x ∈ B) : f (k (q x)) = q x := hright _ (hqD ⟨x,hx,rfl⟩)
  have aaS8 : fF (k ∘ p) A := by
    obtain ⟨_,_,_,_,_,_,⟨_,⟨K,hK,hKA,_⟩,_⟩,_⟩ := hA
    rw [←hKA]
    apply hf.a4T he hfi K hK
      ((hkc.comp hp.continuousOn (fun x hx => hpD ⟨x,hx,rfl⟩)).mono hKA.subset)
      (hkp.mono_left hKA.subset)
    exact (hp.restrict_finite K hK hKA.subset).congr (fun x hx => (hpk x (hKA.subset hx)).symm)
  have aaS9 : fF (k ∘ q) B := by
    obtain ⟨_,_,_,_,_,_,⟨_,⟨K,hK,hKB,_⟩,_⟩,_⟩ := hB
    rw [←hKB]
    apply hf.a4T he hfi K hK
      ((hkc.comp hq.continuousOn (fun x hx => hqD ⟨x,hx,rfl⟩)).mono hKB.subset)
      (hkq.mono_left hKB.subset)
    exact (hq.restrict_finite K hK hKB.subset).congr (fun x hx => (hqk x (hKB.subset hx)).symm)
  have hkpi : InjOn (k ∘ p) A := by
    intro x hx y hy hxy
    exact hpi hx hy ((hpk x hx).symm.trans ((congrArg f hxy).trans (hpk y hy)))
  have hkqi : InjOn (k ∘ q) B := by
    intro x hx y hy hxy
    exact hqi hx hy ((hqk x hx).symm.trans ((congrArg f hxy).trans (hqk y hy)))
  have hmark : (k ∘ p) '' a = (k ∘ q) '' b := by rw [image_comp,image_comp,lW]
  have hAB := hD.qXy (hA.image aaS8 hkpi)
    (hmark.symm ▸ hB.image aaS9 hkqi) (image_subset_iff.mpr hkp) (image_subset_iff.mpr hkq)
  have bO3 : f '' ((k ∘ p) '' A) = p '' A := by
    rw [←image_comp]
    exact image_congr hpk
  have bZr : f '' ((k ∘ q) '' B) = q '' B := by
    rw [←image_comp]
    exact image_congr hqk
  rw [←bO3,←bZr,hAB]
end PoincareMT.aY
end
section
open Set Geometry unitInterval
namespace PoincareMT.aY
variable {X ι κ : Type*} [Qd X] [T2Space X]
theorem m0A
    (e : ι → Qb X (Fin 3 → ℝ))
    (d : κ → Qb X (Fin 3 → ℝ)) (R : Set X) :
    dhz e d R := by
  classical
  intro hR he hd U hU fq aro
  by_cases hne : R.Nonempty
  swap
  · refine ⟨ContinuousMap.id R, ⟨he, hd, isOpen_univ, ?_⟩, rfl, ?_⟩
    · intro x _
      exact False.elim (hne ⟨x, x.property⟩)
    · exact ⟨ContinuousMap.HomotopyRel.refl _ _⟩
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨s, F, C, K, H, hC, hAC, hCR, cW, hK, hF, akw, hHF, abp⟩ :=
    abtI hR he hU fq
  obtain ⟨q, T, V, akv, _, hTR, hV, a80, hT0, hT1, bUC⟩ :=
    abtH e d aro hCR cW
      K hK H F ⟨x0, hx0⟩ hHF abp
  let G : C(I × C, X) :=
    ⟨fun z => T (z.1, H z.2),
      T.continuous.comp (continuous_fst.prodMk (H.continuous.comp continuous_snd))⟩
  have hG0 (x : C) : G (0, x) = (x : X) := by
    change T (0, H x) = (x : X)
    rw [hT0, H.symm_apply_apply]
  obtain ⟨S, W, hW, hcover, hSC, hSW, hS0, kZ⟩ :=
    abtK hC.isClosed hCR G
      (fun z => hTR (z.1, H z.2)) hG0 hV a80 bUC
  let phi : C(R, R) :=
    ⟨fun x => S (1, x), S.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have abtL (x : R) (hx : (x : X) ∈ C) : (phi x : X) = q (F x) := by
    change (S (1, x) : X) = q (F x)
    rw [hSC 1 ⟨x, hx⟩]
    change T (1, H ⟨x, hx⟩) = q (F x)
    rw [hT1, hHF]
  have abtM : aIT e d phi ((Subtype.val : R → X) ⁻¹' interior C) :=
    abtG e d he hd phi
      (hCR.trans interior_subset) K H F hF akw hHF q akv abtL
  let O : Set R := U ∩ (Subtype.val : R → X) ⁻¹' W
  have hO : IsOpen O := hU.inter (hW.preimage continuous_subtype_val)
  have abtN : aIT e d phi O :=
    aro.congr_mono hO inter_subset_left (fun x hx => (hSW 1 x hx.2).symm)
  have hlocal (x : R) : ∃ Z : Set R, aIT e d phi Z ∧ x ∈ Z := by
    by_cases hx : (x : X) ∈ interior C
    · exact ⟨_, abtM, hx⟩
    · refine ⟨O, abtN, ?_, hcover hx⟩
      by_contra hxU
      exact hx (hAC ⟨x, hxU, rfl⟩)
  refine ⟨phi, ⟨he, hd, isOpen_univ, ?_⟩, kZ 1, ?_⟩
  · intro x _
    obtain ⟨Z, hZ, hxZ⟩ := hlocal x
    obtain ⟨i, j, J, N, a, hJ, hN, hxN, _, hNi, hNJ, hJt, hJZ, ha, hval⟩ :=
      hZ.coordinates x hxZ
    refine ⟨i, j, J, N, a, hJ, hN, hxN, subset_univ _, hNi, hNJ, hJt, ?_, ha, hval⟩
    intro z hz
    obtain ⟨y, _, hy⟩ := hJZ hz
    exact ⟨y, mem_univ _, hy⟩
  · refine ⟨{
      toFun := S
      continuous_toFun := S.continuous
      map_zero_left := hS0
      map_one_left := fun _ => rfl
      prop' := ?_
    }⟩
    intro t x hx
    apply hSW
    apply hcover
    intro hxC
    exact hx.2 (hCR (interior_subset hxC))
end PoincareMT.aY
end
section
open Set Geometry Topology Metric
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem rAV
    {X E ι : Type*} [Qd X]
    [Qa E] [Qc ℝ E]
    {N : Set X} {e : ι → Qb X V3}
    {d : ι × N → Qb N V3}
    (hsource : ∀ k, MapsTo (Subtype.val : N → X) (d k).source (e k.1).source)
    (hval : ∀ k, (d k : N → V3) = (e k.1) ∘ Subtype.val)
    {f : E → N} {S : Set E} (hf : e5 d f S) :
    e5 e ((Subtype.val : N → X) ∘ f) S := by
  refine ⟨continuous_subtype_val.comp_continuousOn hf.continuousOn, ?_⟩
  intro x
  obtain ⟨k, K, U, hK, hKS, hU, hxU, hUK, hmaps, aae⟩ := hf.coordinates x
  refine ⟨k.1, K, U, hK, hKS, hU, hxU, hUK, (hsource k).comp hmaps, ?_⟩
  simpa only [hval, Function.comp_assoc] using aae
end PoincareMT.aY
end
