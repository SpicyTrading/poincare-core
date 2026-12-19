/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Topology.ContinuousMap.Basic
import PoincareCore.Part169
import PoincareCore.Part171
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => NormedAddCommGroup
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => NormedSpace
local notation:max "Qe" => IsCompact
local notation:max "Qf" => ContMDiffOn
local notation:max "Qg" => AddCircle
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.akl.Terminal
open cDe
private abbrev E1 := EuclideanSpace Real (Fin 1)
private abbrev E2 := EuclideanSpace Real (Fin 2)
private def mqT : Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞ where
  toFun x := WithLp.toLp 2 ![x 0, 1 - x 1]
  invFun x := WithLp.toLp 2 ![x 0, 1 - x 1]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  contMDiff_toFun := by
    apply ContDiff.contMDiff
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := Real) (0 : Fin 2)).contDiff
    · exact contDiff_const.sub (EuclideanSpace.proj (𝕜 := Real) (1 : Fin 2)).contDiff
  contMDiff_invFun := by
    apply ContDiff.contMDiff
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := Real) (0 : Fin 2)).contDiff
    · exact contDiff_const.sub (EuclideanSpace.proj (𝕜 := Real) (1 : Fin 2)).contDiff
theorem zz0
    (A B : Fin 2 → Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞)
    (hA : Disjoint (A 0 '' closedBall 0 1) (A 1 '' closedBall 0 1))
    (hB : Disjoint (B 0 '' closedBall 0 1) (B 1 '' closedBall 0 1))
    (R : Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞)
    {w a : Real} (hw : 0 < w) (ha : 0 < a) (haw : a < w)
    (u6 : ∀ i : Fin 2, ∀ s ∈ Ioo (-w) w,
      R (WithLp.toLp 2 ![s, (i : Real)]) ∈
        (A i '' sphere (0 : E2) 1) ∩ (B i '' sphere (0 : E2) 1))
    (kO : ∀ s ∈ Ioo (-w) w,
      Disjoint ((fun t : Real => R (WithLp.toLp 2 ![s, t])) '' Ioo 0 1)
        ((frontier (A 0 '' closedBall 0 1) ∪ frontier (A 1 '' closedBall 0 1)) ∪
          (frontier (B 0 '' closedBall 0 1) ∪ frontier (B 1 '' closedBall 0 1)))) :
    ∃ K : Set E2, Qe K ∧ Disjoint K
      ((fun z : Real × Real => R (WithLp.toLp 2 ![z.1, z.2])) ''
        (Icc (-a) a ×ˢ Icc 0 1)) ∧
      ∃ Φ : Real → Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞,
        (∀ x, Φ 0 x = x) ∧
        ContDiff Real ∞ (fun z : Real × E2 => Φ z.1 z.2) ∧
        ContDiff Real ∞ (fun z : Real × E2 => (Φ z.1).symm z.2) ∧
        (∀ t x, x ∉ K → Φ t x = x) ∧
        (∀ i, Φ 1 '' (A i '' closedBall 0 1) = B i '' closedBall 0 1) ∧
        ∃ U : Set E2, IsOpen U ∧
          ((fun z : Real × Real => R (WithLp.toLp 2 ![z.1, z.2])) ''
            (Icc (-a) a ×ˢ Icc 0 1)) ⊆ U ∧ ∀ t, EqOn (Φ t) id U := by
  classical
  let T (i : Fin 2) := if i = 0 then R else mqT.trans R
  have hTeq (i : Fin 2) (s : Real) :
      T i (WithLp.toLp 2 ![s, 0]) = R (WithLp.toLp 2 ![s, (i : Real)]) := by
    fin_cases i
    · simp [T]
    · change R (WithLp.toLp 2 ![s, 1 - 0]) = _
      simp
  have zAf (i : Fin 2) := qqr
    (A i) (T i) hw ha haw (fun s hs => by rw [hTeq]; exact (u6 i s hs).1)
  have zAg (i : Fin 2) := qqr
    (B i) (T i) hw ha haw (fun s hs => by rw [hTeq]; exact (u6 i s hs).2)
  choose rA hrA zAh f hfi hfl hf using zAf
  choose rB hrB harB g hgi hgl hg using zAg
  let r := min (min (rA 0) (rA 1)) (min (rB 0) (rB 1))
  have hr : 1 < r := lt_min (lt_min (hrA 0) (hrA 1)) (lt_min (hrB 0) (hrB 1))
  have j6b (i : Fin 2) : r ≤ rA i := by
    fin_cases i
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
  have mqU (i : Fin 2) : r ≤ rB i := by
    fin_cases i
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have cKU (i : Fin 2) (x : E1) (hx : x ∈ closedBall 0 r) :
      A i (f i x) = R (WithLp.toLp 2 ![a * x 0, (i : Real)]) :=
    (hf i x (closedBall_subset_closedBall (j6b i) hx)).trans (hTeq i _)
  have f29 (i : Fin 2) (x : E1) (hx : x ∈ closedBall 0 r) :
      B i (g i x) = R (WithLp.toLp 2 ![a * x 0, (i : Real)]) :=
    (hg i x (closedBall_subset_closedBall (mqU i) hx)).trans (hTeq i _)
  have kH (i : Fin 2) : ∃ V : Set E2, IsOpen V ∧
      (fun s : Real => R (WithLp.toLp 2 ![s, (i : Real)])) '' Ioo (-w) w ⊆ V ∧
      V ∩ (A i '' closedBall 0 1) = V ∩ (B i '' closedBall 0 1) := by
    fin_cases i
    · simpa using qqs A B hA hB R hw
        (fun s hs => by simpa using u6 0 s hs)
        (fun s hs => by
          simpa using (show R (WithLp.toLp 2 ![s, ((1 : Fin 2) : Real)]) ∈
            (A 1 '' closedBall 0 1) ∩ (B 1 '' closedBall 0 1) from
            ⟨image_mono sphere_subset_closedBall (u6 1 s hs).1,
              image_mono sphere_subset_closedBall (u6 1 s hs).2⟩)) kO
    · have zAi : ∀ s ∈ Ioo (-w) w,
          Disjoint ((fun t : Real => (mqT.trans R) (WithLp.toLp 2 ![s, t])) '' Ioo 0 1)
            ((frontier (A 1 '' closedBall 0 1) ∪ frontier (A 0 '' closedBall 0 1)) ∪
              (frontier (B 1 '' closedBall 0 1) ∪ frontier (B 0 '' closedBall 0 1))) := by
        intro s hs
        apply disjoint_left.mpr
        rintro x ⟨t, ht, rfl⟩ hx
        apply disjoint_left.mp (kO s hs)
          (mem_image_of_mem _ (show 1 - t ∈ Ioo (0 : Real) 1 from
            ⟨by linarith [ht.2], by linarith [ht.1]⟩))
        change R (WithLp.toLp 2 ![s, 1 - t]) ∈ _ at hx
        simpa only [union_comm] using hx
      obtain ⟨V, hV, iHE, heq⟩ :=
        qqs ![A 1, A 0] ![B 1, B 0]
          hA.symm hB.symm (mqT.trans R) hw
          (fun s hs => by
            change R (WithLp.toLp 2 ![s, 1 - 0]) ∈ _
            simpa using u6 1 s hs)
          (fun s hs => by
            change R (WithLp.toLp 2 ![s, 1 - 1]) ∈ _
            simpa using (show R (WithLp.toLp 2 ![s, ((0 : Fin 2) : Real)]) ∈
              (A 0 '' closedBall 0 1) ∩ (B 0 '' closedBall 0 1) from
              ⟨image_mono sphere_subset_closedBall (u6 0 s hs).1,
                image_mono sphere_subset_closedBall (u6 0 s hs).2⟩)) zAi
      refine ⟨V, hV, ?_, heq⟩
      rintro _ ⟨s, hs, rfl⟩
      have h := iHE (mem_image_of_mem _ hs)
      change R (WithLp.toLp 2 ![s, 1 - 0]) ∈ V at h
      simpa using h
  choose V hV iHE czN using kH
  have u7 (x : E1) (hx : x ∈ closedBall 0 r) : a * x 0 ∈ Ioo (-w) w := by
    have hnorm : ‖x‖ ≤ r := by simpa only [mem_closedBall, dist_zero_right] using hx
    have jU : |x 0| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
    apply abs_lt.mp
    rw [abs_mul, abs_of_pos ha]
    exact (mul_le_mul_of_nonneg_left (jU.trans (hnorm.trans (j6b 0))) ha.le).trans_lt
      (zAh 0)
  have hcover (i : Fin 2) :
      (fun s : Real => R (WithLp.toLp 2 ![s, (i : Real)])) '' Icc (-a) a ⊆
        (fun x => A i (f i x)) '' closedBall (0 : E1) 1 := by
    rintro _ ⟨s, hs, rfl⟩
    let x : E1 := WithLp.toLp 2 ![s / a]
    have hx : x ∈ closedBall (0 : E1) 1 := by
      rw [mem_closedBall, dist_zero_right]
      have hxnorm : ‖x‖ = |s / a| := by
        simp [x, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs, abs_div]
      rw [hxnorm, abs_div, abs_of_pos ha]
      exact (div_le_one ha).mpr (abs_le.mpr hs)
    refine ⟨x, hx, ?_⟩
    change A i (f i x) = R (WithLp.toLp 2 ![s, (i : Real)])
    rw [cKU i x (closedBall_subset_closedBall hr.le hx)]
    have hax : a * x 0 = s := by
      change a * (s / a) = s
      field_simp
    rw [hax]
  have hin {s : Real} (hs : s ∈ Icc (-a) a) : s ∈ Ioo (-w) w := by
    constructor <;> linarith [hs.1, hs.2]
  let P := (fun z : Real × Real => R (WithLp.toLp 2 ![z.1, z.2])) ''
    (Icc (-a) a ×ˢ Icc 0 1)
  have hAP := qqt A hA R R.continuous a
    (fun s hs => by
      simpa using image_mono sphere_subset_closedBall (u6 0 s (hin hs)).1)
    (fun s hs => by
      simpa using image_mono sphere_subset_closedBall (u6 1 s (hin hs)).1)
    (fun s hs => (kO s (hin hs)).mono_right subset_union_left)
  have hBP := qqt B hB R R.continuous a
    (fun s hs => by
      simpa using image_mono sphere_subset_closedBall (u6 0 s (hin hs)).2)
    (fun s hs => by
      simpa using image_mono sphere_subset_closedBall (u6 1 s (hin hs)).2)
    (fun s hs => (kO s (hin hs)).mono_right subset_union_right)
  obtain ⟨K, hK, hKP, _, Φ, hΦ0, hΦs, hΦi, bJO, f28, U, hU, hPU, hΦU⟩ :=
    zAj A B hA hB hr f g
      (fun i => (hfi i).mono (closedBall_subset_closedBall (j6b i)))
      (fun i x hx => hfl i x (closedBall_subset_closedBall (j6b i) hx))
      (fun i => (hgi i).mono (closedBall_subset_closedBall (mqU i)))
      (fun i x hx => hgl i x (closedBall_subset_closedBall (mqU i) hx))
      (fun i x hx => (cKU i x hx).trans (f29 i x hx).symm)
      V hV (fun i => by
        rintro _ ⟨x, hx, rfl⟩
        change A i (f i x) ∈ V i
        rw [cKU i x hx]
        exact iHE i (mem_image_of_mem _ (u7 x hx))) czN
      P hAP.1.isClosed
      (fun i => (hAP.2 i).trans (hcover i)) (fun i => (hBP.2 i).trans (hcover i))
  exact ⟨K, hK, hKP, Φ, hΦ0, hΦs, hΦi, bJO, f28, U, hU, hPU, hΦU⟩
end Poincare.Manifold.kG.akl.Terminal
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : EuclideanSpace Real (Fin 3)) 1
local notation "Iprod" => ModelWithCorners.prod (𝓡 1) 𝓘(Real, Real)
theorem zHF
    {ε a : Real} (ha : 0 < a) (haε : a < ε / 4) (ha1 : a < 1 / 4)
    (T : Qa (S1 × Real) S2)
    (hT : Qf Iprod (𝓡 2) ∞ T T.source)
    (hTi : Qf (𝓡 2) Iprod ∞ T.symm T.target)
    (hsource : T.source = univ ×ˢ Ioo (-ε) ε)
    (d : Qa E2 S2)
    (hd : Qf (𝓡 2) (𝓡 2) ∞ d d.source)
    (hdi : Qf (𝓡 2) (𝓡 2) ∞ d.symm d.target)
    (aMf : closedBall 0 (1 + 2 * a) ⊆ d.source)
    (q : Diffeomorph (𝓡 1) (𝓡 1) S1 S1 ∞)
    (hmatch : ∀ p : S1, ∀ t : Real, |t| ≤ 2 * a ->
      d ((1 + t) • (p : E2)) = T (q p, t)) :
    ∃ dG6 cK3 : Qa E2 S2,
      closedBall 0 1 ⊆ dG6.source ∧ closedBall 0 1 ⊆ cK3.source ∧
      Qf (𝓡 2) (𝓡 2) ∞ dG6 dG6.source ∧
      Qf (𝓡 2) (𝓡 2) ∞ dG6.symm dG6.target ∧
      Qf (𝓡 2) (𝓡 2) ∞ cK3 cK3.source ∧
      Qf (𝓡 2) (𝓡 2) ∞ cK3.symm cK3.target ∧
      dG6 '' closedBall 0 1 = d '' closedBall 0 (1 + a) ∧
      dG6 '' ball 0 1 = d '' ball 0 (1 + a) ∧
      cK3 '' closedBall 0 1 = (d '' ball 0 (1 - a))ᶜ ∧
      cK3 '' ball 0 1 = (d '' closedBall 0 (1 - a))ᶜ ∧
      ∃ dfb dfc : Qa (S1 × Real) S2,
        dfb.source = univ ×ˢ Ioo (-(a / 2)) (a / 2) ∧
        dfc.source = univ ×ˢ Ioo (-(a / 2)) (a / 2) ∧
        Qf Iprod (𝓡 2) ∞ dfb dfb.source ∧
        Qf (𝓡 2) Iprod ∞ dfb.symm dfb.target ∧
        Qf Iprod (𝓡 2) ∞ dfc dfc.source ∧
        Qf (𝓡 2) Iprod ∞ dfc.symm dfc.target ∧
        (∀ p t, dfb (p, t) = T (p, a + t)) ∧
        (∀ p t, dfc (p, t) = T (p, -a - t)) ∧
        range (fun p : S1 => dfb (p, 0)) = dG6 '' sphere (0 : E2) 1 ∧
        range (fun p : S1 => dfc (p, 0)) = cK3 '' sphere (0 : E2) 1 ∧
        (∀ p : S1, ∀ t ∈ Ioo (-(a / 2)) 0, dfb (p, t) ∈ dG6 '' ball 0 1) ∧
        (∀ p : S1, ∀ t ∈ Ioo (-(a / 2)) 0, dfc (p, t) ∈ cK3 '' ball 0 1) := by
  have aec : 0 < 1 - a := by linarith
  have aeB : 0 < 1 + a := by linarith
  have eyE : closedBall (0 : E2) (1 - a) ⊆ d.source :=
    (closedBall_subset_closedBall (by linarith)).trans aMf
  have f3D : closedBall (0 : E2) (1 + a) ⊆ d.source :=
    (closedBall_subset_closedBall (by linarith)).trans aMf
  have eAb {t : Real} (ht : |t| ≤ 2 * a) : 0 < 1 + t := by
    have hh := (abs_le.mp ht).1
    linarith
  have ads {x : E2} (hx : 0 < ‖x‖) :
      ‖x‖ • (bYl.direction x : E2) = x := by
    rw [bYl.f3C (norm_pos_iff.mp hx), smul_smul,
      mul_inv_cancel₀ hx.ne', one_smul]
  have aaW (t : Real) (ht : |t| ≤ 2 * a) :
      d '' sphere (0 : E2) (1 + t) = range (fun p : S1 => T (p, t)) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hnorm := mem_sphere_zero_iff_norm.mp hx
      refine ⟨q (bYl.direction x), ?_⟩
      have hh := hmatch (bYl.direction x) t ht
      rw [← hnorm, ads (hnorm.symm ▸ eAb ht)] at hh
      exact hh.symm
    · rintro ⟨p, rfl⟩
      refine ⟨(1 + t) • ((q.symm p : S1) : E2), ?_, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (eAb ht), norm_eq_of_mem_sphere, mul_one]
      · rw [hmatch _ t ht, q.apply_symm_apply]
  obtain ⟨dG6, hIs, hI, hIi, hIc, hIb, mtd⟩ :=
    bBe.gOs aeB d f3D hd hdi
  let D : PartialDiffeomorph (𝓡 2) (𝓡 2) E2 S2 ∞ :=
    { d with contMDiffOn_toFun := hd, contMDiffOn_invFun := hdi }
  obtain ⟨R, E, hR, hEs, hE, hEi, hEc⟩ := j64
    aec d (d.injOn.mono eyE)
      (fun x hx => D.isLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (eyE hx))
  obtain ⟨cK3, hOs, hO, hOi, hOc, _, _⟩ :=
    bBe.gOs hR E hEs hE hEi
  have mte : cK3 '' closedBall 0 1 = (d '' ball 0 (1 - a))ᶜ := hOc.trans hEc
  have qtA : cK3 '' ball 0 1 = (d '' closedBall 0 (1 - a))ᶜ := by
    rw [cK3.cbD hOs mte, interior_compl,
      bBe.cnm aec d eyE]
  have zHG : cK3 '' sphere (0 : E2) 1 = range (fun p : S1 => T (p, -a)) := by
    rw [cK3.bF5 hOs mte, frontier_compl,
      bBe.dcV aec d eyE hd hdi]
    convert! aaW (-a) (by rw [abs_neg, abs_of_pos ha]; linarith) using 1
  obtain ⟨dfb, hPs, hP, hPi, dsi⟩ := iIA
    T hT hTi hsource a 1 one_ne_zero (r := a / 2) (by positivity)
      (by rw [abs_of_pos ha, abs_one, one_mul]; linarith)
  obtain ⟨dfc, hMs, hM, hMi, zHH⟩ := iIA
    T hT hTi hsource (-a) (-1) (by norm_num) (r := a / 2) (by positivity)
      (by rw [abs_neg, abs_of_pos ha, abs_neg, abs_one, one_mul]; linarith)
  have bMx (p : S1) (t : Real) : dfb (p, t) = T (p, a + t) := by
    simpa only [one_mul] using dsi p t
  have dfd (p : S1) (t : Real) : dfc (p, t) = T (p, -a - t) := by
    simpa only [neg_one_mul, sub_eq_add_neg] using zHH p t
  refine ⟨dG6, cK3, hIs, hOs, hI, hIi, hO, hOi, hIc, hIb,
    mte, qtA, dfb, dfc, hPs, hMs, hP, hPi, hM, hMi,
    bMx, dfd, ?_, ?_, ?_, ?_⟩
  · rw [mtd, aaW a (by rw [abs_of_pos ha]; linarith)]
    apply congrArg range
    funext p
    simpa only [add_zero] using bMx p 0
  · rw [zHG]
    apply congrArg range
    funext p
    simpa only [sub_zero] using dfd p 0
  · intro p t ht
    have htime : |a + t| ≤ 2 * a := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have heq := hmatch (q.symm p) (a + t) htime
    rw [q.apply_symm_apply] at heq
    rw [hIb, bMx, ← heq]
    refine mem_image_of_mem d ?_
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_pos (eAb htime), norm_eq_of_mem_sphere, mul_one]
    linarith [ht.2]
  · intro p t ht
    have htime : |-a - t| ≤ 2 * a := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have heq := hmatch (q.symm p) (-a - t) htime
    rw [q.apply_symm_apply] at heq
    rw [qtA, dfd, ← heq]
    have hxs : (1 + (-a - t)) • ((q.symm p : S1) : E2) ∈ d.source := by
      apply aMf
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (eAb htime), norm_eq_of_mem_sphere, mul_one]
      linarith [ht.1]
    rintro ⟨z, hz, hzd⟩
    have aB0 := d.injOn (eyE hz) hxs hzd
    have eYQ := mem_closedBall_zero_iff.mp hz
    rw [aB0, norm_smul, Real.norm_eq_abs, abs_of_pos (eAb htime),
      norm_eq_of_mem_sphere, mul_one] at eYQ
    linarith [ht.2]
end Poincare.Manifold.kG
end
end
section
attribute [local instance] Geometry.aaU.Stage.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
universe u v w z
open Set Geometry PreAbstractSimplicialComplex.afK
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
variable {U : Type u} {G : Type v} {M : Type w} {ι : Type z}
  [Qb U] [Qd ℝ U]
  [Qb G] [Qd ℝ G] [FiniteDimensional ℝ G]
  [DecidableEq G] [Qc M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}
theorem Stage.aa3y (st : Stage e S f r C)
    {R : Set M} {N : Set st.Carrier} (hN : IsClosed N)
    (hDN : st.af8 '' S.space ⊆ N) (hNR : N ⊆ st.projection ⁻¹' R)
    {u : U} (hu : u ∈ S.space) (hfu : f u ∈ frontier R)
    (a : C(N, N))
    (H : (ContinuousMap.id N).HomotopyRel a (Subtype.val ⁻¹' (st.af8 '' S.space)))
    (ha : range a = Subtype.val ⁻¹' (st.af8 '' S.space))
    (K : SimplicialComplex ℝ G) (hK : K.faces.Finite)
    (A : SimplicialComplex ℝ G) (hAK : A ≤ K)
    (kL : ∀ s ∈ K.faces, (∀ p ∈ s, p ∈ A.vertices) → s ∈ A.faces)
    (J : N ≃ₜ K.space) (F : st.Carrier → G) (g : G → N)
    (hJF : ∀ x : N, (J x : G) = F x)
    (hg : ∀ z : K.space, (g z : st.Carrier) = (J.symm z : st.Carrier))
    (hAs : A.space = F '' frontier N)
    (ac6 : ∀ p ∈ K.vertices, ∃ B : Qa st.Carrier V3,
      MapsTo (fun z => (g z : st.Carrier)) (K.jZ p).space B.source ∧
      (K.jZ p).n9 (fun z => B (g z)) ∧
      (B.source ⊆ N ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
        ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ N ↔ 0 ≤ ell (B y)))
    (yP : ∀ (Y : Type (max w v)) [Qc Y]
      [T2Space Y] [ConnectedSpace Y] (p : Y → st.Carrier),
      IsCoveringMap p → (∀ x, (p ⁻¹' {x}).ncard = 2) → False)
    (c : A.lJ.pZ.ConnectedComponent) :
    ∃ L : (A.abX c).space ≃ₜ frontier (aoI.aqr 1),
      L.f8 := by
  classical
  have hA : A.faces.Finite := hK.subset hAK
  have fq (x : G) (hx : x ∈ K.space) :
      (g x : st.Carrier) ∈ frontier N ↔ x ∈ A.space := by
    rw [hAs]
    exact PoincareMT.aY.bUK J F g hJF hg
      hN.frontier_subset ⟨x, hx⟩
  obtain ⟨hpure, aKZ, abz⟩ := PoincareMT.aY.dtL
    K A hK hAK hN.frontier_subset J g hg fq ac6
  obtain ⟨T, hT, dg9, ays⟩ := st.aa8Y
    hN hDN hNR hu hfu a H ha K hK A hAK kL J F g hJF hg hAs ac6 yP c
  apply A.q3Q hA c hpure _ abz T hT dg9 ays
  intro s hs hsc
  have ace : (A.aaQ s).vertices.ncard =
      {t : Finset G | t ∈ A.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard := by
    simpa only [hsc] using A.a7d s
  exact ace.symm.trans (aKZ s hs hsc)
end Geometry.aaU
end
section
open Set Geometry alF
namespace Polygon
variable {E : Type*} [Qb E] [Qd ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}
theorem abE0
    (P : Polygon E (n + 3)) (t : Fin (n + 3) → ℝ)
    (ht : ∀ i, t i ∈ Icc (0 : ℝ) 1)
    (F : Fin (n + 3) → ((ℝ × ℝ) × ℝ) → E)
    (f : Fin (n + 3) → ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E)
    {r : ℝ} (hr : 0 < r)
    (hF : ∀ i, fF (F i) (box r))
    (hinj : ∀ i, InjOn (F i) (box r))
    (lP : ∀ i, F i '' (({0} ×ˢ Icc (-r) r) ×ˢ {0}) = P.aT2 t i)
    (ahi : ∀ i (j : Bool) u z, u ∈ Icc (-r) r → z ∈ Icc (-r) r →
      F i ((u, if j then r else -r), z) =
        f (if j then finRotate (n + 3) i else i) ((u, 0), z))
    (kS : ∀ i, (F i '' box r) ∩ (F (finRotate (n + 3) i) '' box r) =
      f (finRotate (n + 3) i) '' ((Icc (-r) r ×ˢ {0}) ×ˢ Icc (-r) r)) :
    P.boundary ℝ ⊆ interior (⋃ i, F i '' box r) := by
  have hzero : (0 : ℝ) ∈ Icc (-r) r := ⟨neg_nonpos.mpr hr.le, hr.le⟩
  have aLO (i : Fin (n + 3)) :
      f (finRotate (n + 3) i) 0 ∈ interior (⋃ j, F j '' box r) := by
    apply interior_mono (union_subset (subset_iUnion _ i)
      (subset_iUnion _ (finRotate (n + 3) i)))
    exact acJ5 (F i) (F (finRotate (n + 3) i))
      (f (finRotate (n + 3) i)) hr (hF i) (hF (finRotate (n + 3) i))
      (hinj i) (hinj (finRotate (n + 3) i)) (ahi i true)
      (ahi (finRotate (n + 3) i) false) (kS i)
  intro y hy
  obtain ⟨i, hi⟩ := mem_iUnion.mp ((P.i4t t ht).symm.subset hy)
  rw [← lP i] at hi
  obtain ⟨⟨⟨u, s⟩, z⟩, ⟨⟨hu, hs⟩, hz⟩, rfl⟩ := hi
  have hu0 : u = 0 := hu
  have hz0 : z = 0 := hz
  subst u
  subst z
  by_cases hneg : s = -r
  · subst s
    have ao4 : F i ((0, -r), 0) = f i 0 := ahi i false 0 0 hzero hzero
    rw [ao4]
    simpa only [Equiv.apply_symm_apply] using aLO ((finRotate (n + 3)).symm i)
  by_cases hpos : s = r
  · subst s
    have ao4 : F i ((0, r), 0) = f (finRotate (n + 3) i) 0 :=
      ahi i true 0 0 hzero hzero
    rw [ao4]
    exact aLO i
  have hsource : ((0, s), 0) ∈ interior (box r) := by
    simp only [box, base, interior_prod_eq, interior_Icc, mem_prod, mem_Ioo]
    exact ⟨⟨⟨by linarith, hr⟩, lt_of_le_of_ne hs.1 (Ne.symm hneg),
      lt_of_le_of_ne hs.2 hpos⟩, by linarith, hr⟩
  exact interior_mono (subset_iUnion _ i)
    ((hF i).ciM (f i).linear.finrank_eq (hinj i) hsource)
omit [FiniteDimensional ℝ E] in
theorem abE1
    (P : Polygon E (n + 3)) {S U : Set E} (hS : Qe S) (hU : IsOpen U)
    (hPU : P.boundary ℝ ⊆ U) (A : E → ℝ) (c : ℝ)
    (hA : ContinuousOn A S) (adi : S ∩ {x | A x = c} = P.boundary ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, δ ∈ Ioo 0 ε ∧ S ∩ {x | |A x - c| ≤ δ} ⊆ U := by
  have hzero : S ∩ {x | A x - c = 0} ⊆ U := by
    intro x hx
    apply hPU
    rw [← adi]
    exact ⟨hx.1, sub_eq_zero.mp hx.2⟩
  obtain ⟨ρ, hρ, sW⟩ := hS.kol
    hU (hA.sub continuousOn_const) hzero
  let δ := min ρ ε / 2
  have hδ : 0 < δ := half_pos (lt_min hρ hε)
  have hδρ : δ ≤ ρ := (half_le_self (le_of_lt (lt_min hρ hε))).trans (min_le_left _ _)
  have hδε : δ < ε := (half_lt_self (lt_min hρ hε)).trans_le (min_le_right _ _)
  exact ⟨δ, ⟨hδ, hδε⟩, fun x hx => sW x hx.1 (hx.2.trans hδρ)⟩
end Polygon
end
section
open Set Geometry
namespace wZ
theorem ac4y {L d : ℝ}
    (hL : 0 < L) (hd : 0 < d) (oT : 4 * d < L) (lP : 6 * d ≤ L) :
    letI : Fact (0 < 4 * L) := ⟨by linarith⟩
    let arc := ((↑) : ℝ → AddCircle (4 * L)) '' Ioo (-d) d
    ∃ H V : OpenPartialHomeomorph (AddCircle (4 * L) × AddCircle (4 * L)) (ℝ × ℝ),
      H.source = univ ×ˢ arc ∧ V.source = arc ×ˢ univ ∧
      EqOn H V (H.source ∩ V.source) ∧
      (∀ s ∈ Ioo (-d) d, ∀ t ∈ Ioo (-d) d,
        H ((s : AddCircle (4 * L)), (t : AddCircle (4 * L))) = (s, t)) ∧
      (∀ s ∈ Ioo (-d) d, ∀ t ∈ Ioo (-d) d,
        V ((s : AddCircle (4 * L)), (t : AddCircle (4 * L))) = (s, t)) ∧
      ∀ a b : ℝ,
        let Q := (AddCircle.openPartialHomeomorphCoe (4 * L) a).prod
          (AddCircle.openPartialHomeomorphCoe (4 * L) b)
        (Q.trans H ∈ jz (ℝ × ℝ)) ∧
          Q.trans V ∈ jz (ℝ × ℝ) := by
  let : Fact (0 < 4 * L) := ⟨by linarith⟩
  let arc := ((↑) : ℝ → AddCircle (4 * L)) '' Ioo (-d) d
  obtain ⟨H, hHS, _, bk8, apQ⟩ := acJG hL hd oT lP
  let S := (Homeomorph.prodComm (AddCircle (4 * L)) (AddCircle (4 * L))).toOpenPartialHomeomorph
  let W := (Homeomorph.prodComm ℝ ℝ).toOpenPartialHomeomorph
  let V := S.trans (H.trans W)
  have hVS : V.source = arc ×ˢ univ := by
    ext p
    change (p ∈ univ ∧ (p.2, p.1) ∈ H.source ∧ H (p.2, p.1) ∈ univ) ↔
      (p.1 ∈ arc ∧ p.2 ∈ univ)
    rw [hHS]
    simp only [mem_univ, mem_prod, true_and, and_true]
    rfl
  have bWd (p : AddCircle (4 * L) × AddCircle (4 * L)) : V p = (H p.swap).swap := rfl
  have gA3 (s : ℝ) (hs : s ∈ Ioo (-d) d) (t : ℝ) (ht : t ∈ Ioo (-d) d) :
      V ((s : AddCircle (4 * L)), (t : AddCircle (4 * L))) = (s, t) := by
    rw [bWd]
    change (H ((t : AddCircle (4 * L)), (s : AddCircle (4 * L)))).swap = (s, t)
    rw [bk8 t ht s hs]
    rfl
  have hW : W ∈ jz (ℝ × ℝ) := by
    let A := (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap.prod
      (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap
    exact ⟨adV A isOpen_univ,
      adV A isOpen_univ⟩
  refine ⟨H, V, hHS, hVS, ?_, bk8, gA3, ?_⟩
  · intro p hp
    have hx : p.1 ∈ arc := by simpa only [hVS, mem_prod, mem_univ, and_true] using hp.2
    have hy : p.2 ∈ arc := by simpa only [hHS, mem_prod, mem_univ, true_and] using hp.1
    obtain ⟨s, hs, hsp⟩ := hx
    obtain ⟨t, ht, htp⟩ := hy
    have anH : p = ((s : AddCircle (4 * L)), (t : AddCircle (4 * L))) :=
      Prod.ext hsp.symm htp.symm
    rw [anH, bk8 s hs t ht, gA3 s hs t ht]
  · intro a b
    refine ⟨apQ a b, ?_⟩
    let qa := AddCircle.openPartialHomeomorphCoe (4 * L) a
    let qb := AddCircle.openPartialHomeomorphCoe (4 * L) b
    have hswap : (qa.prod qb).trans S = W.trans (qb.prod qa) := by
      refine OpenPartialHomeomorph.ext ((qa.prod qb).trans S) (W.trans (qb.prod qa))
        (fun _ => rfl) (fun _ => rfl) ?_
      ext p
      change ((p.1 ∈ qa.source ∧ p.2 ∈ qb.source) ∧ (qa p.1, qb p.2) ∈ univ) ↔
        (p ∈ univ ∧ p.2 ∈ qb.source ∧ p.1 ∈ qa.source)
      simp only [mem_univ, true_and, and_comm]
    have xg : (qa.prod qb).trans V = W.trans (((qb.prod qa).trans H).trans W) := by
      calc
        (qa.prod qb).trans V = ((qa.prod qb).trans S).trans (H.trans W) :=
          (OpenPartialHomeomorph.trans_assoc _ _ _).symm
        _ = (W.trans (qb.prod qa)).trans (H.trans W) := by rw [hswap]
        _ = _ := by simp only [OpenPartialHomeomorph.trans_assoc]
    rw [xg]
    exact (jz (ℝ × ℝ)).trans hW
      ((jz (ℝ × ℝ)).trans (apQ b a) hW)
end wZ
end
section
open Set
namespace Geometry
variable {E : Type*} [Qb E] [Qd ℝ E]
  [FiniteDimensional ℝ E]
theorem aml.acOx {S : Set E}
    {A : E →ᵃ[ℝ] ℝ} {q : E} {β : ℝ} (M : aml S A q β)
    {n : ℕ} (P : Polygon E (n + 3))
    (hPe : P.vH) (hPi : Function.Injective P)
    (hqP : q ∈ P.boundary ℝ) {d s₀ s₁ U : Set E}
    (hd : c8 (ℝ × ℝ) d (P.boundary ℝ))
    (hs₀ : c8 (ℝ × ℝ) s₀ (P.boundary ℝ))
    (hs₁ : c8 (ℝ × ℝ) s₁ (P.boundary ℝ))
    (hunion : s₀ ∪ s₁ = S) (hinter : s₀ ∩ s₁ = P.boundary ℝ)
    (aiW : d ⊆ {x | A x = 0}) (hcap : d ∩ S = P.boundary ℝ)
    (N : SimplicialComplex ℝ E) (hN : N.faces.Finite)
    (adi : S ∩ {x | A x = 0} = P.boundary ℝ ∪ N.space)
    (hdN : d ∩ N.space ⊆ {q}) (hU : IsOpen U) (hdU : d ⊆ U)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ s s' : Set E, ((s = s₀ ∧ s' = s₁) ∨ (s = s₁ ∧ s' = s₀)) ∧
      c8 (ℝ × ℝ) s (P.boundary ℝ) ∧
      c8 (ℝ × ℝ) s' (P.boundary ℝ) ∧
      s ∪ s' = S ∧ s ∩ s' = P.boundary ℝ ∧
      d ∩ closure ((s ∪ d) ∩ {x | A x < 0}) ⊆ {q} ∧
      P.boundary ℝ \ {q} ⊆ closure ((s ∪ d) ∩ {x | 0 < A x}) ∧
      ∃ H : E ≃ₜ E,
        (∀ (L : SimplicialComplex ℝ E), L.faces.Finite →
          fF (H : E → E) L.space) ∧
        fF (H : E → E) (s ∪ d) ∧
        c8 (ℝ × ℝ) (H '' d) (H '' P.boundary ℝ) ∧
        (∀ x ∈ M.residual, H x = x) ∧
        (∀ x ∈ (s ∪ d) ∩ {x | A x < 0}, H x = x) ∧
        (∀ x, x ∉ U → H x = x) ∧
        (∀ x, δ ≤ |A x| → H x = x) ∧
        (∀ x, β ≤ A x → H x = x) ∧
        (∀ x, A x ≤ A (H x)) ∧
        ((H '' (s ∪ d)) ∩ {x | A x = 0} =
          (((s ∪ d) ∩ {x | A x = 0}) \ d) ∪ (d ∩ {q})) ∧
        Nonempty (aml (H '' (s ∪ d)) A q β) ∧
        ((∀ x ∈ S, A x ∈ Ioo (0 : ℝ) β →
            x ∈ closure (S ∩ {y | A y < A x}) ∧
              x ∈ closure (S ∩ {y | A x < A y})) →
          ∀ x ∈ H '' (s ∪ d), A x ∈ Ioo (0 : ℝ) β →
            x ∈ closure ((H '' (s ∪ d)) ∩ {y | A y < A x}) ∧
              x ∈ closure ((H '' (s ∪ d)) ∩ {y | A x < A y})) ∧
        ∀ c : ℝ, c ≠ 0 →
          ∃ F : (s ∩ {x | A x = c} : Set E) ≃ₜ
              ((H '' (s ∪ d)) ∩ {x | A x = c} : Set E), F.f8 ∧
            ∀ x : ((M.residual ∩ s) ∩ {x | A x = c} : Set E),
              ∃ y : (s ∩ {x | A x = c} : Set E), (y : E) = x ∧ (F y : E) = x := by
  have hP : P.boundary ℝ ⊆ S ∩ {x | A x = 0} :=
    subset_union_left.trans adi.symm.subset
  obtain ⟨s, s', ae0, hs, hs', hss, bnH, aeG, kH, bt7⟩ :=
    M.rH7 P hPe hPi hd hs₀ hs₁ hunion hinter aiW hcap
      N hN adi hdN
  obtain ⟨ec⟩ := P.blL hPe hPi
  have cxe := dZ1 (P.boundary ℝ) ec q
  obtain ⟨x, hx⟩ := cxe.nonempty
  obtain ⟨v, hv⟩ := M.knD (hP hx.1) hx.2
  let V : Set E := U ∩ {x | |A x| < δ}
  have hV : IsOpen V := hU.inter
    (isOpen_lt A.continuous_of_finiteDimensional.abs continuous_const)
  have hdV : d ⊆ V := fun x hx => ⟨hdU hx, by
    change |A x| < δ
    rw [aiW hx, abs_zero]
    exact hδ⟩
  obtain ⟨g, hg, cDv, geX, gZY, hgN, hgq, hgR,
      ε₀, hε₀, H₀, acOA, _, _, nkg, rIB⟩ :=
    M.acJp hs hs'.isCompact.isClosed hd aiW hqP hss
      bnH.subset hcap cxe N hN adi hdN kH aeG v hv hV hdV
  have dit := hs
  have cDY := hd
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨Ks, hKs, blV, _⟩, _⟩, _⟩ := dit
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨Kd, hKd, dvK, _⟩, _⟩, _⟩ := cDY
  obtain ⟨κ, hκ, ajv⟩ := M.acJ8 hs.isCompact.isClosed
    hs'.isCompact.isClosed hss bnH.subset hs.1 hd.1 aiW adi
    aeG Ks hKs blV hg hgN hgq hgR cDv geX
    (fun x hx => (gZY x hx).1) (fun x hx => (gZY x hx).2) v hv
  let ε := min ε₀ (κ / 2)
  have hε : 0 < ε := lt_min hε₀ (half_pos hκ)
  have hεle : ε ≤ ε₀ := min_le_left _ _
  have hεκ : ε < κ := (min_le_right _ _).trans_lt (half_lt_self hκ)
  let embed : Icc (-ε) ε → Icc (-ε₀) ε₀ := fun t =>
    ⟨t, (neg_le_neg hεle).trans t.property.1, t.property.2.trans hεle⟩
  let H : Icc (-ε) ε → E ≃ₜ E := fun t => H₀ (embed t)
  have ahv (t : Icc (-ε) ε) (L : SimplicialComplex ℝ E) (hL : L.faces.Finite) :
      fF (H t : E → E) L.space := acOA (embed t) L hL
  have oA (t : Icc (-ε) ε) (x : E) : H t x = x + ((t : ℝ) * g x) • v :=
    nkg (embed t) x
  obtain ⟨t, ht, cmf⟩ := M.acMd hs.isCompact.isClosed
    hs'.isCompact.isClosed hss bnH.subset (hs.1 hqP) hqP hcap hd.1 aiW
    N Ks Kd (P.aSn hPe) hN hKs blV hKd dvK
    (P.bew hPe) (P.a69 hPe)
    adi hdN aeG hg hgN hgq hgR v hv hε H ahv oA
    (fun t ht => by
      obtain ⟨_, _, _, hneg, _, tW, mo⟩ := rIB (embed t)
      obtain ⟨aD3, hzero, _⟩ := mo ht
      exact ⟨aD3, fun x hx hxA => hneg x ⟨Or.inl hx, hxA⟩, tW, hzero⟩)
  obtain ⟨hPL, hball, coT, hneg, dtk, tW, mo⟩ := rIB (embed t)
  obtain ⟨aD3, hzero, ao2⟩ := mo ht
  have htκ : |(t : ℝ)| < κ := (abs_le.mpr t.property).trans_lt hεκ
  have aGe := ajv t ht htκ (H t) (ahv t) (oA t)
    (fun x _ => aD3 x) (fun x hx hxA => hneg x ⟨Or.inl hx, hxA⟩)
  refine ⟨s, s', ae0, hs, hs', hss, bnH, kH, bt7,
    H t, ahv t, hPL, hball, coT, hneg, ?_, ?_, tW, aD3,
    hzero, cmf, aGe, ao2⟩
  · exact fun x hx => dtk x (fun h => hx h.1)
  · exact fun x hx => dtk x (fun h => (not_lt_of_ge hx) h.2)
end Geometry
end
section
open Set
namespace Geometry
variable {E : Type*} [Qb E] [Qd ℝ E]
  [FiniteDimensional ℝ E]
theorem aml.rGm
    {S : Set E} {A : E →ᵃ[ℝ] ℝ} {q : E} {β γ : ℝ}
    (M : aml S A q β) (bby : aml S (-A) q γ)
    (l7 : ∀ c ∈ Ioo (0 : ℝ) β,
      asa (S ∩ {x | A x = c}))
    (ajv : ∀ x ∈ S, A x ∈ Ioo (0 : ℝ) β →
      x ∈ closure (S ∩ {y | A y < A x}) ∧
        x ∈ closure (S ∩ {y | A x < A y}))
    {n : ℕ} (P : Polygon E (n + 3))
    (hPe : P.vH) (hPi : Function.Injective P)
    (hqP : q ∉ P.boundary ℝ) {d s₀ s₁ U : Set E}
    (hd : c8 (ℝ × ℝ) d (P.boundary ℝ))
    (hs₀ : c8 (ℝ × ℝ) s₀ (P.boundary ℝ))
    (hs₁ : c8 (ℝ × ℝ) s₁ (P.boundary ℝ))
    (hunion : s₀ ∪ s₁ = S) (hinter : s₀ ∩ s₁ = P.boundary ℝ)
    (aiW : d ⊆ {x | A x = 0}) (hcap : d ∩ S = P.boundary ℝ)
    (N : SimplicialComplex ℝ E) (hN : N.faces.Finite)
    (adi : S ∩ {x | A x = 0} = P.boundary ℝ ∪ N.space)
    (hdN : d ∩ N.space ⊆ {q}) (hU : IsOpen U) (hdU : d ⊆ U)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ s s' : Set E, ((s = s₀ ∧ s' = s₁) ∨ (s = s₁ ∧ s' = s₀)) ∧
      c8 (ℝ × ℝ) s (P.boundary ℝ) ∧
      c8 (ℝ × ℝ) s' (P.boundary ℝ) ∧
      s ∪ s' = S ∧ s ∩ s' = P.boundary ℝ ∧
      d ∩ closure ((s ∪ d) ∩ {x | A x < 0}) ⊆ {q} ∧
      P.boundary ℝ \ {q} ⊆ closure ((s ∪ d) ∩ {x | 0 < A x}) ∧
      ∃ t : ℝ, t ∈ Ioo 0 β ∧ ∃ p : E, p ∈ d \ P.boundary ℝ ∧
        ∃ H : E ≃ₜ E,
          (∀ (L : SimplicialComplex ℝ E), L.faces.Finite →
            fF (H : E → E) L.space) ∧
          fF (H : E → E) (s ∪ d) ∧
          c8 (ℝ × ℝ) (H '' d) (H '' P.boundary ℝ) ∧
          (∀ x ∈ M.residual, H x = x) ∧
          (∀ x ∈ (s ∪ d) ∩ {x | A x < 0}, H x = x) ∧
          (∀ x, β ≤ A x → H x = x) ∧
          (∀ x, x ∉ U → H x = x) ∧ (∀ x, δ ≤ |A x| → H x = x) ∧
          (∀ x, A x ≤ A (H x)) ∧
          ((H '' (s ∪ d)) ∩ {x | A x = 0} = (((s ∪ d) ∩ {x | A x = 0}) \ d)) ∧
          (q ∈ s →
            Nonempty (aml (H '' (s ∪ d)) A q β) ∧
            Nonempty (aml (H '' (s ∪ d)) (-A) q γ)) ∧
          ((H '' d) ∩ {x | A x = t * (2 / 3)} = {H p}) ∧
          (∀ c : ℝ, c < t * (2 / 3) ∨ t < c → (H '' d) ∩ {x | A x = c} = ∅) ∧
          (∀ a : ℝ, a ∈ Ioc (2 / 3) 1 →
            c8 (ℝ × ℝ) ((H '' d) ∩ {x | A x ≤ t * a})
              ((H '' d) ∩ {x | A x = t * a})) ∧
          (∀ c : ℝ, c < 0 ∨ t ≤ c →
            ∃ F : (s ∩ {x | A x = c} : Set E) ≃ₜ
              ((H '' (s ∪ d)) ∩ {x | A x = c} : Set E), F.f8) ∧
          (∀ c ∈ Ioo (0 : ℝ) t,
            aP9 ((H '' (s ∪ d)) ∩ {x | A x = c}) 0 ∧
              (c ≠ t * (2 / 3) →
                asa ((H '' (s ∪ d)) ∩ {x | A x = c}))) ∧
          (∀ a b : ℝ, t < a → b ≤ β →
            ∃ G : (s ∩ {x | A x ∈ Icc a b} : Set E) ≃ₜ
                ((H '' (s ∪ d)) ∩ {x | A x ∈ Icc a b} : Set E),
              G.f8 ∧ ∀ x, A (G x) = A x) ∧
          (∀ x ∈ H '' (s ∪ d), A x ∈ Ioo (0 : ℝ) β → x ≠ H p →
            x ∈ closure ((H '' (s ∪ d)) ∩ {y | A y < A x}) ∧
              x ∈ closure ((H '' (s ∪ d)) ∩ {y | A x < A y})) ∧
          ∃ TX TY : Set E, TX ⊆ M.collar ∧ TY ⊆ M.collar ∧ TX ⊆ s ∧ TY ⊆ s ∧
            M.collar ∩ s = TX ∪ TY ∧ Disjoint TX TY ∧ Disjoint d TX ∧
            (∀ w : {w : E × ℝ | w.1 ∈ S ∩ {x | A x = 0} ∧
                w.2 ∈ Icc 0 (M.upper w.1)},
              (M.chart w : E) ∈ TX ↔ (w : E × ℝ).1 ∈ N.space ∩ s) ∧
            (∀ w : {w : E × ℝ | w.1 ∈ S ∩ {x | A x = 0} ∧
                w.2 ∈ Icc 0 (M.upper w.1)},
              (M.chart w : E) ∈ TY ↔ (w : E × ℝ).1 ∈ P.boundary ℝ) ∧
            ∃ F : (TX ∪ (M.residual ∩ s) : Set E) ≃ₜ
                ((H '' TX) ∪ (M.residual ∩ s) : Set E), F.f8 ∧
              (∀ x : (TX ∪ (M.residual ∩ s) : Set E), A (F x) = A x) ∧
              (∀ x : (M.residual ∩ s : Set E), (F ⟨x, Or.inr x.property⟩ : E) = x) ∧
              (∀ x : (TX ∪ (M.residual ∩ s) : Set E),
                (x : E) ∈ TX ↔ (F x : E) ∈ H '' TX) ∧
              (∀ x : (TX ∪ (M.residual ∩ s) : Set E),
                (x : E) ∈ M.residual ∩ s ↔ (F x : E) ∈ M.residual ∩ s) ∧
              (∀ x ∈ P.boundary ℝ, t < M.upper x) ∧
              (∀ x ∈ TY, t ≤ A (H x)) ∧
              ∀ x ∈ TY, A (H x) = t → x ∈ P.boundary ℝ := by
  obtain ⟨s, s', ae0, hs, hs', hss, bnH, kH, bt7,
      t, ht, p, hp, H, ahv, hPL, hball, coT, hneg, tW, hfix, abC,
      aD3, hzero, cmf, ai4, hempty, a5d, ao2, nW,
      yP, ni2, TX, TY, hTX, hTY, hXs, hYs, hsplit, hdisj, dNM, hCX, hCY,
      F, hF, hFA, hFR, hFT, e5H, aZf, c31, gZ2⟩ :=
    M.acJv bby
      P hPe hPi hqP hd hs₀ hs₁ hunion hinter aiW hcap N hN adi hdN hU hdU hδ
  have j8 : s ∩ s' ⊆ {x | A x = 0} :=
    bnH.subset.trans (hd.1.trans aiW)
  have ni3 (x : E) (hx : x ∈ H '' (s ∪ d))
      (hxA : A x ∈ Ioo (0 : ℝ) β) (aF3 : x ≠ H p) :
      x ∈ closure ((H '' (s ∪ d)) ∩ {y | A y < A x}) ∧
        x ∈ closure ((H '' (s ∪ d)) ∩ {y | A x < A y}) := by
    by_cases hxt : A x ≤ t
    · exact M.acJw hs'.isCompact.isClosed
        hss j8 hsplit hdisj P.bJ6.isClosed hCY H
        (fun y _ => aD3 y) (fun y hy hyA => hneg y ⟨Or.inl hy, hyA⟩)
        coT ht.2 aZf c31 (fun y hy heq => hd.1 (gZ2 y hy heq)) F hFA
        (fun y hy hyA => ajv y hy ⟨hyA.1, hyA.2.trans_lt ht.2⟩)
        ni2 x hx ⟨hxA.1, hxt⟩ aF3
    · exact Homeomorph.acJx A
        hs'.isCompact.isClosed hss j8 ht.1 yP ajv x hx
          ⟨lt_of_not_ge hxt, hxA.2⟩
  refine ⟨s, s', ae0, hs, hs', hss, bnH, kH, bt7,
    t, ht, p, hp, H, ahv, hPL, hball, coT, hneg, tW, hfix, abC,
    aD3, hzero, cmf, ai4, hempty, a5d, ao2, ?_,
    yP, ni3, TX, TY, hTX, hTY, hXs, hYs, hsplit, hdisj, dNM, hCX, hCY,
    F, hF, hFA, hFR, hFT, e5H, aZf, c31, gZ2⟩
  exact acJy A.continuous_of_finiteDimensional
    hs.isCompact.isClosed hs'.isCompact.isClosed hss j8 P.bJ6 ht.1 H p
    (fun c hc => l7 c ⟨hc.1, hc.2.trans ht.2⟩) ai4 hempty a5d nW
end Geometry
end
section
open Set Geometry wZ
namespace kt4
abbrev Circle := Qg (4 * (16 : ℝ))
noncomputable def map (z : (ℝ × Circle) × Circle) : ayp.Ambient :=
  let u := cFo 16 (by norm_num) (z.1.2, z.1.1 / 64)
  let v := cFo 16 (by norm_num) (z.2, u.2 / 64)
  ((4096 * v.2, u.1), v.1)
theorem niS {r : ℝ} (hr : |r| < 32) : r / 64 ∈ Ioo (-1) 1 := by
  have h := abs_lt.mp hr
  constructor <;> linarith [h.1, h.2]
theorem rFT {r : ℝ} (hr : |r| < 32) (z : Circle) :
    (cFo 16 (by norm_num) (z, r / 64)).2 / 64 ∈ Ioo (-1) 1 := by
  have fO := niS hr
  have h := niK (L := (16 : ℝ)) (d := 1)
    (by norm_num) (by norm_num) (by norm_num) z ⟨fO.1.le, fO.2.le⟩
  constructor <;> linarith [h.1, h.2]
theorem acIU {r s t : ℝ} (hr : |r| ≤ 1 / 4) (hs : |s| ≤ 1 / 4)
    (ht : |t| ≤ 1 / 4) :
    map ((r, (s : Circle)), (t : Circle)) = ((r, s), t) := by
  have dsP : |r / 64| ≤ 1 / 4 := by rw [abs_div]; norm_num; linarith
  have fO := niU (L := (16 : ℝ)) (d := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) hs dsP
  have acI8 : |r / 64 / 64| ≤ 1 / 4 := by
    rw [abs_div, abs_div]
    norm_num
    linarith
  have kJ := niU (L := (16 : ℝ)) (d := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) ht acI8
  unfold map
  rw [fO]
  dsimp only
  rw [kJ]
  apply Prod.ext
  · exact Prod.ext (by dsimp; ring) rfl
  · rfl
theorem acIV :
    k7
      (fun x : ayp.Ambient => map ((x.1.1, (x.1.2 : Circle)), (x.2 : Circle)))
      {x | |x.1.1| < 32} := by
  let U : Set ayp.Ambient := {x | |x.1.1| < 32}
  have hU : IsOpen U := by
    apply isOpen_lt <;> fun_prop
  have jU (i : Fin 3) : k7 (ayp.coordinate i) U :=
    adV (ayp.coordinate i).toContinuousAffineMap hU
  have hr : k7 (fun x : ayp.Ambient => x.1.1 / 64) U := by
    apply (adV
      ((1 / 64 : ℝ) • (ayp.coordinate 0).toContinuousAffineMap) hU).congr
    intro x _
    change 1 / 64 * x.1.1 = x.1.1 / 64
    ring
  have hpair : k7 (fun x : ayp.Ambient =>
      (x.1.2, x.1.1 / 64)) U := (jU 1).prod_mk hr
  have aq5 := rFV
    (L := (16 : ℝ)) (d := 1) (by norm_num) (by norm_num) (by norm_num)
  let f : ayp.Ambient → ℝ × ℝ := fun x =>
    cFo 16 (by norm_num) ((x.1.2 : Circle), x.1.1 / 64)
  have hf : k7 f U :=
    (aq5.comp hpair).mono hU (fun x hx => ⟨hx, mem_univ _, niS hx⟩)
  have acI9 : k7 (fun x => (f x).2 / 64) U := by
    let a := (1 / 64 : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
    apply (((adV a isOpen_univ).comp hf).mono hU
      (fun _ hx => ⟨hx, mem_univ _⟩)).congr
    intro x _
    change 1 / 64 * (f x).2 = (f x).2 / 64
    ring
  let g : ayp.Ambient → ℝ × ℝ := fun x =>
    cFo 16 (by norm_num) ((x.2 : Circle), (f x).2 / 64)
  have hg : k7 g U :=
    (aq5.comp ((jU 2).prod_mk acI9)).mono hU
      (fun x hx => ⟨hx, mem_univ _, rFT hx (x.1.2 : Circle)⟩)
  have acJa : k7 (fun x => 4096 * (g x).2) U := by
    let a := (4096 : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
    exact ((adV a isOpen_univ).comp hg).mono hU
      (fun _ hx => ⟨hx, mem_univ _⟩)
  have acJb : k7 (fun x => (f x).1) U :=
    ((adV
      (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap isOpen_univ).comp hf).mono hU
      (fun _ hx => ⟨hx, mem_univ _⟩)
  have acJc : k7 (fun x => (g x).1) U :=
    ((adV
      (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap isOpen_univ).comp hg).mono hU
      (fun _ hx => ⟨hx, mem_univ _⟩)
  exact (acJa.prod_mk acJb).prod_mk acJc
end kt4
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits HomologicalComplex
open Poincare.Topology
open scoped Simplicial
universe u v
namespace PoincareMT.aY.a3x
variable {X : Type u} [Qc X]
theorem mHV {I : Type v} (U : I → Set X) (n : ℕ) :
    Projective ((bYM U).X n) := by
  classical
  have hli : LinearIndependent ℤ (fun s : C(anC n, X) =>
      ako s (ULift.up 1)) := by
    apply LinearIndependent.of_comp (aCU X n).toLinearMap
    change LinearIndependent ℤ (fun s : C(anC n, X) =>
      aCU X n (ako s (ULift.up 1)))
    have he : (fun s : C(anC n, X) =>
        aCU X n (ako s (ULift.up 1))) =
        (fun s => Finsupp.single s (ULift.up 1 : ULift.{u} ℤ)) :=
      funext (fun s => b7J s (ULift.up 1))
    rw [he]
    exact (Finsupp.linearIndependent_single_of_ne_zero (R := ℤ)
        (v := fun _ : C(anC n, X) => (ULift.up 1 : ULift.{u} ℤ))
        (fun _ h => by have := congrArg ULift.down h; exact one_ne_zero this))
  exact ModuleCat.projective_of_free
    (Module.Basis.span (hli.comp Subtype.val Subtype.val_injective))
abbrev dgt : ModuleCat.{u} ℤ ⥤ ModuleCat.{u} (ZMod 2) :=
  ModuleCat.extendScalars (Int.castRingHom (ZMod 2))
instance afyg : (dgt.{u}).Additive := by
  constructor
  intro M N f g
  apply ModuleCat.ExtendScalars.hom_ext
  intro m
  change (ModuleCat.extendScalars (Int.castRingHom (ZMod 2))).map (f + g) _ =
    (ModuleCat.extendScalars (Int.castRingHom (ZMod 2))).map f _ +
    (ModuleCat.extendScalars (Int.castRingHom (ZMod 2))).map g _
  simp only [ModuleCat.ExtendScalars.map_tmul]
  let : Module ℤ (ZMod 2) := Module.compHom (ZMod 2) (Int.castRingHom (ZMod 2))
  exact TensorProduct.tmul_add _ _ _
abbrev c4I := (dgt.{u}).mapHomologicalComplex (ComplexShape.down ℕ)
def fto (A B : Set X) :
    ShortComplex (ChainComplex (ModuleCat.{u} (ZMod 2)) ℕ) :=
  (dgs A B).map c4I
theorem aazD (A B : Set X) :
    (fto A B).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  let := mHV (aPl A B) n
  have hS := (HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp
    (dH5 A B) n
  let : Projective ((dgs A B).map
      (HomologicalComplex.eval _ _ n)).X₃ := mHV _ n
  exact (hS.splittingOfProjective.map dgt).shortExact
theorem aazB (A B : Set X)
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = Set.univ) :
    QuasiIso (c4I.map
      (a8l (aPl A B))) := by
  let := mHV (aPl A B)
  let : ∀ n, Projective ((zY X).X n) := fun n =>
    eB3.iOb
      (TopCat.toSSet.obj (TopCat.of X)) n
  obtain ⟨e, he⟩ := (ChainComplex.quasiIso_iff_of_projective
    (a8l (aPl A B))).mp
      (ftq A B hA hB hcover)
  rw [← he]
  exact (dgt.mapHomotopyEquiv e).quasiIso_hom
abbrev coefficient : ModuleCat.{u} (ZMod 2) :=
  ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2))
abbrev chains (Y : Type u) [Qc Y] :
    ChainComplex (ModuleCat.{u} (ZMod 2)) ℕ :=
  (TopCat.toSSet.obj (TopCat.of Y)).chainComplex coefficient.{u}
def gRT (Y : Type u) [Qc Y] :
    chains Y ≅ c4I.obj (zY Y) :=
  (((SSet.chainComplexFunctor (ModuleCat.{u} (ZMod 2))).mapIso
    eB3.kdT).app
      (TopCat.toSSet.obj (TopCat.of Y))).symm ≪≫
    eB3.iOc dgt
      (TopCat.toSSet.obj (TopCat.of Y)) akY
theorem aazS {S T : SSet.{u}} (f : S ⟶ T) :
    SSet.chainComplexMap f (dgt.obj akY) ≫
      (eB3.iOc dgt T akY).hom =
    (eB3.iOc dgt S akY).hom ≫
      c4I.map (SSet.chainComplexMap f akY) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply SSet.chainComplex_hom_ext
  intro x
  change S.ιChainComplex x ≫ (SSet.chainComplexMap f _).f n ≫
    sigmaComparison dgt (fun _ : T _⦋n⦌ => akY) =
    S.ιChainComplex x ≫ sigmaComparison dgt
      (fun _ : S _⦋n⦌ => akY) ≫
        dgt.map ((SSet.chainComplexMap f akY).f n)
  rw [SSet.ι_chainComplexMap_f_assoc]
  change Sigma.ι (fun _ : T _⦋n⦌ => dgt.obj akY) _ ≫
    sigmaComparison dgt _ =
    Sigma.ι (fun _ : S _⦋n⦌ => dgt.obj akY) _ ≫
      sigmaComparison dgt _ ≫ _
  simp only [ι_comp_sigmaComparison, ι_comp_sigmaComparison_assoc, ← Functor.map_comp]
  congr 1
  change T.ιChainComplex _ = S.ιChainComplex x ≫
    (SSet.chainComplexMap f akY).f n
  rw [SSet.ι_chainComplexMap_f]
abbrev f6N {Y Z : Type u} [Qc Y] [Qc Z]
    (f : C(Y, Z)) : chains Y ⟶ chains Z :=
  SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) coefficient
@[reassoc]
theorem aazA {Y Z : Type u} [Qc Y] [Qc Z]
    (f : C(Y, Z)) :
    f6N f ≫ (gRT Z).hom =
      (gRT Y).hom ≫ c4I.map (aju.map (TopCat.ofHom f)) := by
  let t := ((SSet.chainComplexFunctor (ModuleCat.{u} (ZMod 2))).mapIso
    eB3.kdT).inv
  have ht := t.naturality (TopCat.toSSet.map (TopCat.ofHom f))
  dsimp only [gRT, Iso.trans_hom, Iso.symm_hom]
  rw [Category.assoc]
  change f6N f ≫ t.app _ ≫ _ = t.app _ ≫ _ ≫ _
  rw [← Category.assoc, ht, Category.assoc, aazS]
  rfl
end PoincareMT.aY.a3x
end
end
section
open Set Geometry Filter Module
open scoped Topology
namespace Geometry.SimplicialComplex
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
theorem qVU
    (P T : SimplicialComplex ℝ V3) (hP : P.faces.Finite) (hT : T.faces.Finite)
    (hPc : ∀ a ∈ P.faces, a.card ≤ 3) (hTc : ∀ t ∈ T.faces, t.card ≤ 3)
    {a t : Finset V3} (ha : a ∈ P.faces) (ht : t ∈ T.faces) (ht3 : t.card = 3)
    {w : V3} (hwa : w ∈ intrinsicInterior ℝ (convexHull ℝ (a : Set V3)))
    (hwt : w ∈ intrinsicInterior ℝ (convexHull ℝ (t : Set V3)))
    (hspan : affineSpan ℝ ((a : Set V3) ∪ (t : Set V3)) = ⊤)
    (aj9 : ∃ d q : Set V3, c8 (Fin 2 → ℝ) d q ∧ d ⊆ P.space ∧
      w ∈ d \ q ∧ IsOpen ((Subtype.val : P.space → V3) ⁻¹' (d \ q)))
    {O : Set V3} (hO : IsOpen O) (hwO : w ∈ O) :
    ∃ B : Qa V3 C3,
      w ∈ B.source ∧ B.source ⊆ O ∧ B w = 0 ∧
      k7 B B.source ∧
      k7 B.symm B.target ∧
      (∀ x ∈ B.source, x ∈ P.space ↔ (B x).2 = 0) ∧
      ∀ x ∈ B.source, x ∈ T.space ↔ (B x).1.1 = 0 := by
  classical
  let V := affineSpan ℝ (t : Set V3)
  have ds6 : finrank ℝ V.direction = 2 := T.bzb ht ht3
  have hwV : w ∈ V := convexHull_subset_affineSpan _ (intrinsicInterior_subset hwt)
  have eBA : V ≠ ⊤ := by
    intro hh
    rw [hh,AffineSubspace.direction_top,finrank_top] at ds6
    norm_num at ds6
  obtain ⟨A,_,hAV⟩ := V.f5Z (by simp) ds6 ⟨w,hwV⟩
  have hAz : A w = 0 := (hAV w).mpr hwV
  have hnonzero : ∃ v ∈ a, A v ≠ 0 := V.kcb
    eBA A hAV (subset_affineSpan ℝ _) hspan
  obtain ⟨u,v,hu,hv,hint,acP⟩ := P.kfm
    hP hPc ha hwa A hAz hnonzero aj9
  have hsign := Set.qMI a A hwa hAz hnonzero
  have hneg : w ∈ closure (P.space ∩ {x | A x < 0}) :=
    closure_mono (inter_subset_inter_left _ (P.convexHull_subset_space ha)) hsign.1
  have hpos : w ∈ closure (P.space ∩ {x | 0 < A x}) :=
    closure_mono (inter_subset_inter_left _ (P.convexHull_subset_space ha)) hsign.2
  obtain ⟨U,hU,hwU,hTU⟩ := T.fta hT hTc ht ht3 hwt
  obtain ⟨J,hJ,_,hPJ⟩ := (P.adC hP).bYC
  have hwP := P.convexHull_subset_space ha (intrinsicInterior_subset hwa)
  obtain ⟨K,L,hK,_,_,hLK,_,hLP,_,_,hwL,hwK,hLc,_⟩ :=
    J.qQz P hJ hP (hPJ.trans interior_subset) hPc hwP (hPJ hwP)
  obtain ⟨d,q,hd,hdP,hwd,hopen⟩ := aj9
  have mHA : IsOpen ((Subtype.val : L.space → V3) ⁻¹' (d \ q)) := by
    obtain ⟨W,hW,eZa⟩ := isOpen_induced_iff.mp hopen
    apply isOpen_induced_iff.mpr
    refine ⟨W,hW,?_⟩
    ext x
    exact Set.ext_iff.mp eZa ⟨x,hLP.subset x.property⟩
  obtain ⟨B,hwB,hBO,hBw,hB,hBi,hBP,hBA,_⟩ :=
    K.qQt L hK hLK hLc hwL hwK hd
      (hdP.trans hLP.symm.subset) hwd mHA A hu hv hint.subset
      (by simpa only [hLP] using acP)
      (by simpa only [hLP] using hneg) (by simpa only [hLP] using hpos)
      (hO.inter hU) ⟨hwO,hwU⟩
  refine ⟨B,hwB,fun x hx => (hBO hx).1,hBw,hB,hBi,?_,?_⟩
  · simpa only [hLP] using hBP
  · intro x hx
    have hTx : x ∈ T.space ↔ x ∈ V :=
      ⟨fun h => (hTU.subset ⟨h,(hBO hx).2⟩).1,
        fun h => (hTU.symm.subset ⟨h,(hBO hx).2⟩).1⟩
    exact hTx.trans ((hAV x).symm.trans (hBA x hx))
private noncomputable def aaOR : C3 ≃ᴬ[ℝ] C3 :=
  let L : C3 ≃ₗ[ℝ] C3 :=
    { toFun := fun z => ((z.2,z.1.2),z.1.1)
      invFun := fun z => ((z.2,z.1.2),z.1.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  L.toContinuousLinearEquiv.toContinuousAffineEquiv
theorem mLy
    {E : Type*} [Qb E] [Qd ℝ E] [FiniteDimensional ℝ E]
    (B : Qa E C3) {w : E} (hwB : w ∈ B.source) (hBw : B w = 0)
    (hB : k7 B B.source)
    (hBi : k7 B.symm B.target)
    {S T : Set E}
    (hS : ∀ x ∈ B.source, x ∈ S ↔ (B x).2 = 0)
    (hT : ∀ x ∈ B.source, x ∈ T ↔ (B x).1.1 = 0) :
    ∃ C : Qa E C3,
      C.source = B.source ∧ w ∈ C.source ∧ C w = 0 ∧
      k7 C C.source ∧ k7 C.symm C.target ∧
      (∀ x ∈ C.source, x ∈ T ↔ (C x).2 = 0) ∧
      ∀ x ∈ C.source, x ∈ S ↔ (C x).1.1 = 0 := by
  let A := aaOR
  let C := B.trans A.toHomeomorph.toOpenPartialHomeomorph
  have hCs : C.source = B.source := by
    change B.source ∩ B ⁻¹' univ = B.source
    simp
  refine ⟨C,hCs,hCs.symm ▸ hwB,?_,?_,?_,?_,?_⟩
  · change A (B w) = 0
    rw [hBw]
    rfl
  · exact (adV A.toContinuousAffineMap isOpen_univ).comp hB
  · exact hBi.comp (adV A.symm.toContinuousAffineMap isOpen_univ)
  · intro x hx
    exact hT x (hCs.subset hx)
  · intro x hx
    exact hS x (hCs.subset hx)
theorem aaOG
    (P T : SimplicialComplex ℝ V3) (hP : P.faces.Finite) (hT : T.faces.Finite)
    (hPc : ∀ a ∈ P.faces, a.card ≤ 3) (hTc : ∀ t ∈ T.faces, t.card ≤ 3)
    {Z : Set V3} (hZ : Disjoint Z T.space)
    (arx : ∀ a ∈ P.faces, convexHull ℝ (a : Set V3) ⊆ Z ∨
      ∀ t ∈ T.faces, affineSpan ℝ ((a : Set V3) ∪ (t : Set V3)) = ⊤ ∨
        Disjoint (intrinsicInterior ℝ (convexHull ℝ (a : Set V3)))
          (convexHull ℝ (t : Set V3)))
    {w : V3} (hw : w ∈ P.space ∩ T.space)
    (aaOS : ∃ d q : Set V3, c8 (Fin 2 → ℝ) d q ∧ d ⊆ P.space ∧
      w ∈ d \ q ∧ IsOpen ((Subtype.val : P.space → V3) ⁻¹' (d \ q)))
    (mLu : ∃ d q : Set V3, c8 (Fin 2 → ℝ) d q ∧ d ⊆ T.space ∧
      w ∈ d \ q ∧ IsOpen ((Subtype.val : T.space → V3) ⁻¹' (d \ q)))
    {O : Set V3} (hO : IsOpen O) (hwO : w ∈ O) :
    ∃ B : Qa V3 C3,
      w ∈ B.source ∧ B.source ⊆ O ∧ B w = 0 ∧
      k7 B B.source ∧
      k7 B.symm B.target ∧
      (∀ x ∈ B.source, x ∈ P.space ↔ (B x).2 = 0) ∧
      ∀ x ∈ B.source, x ∈ T.space ↔ (B x).1.1 = 0 := by
  obtain ⟨a,ha,hwa⟩ := P.aYl hP hw.1
  obtain ⟨t,ht,hwt⟩ := T.aYl hT hw.2
  have hspan : affineSpan ℝ ((a : Set V3) ∪ (t : Set V3)) = ⊤ := by
    rcases arx a ha with hp | hp
    · exact False.elim (disjoint_left.mp hZ (hp (intrinsicInterior_subset hwa)) hw.2)
    rcases hp t ht with hp | hd
    · exact hp
    · exact False.elim (disjoint_left.mp hd hwa (intrinsicInterior_subset hwt))
  have aGy : a.card = 3 ∨ t.card = 3 := by
    by_contra hn
    have hac : a.card ≤ 2 := by have := hPc a ha; omega
    have htc : t.card ≤ 2 := by have := hTc t ht; omega
    have hjoin : affineSpan ℝ (a : Set V3) ⊔ affineSpan ℝ (t : Set V3) = ⊤ := by
      rw [←AffineSubspace.span_union]
      exact hspan
    have hrank := (affineSpan ℝ (a : Set V3)).f5w
      (affineSpan ℝ (t : Set V3))
      (convexHull_subset_affineSpan _ (intrinsicInterior_subset hwa))
      (convexHull_subset_affineSpan _ (intrinsicInterior_subset hwt)) hjoin
    have ha1 := cUY (P.nonempty_of_mem_faces ha) (d:=1) hac
    have ht1 := cUY (T.nonempty_of_mem_faces ht) (d:=1) htc
    have hdim : finrank ℝ V3 = 3 := by simp
    omega
  rcases aGy with ha3 | ht3
  · obtain ⟨B,hwB,hBO,hBw,hB,hBi,hBT,hBP⟩ :=
      T.qVU P hT hP hTc hPc ht ha ha3 hwt hwa
        (by simpa only [union_comm] using hspan) mLu hO hwO
    obtain ⟨C,hCs,hwC,hCw,hC,hCi,hCP,hCT⟩ :=
      mLy B hwB hBw hB hBi hBT hBP
    exact ⟨C,hwC,hCs.subset.trans hBO,hCw,hC,hCi,hCP,hCT⟩
  · exact P.qVU T hP hT hPc hTc ha ht ht3
      hwa hwt hspan aaOS hO hwO
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem qRy
    {X κ : Type*} [Qc X]
    (Q : Qa X V3) (J Z : Set V3) (S : κ → Set X) :
    (Q '' ((⋃ i, S i) ∩ Q.source) ∩ J) ∩ Z =
      ⋃ i, (Q '' (S i ∩ Q.source) ∩ J) ∩ Z := by
  simp only [iUnion_inter,image_iUnion]
theorem aaCh
    {X ι κ : Type*} [TopologicalSpace X] [T2Space X] [Finite κ] [DecidableEq κ]
    {e : ι → OpenPartialHomeomorph X V3}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j)) (j : κ)
    (Q : OpenPartialHomeomorph X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (J : SimplicialComplex ℝ V3) (hJ : J.faces.Finite) (hJQ : J.space ⊆ Q.target)
    (A : V3 →ᴬ[ℝ] ℝ) (t : ℝ)
    (hpres : asa
      ((Q '' ((⋃ i, S i) ∩ Q.source) ∩ J.space) ∩ {x | A x = t}))
    {n : ℕ} (L : Polygon V3 (n + 3))
    (hi : Function.Injective L) (he : L.vH)
    (hLS : L.boundary ℝ ⊆ (Q '' (S j ∩ Q.source) ∩ J.space) ∩ {x | A x = t})
    (awd : IsCompact (((Q '' ((⋃ i, S i) ∩ Q.source) ∩ J.space) ∩ {x | A x = t}) \ L.boundary ℝ))
    (N : Bool → Set X) (sN : ∀ b, oG e (N b))
    (hNd : Disjoint (N true) (N false))
    (hNS : ∀ b i, i ≠ j → Disjoint (N b) (S i))
    (blA : (N true ∪ N false) ∩ Q.symm '' (Q.target ∩ {x | A x = t}) =
      (S j ∩ Q.symm '' (Q.target ∩ {x | A x = t})) \ Q.symm '' L.boundary ℝ) :
    ∀ b, let S' := Function.update S j (N b)
      asa
        ((Q '' ((⋃ i, S' i) ∩ Q.source) ∩ J.space) ∩ {x | A x = t}) ∧
      Nat.card (ConnectedComponents ↥((Q '' ((⋃ i, S' i) ∩ Q.source) ∩ J.space) ∩ {x | A x = t})) <
        Nat.card (ConnectedComponents ↥((Q '' ((⋃ i, S i) ∩ Q.source) ∩ J.space) ∩ {x | A x = t})) ∧
      ((Q '' ((⋃ i, S' i) ∩ Q.source) ∩ J.space) ∩ {x | A x = t}) ⊆
        ((Q '' ((⋃ i, S i) ∩ Q.source) ∩ J.space) ∩ {x | A x = t}) := by
  let slice (T : Set X) := (Q '' (T ∩ Q.source) ∩ J.space) ∩ {x | A x = t}
  have hclosed {T : Set X} (sT : oG e T) : IsClosed (slice T) := by
    obtain ⟨P,hP,hPs,_,_⟩ := sT.dHM Q hQ J hJ hJQ
    change IsClosed ((Q '' (T ∩ Q.source) ∩ J.space) ∩ {x | A x = t})
    rw [← hPs]
    exact (P.adC hP).isClosed.inter (isClosed_eq A.continuous continuous_const)
  have hmem {T : Set X} {x : V3} (hx : x ∈ slice T) : Q.symm x ∈ T := by
    obtain ⟨y,hy,hyx⟩ := hx.1.1
    rw [← hyx,Q.left_inv hy.2]
    exact hy.1
  have hsep {T U : Set X} (hTU : Disjoint T U) : Disjoint (slice T) (slice U) :=
    disjoint_left.mpr (fun _ hx hy => disjoint_left.mp hTU (hmem hx) (hmem hy))
  have oL : slice (⋃ i, S i) = ⋃ i, slice (S i) :=
    qRy Q J.space {x | A x = t} S
  have ftz : slice (N true) ∪ slice (N false) = slice (S j) \ L.boundary ℝ :=
    aaCi Q hJQ
      (fun _ hx => hJQ (hLS hx).1.2) A t N blA
  have f4j : IsCompact (slice (⋃ i, S i) \ L.boundary ℝ) := awd
  rw [oL] at f4j
  have aKZ := qRp (fun i => slice (S i))
    (fun i => hclosed (sS i)) (fun i k hik => hsep (hdis hik)) j
    (oL ▸ hpres) L hi he hLS f4j
    (fun b => slice (N b)) (fun b => hclosed (sN b)) (hsep hNd)
    (fun b i hij => hsep (hNS b i hij)) ftz
  intro b
  have bCc : slice (⋃ i, Function.update S j (N b) i) =
      ⋃ i, Function.update (fun i => slice (S i)) j (slice (N b)) i := by
    rw [show slice (⋃ i, Function.update S j (N b) i) =
      ⋃ i, slice (Function.update S j (N b) i) from
      qRy Q J.space {x | A x = t} (Function.update S j (N b))]
    congr 1
    funext i
    by_cases hij : i = j
    · subst i
      simp only [Function.update_self]
    · simp only [Function.update_of_ne hij]
  change asa (slice (⋃ i, Function.update S j (N b) i)) ∧
    Nat.card (ConnectedComponents (slice (⋃ i, Function.update S j (N b) i))) <
      Nat.card (ConnectedComponents (slice (⋃ i, S i))) ∧
    slice (⋃ i, Function.update S j (N b) i) ⊆ slice (⋃ i, S i)
  rw [bCc,oL]
  refine ⟨(aKZ b).1,(aKZ b).2,?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  by_cases hij : i = j
  · subst i
    simp only [Function.update_self] at hi
    apply mem_iUnion_of_mem j
    apply (ftz.subset ?_).1
    cases b
    · exact Or.inr hi
    · exact Or.inl hi
  · exact mem_iUnion_of_mem i (by simpa only [Function.update_of_ne hij] using hi)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
theorem aaC1
    {X : Type*} [Qc X] {S T F G : Set X}
    (Q : Qa X V3) (hFQ : F ⊆ Q.source)
    (hG : IsOpen G) (hTG : T ∩ F ⊆ G)
    (hagree : ∀ x ∈ G, x ∈ T ↔ x ∈ S)
    (mD : ∀ w ∈ Q '' (S ∩ F), ∀ O : Set V3, IsOpen O → w ∈ O →
      ∃ B : Qa V3 C3,
        w ∈ B.source ∧ B.source ⊆ O ∩ Q.target ∧ B w = 0 ∧
        k7 B B.source ∧ k7 B.symm B.target ∧
        (∀ x ∈ B.source, Q.symm x ∈ S ↔ (B x).2 = 0) ∧
        ∀ x ∈ B.source, Q.symm x ∈ F ↔ (B x).1.1 = 0) :
    ∀ w ∈ Q '' (T ∩ F), ∀ O : Set V3, IsOpen O → w ∈ O →
      ∃ B : Qa V3 C3,
        w ∈ B.source ∧ B.source ⊆ O ∩ Q.target ∧ B w = 0 ∧
        k7 B B.source ∧ k7 B.symm B.target ∧
        (∀ x ∈ B.source, Q.symm x ∈ T ↔ (B x).2 = 0) ∧
        ∀ x ∈ B.source, Q.symm x ∈ F ↔ (B x).1.1 = 0 := by
  intro w hw O hO hwO
  obtain ⟨y,hy,rfl⟩ := hw
  have hyQ := hFQ hy.2
  have hyG := hTG hy
  have hyS : y ∈ S := (hagree y hyG).mp hy.1
  let V := O ∩ (Q.target ∩ Q.symm ⁻¹' G)
  have hV : IsOpen V := hO.inter (Q.symm.isOpen_inter_preimage hG)
  have hyV : Q y ∈ V := ⟨hwO,Q.map_source hyQ,by
    change Q.symm (Q y) ∈ G
    rwa [Q.left_inv hyQ]⟩
  obtain ⟨B,hyB,hBV,hB0,hB,hBi,hBS,hBF⟩ :=
    mD (Q y) ⟨y,⟨hyS,hy.2⟩,rfl⟩ V hV hyV
  refine ⟨B,hyB,(fun x hx => ⟨(hBV hx).1.1,(hBV hx).2⟩),hB0,hB,hBi,?_,hBF⟩
  intro x hx
  exact (hagree _ (hBV hx).1.2.2).trans (hBS x hx)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aaBK
    {X ι κ : Type*} [TopologicalSpace X] [T2Space X] [Finite κ] [DecidableEq κ]
    {e : ι → OpenPartialHomeomorph X V3}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j)) (j : κ)
    (Q : OpenPartialHomeomorph X V3) {F : Set X} (hF : IsClosed F)
    (hFQ : F ⊆ Q.source)
    (hpres : asa (Q '' ((⋃ i, S i) ∩ F)))
    {n : ℕ} (L : Polygon V3 (n + 3))
    (hi : Function.Injective L) (he : L.vH)
    (hLS : L.boundary ℝ ⊆ Q '' (S j ∩ F))
    (awd : IsCompact ((Q '' ((⋃ i, S i) ∩ F)) \ L.boundary ℝ))
    (N : Bool → Set X) (sN : ∀ b, oG e (N b))
    (hNd : Disjoint (N true) (N false))
    (hNS : ∀ b i, i ≠ j → Disjoint (N b) (S i))
    (blA : (N true ∪ N false) ∩ F = (S j ∩ F) \ Q.symm '' L.boundary ℝ) :
    ∀ b, let S' := Function.update S j (N b)
      asa (Q '' ((⋃ i, S' i) ∩ F)) ∧
      Nat.card (ConnectedComponents ↥(Q '' ((⋃ i, S' i) ∩ F))) <
        Nat.card (ConnectedComponents ↥(Q '' ((⋃ i, S i) ∩ F))) ∧
      (⋃ i, S' i) ∩ F ⊆ (⋃ i, S i) ∩ F := by
  let contact (T : Set X) := Q '' (T ∩ F)
  have hclosed {T : Set X} (sT : oG e T) : IsClosed (contact T) :=
    ((sT.isCompact.inter_right hF).image_of_continuousOn
      (Q.continuousOn.mono (inter_subset_right.trans hFQ))).isClosed
  have hmem {T : Set X} {x : V3} (hx : x ∈ contact T) : Q.symm x ∈ T ∩ F := by
    obtain ⟨y,hy,rfl⟩ := hx
    rwa [Q.left_inv (hFQ hy.2)]
  have hsep {T U : Set X} (hTU : Disjoint T U) : Disjoint (contact T) (contact U) :=
    disjoint_left.mpr (fun _ hx hy => disjoint_left.mp hTU (hmem hx).1 (hmem hy).1)
  have oL : contact (⋃ i, S i) = ⋃ i, contact (S i) := by
    simp only [contact,iUnion_inter,image_iUnion]
  have hLQ : L.boundary ℝ ⊆ Q.target := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := hLS hx
    exact Q.map_source (hFQ hy.2)
  have ftz : contact (N true) ∪ contact (N false) = contact (S j) \ L.boundary ℝ := by
    ext x
    constructor
    · intro hx
      have hxF : Q.symm x ∈ F := by
        rcases hx with hx | hx
        · exact (hmem hx).2
        · exact (hmem hx).2
      have hxN : Q.symm x ∈ N true ∪ N false := by
        rcases hx with hx | hx
        · exact Or.inl (hmem hx).1
        · exact Or.inr (hmem hx).1
      have hh := blA.subset ⟨hxN,hxF⟩
      have hxQ : x ∈ Q.target := by
        rcases hx with hx | hx <;> obtain ⟨y,hy,rfl⟩ := hx <;>
          exact Q.map_source (hFQ hy.2)
      exact ⟨⟨Q.symm x,hh.1,Q.right_inv hxQ⟩,
        fun hxL => hh.2 (mem_image_of_mem Q.symm hxL)⟩
    · rintro ⟨hx,hxL⟩
      have hxF := hmem hx
      have hxnot : Q.symm x ∉ Q.symm '' L.boundary ℝ := by
        rintro ⟨z,hz,hzx⟩
        have hxQ : x ∈ Q.target := by
          obtain ⟨y,hy,rfl⟩ := hx
          exact Q.map_source (hFQ hy.2)
        exact hxL ((Q.symm.injOn (hLQ hz) hxQ hzx) ▸ hz)
      have hh := blA.symm.subset ⟨hxF,hxnot⟩
      obtain ⟨y,hy,hyx⟩ := hx
      rcases hh.1 with hn | hn
      · exact Or.inl ⟨y,⟨by simpa only [←hyx,Q.left_inv (hFQ hy.2)] using hn,hy.2⟩,hyx⟩
      · exact Or.inr ⟨y,⟨by simpa only [←hyx,Q.left_inv (hFQ hy.2)] using hn,hy.2⟩,hyx⟩
  have f4j : IsCompact ((⋃ i, contact (S i)) \ L.boundary ℝ) := oL ▸ awd
  have aKZ := qRp (fun i => contact (S i))
    (fun i => hclosed (sS i)) (fun i k hik => hsep (hdis hik)) j (oL ▸ hpres)
    L hi he hLS f4j (fun b => contact (N b)) (fun b => hclosed (sN b))
    (hsep hNd) (fun b i hij => hsep (hNS b i hij)) ftz
  intro b
  have bCc : contact (⋃ i, Function.update S j (N b) i) =
      ⋃ i, Function.update (fun i => contact (S i)) j (contact (N b)) i := by
    simp only [contact,iUnion_inter,image_iUnion]
    congr 1
    funext i
    by_cases hij : i = j
    · subst i
      simp only [Function.update_self]
    · simp only [Function.update_of_ne hij]
  refine ⟨?_,?_,?_⟩
  · change asa (contact (⋃ i, Function.update S j (N b) i))
    rw [bCc]
    exact (aKZ b).1
  · change Nat.card (ConnectedComponents ↥(contact (⋃ i, Function.update S j (N b) i))) <
      Nat.card (ConnectedComponents ↥(contact (⋃ i, S i)))
    rw [bCc,oL]
    exact (aKZ b).2
  · rintro x ⟨hx,hxF⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    refine ⟨?_,hxF⟩
    by_cases hij : i = j
    · subst i
      simp only [Function.update_self] at hi
      apply mem_iUnion_of_mem j
      apply (blA.subset ⟨?_,hxF⟩).1.1
      cases b
      · exact Or.inr hi
      · exact Or.inl hi
    · exact mem_iUnion_of_mem i (by simpa only [Function.update_of_ne hij] using hi)
end PoincareMT.aY
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  {K L : SimplicialComplex ℝ E} [Fintype K.faces] [Fintype L.faces]
  {T : cwo K L}
local notation "I" => Icc (0 : ℝ) 1
local notation "V3" => (Fin 3 → ℝ)
theorem cLH.aaXd (P : cLH T)
    (hLK : L ≤ K) (aIs : ∀ u ∈ L.faces, u.card ≤ 3)
    (kL : ∀ u ∈ K.faces, (∀ p ∈ u, p ∈ L.vertices) → u ∈ L.faces)
    {p : E} (hp : p ∈ L.vertices) (B : cD2 K L p) :
    let W := (L.m6 {p}).space
    ∃ H : (W ×ˢ I : Set (E × ℝ)) ≃ₜ (K.m6 {p}).space,
      H.f8 ∧
      (∀ (x : E) (hx : x ∈ W), (H ⟨(x, 0), ⟨hx, le_rfl, zero_le_one⟩⟩ : E) = x) ∧
      (∀ x : (W ×ˢ I : Set (E × ℝ)), (H x : E) ∈ L.space ↔ (x : E × ℝ).2 = 0) ∧
      (∀ s ∈ L.faces, s.card = 2 → ∀ hps : p ∈ s,
        ∀ (x : E × ℝ) (hx : x ∈ (L.m6 s).space ×ˢ I),
          (H ⟨x, ⟨zV (L.a04
            (Finset.singleton_subset_iff.mpr hps)) hx.1, hx.2⟩⟩ : E) = P.map s x) := by
  classical
  let N := (K.m6 {p}).space
  let W := (L.m6 {p}).space
  let Q := ((K.m6 {p}).link p).space
  let q := Q ∩ W
  obtain ⟨hQ, hW⟩ := B.qMY
  let a : V3 ≃L[ℝ] ((ℝ × ℝ) × ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
  have hN : c8 ((ℝ × ℝ) × ℝ) N (Q ∪ W) := B.ball.blH a
  have hout : ((Q ∪ W) \ W).Nonempty := by
    obtain ⟨_, C, _, _, hne, G, _, hGb⟩ := hQ
    obtain ⟨y, hy⟩ := hne
    let z := G.symm ⟨y, interior_subset hy⟩
    refine ⟨z, Or.inl z.property, ?_⟩
    intro hzW
    have hzq : (z : E) ∈ q := ⟨z.property, hzW⟩
    have cW := (hGb z).mp hzq
    have hval : (G z : ℝ × ℝ) = y := congrArg Subtype.val (G.apply_symm_apply _)
    rw [hval] at cW
    exact cW.2 hy
  obtain ⟨f, hf, hi, hins, hzero, kS, aas⟩ :=
    P.f7X hLK aIs kL hp
  obtain ⟨H, hH, hH0, eg4, hHb, _⟩ :=
    hN.fuq hW subset_union_right hout f hf hi
      (fun x hx => Or.inl (hins hx)) hzero kS
  refine ⟨H, hH, hH0, ?_, ?_⟩
  · intro x
    have hNW := K.aQO L hLK {p}
    have hmem : (H x : E) ∈ L.space ↔ (H x : E) ∈ W := by
      constructor
      · exact fun h => hNW.subset ⟨(H x).property, h⟩
      · exact fun h => (hNW.symm.subset h).2
    exact hmem.trans (hHb x)
  · intro s hs hc hps x hx
    have hxQ : x.1 ∈ Q := K.mNn L hLK hp hc hps
      (zV (K.bG0 L hLK s) hx.1)
    have hxW : x.1 ∈ W := zV
      (L.a04 (Finset.singleton_subset_iff.mpr hps)) hx.1
    exact (eg4 x ⟨⟨hxQ, hxW⟩, hx.2⟩).trans (aas s hs hc hps x hx)
end Geometry.SimplicialComplex
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
theorem ab1n {E : Type*}
    [Qb E] [Qd ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 3)
    {Q : Set (ℝ × ℝ)} {S V : Set E} {f : (ℝ × ℝ) → E}
    (hf : fF f Q) (hinj : InjOn f Q)
    (hf0 : f 0 = 0) (h0Q : (0 : ℝ × ℝ) ∈ interior Q)
    (hV : IsOpen V) (h0V : (0 : E) ∈ V)
    (kL : S ∩ V = (f '' Q) ∩ V) :
    ∃ H : Qa E ((ℝ × ℝ) × ℝ),
      (0 : E) ∈ H.source ∧ H.source ⊆ V ∧
      H.target = interior (alF.box 1) ∧
      k7 H H.source ∧
      k7 H.symm H.target ∧ H 0 = 0 ∧
      ∀ x ∈ H.source, x ∈ S ↔ (H x).2 = 0 := by
  classical
  obtain ⟨K, hK, hKQ, hfK⟩ := hf
  obtain ⟨L, hL, hLK, h0L⟩ := K.e1E hK {0}
    (by simpa only [Finset.coe_singleton, singleton_subset_iff, hKQ]
        using interior_subset h0Q)
  have hLQ : L.space = Q := hLK.aaN.trans hKQ
  have ndj : (0 : ℝ × ℝ) ∈ L.vertices := h0L (by simp)
  have hfL : L.n9 f := hLK.a50 hfK
  have bjP : InjOn f L.space := hinj.mono hLQ.subset
  have hsource := L.f8D hL ndj
    (hLQ.symm ▸ h0Q) (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  obtain ⟨n, P, hPi, hPe, hPb⟩ := hsource.bIv
  have bc1 : (L.link 0).space ⊆ L.space :=
    SimplicialComplex.zV (fun _ hs => hs.1)
  have hPQ : P.boundary ℝ ⊆ Q := hPb.subset.trans (bc1.trans hLQ.subset)
  obtain ⟨m, P0, fxz, m3V, m3W⟩ :=
    P.brO hPe hPi
      ⟨L, hL, hLQ, hfL⟩ hPQ (hinj.mono hPQ)
  let M := hfL.afc bjP
  have hM : M.faces.Finite := hfL.apx bjP hL
  have hMs : M.space = f '' Q := by rw [hfL.akX, hLQ]
  have h0M : (0 : E) ∈ M.vertices := by
    rw [hfL.aTS]
    exact ⟨0, ndj, hf0⟩
  have cVc : (M.link 0).space = f '' (L.link 0).space := by
    simpa only [hf0] using hfL.blI bjP ndj
  have m3X : P0.boundary ℝ = (M.link 0).space := by
    rw [m3W, hPb, ← cVc]
  let coords : E ≃L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simpa using hdim)
  obtain ⟨C, forms, J, hC, hcv, h0C, hCV, hdisj, ab8,
    cmr, hrep, hJ, hJC⟩ :=
    M.fuz hM h0M hV h0V coords
  obtain ⟨k, P1, iYA, m3Y, e4n⟩ :=
    M.knp hM P0 m3V fxz m3X
      hC hcv h0C hdisj forms cmr hrep
  have m3Z : ((M.jZ 0).space ∩ frontier C).Nonempty := by
    rw [← e4n]
    exact ⟨P1 0, P1.aWK 0⟩
  have hSC : S ∩ C = M.space ∩ C := by
    ext x
    constructor
    · rintro ⟨hxS, hxC⟩
      exact ⟨hMs.symm.subset (kL.subset ⟨hxS, hCV hxC⟩).1, hxC⟩
    · rintro ⟨hxM, hxC⟩
      exact ⟨(kL.symm.subset ⟨hMs.subset hxM, hCV hxC⟩).1, hxC⟩
  have hcone : S ∩ C = convexJoin ℝ {0} (P1.boundary ℝ) := by
    rw [hSC, e4n,
      M.gQA hC hcv h0C hdisj m3Z]
    exact ab8
  have gb4 : interior M.space = ∅ := by
    apply M.kcN hM
    intro s hs
    rw [hfL.aq0 bjP] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    have htcard := (L.indep ht).card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    have ht3 : t.card ≤ 3 := by simpa [Module.finrank_prod] using htcard
    rw [hdim]
    exact Finset.card_image_le.trans ht3
  obtain ⟨q, hq⟩ := M.m37 gb4
    (M.vertices_subset_space h0M) hC hcv h0C
  have m38 : P1.boundary ℝ ⊆ frontier C := e4n.subset.trans inter_subset_right
  have hqP : (q : E) ∉ P1.boundary ℝ := fun hx => hq (e4n.subset hx).1
  obtain ⟨d0, d1, hd0, hd1, hcover, hinter, _⟩ :=
    J.gRk hJ hC hcv ⟨0, h0C⟩ hJC hdim
      P1 m3Y iYA m38 q hqP
  obtain ⟨H, hHs, hHt, hH, hHi, hH0, hHS⟩ :=
    m39 hdim hC hcv h0C hd0 hd1 hcover hinter hcone
  exact ⟨H, hHs.symm.subset h0C,
    fun _ hx => hCV (interior_subset (hHs.subset hx)), hHt, hH, hHi, hH0, hHS⟩
end PoincareMT.aY.afP
end
section
open Set Geometry aDv
namespace PoincareMT.aY.dO.bBA
local notation "P2" => (ℝ × ℝ)
local notation "I01" => Icc (0 : ℝ) 1
local notation "TR" => convexHull ℝ (range atV)
local notation "TL" => convexHull ℝ (range aON)
local notation "T" => (TR ∪ TL : Set P2)
local notation "Strip" => aef.source
open aef ksU
variable {SA SM SC : Set P2} {pA pL pR pC : I01 → P2}
  (s : bBA SA SM SC pA pL pR pC)
theorem acAF {X : Type*} (f u : P2 → X) (Z : Set X)
    (hSA : IsClosed SA) (hSM : IsClosed SM) (hSC : IsClosed SC)
    (hQA : frontier SA = (SA ∩ f ⁻¹' Z) ∪ range pA)
    (hQM : frontier SM = ((SM ∩ f ⁻¹' Z) ∪ range pR) ∪ range pL)
    (hQC : frontier SC = (SC ∩ f ⁻¹' Z) ∪ range pC)
    (hQS : bKc = ((Strip ∩ u ⁻¹' Z) ∪ arm (-1)) ∪ arm 1)
    (eCT : range pA ∩ f ⁻¹' Z = {pA 0, pA 1})
    (fu2 : range pL ∩ f ⁻¹' Z = {pL 0, pL 1})
    (fu3 : range pR ∩ f ⁻¹' Z = {pR 0, pR 1})
    (eCU : range pC ∩ f ⁻¹' Z = {pC 0, pC 1})
    (aeB : arm 1 ∩ u ⁻¹' Z = {(0, 1), (1, 1)})
    (aec : arm (-1) ∩ u ⁻¹' Z = {(0, -1), (1, -1)})
    (hdisj : Disjoint (range pL) (range pR))
    (hA : ∀ t, f (pA t) = u ((t : ℝ), 1))
    (hL : ∀ t, f (pL t) = u ((t : ℝ), -1))
    (hR : ∀ t, f (pR t) = u ((t : ℝ), -1))
    (hC : ∀ t, f (pC t) = u ((t : ℝ), 1)) :
    ∃ g : P2 → X,
      frontier T = T ∩ g ⁻¹' Z ∧
      (∀ x : SA, g (s.br0 x) = f x) ∧
      (∀ x : Strip, g (s.ekc x) = u x) ∧
      (∀ x : SM, g (s.ekd x) = f x) ∧
      (∀ x : Strip, g (s.eke x) = u x) ∧
      ∀ x : SC, g (s.eER x) = f x := by
  let B := s.boundary
  have hAS : range pA ⊆ SA := (subset_union_left.trans B.rCu.subset).trans
    hSA.frontier_subset
  have hLS : range pL ⊆ SM := (subset_union_left.trans B.rCv.subset).trans
    hSM.frontier_subset
  have hCS : range pC ⊆ SC := (subset_union_left.trans B.rCw.subset).trans
    hSC.frontier_subset
  have acAG : arm 1 ⊆ Strip := by
    intro x hx
    exact ⟨hx.1, by rw [show x.2 = 1 from hx.2]; norm_num⟩
  have acAH : arm (-1) ⊆ Strip := by
    intro x hx
    exact ⟨hx.1, by rw [show x.2 = -1 from hx.2]; norm_num⟩
  have hpm : arm 1 ∩ arm (-1) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have h0 : x.2 = 1 := hx.1.2
    have h1 : x.2 = -1 := hx.2.2
    linarith
  obtain ⟨g1, h1A, h1L, acAI⟩ := ksV s.nA s.nL f u
    (by
      intro x y hxy
      obtain ⟨t, hx, hy⟩ := (s.gT3 x y).mp hxy
      rw [hx, hy]
      exact hA t) (f 0)
  obtain ⟨hD1, hV1⟩ := ngv s.nA s.nL hAS acAG
    B.rCu B.acAJ B.acAK B.acAL hQA hQS eCT aeB hpm
    h1L (acAI Z) B.rCx
    (show ((0, -1) : P2) ∈ Strip by norm_num [source])
    (show ((1, -1) : P2) ∈ Strip by norm_num [source]) aec B.acAM
    (by simpa [B.rCy] using B.rCz)
  have acAN : B.i2S ∩ g1 ⁻¹' Z = {B.i2T 0, B.i2T 1} := by
    simpa [B.rCy] using hV1
  have hV1S : B.i2S ⊆ T := by
    rw [B.rCx]
    rintro z ⟨x, _, rfl⟩
    exact Or.inr (s.nL x).property
  obtain ⟨g2, rCA, h2M, acAP⟩ := ksV s.mL s.nM g1 f
    (by
      intro x y hxy
      obtain ⟨t, hx, hy⟩ := (s.f8P x y).mp hxy
      rw [hx, hy, h1L]
      exact (hL t).symm) (f 0)
  obtain ⟨acAQ, hV⟩ := ngv s.mL s.nM hV1S hLS
    rfl B.rCv B.rCz B.acAR
    (by rw [hD1, union_comm]) hQM acAN fu2
    (disjoint_iff_inter_eq_empty.mp hdisj) h2M (acAP Z) B.rCB
    (s.eCV 0) (s.eCV 1) fu3 B.acAS
    (by simpa only [B.rCD] using B.rCE)
  have iVC : B.i2U ∩ g2 ⁻¹' Z = {B.i2V 0, B.i2V 1} := by
    simpa only [B.rCD] using hV
  have hVS : B.i2U ⊆ T := by
    rw [B.rCB]
    rintro z ⟨x, _, rfl⟩
    exact Or.inr (s.nM x).property
  obtain ⟨g3, ngx, h3R, acAT⟩ := ksV s.aPn s.nR g2 u
    (by
      intro x y hxy
      obtain ⟨t, hx, hy⟩ := (s.ehB x y).mp hxy
      rw [hx, hy, h2M]
      exact hR t) (f 0)
  have mJR : bKc = ((Strip ∩ u ⁻¹' Z) ∪ arm 1) ∪ arm (-1) := by
    rw [hQS]
    ac_rfl
  obtain ⟨acAU, hV2⟩ := ngv s.aPn s.nR hVS acAH
    rfl B.acAV B.rCE B.acAW
    (by rw [acAQ, union_comm]) mJR iVC aec
    (by rw [inter_comm]; exact hpm) h3R (acAT Z) B.rCF
    (show ((0, 1) : P2) ∈ Strip by norm_num [source])
    (show ((1, 1) : P2) ∈ Strip by norm_num [source]) aeB B.acAX
    (by simpa [B.rCG] using B.rCH)
  have acAY : B.i2W ∩ g3 ⁻¹' Z = {B.i2X 0, B.i2X 1} := by
    simpa [B.rCG] using hV2
  have hV2S : B.i2W ⊆ T := by
    rw [B.rCF]
    rintro z ⟨x, _, rfl⟩
    exact Or.inr (s.nR x).property
  obtain ⟨g4, ksW, h4C, acA0⟩ := ksV s.mR s.nC g3 f
    (by
      intro x y hxy
      obtain ⟨t, hx, hy⟩ := (s.dYR x y).mp hxy
      rw [hx, hy, h3R]
      exact (hC t).symm) (f 0)
  have lW := khP (fun x : T => (s.mR x : P2))
    (fun x : SC => (s.nC x : P2)) hV2S hCS rfl B.rCw
      B.rCH B.acA1
      (by rw [acAU, union_comm])
      (show frontier SC = ((SC ∩ f ⁻¹' Z) ∪ ∅) ∪ range pC by simpa using hQC)
      acAY eCU (inter_empty _) (acA0 Z)
  have cW : frontier T = T ∩ g4 ⁻¹' Z := by
    rw [B.geB]
    simpa only [preimage_empty, image_empty, union_empty] using lW
  refine ⟨g4, cW, ?_, ?_, ?_, ?_, h4C⟩
  · intro x
    change g4 (s.mR _) = f x
    dsimp only [aBs, a2i]
    rw [ksW, ngx, rCA, h1A]
  · intro x
    change g4 (s.mR _) = u x
    dsimp only [aBs, a2i]
    rw [ksW, ngx, rCA, h1L]
  · intro x
    change g4 (s.mR _) = f x
    dsimp only [aBs, a2i]
    rw [ksW, ngx, h2M]
  · intro x
    change g4 (s.mR _) = u x
    dsimp only [aBs, a2i]
    rw [ksW, h3R]
end PoincareMT.aY.dO.bBA
end
section
open Set Geometry aDv
namespace PoincareMT.aY.dO.bBA
local notation "P2" => (ℝ × ℝ)
local notation "I01" => Icc (0 : ℝ) 1
local notation "TR" => convexHull ℝ (range atV)
local notation "TL" => convexHull ℝ (range aON)
local notation "T" => (TR ∪ TL : Set P2)
local notation "Strip" => aef.source
variable {SA SM SC : Set P2} {pA pL pR pC : I01 → P2}
  (s : bBA SA SM SC pA pL pR pC)
theorem iRK (x : SA) (y : Strip) :
    s.br0 x = s.ekc y ↔
      ∃ t : I01, (x : P2) = pA t ∧ (y : P2) = ((t : ℝ), 1) := by
  have heq : s.br0 x = s.ekc y ↔ (s.nA x : P2) = s.nL y := by
    constructor
    · intro h
      have h1 := (bh5 s.mR).injective h
      have h2 := (bh5 s.aPn).injective h1
      exact congrArg Subtype.val ((bh5 s.mL).injective h2)
    · intro h
      exact congrArg (fun z : T => aBs s.mR
        (aBs s.aPn (aBs s.mL z))) (Subtype.ext h)
  exact heq.trans (s.gT3 x y)
theorem f8T (x : Strip) (y : SM) :
    s.ekc x = s.ekd y ↔
      ∃ t : I01, (x : P2) = ((t : ℝ), -1) ∧ (y : P2) = pL t := by
  have heq : s.ekc x = s.ekd y ↔
      (s.mL (a2i s.nL x) : P2) = s.nM y := by
    constructor
    · intro h
      exact congrArg Subtype.val ((bh5 s.aPn).injective
        ((bh5 s.mR).injective h))
    · intro h
      exact congrArg (fun z : T => aBs s.mR (aBs s.aPn z))
        (Subtype.ext h)
  rw [heq, s.f8P]
  apply exists_congr
  intro t
  constructor
  · rintro ⟨h, hy⟩
    exact ⟨congrArg Subtype.val (s.nL.injective (Subtype.ext h)), hy⟩
  · rintro ⟨h, hy⟩
    exact ⟨congrArg (fun z : Strip => (s.nL z : P2)) (Subtype.ext h), hy⟩
theorem f8U (x : SM) (y : Strip) :
    s.ekd x = s.eke y ↔
      ∃ t : I01, (x : P2) = pR t ∧ (y : P2) = ((t : ℝ), -1) := by
  have heq : s.ekd x = s.eke y ↔
      (s.aPn (a2i s.nM x) : P2) = s.nR y := by
    constructor
    · exact fun h => congrArg Subtype.val ((bh5 s.mR).injective h)
    · exact fun h => congrArg (aBs s.mR) (Subtype.ext h)
  rw [heq, s.ehB]
  apply exists_congr
  intro t
  constructor
  · rintro ⟨h, hy⟩
    exact ⟨congrArg Subtype.val (s.nM.injective (Subtype.ext h)), hy⟩
  · rintro ⟨h, hy⟩
    exact ⟨congrArg (fun z : SM => (s.nM z : P2)) (Subtype.ext h), hy⟩
theorem iRL (x : Strip) (y : SC) :
    s.eke x = s.eER y ↔
      ∃ t : I01, (x : P2) = ((t : ℝ), 1) ∧ (y : P2) = pC t := by
  have heq : s.eke x = s.eER y ↔
      (s.mR (a2i s.nR x) : P2) = s.nC y := Subtype.ext_iff
  rw [heq, s.dYR]
  apply exists_congr
  intro t
  constructor
  · rintro ⟨h, hy⟩
    exact ⟨congrArg Subtype.val (s.nR.injective (Subtype.ext h)), hy⟩
  · rintro ⟨h, hy⟩
    exact ⟨congrArg (fun z : Strip => (s.nR z : P2)) (Subtype.ext h), hy⟩
theorem ngt (x : SA) (y : SM) : s.br0 x ≠ s.ekd y := by
  intro h
  have h1 := (bh5 s.mR).injective h
  have h2 := congrArg Subtype.val ((bh5 s.aPn).injective h1)
  obtain ⟨t, ht, _⟩ := (s.f8P (aBs s.nA x) y).mp h2
  obtain ⟨u, _, hu⟩ := (s.gT3 x ⟨((t : ℝ), -1), t.property, by norm_num⟩).mp ht
  have hv := congrArg Prod.snd hu
  norm_num at hv
theorem rCj (x : SA) (y : Strip) : s.br0 x ≠ s.eke y := by
  intro h
  have h1 := congrArg Subtype.val ((bh5 s.mR).injective h)
  obtain ⟨t, ht, _⟩ := (s.ehB (aBs s.mL (aBs s.nA x)) y).mp h1
  apply s.ngt x ⟨pR t, s.eCV t⟩
  exact congrArg (fun z : T => aBs s.mR (aBs s.aPn z))
    (Subtype.ext ht)
theorem A_ne_C (x : SA) (y : SC) : s.br0 x ≠ s.eER y := by
  intro h
  obtain ⟨t, ht, _⟩ := (s.dYR
    (aBs s.aPn (aBs s.mL (aBs s.nA x))) y).mp
      (congrArg Subtype.val h)
  obtain ⟨u, _, hu⟩ := (s.ehB (aBs s.mL (aBs s.nA x))
    ⟨((t : ℝ), 1), t.property, by norm_num⟩).mp ht
  have hv := congrArg Prod.snd hu
  norm_num at hv
theorem rCk (x : Strip) (y : SC) : s.ekc x ≠ s.eER y := by
  intro h
  obtain ⟨t, ht, _⟩ := (s.dYR
    (aBs s.aPn (aBs s.mL (a2i s.nL x))) y).mp
      (congrArg Subtype.val h)
  obtain ⟨u, _, hu⟩ := (s.ehB (aBs s.mL (a2i s.nL x))
    ⟨((t : ℝ), 1), t.property, by norm_num⟩).mp ht
  have hv := congrArg Prod.snd hu
  norm_num at hv
theorem rCl (x : SM) (y : SC) : s.ekd x ≠ s.eER y := by
  intro h
  obtain ⟨t, ht, _⟩ := (s.dYR (aBs s.aPn (a2i s.nM x)) y).mp
    (congrArg Subtype.val h)
  obtain ⟨u, _, hu⟩ := (s.ehB (a2i s.nM x)
    ⟨((t : ℝ), 1), t.property, by norm_num⟩).mp ht
  have hv := congrArg Prod.snd hu
  norm_num at hv
theorem left_ne_right (hdisj : Disjoint (range pL) (range pR))
    (x y : Strip) : s.ekc x ≠ s.eke y := by
  intro h
  have h1 := congrArg Subtype.val ((bh5 s.mR).injective h)
  obtain ⟨t, ht, _⟩ := (s.ehB (aBs s.mL (a2i s.nL x)) y).mp h1
  obtain ⟨u, _, hu⟩ := (s.f8P (a2i s.nL x) ⟨pR t, s.eCV t⟩).mp ht
  exact disjoint_left.mp hdisj ⟨u, hu.symm⟩ ⟨t, rfl⟩
end PoincareMT.aY.dO.bBA
end
section
open Set Geometry
namespace PoincareMT.aY.dO
open aef
local notation "P2" => (ℝ × ℝ)
local notation "I" => Icc (0 : ℝ) 1
theorem krF
    {E : Type*} {Q₀ Q₁ : Set E} (c : P2 → E) (hdis : Disjoint Q₀ Q₁)
    (cW : ∀ p ∈ source, c p ∈ Q₀ ∪ Q₁ ↔ p.1 = 0 ∨ p.1 = 1)
    (h0 : (c '' arm 0 ∩ Q₀).Nonempty) (h1 : (c '' arm 0 ∩ Q₁).Nonempty) :
    (c (0, 0) ∈ Q₀ ∧ c (1, 0) ∈ Q₁) ∨ (c (0, 0) ∈ Q₁ ∧ c (1, 0) ∈ Q₀) := by
  have j6 {Q : Set E} (hQ : Q ⊆ Q₀ ∪ Q₁) (h : (c '' arm 0 ∩ Q).Nonempty) :
      c (0, 0) ∈ Q ∨ c (1, 0) ∈ Q := by
    obtain ⟨x, ⟨p, hp, rfl⟩, hxQ⟩ := h
    have hpS : p ∈ source := ⟨hp.1, by rw [hp.2]; norm_num⟩
    rcases (cW p hpS).mp (hQ hxQ) with ht | ht
    · exact Or.inl ((congrArg c (show p = (0, 0) from Prod.ext ht hp.2)) ▸ hxQ)
    · exact Or.inr ((congrArg c (show p = (1, 0) from Prod.ext ht hp.2)) ▸ hxQ)
  rcases j6 subset_union_left h0 with h00 | h10
  · rcases j6 subset_union_right h1 with h01 | h11
    · exact (disjoint_left.mp hdis h00 h01).elim
    · exact Or.inl ⟨h00, h11⟩
  · rcases j6 subset_union_right h1 with h01 | h11
    · exact Or.inr ⟨h01, h10⟩
    · exact (disjoint_left.mp hdis h10 h11).elim
theorem acy1
    {E X : Type*} {S : Set E} (Q : Bool → Set E) (mark : Bool → Set X)
    (f : E → X) (c : Bool → P2 → E)
    (hcS : ∀ i, MapsTo (c i) source S)
    (bQP : Disjoint (Q false) (Q true)) (gZq : Disjoint (mark false) (mark true))
    (hmark : ∀ i, MapsTo f (S ∩ Q i) (mark i))
    (cW : ∀ i p, p ∈ source → (c i p ∈ Q false ∪ Q true ↔ p.1 = 0 ∨ p.1 = 1))
    (hpair : ∀ t : I, f (c false (t, 0)) = f (c true (t, 0)))
    (h0 : (c false '' arm 0 ∩ Q false).Nonempty)
    (h1 : (c false '' arm 0 ∩ Q true).Nonempty) :
    (∀ j, c j (0, 0) ∈ Q false ∧ c j (1, 0) ∈ Q true) ∨
      (∀ j, c j (0, 0) ∈ Q true ∧ c j (1, 0) ∈ Q false) := by
  have avi (b : Bool) (t : I) (ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1)
      (h : c false (t, 0) ∈ Q b) : c true (t, 0) ∈ Q b := by
    have hp : ((t : ℝ), 0) ∈ source := ⟨t.property, by norm_num⟩
    have hm := hmark b ⟨hcS false hp, h⟩
    rw [hpair t] at hm
    have hc := (cW true _ hp).mpr ht
    cases b
    · exact hc.resolve_right (fun hbad ↦ disjoint_left.mp gZq hm
        (hmark true ⟨hcS true hp, hbad⟩))
    · exact hc.resolve_left (fun hbad ↦ disjoint_left.mp gZq
        (hmark false ⟨hcS true hp, hbad⟩) hm)
  rcases krF (c false) bQP (cW false) h0 h1 with h | h
  · refine Or.inl ?_
    intro j
    cases j
    · exact h
    · exact ⟨avi false 0 (Or.inl rfl) h.1, avi true 1 (Or.inr rfl) h.2⟩
  · refine Or.inr ?_
    intro j
    cases j
    · exact h
    · exact ⟨avi true 0 (Or.inl rfl) h.1, avi false 1 (Or.inr rfl) h.2⟩
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO
open aef
local notation "P2" => (ℝ × ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Sq" => (I ×ˢ I : Set P2)
private theorem ksZ {Q : Set P2}
    (c : P2 → P2) {u k : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) (hk : k ∈ I)
    (hQ : ∀ z ∈ source, c z ∈ Q ↔ z.1 = k) :
    (c '' arm u) ∩ Q = {c (k, u)} := by
  apply Subset.antisymm
  · rintro y ⟨⟨z, hz, rfl⟩, hy⟩
    have hzS : z ∈ source := ⟨hz.1, hz.2.symm ▸ hu⟩
    exact congrArg c (Prod.ext ((hQ z hzS).mp hy) hz.2)
  · rintro y rfl
    exact ⟨⟨(k, u), ⟨hk, rfl⟩, rfl⟩, (hQ (k, u) ⟨hk, hu⟩).mpr rfl⟩
theorem aczM
    {S T : Set P2}
    (hS : c8 P2 S (frontier S))
    (hT : c8 P2 T (frontier T)) (hST : S ⊆ interior T)
    (c : Bool → P2 → P2)
    (apZ : ∀ i, fF (c i) source)
    (hci : ∀ i, InjOn (c i) source)
    (hcin : ∀ i, MapsTo (c i) source (T \ interior S))
    (o9 : ∀ i z, z ∈ source → (c i z ∈ frontier T ↔ z.1 = 0))
    (hinner : ∀ i z, z ∈ source → (c i z ∈ frontier S ↔ z.1 = 1))
    (hdis : Disjoint (c false '' source) (c true '' source)) :
    ∃ (positive : Bool → Bool) (E : Fin 2 → Set P2) (H : ∀ j, Sq ≃ₜ E j),
      let sign := fun (j : Fin 2) (i : Bool) ↦ if j = 0 then positive i else !(positive i)
      (∀ j, (H j).f8) ∧
      (∀ j, E j ⊆ T \ interior S) ∧ Disjoint (E 0) (E 1) ∧
      (c false '' source ∪ c true '' source) ∪ (E 0 ∪ E 1) = T \ interior S ∧
      (∀ j i, E j ∩ (c i '' source) = c i '' arm (adl (sign j i))) ∧
      (∀ j (t : I), (H j ⟨(0, t), by norm_num, t.property⟩ : P2) =
        c false (t, adl (sign j false))) ∧
      (∀ j (t : I), (H j ⟨(1, t), by norm_num, t.property⟩ : P2) =
        c true (t, adl (sign j true))) ∧
      (∀ j (z : Sq), (H j z : P2) ∈ frontier T ↔ (z : P2).2 = 0) ∧
      (∀ j (z : Sq), (H j z : P2) ∈ frontier S ↔ (z : P2).2 = 1) := by
  classical
  obtain ⟨positive, E, hE, hES, hEdis, hcover, kS, hW⟩ :=
    acBd hS hT hST c apZ hci hcin o9 hinner hdis
  let sign (j : Fin 2) (i : Bool) := if j = 0 then positive i else !(positive i)
  have acH (j : Fin 2) (i : Bool) : adl (sign j i) ∈ Icc (-1 : ℝ) 1 := by
    cases sign j i <;> norm_num [adl]
  have bQP : Disjoint (frontier T) (frontier S) := by
    refine disjoint_left.mpr ?_
    intro z hzT hzS
    exact disjoint_left.mp disjoint_interior_frontier (hST (hS.1 hzS)) hzT
  have hex (j : Fin 2) : ∃ H : Sq ≃ₜ E j, H.f8 ∧
      (∀ t : I, (H ⟨(0, t), by norm_num, t.property⟩ : P2) =
        c false (t, adl (sign j false))) ∧
      (∀ t : I, (H ⟨(1, t), by norm_num, t.property⟩ : P2) =
        c true (t, adl (sign j true))) ∧
      (∀ z : Sq, (H z : P2) ∈ frontier T ↔ (z : P2).2 = 0) ∧
      (∀ z : Sq, (H z : P2) ∈ frontier S ↔ (z : P2).2 = 1) := by
    obtain ⟨_, _, l, hl, bfw⟩ := c5l
      (c false) (apZ false) (hci false) _ (acH j false)
    obtain ⟨_, _, r, hr, aDn⟩ := c5l
      (c true) (apZ true) (hci true) _ (acH j true)
    obtain ⟨H, hH, hHl, hHr, hHo, hHi⟩ := acBe
      (hE j) (hW j false) (hW j true)
      (hdis.mono (image_mono (b7L _))
        (image_mono (b7L _)))
      isClosed_frontier isClosed_frontier bQP
      (ksZ (c false) (acH j false) (by norm_num) (o9 false))
      (ksZ (c false) (acH j false) (by norm_num) (hinner false))
      (ksZ (c true) (acH j true) (by norm_num) (o9 true))
      (ksZ (c true) (acH j true) (by norm_num) (hinner true))
      l r hl hr (bfw _) (bfw _) (aDn _) (aDn _)
    exact ⟨H, hH, fun t ↦ (hHl t).trans (bfw t),
      fun t ↦ (hHr t).trans (aDn t), hHo, hHi⟩
  choose H hH hHl hHr hHo hHi using hex
  exact ⟨positive, E, H, hH, hES, hEdis, hcover, kS, hHl, hHr, hHo, hHi⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval
open scoped Topology
namespace PoincareMT.aY.dO.Annuli
open Classical in
theorem acyB
    {E X ι : Type*} [Qb E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qc X] [T2Space X]
    {e : ι → Qa X (Fin 3 → ℝ)} {f : E → X}
    {S Q : Set E} {R : Set X}
    (hf : e5 e f S) (hR : MapsTo f S R)
    (kZ : ∀ x ∈ S, f x ∈ frontier R ↔ x ∈ Q)
    (G : SimplicialComplex ℝ E) (ae4 : G.space ≃ₜ G.space)
    (hG : G.faces.Finite) (hGs : G.space = aac f S)
    (hp : ae4.f8) (hp2 : Function.Involutive ae4)
    (c5r : ∀ x : G.space, ae4 x ≠ x)
    (bGc : ∀ x : G.space, f x = f (ae4 x))
    (bFW : ∀ (x : G.space) (y : E), y ∈ S → (x : E) ≠ y →
      f x = f y → y = (ae4 x : E))
    (hprim : ∀ x : G.space, (ae4 x : E) ∈ Q ↔ (x : E) ∈ Q)
    (hcard : ∀ a ∈ G.faces, a.card ≤ 2)
    (hdegree : ∀ v : G.vertices,
      (G.lJ.pZ.neighborSet v).ncard =
        if (v : E) ∈ Q then 1 else 2)
    (lW : G.space ∩ Q = Subtype.val '' {v : G.vertices |
      (G.lJ.pZ.neighborSet v).ncard = 1}) :
  ∃ (pieces : G.lJ.pZ.ConnectedComponent → Set E)
    (mate : Equiv.Perm G.lJ.pZ.ConnectedComponent),
    Finite G.lJ.pZ.ConnectedComponent ∧
    (∀ A, pieces A = A.toSimpleGraph.akK (fun v => (v.val : E))) ∧
    G.space = ⋃ A, pieces A ∧
    Pairwise (fun A B => Disjoint (pieces A) (pieces B)) ∧
    (∀ A, Qe (pieces A) ∧ IsConnected (pieces A) ∧
      IsClopen ((Subtype.val : G.space → E) ⁻¹' pieces A)) ∧
    (∀ A, c8 ℝ (pieces A) (pieces A ∩ Q) ∨
      ∃ (n : ℕ) (P : Polygon E (n + 3)), Function.Injective P ∧
        P.vH ∧ P.boundary ℝ = pieces A ∧ Disjoint (pieces A) Q) ∧
    Function.Involutive mate ∧
    (∀ A (x : G.space), (x : E) ∈ pieces A ↔
      (ae4 x : E) ∈ pieces (mate A)) ∧
    (∀ A, f '' pieces (mate A) =
      f '' pieces A) ∧
    (∀ A B, A ≠ B → mate A ≠ B → Disjoint
      (f '' pieces A)
      (f '' pieces B)) ∧
    ∀ A, c8 ℝ (pieces A) (pieces A ∩ Q) →
      mate A ≠ A ∧
      ∃ (alpha : I ≃ₜ pieces A) (beta : I ≃ₜ pieces (mate A)) (arc : ℝ → X),
        alpha.f8 ∧ beta.f8 ∧
        (∀ u : I, ∃ hx : (alpha u : E) ∈ G.space,
          (beta u : E) = (ae4 ⟨alpha u, hx⟩ : E)) ∧
        pieces A ∩ Q = {(alpha 0 : E), (alpha 1 : E)} ∧
        pieces (mate A) ∩ Q = {(beta 0 : E), (beta 1 : E)} ∧
        IsEmbedding (fun u : I => arc u) ∧
        e5 e arc (Icc (0 : ℝ) 1) ∧
        (∀ u : I, arc u = f (alpha u) ∧
          arc u = f (beta u)) ∧
        (∀ x ∈ S, f x ∈
          range (fun u : I => arc u) ↔ x ∈ pieces A ∪ pieces (mate A)) ∧
        (∀ u : I, arc u ∈ frontier R ↔ u = 0 ∨ u = 1) ∧
        ∀ u : I, u ≠ 0 → u ≠ 1 → arc u ∈ interior R := by
  classical
  let : Finite G.vertices := (G.asy hG).to_subtype
  let Γ := G.lJ.pZ
  let pieces := fun A : Γ.ConnectedComponent =>
    A.toSimpleGraph.akK (fun v => (v.val : E))
  have u6 {v w : G.vertices} (hvw : Γ.Adj v w) :
      ({(v : E), (w : E)} : Finset E) ∈ G.faces := by
    have h := hvw.2
    change ({v, w} : Finset G.vertices).map (Function.Embedding.subtype _) ∈ G.faces at h
    simpa only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype]
      using h
  have hinter {v w a b : G.vertices} (hvw : Γ.Adj v w) (hab : Γ.Adj a b) :
      segment ℝ (v : E) (w : E) ∩ segment ℝ (a : E) (b : E) ⊆
        convexHull ℝ (({(v : E), (w : E)} : Set E) ∩ {(a : E), (b : E)}) := by
    simpa only [Finset.coe_pair, convexHull_pair] using
      G.inter_subset_convexHull (u6 hvw) (u6 hab)
  have mo (v : G.vertices) : 0 < (Γ.neighborSet v).ncard := by
    change 0 < (G.lJ.pZ.neighborSet v).ncard
    rw [hdegree]
    split_ifs <;> norm_num
  have fwu (v : G.vertices) : (Γ.neighborSet v).ncard ≤ 2 := by
    change (G.lJ.pZ.neighborSet v).ncard ≤ 2
    rw [hdegree]
    split_ifs <;> norm_num
  have agu (A : Γ.ConnectedComponent) (v : A) : (v.val : E) ∈ pieces A := by
    obtain ⟨w, hvw⟩ := (Set.ncard_pos (Set.toFinite (Γ.neighborSet v.val))).mp
      (mo v.val)
    have hw : w ∈ A.supp := A.mem_supp_of_adj_mem_supp v.property hvw
    exact ⟨v, ⟨w, hw⟩, hvw, left_mem_segment ℝ _ _⟩
  have o7 : Γ.akK (Subtype.val : G.vertices → E) = G.space := by
    apply subset_antisymm
    · rintro x ⟨v, w, hvw, hx⟩
      exact G.convexHull_subset_space (u6 hvw)
        (by simpa only [Finset.coe_pair, convexHull_pair] using hx)
    · intro x hx
      obtain ⟨face, hf, hxf⟩ := SimplicialComplex.mem_space_iff.mp hx
      have hpos := Finset.card_pos.mpr (G.nonempty_of_mem_faces hf)
      rcases (show face.card = 1 ∨ face.card = 2 by have := hcard face hf; omega) with h1 | h2
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
        have hxv : x = v := by
          simpa only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] using hxf
        subst x
        obtain ⟨w, hvw⟩ := (Set.ncard_pos (Set.toFinite (Γ.neighborSet ⟨v, hf⟩))).mp
          (mo ⟨v, hf⟩)
        exact ⟨⟨v, hf⟩, w, hvw, left_mem_segment ℝ _ _⟩
      · obtain ⟨v, w, hvw, rfl⟩ := Finset.card_eq_two.mp h2
        have hv := G.ala hf (Finset.mem_insert_self _ _)
        have hw := G.ala hf (Finset.mem_insert_of_mem
          (Finset.mem_singleton_self _))
        have hadj : Γ.Adj ⟨v, hv⟩ ⟨w, hw⟩ := by
          refine ⟨fun h => hvw (congrArg Subtype.val h), ?_⟩
          change ({(⟨v, hv⟩ : G.vertices), ⟨w, hw⟩} : Finset G.vertices).map
            (Function.Embedding.subtype _) ∈ G.faces
          simpa only [Finset.map_insert, Finset.map_singleton,
            Function.Embedding.coe_subtype] using hf
        exact ⟨⟨v, hv⟩, ⟨w, hw⟩, hadj,
          by simpa only [Finset.coe_pair, convexHull_pair] using hxf⟩
  have hcover : G.space = ⋃ A, pieces A :=
    o7.symm.trans (Γ.f7o _)
  have hsub (A : Γ.ConnectedComponent) : pieces A ⊆ G.space :=
    fun _ hx => hcover.symm.subset (mem_iUnion.mpr ⟨A, hx⟩)
  have hdisj : Pairwise (fun A B => Disjoint (pieces A) (pieces B)) :=
    Γ.e04 _ Subtype.val_injective
      (fun {_ _ _ _} h h' => hinter h h')
  have aap {A B : Γ.ConnectedComponent} {x : E}
      (hx : x ∈ pieces A) (hy : x ∈ pieces B) : A = B := by
    by_contra h
    exact disjoint_left.mp (hdisj h) hx hy
  have fq (A : Γ.ConnectedComponent) : pieces A ∩ Q =
      (fun v : A => (v.val : E)) ''
        {v | (A.toSimpleGraph.neighborSet v).ncard = 1} := by
    ext x
    constructor
    · intro hx
      obtain ⟨v, hv, hvx⟩ := lW.subset ⟨hsub A hx.1, hx.2⟩
      let B := Γ.connectedComponentMk v
      have hvB : v ∈ B.supp := rfl
      have hBA : B = A := aap (agu B ⟨v, hvB⟩) (hvx.symm ▸ hx.1)
      have hvA : v ∈ A.supp := hBA ▸ hvB
      exact ⟨⟨v, hvA⟩, (A.co0 Γ ⟨v, hvA⟩).trans hv, hvx⟩
    · rintro ⟨v, hv, rfl⟩
      refine ⟨agu A v, ?_⟩
      exact (lW.symm.subset ⟨v.val,
        (A.co0 Γ v).symm.trans hv, rfl⟩).2
  have ayf (A : Γ.ConnectedComponent) :
      c8 ℝ (pieces A) (pieces A ∩ Q) ∨
        ∃ (n : ℕ) (P : Polygon E (n + 3)), Function.Injective P ∧
          P.vH ∧ P.boundary ℝ = pieces A ∧ Disjoint (pieces A) Q := by
    by_cases aSm : ∃ v : A, (A.toSimpleGraph.neighborSet v).ncard = 1
    · left
      rw [fq]
      exact A.toSimpleGraph.kdC
        (fun v => (v.val : E)) A.connected_toSimpleGraph
        (fun v => (A.co0 Γ v).le.trans (fwu v.val)) aSm
        (Subtype.val_injective.comp Subtype.val_injective)
        (fun {_ _ _ _} h h' => hinter h h')
    · have htwo (v : A) : (A.toSimpleGraph.neighborSet v).ncard = 2 := by
        have hpv := mo v.val
        have hb := fwu v.val
        have heq := A.co0 Γ v
        have hn : (A.toSimpleGraph.neighborSet v).ncard ≠ 1 :=
          fun h => aSm ⟨v, h⟩
        omega
      obtain ⟨n, P, hPi, hP, hPs⟩ := A.toSimpleGraph.f7p
        (fun v => (v.val : E)) A.connected_toSimpleGraph htwo
        (Subtype.val_injective.comp Subtype.val_injective)
        (fun {_ _ _ _} h h' => hinter h h')
      refine Or.inr ⟨n, P, hPi, hP, hPs, disjoint_iff_inter_eq_empty.mpr ?_⟩
      rw [fq]
      apply eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨v, hv, _⟩
      exact aSm ⟨v, hv⟩
  have htop (A : Γ.ConnectedComponent) : Qe (pieces A) ∧ IsConnected (pieces A) := by
    rcases ayf A with hball | ⟨n, P, hPi, hP, hPs, _⟩
    · exact ⟨hball.isCompact, hball.isConnected⟩
    · obtain ⟨eP⟩ := P.blL hP hPi
      have hc : IsConnected (P.boundary ℝ) := isConnected_iff_connectedSpace.mpr
        (eP.connectedSpace_iff.mpr inferInstance)
      exact ⟨hPs ▸ P.bJ6, hPs ▸ hc⟩
  have htri (A : Γ.ConnectedComponent) : ∃ K : SimplicialComplex ℝ E,
      K.faces.Finite ∧ K.space = pieces A := by
    rcases ayf A with hball | ⟨n, P, _hPi, hP, hPs, _⟩
    · obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hball
      exact ⟨K, hK, hKs⟩
    · exact ⟨P.aSn hP, P.bew hP,
        (P.a69 hP).trans hPs⟩
  have hclopen (A : Γ.ConnectedComponent) :
      IsClopen ((Subtype.val : G.space → E) ⁻¹' pieces A) := by
    have hc : IsClosed ((Subtype.val : G.space → E) ⁻¹' pieces A) :=
      (htop A).1.isClosed.preimage continuous_subtype_val
    have hcompl : ((Subtype.val : G.space → E) ⁻¹' pieces A)ᶜ =
        ⋃ B : {B : Γ.ConnectedComponent // B ≠ A},
          (Subtype.val : G.space → E) ⁻¹' pieces B.val := by
      ext x
      constructor
      · intro hx
        obtain ⟨B, hxB⟩ := mem_iUnion.mp (hcover.subset x.property)
        exact mem_iUnion.mpr ⟨⟨B, fun h => hx (h ▸ hxB)⟩, hxB⟩
      · rintro hx hxA
        obtain ⟨B, hxB⟩ := mem_iUnion.mp hx
        exact B.property (aap hxB hxA)
    refine ⟨hc, isClosed_compl_iff.mp ?_⟩
    rw [hcompl]
    exact isClosed_iUnion_of_finite fun B =>
      (htop B.val).1.isClosed.preimage continuous_subtype_val
  obtain ⟨sigma, oO, bKk⟩ := hp
  have fvL {x : E} (hx : x ∈ G.space) : sigma x ∈ G.space := by
    rw [← bKk ⟨x, hx⟩]
    exact (ae4 ⟨x, hx⟩).property
  have ddx {x : E} (hx : x ∈ G.space) : sigma (sigma x) = x := by
    rw [← bKk ⟨x, hx⟩, ← bKk (ae4 ⟨x, hx⟩)]
    exact congrArg Subtype.val (hp2 ⟨x, hx⟩)
  have avi : ∀ A : Γ.ConnectedComponent, ∃ B, sigma '' pieces A ⊆ pieces B := by
    intro A
    have hc := (htop A).2.image sigma (oO.continuousOn.mono (hsub A))
    obtain ⟨B, hB⟩ := hc.eh6 pieces
      (fun B => (htop B).1.isClosed)
      (by rintro _ ⟨x, hx, rfl⟩; exact hcover.subset (fvL (hsub A hx)))
      (g := ∅) (fun A B hAB => (disjoint_iff_inter_eq_empty.mp (hdisj hAB)).subset)
      (disjoint_empty _)
    exact ⟨B, subset_closure.trans hB⟩
  choose mate avi using avi
  have duq (A : Γ.ConnectedComponent) : mate (mate A) = A := by
    obtain ⟨x, hx⟩ := (htop A).2.nonempty
    have h1 := avi A (mem_image_of_mem sigma hx)
    have h2 := avi (mate A) (mem_image_of_mem sigma h1)
    rw [ddx (hsub A hx)] at h2
    exact aap h2 hx
  let perm : Equiv.Perm Γ.ConnectedComponent :=
    { toFun := mate, invFun := mate, left_inv := duq, right_inv := duq }
  have hmem (A : Γ.ConnectedComponent) (x : G.space) :
      (x : E) ∈ pieces A ↔ (ae4 x : E) ∈ pieces (perm A) := by
    rw [bKk]
    constructor
    · exact fun hx => avi A (mem_image_of_mem sigma hx)
    · intro hx
      have h := avi (mate A) (mem_image_of_mem sigma hx)
      rwa [duq, ddx x.property] at h
  have arT (A : Γ.ConnectedComponent) :
      (ae4.aqz (hsub A) (hsub (perm A)) (hmem A)).f8 := by
    obtain ⟨K, hK, hKs⟩ := htri A
    exact (show ae4.f8 from ⟨sigma, oO, bKk⟩).aqz
      (hsub A) (hsub (perm A)) (hmem A) K hK hKs
  have iVs {x : E} (hx : x ∈ G.space) : f (sigma x) = f x := by
    rw [← bKk ⟨x, hx⟩]
    exact (bGc ⟨x, hx⟩).symm
  have a6E (A : Γ.ConnectedComponent) : f '' pieces (perm A) = f '' pieces A := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxG := hsub (perm A) hx
      have hxA := (hmem A ⟨sigma x, fvL hxG⟩).mpr (by
        rw [bKk, ddx hxG]
        exact hx)
      exact ⟨sigma x, hxA, iVs hxG⟩
    · rintro ⟨x, hx, rfl⟩
      have hxG := hsub A hx
      refine ⟨sigma x, ?_, iVs hxG⟩
      simpa only [bKk] using (hmem A ⟨x, hxG⟩).mp hx
  have iTC (A B : Γ.ConnectedComponent) (hAB : A ≠ B) (f44 : perm A ≠ B) :
      Disjoint (f '' pieces A) (f '' pieces B) := by
    apply disjoint_left.mpr
    rintro y ⟨x, hx, hxy⟩ ⟨z, hz, hzy⟩
    have hxG := hsub A hx
    have hzG := hsub B hz
    by_cases hxz : x = z
    · exact hAB (aap hx (hxz.symm ▸ hz))
    · have heq := bFW ⟨x, hxG⟩ z (hGs.subset hzG).1 hxz (hxy.trans hzy.symm)
      exact f44 (aap ((hmem A ⟨x, hxG⟩).mp hx) (heq ▸ hz))
  refine ⟨pieces, perm, inferInstance, fun _ => rfl, hcover, hdisj,
    fun A => ⟨(htop A).1, (htop A).2, hclopen A⟩,
    ayf, duq, hmem, a6E, iTC, ?_⟩
  intro A hball
  obtain ⟨a, b, hab, aHQ⟩ := hball.brT
  have bkM : c8 ℝ (pieces A) {a, b} := by
    simpa only [aHQ] using hball
  obtain ⟨alpha, aal, erx, f0d⟩ := bkM.aDH hab
  let d := ae4.aqz (hsub A) (hsub (perm A)) (hmem A)
  have hd : d.f8 := arT A
  have hne : perm A ≠ A := by
    intro heq
    have hm : ∀ x : G.space, (x : E) ∈ pieces A ↔ (ae4 x : E) ∈ pieces A := by
      intro x
      simpa only [heq] using hmem A x
    let d0 := ae4.aqz (hsub A) (hsub A) hm
    obtain ⟨K, hK, hKs⟩ := htri A
    have hd0 : d0.f8 :=
      (show ae4.f8 from ⟨sigma, oO, bKk⟩).aqz
        (hsub A) (hsub A) hm K hK hKs
    let e0 := alpha.trans (d0.trans alpha.symm)
    obtain ⟨F, hF, aos⟩ := aal.trans (hd0.trans aal.symm)
    have hFI : MapsTo F (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
      intro x hx
      rw [← aos ⟨x, hx⟩]
      exact (e0 ⟨x, hx⟩).property
    obtain ⟨x, hx, hFx⟩ := exists_mem_Icc_isFixedPt_of_mapsTo
      hF.continuousOn zero_le_one hFI
    have he0 : e0 ⟨x, hx⟩ = ⟨x, hx⟩ := Subtype.ext ((aos ⟨x, hx⟩).trans hFx)
    have iVt : d0 (alpha ⟨x, hx⟩) = alpha ⟨x, hx⟩ := by
      have h := congrArg alpha he0
      change alpha (alpha.symm (d0 (alpha ⟨x, hx⟩))) = alpha ⟨x, hx⟩ at h
      simpa only [alpha.apply_symm_apply] using h
    exact c5r ⟨alpha ⟨x, hx⟩, hsub A (alpha ⟨x, hx⟩).property⟩
      (Subtype.ext (congrArg (fun y : pieces A => (y : E)) iVt))
  let beta := alpha.trans d
  have aam : beta.f8 := aal.trans hd
  have ehZ (u : I) : (beta u : E) =
      (ae4 ⟨alpha u, hsub A (alpha u).property⟩ : E) := rfl
  have cdg : pieces A ∩ Q = {(alpha 0 : E), (alpha 1 : E)} := by
    have h0 : (alpha (0 : I) : E) = a := erx
    have h1 : (alpha (1 : I) : E) = b := f0d
    rw [h0, h1]
    exact aHQ
  have iVu : pieces (perm A) ∩ Q = {(beta 0 : E), (beta 1 : E)} := by
    ext x
    constructor
    · intro hx
      let y : pieces A := d.symm ⟨x, hx.1⟩
      have hdx : (d y : E) = x := congrArg Subtype.val (d.apply_symm_apply ⟨x, hx.1⟩)
      have hyr : (y : E) ∈ Q := (hprim ⟨y, hsub A y.property⟩).mp (hdx.symm ▸ hx.2)
      rcases cdg.subset ⟨y.property, hyr⟩ with h0 | h1
      · exact Or.inl (hdx.symm.trans (congrArg (fun z : pieces A => (d z : E))
          (Subtype.ext h0)))
      · exact Or.inr (hdx.symm.trans (congrArg (fun z : pieces A => (d z : E))
          (Subtype.ext h1)))
    · rintro (rfl | rfl)
      · exact ⟨(beta 0).property, (hprim ⟨alpha 0, hsub A (alpha 0).property⟩).mpr
          (cdg.symm.subset (Or.inl rfl)).2⟩
      · exact ⟨(beta 1).property, (hprim ⟨alpha 1, hsub A (alpha 1).property⟩).mpr
          (cdg.symm.subset (Or.inr rfl)).2⟩
  obtain ⟨l, hl, bfw⟩ := aal
  have hlD : MapsTo l (Icc (0 : ℝ) 1) S := by
    intro u hu
    rw [← bfw ⟨u, hu⟩]
    exact (hGs.subset (hsub A (alpha ⟨u, hu⟩).property)).1
  let arc := f ∘ l
  have afn (u : I) : arc u = f (alpha u) := congrArg f (bfw u).symm
  have caH (u : I) : arc u = f (beta u) :=
    (afn u).trans (bGc ⟨alpha u, hsub A (alpha u).property⟩)
  have fwv : e5 e arc (Icc (0 : ℝ) 1) := by
    obtain ⟨K, hK, hKs, iVv⟩ := hl
    have h := hf.afH K hK
      (show fF l K.space from
        ⟨K, hK, rfl, iVv⟩) (by simpa only [hKs] using hlD)
    simpa only [hKs] using h
  have fLE : Function.Injective (fun u : I => arc u) := by
    intro u v huv
    have huG := hsub A (alpha u).property
    have hvG := hsub A (alpha v).property
    by_cases heq : (alpha u : E) = (alpha v : E)
    · exact alpha.injective (Subtype.ext heq)
    · have hval : f (alpha u) = f (alpha v) := (afn u).symm.trans (huv.trans (afn v))
      have h := bFW ⟨alpha u, huG⟩ (alpha v) (hGs.subset hvG).1 heq hval
      exact (disjoint_left.mp (hdisj hne) ((hmem A ⟨alpha u, huG⟩).mp (alpha u).property)
        (h ▸ (alpha v).property)).elim
  have iVw : IsEmbedding (fun u : I => arc u) :=
    (fwv.continuousOn.domRestrict.isClosedEmbedding fLE).isEmbedding
  have aHl (x : E) (hx : x ∈ S) : f x ∈ range (fun u : I => arc u) ↔
      x ∈ pieces A ∪ pieces (perm A) := by
    constructor
    · rintro ⟨u, hu⟩
      by_cases hxu : (alpha u : E) = x
      · exact Or.inl (hxu ▸ (alpha u).property)
      · have hval : f (alpha u) = f x := (afn u).symm.trans hu
        have h := bFW ⟨alpha u, hsub A (alpha u).property⟩ x hx hxu hval
        exact Or.inr (h.symm ▸ (hmem A ⟨alpha u, hsub A (alpha u).property⟩).mp (alpha u).property)
    · rintro (hxA | hxB)
      · refine ⟨alpha.symm ⟨x, hxA⟩, ?_⟩
        change arc (alpha.symm ⟨x, hxA⟩) = f x
        rw [afn, alpha.apply_symm_apply]
      · refine ⟨beta.symm ⟨x, hxB⟩, ?_⟩
        change arc (beta.symm ⟨x, hxB⟩) = f x
        rw [caH, beta.apply_symm_apply]
  have kZ (u : I) : arc u ∈ frontier R ↔ u = 0 ∨ u = 1 := by
    have hxD := (hGs.subset (hsub A (alpha u).property)).1
    have ht : f (alpha u) ∈ frontier R ↔ (alpha u : E) ∈ Q :=
      kZ _ hxD
    rw [afn]
    change f (alpha u) ∈ frontier R ↔ _
    rw [ht]
    constructor
    · intro hu
      rcases cdg.subset ⟨(alpha u).property, hu⟩ with h0 | h1
      · exact Or.inl (alpha.injective (Subtype.ext h0))
      · exact Or.inr (alpha.injective (Subtype.ext h1))
    · rintro (rfl | rfl)
      · exact (cdg.symm.subset (Or.inl rfl)).2
      · exact (cdg.symm.subset (Or.inr rfl)).2
  refine ⟨hne, alpha, beta, arc, ⟨l, hl, bfw⟩, aam,
    fun u => ⟨hsub A (alpha u).property, ehZ u⟩, cdg, iVu,
    iVw, fwv, fun u => ⟨afn u, caH u⟩, aHl, kZ, ?_⟩
  intro u hu0 hu1
  have hxD := (hGs.subset (hsub A (alpha u).property)).1
  have hin : arc u ∈ R := by
    rw [afn]
    exact hR hxD
  have hn : arc u ∉ frontier R := by
    rw [kZ]
    exact not_or.mpr ⟨hu0, hu1⟩
  exact (closure_sdiff_frontier R).subset ⟨subset_closure hin, hn⟩
end PoincareMT.aY.dO.Annuli
end
section
open Set Metric Geometry wZ
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "Ann" => m9 8 1
theorem qVq
    {X ι : Type*} [Qc X]
    {e : ι → Qa X V3} {R : Set X}
    (he : j3 e R)
    (K : SimplicialComplex ℝ P2) (hK : K.faces.Finite) (hKs : K.space = Ann)
    {j : P2 → X} (hj : e5 e j K.space)
    (hemb : Topology.IsEmbedding (fun z : K.space => j z))
    (hjR : MapsTo j K.space R)
    (kZ : ∀ x ∈ K.space,
      j x ∈ frontier R ↔ depth 8 x = -1 ∨ depth 8 x = 1)
    (z : K.space) (hz : j z ∈ frontier R) :
    ∃ C : Qa X C3,
      j z ∈ C.source ∧ C.target = interior (alF.box 1) ∧ C (j z) = 0 ∧
      (∀ x ∈ C.source, x ∈ R ↔ 0 ≤ (C x).1.1) ∧
      (∀ x ∈ C.source, x ∈ j '' K.space ↔ 0 ≤ (C x).1.1 ∧ (C x).2 = 0) ∧
      ∀ i,
        k7 ((e i).symm.trans C) ((e i).symm.trans C).source ∧
        k7 (C.symm.trans (e i)) (C.symm.trans (e i)).source := by
  classical
  obtain ⟨H, B, hzH, hHz, hB, _, hHi, kF, fq⟩ :=
    rBH (hKs.subset z.property) ((kZ z z.property).mp hz)
  let L : P2 ≃L[ℝ] V2 := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let H' := H.trans L.toHomeomorph.toOpenPartialHomeomorph
  have hHs : H'.source = H.source := by
    change H.source ∩ H ⁻¹' (univ : Set P2) = H.source
    rw [preimage_univ, inter_univ]
  have hHz' : H' z = 0 := by
    change L (H z) = 0
    rw [hHz, map_zero]
  have gp4 : k7 H'.symm H'.target :=
    hHi.comp (adV
      L.symm.toContinuousLinearMap.toContinuousAffineMap isOpen_univ)
  let B' : V2 →ₗ[ℝ] ℝ := B.comp L.symm.toLinearMap
  have hB' : B' ≠ 0 := by
    intro hzero
    apply hB
    apply LinearMap.ext
    intro x
    have hx := congrArg (fun A : V2 →ₗ[ℝ] ℝ => A (L x)) hzero
    change B (L.symm (L x)) = 0 at hx
    simpa only [L.symm_apply_apply, LinearMap.zero_apply] using hx
  have a2K (x : P2) : B' (H' x) = B (H x) := by
    change B (L.symm (L (H x))) = B (H x)
    rw [L.symm_apply_apply]
  have gwE (x : P2) (hx : x ∈ H'.source) : x ∈ K.space ↔ 0 ≤ B' (H' x) := by
    rw [hKs, a2K]
    exact kF x (hHs.subset hx)
  obtain ⟨G, A, hzG, hGz, hA, lV, crt, bex⟩ := he.gSf hz
  have mo (x : P2) (hx : x ∈ K.space) (hxG : j x ∈ G.source) :
      0 ≤ A (G (j x)) := (crt (j x) hxG).mp (hjR hx)
  have hzero (x : P2) (hx : x ∈ K.space) (hxH : x ∈ H'.source)
      (hxG : j x ∈ G.source) : A (G (j x)) = 0 ↔ B' (H' x) = 0 := by
    rw [a2K]
    exact (bex (j x) hxG).symm.trans
      ((kZ x hx).trans (fq x (hHs.subset hxH)))
  obtain ⟨C, hzC, hCG, hCt, hCz, hCA, hCS, aXy⟩ :=
    m9E K hK hj hemb z H'
      (hHs.symm.subset hzH) hHz' gp4 B' hB' gwE
      G lV hzG hGz A hA mo hzero
  exact ⟨C, hzC, hCt, hCz, fun x hx =>
    (crt x (hCG hx)).trans (hCA x hx), hCS, aXy⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
variable {U V M ι : Type*}
  [Qb U] [Qd ℝ U]
  [Qb V] [Qd ℝ V] [FiniteDimensional ℝ V]
  [Qc M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}
theorem bjO.mOT
    {s t : Stage e S f r C} {step : Step s t}
    {K K₀ K₁ : SimplicialComplex ℝ V} (hK : K.faces.Finite) (hK₀ : K₀ ≤ K)
    {face : Finset V} (n8 : face ∈ K.faces)
    (hsucc : K₁.space = K₀.space ∪ convexHull ℝ (face : Set V))
    {j ajg : V → t.Carrier} (hj : e5 t.charts j K.space)
    (hji : InjOn j K.space) (hfinal : InjOn ajg K.space)
    {Q : Qa t.Carrier V3}
    (hQ : ∀ k, (t.charts k).symm.trans Q ∈ jz V3)
    (hjQ : MapsTo j (convexHull ℝ (face : Set V)) Q.source)
    {B : Qa s.Carrier V3}
    (hval : ∀ z, Q z = B (step.projection (step.inclusion z)))
    (hmaps : MapsTo (step.projection ∘ step.inclusion) Q.source B.source)
    {J : SimplicialComplex ℝ V3} {U : K.faces → Set t.Carrier}
    {R wS : Set M} {boundary : Bool}
    (motion : bjO step K K₀ K₁ j Q B J U R wS boundary)
    (hold : EqOn ajg j K₀.space)
    (hnext : EqOn ajg (motion.ambient 1 ∘ j) K₁.space)
    (cwQ : ∀ c ∈ K.faces, c.card ≤ 3)
    (A : SimplicialComplex ℝ V) (bXi : ∀ c ∈ A.faces, c.card ≤ 2)
    (old : K₀.faces)
    (hmarked : boundary = true → face ∈ A.faces ∧ old.val ∈ A.faces)
    (cQ : boundary = true ∨ face.card ≤ 2 ∨ old.val.card ≤ 2)
    (hcell : InjOn ((step.projection ∘ step.inclusion) ∘ ajg)
      (convexHull ℝ (old.val : Set V))) :
    {z : V × V | z.1 ∈ convexHull ℝ (face : Set V) ∧ z.1 ∉ K₀.space ∧
      z.2 ∈ convexHull ℝ (old.val : Set V) ∧
      step.projection (step.inclusion (ajg z.1)) =
        step.projection (step.inclusion (ajg z.2))}.Finite := by
  let pairs : Set (V × V) :=
    {z | z.1 ∈ convexHull ℝ (face : Set V) ∧ z.1 ∉ K₀.space ∧
      z.2 ∈ convexHull ℝ (old.val : Set V) ∧
      step.projection (step.inclusion (ajg z.1)) =
        step.projection (step.inclusion (ajg z.2))}
  let value (z : V × V) : V3 := Q (ajg z.1)
  have aae (z : V × V) (hz : z ∈ pairs) : ajg z.1 ∈ Q.source ∧
      value z ∈ motion.coordinates.map 1 '' motion.source.space ∧
      value z ∉ motion.bQZ.space ∧ value z ∈ (motion.targets old).space := by
    have aPb : z.1 ∈ K₁.space := hsucc.symm.subset (Or.inr hz.1)
    have hxQ := hjQ hz.1
    have hxC : Q (j z.1) ∈ motion.support.space :=
      interior_subset (motion.ehh z.1 aPb hz.2.1)
    have hvalue : value z = motion.coordinates.map 1 (Q (j z.1)) :=
      motion.c48 hnext aPb hxQ hxC
    have hwC : value z ∈ motion.support.space := by
      rw [hvalue]
      exact (motion.coordinates.carrier 1).subset
        (mem_image_of_mem (motion.coordinates.map 1) hxC)
    have dIG : ajg z.1 = Q.symm (motion.coordinates.map 1 (Q (j z.1))) :=
      (hnext aPb).trans (motion.dgU 1 hxQ)
    have cVN : ajg z.1 ∈ Q.source := by
      rw [dIG]
      apply Q.map_target
      apply motion.cVO
      rwa [← hvalue]
    refine ⟨cVN, ?_, ?_, ?_⟩
    · refine ⟨Q (j z.1), ?_, hvalue.symm⟩
      rw [motion.ayU]
      exact ⟨⟨j z.1, ⟨mem_image_of_mem j aPb, hxQ⟩, rfl⟩, hxC⟩
    · intro aZh
      have hfix : motion.coordinates.map 1 (value z) = value z :=
        motion.coordinates.a4Q 1 (value z) aZh
      have aap : Q (j z.1) = value z := (motion.coordinates.map 1).injective
        (hvalue.symm.trans hfix.symm)
      rw [motion.ci5] at aZh
      obtain ⟨⟨v, ⟨⟨cwP, ajL, rfl⟩, dIH⟩, jU⟩, _⟩ := aZh
      have hjx : j z.1 = j cwP := Q.injOn hxQ dIH (aap.trans jU.symm)
      have hxx : z.1 = cwP := hji (K.convexHull_subset_space n8 hz.1)
        (SimplicialComplex.zV hK₀ ajL) hjx
      exact hz.2.1 (hxx.symm ▸ ajL)
    · have agh : value z = B (step.projection (step.inclusion (ajg z.2))) := by
        change Q (ajg z.1) = B (step.projection (step.inclusion (ajg z.2)))
        rw [hval, hz.2.2.2]
      rw [motion.dII hold old]
      refine ⟨⟨step.projection (step.inclusion (ajg z.2)), ?_, agh.symm⟩, hwC⟩
      refine ⟨mem_image_of_mem ((step.projection ∘ step.inclusion) ∘ ajg) hz.2.2.1, ?_⟩
      have hyB := hmaps cVN
      change step.projection (step.inclusion (ajg z.1)) ∈ B.source at hyB
      rwa [hz.2.2.2] at hyB
  have hinj : InjOn value pairs := by
    intro z hz w hw hzw
    have hx : z.1 = w.1 := hfinal (K.convexHull_subset_space n8 hz.1)
      (K.convexHull_subset_space n8 hw.1)
      (Q.injOn (aae z hz).1 (aae w hw).1 hzw)
    have hy : z.2 = w.2 := hcell hz.2.2.1 hw.2.2.1
      (hz.2.2.2.symm.trans ((congrArg
        (fun x => step.projection (step.inclusion (ajg x))) hx).trans hw.2.2.2))
    exact Prod.ext hx hy
  have hfinite := motion.mOU
    hK hK₀ n8 hsucc hj hQ cwQ A bXi old hmarked cQ
  exact hfinite.of_injOn (fun z hz => (aae z hz).2) hinj
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aH2
theorem rzC
    {E X ι : Type*} [Qc E] [T2Space E]
    [Qc X] [T2Space X]
    {e : ι → Qa X (Fin 3 → ℝ)} {f : E → X}
    {S₀ S₁ : Set E} {R : Set X} {x y : E}
    (hS₀ : Qe S₀) (hS₁ : Qe S₁) (hdis : Disjoint S₀ S₁)
    (hf : ContinuousOn f (S₀ ∪ S₁)) (bQT : InjOn f S₀) (bK5 : InjOn f S₁)
    (hx : x ∈ S₀) (hy : y ∈ S₁) (hxy : f x = f y)
    (T : Qa X (Fin 3 → ℝ)) (hxT : f x ∈ T.source)
    (hTR : T.source ⊆ interior R)
    (lV : ∀ i, (e i).symm.trans T ∈ jz (Fin 3 → ℝ))
    (fO : ∀ z ∈ T.source, z ∈ f '' S₀ ↔ T z 0 = 0)
    (kJ : ∀ z ∈ T.source, z ∈ f '' S₁ ↔ T z 1 = 0) :
    Nonempty (arZ e f (S₀ ∪ S₁) R x y) := by
  let A := S₀ ∩ f ⁻¹' T.source
  let B := S₁ ∩ f ⁻¹' T.source
  have aEU : IsOpen ((Subtype.val : (S₀ ∪ S₁ : Set E) → E) ⁻¹' S₀) := by
    have heq : (Subtype.val : (S₀ ∪ S₁ : Set E) → E) ⁻¹' S₀ =
        ((Subtype.val : (S₀ ∪ S₁ : Set E) → E) ⁻¹' S₁)ᶜ := by
      ext z
      constructor
      · exact fun hz hh => disjoint_left.mp hdis hz hh
      · exact fun hz => z.property.resolve_right hz
    rw [heq]
    exact (hS₁.isClosed.preimage continuous_subtype_val).isOpen_compl
  have bkR : IsOpen ((Subtype.val : (S₀ ∪ S₁ : Set E) → E) ⁻¹' S₁) := by
    have heq : (Subtype.val : (S₀ ∪ S₁ : Set E) → E) ⁻¹' S₁ =
        ((Subtype.val : (S₀ ∪ S₁ : Set E) → E) ⁻¹' S₀)ᶜ := by
      ext z
      constructor
      · exact fun hz hh => disjoint_left.mp hdis hh hz
      · exact fun hz => z.property.resolve_left hz
    rw [heq]
    exact (hS₀.isClosed.preimage continuous_subtype_val).isOpen_compl
  have neF : IsEmbedding (fun z : S₀ => f z) := by
    let : CompactSpace S₀ := isCompact_iff_compactSpace.mp hS₀
    exact ((hf.mono subset_union_left).domRestrict.isClosedEmbedding
      (fun z w h => Subtype.ext (bQT z.property w.property h))).isEmbedding
  have neG : IsEmbedding (fun z : S₁ => f z) := by
    let : CompactSpace S₁ := isCompact_iff_compactSpace.mp hS₁
    exact ((hf.mono subset_union_right).domRestrict.isClosedEmbedding
      (fun z w h => Subtype.ext (bK5 z.property w.property h))).isEmbedding
  refine ⟨{
    chart := T, left := A, right := B,
    b7Z := fun _ hz => Or.inl hz.1,
    b70 := fun _ hz => Or.inr hz.1,
    bEg := aEU.inter (T.open_source.preimage hf.domRestrict),
    bEh := bkR.inter (T.open_source.preimage hf.domRestrict),
    disjoint := hdis.mono inter_subset_left inter_subset_left,
    labels := Or.inl ⟨⟨hx,hxT⟩,⟨hy,show f y ∈ T.source from hxy ▸ hxT⟩⟩,
    point := hxT,
    brY := neF.comp (IsEmbedding.inclusion inter_subset_left),
    brZ := neG.comp (IsEmbedding.inclusion inter_subset_left),
    aS1 := by ext z; exact or_and_right,
    compatible := lV,
    blR := ?_, blS := ?_, region := Or.inl hTR }⟩
  · intro z hz
    have hi : z ∈ f '' A ↔ z ∈ f '' S₀ := by
      constructor
      · exact fun h => image_mono inter_subset_left h
      · rintro ⟨a,ha,haz⟩
        exact ⟨a,⟨ha,show f a ∈ T.source from haz.symm ▸ hz⟩,haz⟩
    rw [hi,fO z hz]
    exact iff_self_and.mpr (fun _ => interior_subset (hTR hz))
  · intro z hz
    have hi : z ∈ f '' B ↔ z ∈ f '' S₁ := by
      constructor
      · exact fun h => image_mono inter_subset_left h
      · rintro ⟨a,ha,haz⟩
        exact ⟨a,⟨ha,show f a ∈ T.source from haz.symm ▸ hz⟩,haz⟩
    rw [hi,kJ z hz]
    exact iff_self_and.mpr (fun _ => interior_subset (hTR hz))
end PoincareMT.aY.dO.Annuli.aH2
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aH2
theorem acqK
    {E F X ι : Type*} [Qc E] [Qc F]
    [Qc X] [T2Space X]
    {e : ι → Qa X (Fin 3 → ℝ)}
    {f : E → X} {g : F → X} {S T : Set E} {U V : Set F} {R : Set X}
    (hS : Qe S) (hU : Qe U) (hTS : T ⊆ S) (hVU : V ⊆ U)
    (hf : ContinuousOn f S) (hg : ContinuousOn g U)
    (hfi : InjOn f S) (hgi : InjOn g U)
    {x : E} {y : F} (hx : x ∈ interior T) (hy : y ∈ interior V)
    (hxy : f x = g y) (hxR : f x ∈ interior R)
    (C : aes e (f '' S) (g '' U) (f x) false) :
    ∃ Q : Qa X (Fin 3 → ℝ), f x ∈ Q.source ∧ Q.source ⊆ interior R ∧
      (∀ i, (e i).symm.trans Q ∈ jz (Fin 3 → ℝ)) ∧
      (∀ z ∈ Q.source, z ∈ f '' T ↔ Q z 0 = 0) ∧
      (∀ z ∈ Q.source, z ∈ g '' V ↔ Q z 1 = 0) := by
  let A := f '' (S \ interior T)
  let B := g '' (U \ interior V)
  have hA : IsClosed A :=
    ((hS.diff isOpen_interior).image_of_continuousOn (hf.mono sdiff_subset)).isClosed
  have hB : IsClosed B :=
    ((hU.diff isOpen_interior).image_of_continuousOn (hg.mono sdiff_subset)).isClosed
  have hxA : f x ∉ A := by
    rintro ⟨z,hz,hzx⟩
    exact hz.2 ((hfi (hTS (interior_subset hx)) hz.1 hzx.symm) ▸ hx)
  have hxB : f x ∉ B := by
    rintro ⟨z,hz,hzx⟩
    exact hz.2 ((hgi (hVU (interior_subset hy)) hz.1 (hxy.symm.trans hzx.symm)) ▸ hy)
  obtain ⟨Q,hxQ,hQW,hQ,fO,kJ⟩ := rzB C
    ((interior R \ A) \ B) ((isOpen_interior.sdiff hA).sdiff hB) ⟨⟨hxR,hxA⟩,hxB⟩
  refine ⟨Q,hxQ,fun _ hz => (hQW hz).1.1,hQ,?_,?_⟩
  · intro z hz
    rw [← fO z hz]
    constructor
    · exact fun h => image_mono hTS h
    · rintro ⟨a,ha,rfl⟩
      have hai : a ∈ interior T := by
        by_contra hh
        exact (hQW hz).1.2 ⟨a,⟨ha,hh⟩,rfl⟩
      exact ⟨a,interior_subset hai,rfl⟩
  · intro z hz
    rw [← kJ z hz]
    constructor
    · exact fun h => image_mono hVU h
    · rintro ⟨a,ha,rfl⟩
      have hai : a ∈ interior V := by
        by_contra hh
        exact (hQW hz).2 ⟨a,⟨ha,hh⟩,rfl⟩
      exact ⟨a,interior_subset hai,rfl⟩
end PoincareMT.aY.dO.Annuli.aH2
end
section
open Set Geometry wZ
namespace PoincareMT.aY.dO.Annuli.aH2
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem acp3
    {X ι : Type*} [Qc X] [T2Space X]
    (e : ι → Qa X V3)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    {L d : ℝ} (hd : 0 < d) (oT : 4 * d < L)
    (τ : C3 → X) (hτ : e5 e τ (_root_.dO.aeU L d))
    (abD : ∀ z ∈ _root_.dO.aeU L d, ∀ w ∈ _root_.dO.aeU L d,
      τ z = τ w ↔ z.1 = w.1 ∧ (z.2 : Qg (4 * L)) = (w.2 : Qg (4 * L)))
    {A B : Set X}
    (hA : ∀ z ∈ _root_.dO.aeU L d, τ z ∈ A ↔ z.1.2 = z.1.1)
    (hB : ∀ z ∈ _root_.dO.aeU L d, τ z ∈ B ↔ z.1.2 = -z.1.1) :
    ∃ a : P2 → X,
      Topology.IsEmbedding (fun x : m9 L d ↦ a x) ∧
      e5 e a (m9 L d) ∧
      (∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d),
        a (aen L (by linarith) ((s : Qg (4 * L)), u)) = τ ((u, d), s)) ∧
      a '' m9 L d = τ '' ((Icc (-d) d ×ˢ {d}) ×ˢ Icc 0 (4 * L)) ∧
      (∀ x ∈ m9 L d, a x ∈ A ↔ depth L x = d) ∧
      (∀ x ∈ m9 L d, a x ∈ B ↔ depth L x = -d) := by
  obtain ⟨a, hai, ha, hp, himage, _⟩ := acp6 e lV hd oT
    (show (0 : ℝ) ≤ 0 by rfl) (show (0 : ℝ) < 2 * d by positivity) τ hτ abD
  have p8 (s : ℝ) (hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d) :
      a (aen L (by linarith) ((s : Qg (4 * L)), u)) = τ ((u, d), s) := by
    simpa [b3S] using hp s hs u
  have u7 (x : P2) (hx : x ∈ m9 L d) :
      ∃ s ∈ Icc 0 (4 * L), a x = τ ((depth L x, d), s) := by
    obtain ⟨s, hs, hsp⟩ := a4R hd oT (⟨x, hx⟩ : m9 L d)
    have hv := p8 s hs ⟨depth L x, arO.mp hx⟩
    rw [← hsp] at hv
    exact ⟨s, hs, hv⟩
  have hmem (x : P2) (hx : x ∈ m9 L d) (s : ℝ) (hs : s ∈ Icc 0 (4 * L)) :
      ((depth L x, d), s) ∈ _root_.dO.aeU L d :=
    ⟨⟨arO.mp hx, ⟨by linarith, le_rfl⟩⟩, hs⟩
  refine ⟨a, hai, ha, p8, ?_, ?_, ?_⟩
  · rw [himage]
    congr 1
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      simpa [b3S] using And.intro (And.intro hp.2 (show d ∈ ({d} : Set ℝ) from rfl)) hp.1
    · rintro ⟨⟨hu, hd'⟩, hs⟩
      refine ⟨(z.2, z.1.1), ⟨hs, hu⟩, ?_⟩
      have hv : z.1.2 = d := hd'
      simp only [b3S, zero_div, sub_zero, one_mul]
      exact Prod.ext (Prod.ext rfl hv.symm) rfl
  · intro x hx
    obtain ⟨s, hs, hv⟩ := u7 x hx
    rw [hv, hA _ (hmem x hx s hs)]
    exact eq_comm
  · intro x hx
    obtain ⟨s, hs, hv⟩ := u7 x hx
    rw [hv, hB _ (hmem x hx s hs)]
    change d = -depth L x ↔ depth L x = -d
    constructor <;> intro hh <;> linarith
end PoincareMT.aY.dO.Annuli.aH2
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.dO.Annuli
theorem acpt
    {X ι : Type*} [Qc X]
    {e : ι → Qa X (Fin 3 → ℝ)} {A B R : Set X} {y : X}
    (C : aes e A B y true)
    (wD : ∀ z ∈ C.coordinates.source,
      C.chart.symm z ∈ R ↔ 0 ≤ (C.coordinates z).1.2)
    (afW : ∀ z ∈ C.coordinates.source,
      C.chart.symm z ∈ frontier R ↔ (C.coordinates z).1.2 = 0)
    (W : Set X) (hW : IsOpen W) (hyW : y ∈ W) :
    ∃ T : Qa X (Fin 3 → ℝ), y ∈ T.source ∧ T.source ⊆ W ∧
      (∀ i, (e i).symm.trans T ∈ jz (Fin 3 → ℝ)) ∧
      (∀ z ∈ T.source, z ∈ A ↔ T z 0 = 0 ∧ z ∈ R) ∧
      (∀ z ∈ T.source, z ∈ B ↔ T z 1 = 0 ∧ z ∈ R) ∧
      (∀ z ∈ T.source, z ∈ R ↔ 0 ≤ T z 2) ∧
      ∀ z ∈ T.source, z ∈ frontier R ↔ T z 2 = 0 := by
  let Q := C.chart.trans (C.coordinates.trans cVP.toHomeomorph.toOpenPartialHomeomorph)
  let T := Q.restrOpen W hW
  have hsource {z : X} (hz : z ∈ T.source) :
      z ∈ C.chart.source ∧ C.chart z ∈ C.coordinates.source := ⟨hz.1.1,hz.1.2.1⟩
  have hR (z : X) (hz : z ∈ T.source) :
      z ∈ R ↔ 0 ≤ (C.coordinates (C.chart z)).1.2 := by
    have hh := wD (C.chart z) (hsource hz).2
    rwa [C.chart.left_inv (hsource hz).1] at hh
  refine ⟨T,⟨⟨C.a3y,C.bnt,mem_univ _⟩,hyW⟩,
    fun _ hz => hz.2,?_,?_,?_,hR,?_⟩
  · intro i
    apply (amL _).mpr
    have jU := (adV
      cVP.toContinuousLinearMap.toContinuousAffineMap isOpen_univ).comp
      C.bwO
    have h := jU.comp (C.compatible i).1
    exact h.mono ((e i).symm.trans T).open_source
      (fun z hz => ⟨⟨hz.1,(hsource hz.2).1⟩,(hsource hz.2).2,mem_univ _⟩)
  · intro z hz
    change z ∈ A ↔ (C.coordinates (C.chart z)).2 = 0 ∧ z ∈ R
    rw [hR z hz]
    have hh := C.bnu (C.chart z) (hsource hz).2
    rw [C.chart.left_inv (hsource hz).1] at hh
    simpa only [true_implies] using hh
  · intro z hz
    change z ∈ B ↔ (C.coordinates (C.chart z)).1.1 = 0 ∧ z ∈ R
    rw [hR z hz]
    have hh := C.bpz (C.chart z) (hsource hz).2
    rw [C.chart.left_inv (hsource hz).1] at hh
    simpa only [true_implies] using hh
  · intro z hz
    have hh := afW (C.chart z) (hsource hz).2
    rwa [C.chart.left_inv (hsource hz).1] at hh
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric
namespace PoincareMT.aY
theorem acux
    {E Z X : Type*} {Q : Set Z} (S : Bool → Set X)
    (hdis : Disjoint (S false) (S true))
    (c : E × ℝ → X) (rim : Bool → Z → E) (f : Bool → Z → X)
    (hbase : ∀ b z, z ∈ Q → c (rim b z, 0) = f b z)
    (hmark : ∀ b, MapsTo (f b) Q (S b)) (b : Bool) :
    (c '' (((rim false '' Q) ∪ (rim true '' Q)) ×ˢ ({0} : Set ℝ))) ∩ S b =
      f b '' Q := by
  ext x
  constructor
  · rintro ⟨⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩, hx⟩
    have ht0 : t = 0 := ht
    subst t
    rcases hz with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
    · cases b
      · exact ⟨z, hz, (hbase false z hz).symm⟩
      · exact False.elim (disjoint_left.mp hdis
          (hmark false hz) ((hbase false z hz) ▸ hx))
    · cases b
      · exact False.elim (disjoint_left.mp hdis
          ((hbase true z hz) ▸ hx) (hmark true hz))
      · exact ⟨z, hz, (hbase true z hz).symm⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨⟨(rim b z, 0), ⟨?_, rfl⟩, hbase b z hz⟩, hmark b hz⟩
    cases b
    · exact Or.inl ⟨z, hz, rfl⟩
    · exact Or.inr ⟨z, hz, rfl⟩
namespace dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "Q" => sphere (0 : V2) 1
theorem rAH
    {X : Type*} [Qc X] {R : Set X}
    (g : V1 × V2 → X)
    (kZ : ∀ z ∈ source, g z ∈ frontier R ↔ z.1 ∈ sphere (0 : V1) 1)
    {x : X} (hx : x ∈ g '' source) (hxR : x ∈ frontier R) :
    ∃ b : Bool, x ∈ (fun z => g (endpoint b, z)) '' Q := by
  obtain ⟨z, hz, rfl⟩ := hx
  obtain ⟨b, hb⟩ := (ehS z.1).mp ((kZ z hz).mp hxR)
  exact ⟨b, z.2, hz.2, congrArg g (Prod.ext hb.symm rfl)⟩
theorem acuy
    {X : Type*} [Qc X] {R : Set X}
    (S : Bool → Set X) (hdis : Disjoint (S false) (S true))
    (g : Bool → V1 × V2 → X)
    (kZ : ∀ i z, ∀ _ : z ∈ source, g i z ∈ frontier R ↔ z.1 ∈ sphere (0 : V1) 1)
    (hmark : ∀ i b, MapsTo (fun z => g i (endpoint b, z)) Q (S b))
    {x : X} (hx : x ∈ g false '' source ∩ g true '' source) (hxR : x ∈ frontier R) :
    ∃ b : Bool, x ∈ ((fun z => g false (endpoint b, z)) '' Q) ∩
      ((fun z => g true (endpoint b, z)) '' Q) := by
  obtain ⟨b, hb⟩ := rAH (g false) (kZ false) hx.1 hxR
  obtain ⟨c, hc⟩ := rAH (g true) (kZ true) hx.2 hxR
  have hxS (i b : Bool) (hx : x ∈ (fun z => g i (endpoint b, z)) '' Q) : x ∈ S b := by
    obtain ⟨z, hz, rfl⟩ := hx
    exact hmark i b hz
  have hbc : b = c := by
    cases b <;> cases c
    · rfl
    · exact False.elim (disjoint_left.mp hdis (hxS false false hb) (hxS true true hc))
    · exact False.elim (disjoint_left.mp hdis (hxS true false hc) (hxS false true hb))
    · rfl
  exact ⟨b, hb, hbc.symm ▸ hc⟩
end dO.afx
end PoincareMT.aY
end
section
open Set Geometry wZ
namespace PoincareMT.aY.dO.Annuli.cFi
local notation "P2" => (ℝ × ℝ)
theorem aco6
    {V X ι : Type*} [Qb V] [Qd ℝ V]
    [FiniteDimensional ℝ V] [Qc X] [T2Space X]
    {e : ι → Qa X V}
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V)
    {L d : ℝ} (hd : 0 < d) (oT : 4 * d < L)
    (φ : P2 → X) (hφ : e5 e φ (rectangle (4 * L) d))
    (abD : ∀ x ∈ rectangle (4 * L) d, ∀ y ∈ rectangle (4 * L) d,
      φ x = φ y ↔ x.2 = y.2 ∧
        (x.1 : Qg (4 * L)) = (y.1 : Qg (4 * L))) :
    ∃ g : P2 → X, e5 e g (m9 L d) ∧
      Topology.IsEmbedding (fun x : m9 L d => g x) ∧
      g '' m9 L d = φ '' rectangle (4 * L) d ∧
      (∀ s ∈ Icc 0 (4 * L), ∀ u : Icc (-d) d,
        g (aen L (by linarith) ((s : Qg (4 * L)),u)) = φ (s,u)) ∧
      ∀ v ∈ Icc (-d) d,
        g '' {x ∈ m9 L d | depth L x = v} =
          φ '' (Icc 0 (4 * L) ×ˢ {v}) := by
  classical
  have hL : 0 < L := by linarith
  let : Fact (0 < 4 * L) := ⟨by linarith⟩
  have j6 (u : Icc (-d) d) : φ (0,u) = φ (4 * L,u) :=
    (abD _ ⟨⟨le_rfl,by positivity⟩,u.property⟩
      _ ⟨⟨by positivity,le_rfl⟩,u.property⟩).mpr
      ⟨rfl,by simp only [AddCircle.coe_zero,AddCircle.coe_period]⟩
  let a : Qg (4 * L) × Icc (-d) d → X := fun p =>
    AddCircle.liftIco (4 * L) 0 (fun s => φ (s,p.2)) p.1
  have ha (s : ℝ) (hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d) :
      a ((s : Qg (4 * L)),u) = φ (s,u) :=
    AddCircle.gak (j6 u) hs
  have hac : Continuous a := by
    apply AddCircle.gVx
      (fun p : ℝ × Icc (-d) d => φ (p.1,p.2))
    exacts [hφ.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)) (fun p => ⟨p.1.property,p.2.property⟩),j6]
  have hrep (z : Qg (4 * L)) :
      ∃ s ∈ Icc 0 (4 * L), (s : Qg (4 * L)) = z := by
    exact ⟨AddCircle.equivIco (4 * L) 0 z,
      ⟨(AddCircle.equivIco (4 * L) 0 z).property.1,
        by simpa only [zero_add] using (AddCircle.equivIco (4 * L) 0 z).property.2.le⟩,
      AddCircle.coe_equivIco⟩
  have hai : Function.Injective a := by
    rintro ⟨z,u⟩ ⟨w,v⟩ h
    obtain ⟨s,hs,rfl⟩ := hrep z
    obtain ⟨t,ht,rfl⟩ := hrep w
    rw [ha s hs u,ha t ht v] at h
    have hh := (abD _ ⟨hs,u.property⟩ _ ⟨ht,v.property⟩).mp h
    exact Prod.ext hh.2 (Subtype.ext hh.1)
  obtain ⟨E,g,_,hg,_,p8,bDG⟩ :=
    _root_.dO.gah lV hd oT φ hφ a ha
  have hpoint (s : ℝ) (hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d) :
      aen L hL ((s : Qg (4 * L)),u) ∈ m9 L d :=
    _root_.dO.ax1 hd oT _ u
  have ahb (s : ℝ) (u : Icc (-d) d) :
      depth L (aen L hL ((s : Qg (4 * L)),u)) = u :=
    bpu hL (lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (abs_le.mpr u.property) (by norm_num)) oT) _
  refine ⟨g,hg,bDG ((hac.isClosedEmbedding hai).isEmbedding),?_,p8,?_⟩
  · ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨s,hs,hxval⟩ := a4R hd oT ⟨x,hx⟩
      have hu := arO.mp hx
      exact ⟨(s,depth L x),⟨hs,hu⟩,
        (p8 s hs ⟨depth L x,hu⟩).symm.trans (congrArg g hxval.symm)⟩
    · rintro ⟨⟨s,u⟩,⟨hs,hu⟩,rfl⟩
      exact ⟨_,hpoint s hs ⟨u,hu⟩,p8 s hs ⟨u,hu⟩⟩
  · intro v hv
    ext y
    constructor
    · rintro ⟨x,⟨hx,hxv⟩,rfl⟩
      obtain ⟨s,hs,hxval⟩ := a4R hd oT ⟨x,hx⟩
      rw [hxv] at hxval
      exact ⟨(s,v),⟨hs,rfl⟩,(p8 s hs ⟨v,hv⟩).symm.trans (congrArg g hxval.symm)⟩
    · rintro ⟨⟨s,u⟩,⟨hs,hu⟩,rfl⟩
      change u = v at hu
      subst u
      exact ⟨_,⟨hpoint s hs ⟨v,hv⟩,ahb s ⟨v,hv⟩⟩,p8 s hs ⟨v,hv⟩⟩
end PoincareMT.aY.dO.Annuli.cFi
end
section
open Set Geometry
namespace PoincareMT.aY.dO.Annuli
open aef
local notation "P2" => (ℝ × ℝ)
def dvC (t : ℝ) : Set P2 := {t} ×ˢ Icc (-1 : ℝ) 1
theorem ryd (t : ℝ) :
    c8 ℝ (dvC t) {(t,-1),(t,1)} := by
  let a : ℝ →ᴬ[ℝ] P2 :=
    (ContinuousAffineMap.const ℝ ℝ t).prod (ContinuousAffineMap.id ℝ ℝ)
  have ha : InjOn a (Icc (-1 : ℝ) 1) := fun x _ y _ h => congrArg Prod.snd h
  have hs : a '' Icc (-1 : ℝ) 1 = dvC t := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨rfl,hy⟩
    · rintro ⟨hx,hy⟩
      exact ⟨x.2,hy,Prod.ext hx.symm rfl⟩
  have hb : a '' ({-1,1} : Set ℝ) = {(t,-1),(t,1)} := by
    rw [image_pair]
    rfl
  exact hs ▸ hb ▸ (aa2 (by norm_num : (-1 : ℝ) < 1)).affine_image a ha
theorem ndZ {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dvC t ⊆ source := by
  rintro p ⟨hp,hq⟩
  exact ⟨(hp : p.1 = t) ▸ ht,hq⟩
theorem acl6 : c8 P2 source (frontier source) := by
  have h := (aa2 (by norm_num : (0 : ℝ) < 1)).prod
    (aa2 (by norm_num : (-1 : ℝ) < 1))
  exact h.aGR rfl ▸ h
theorem nd0 (p : P2) :
    p ∈ frontier source ↔ p ∈ source ∧
      (p.1 = 0 ∨ p.1 = 1 ∨ p.2 = -1 ∨ p.2 = 1) := by
  have h := (aa2 (by norm_num : (0 : ℝ) < 1)).prod
    (aa2 (by norm_num : (-1 : ℝ) < 1))
  rw [source,h.aGR rfl]
  simp only [mem_union,mem_prod,mem_insert_iff,mem_singleton_iff,mem_Icc]
  constructor
  · rintro (⟨h|h,hp⟩ | ⟨hp,h|h⟩)
    · exact ⟨⟨by rw [h]; norm_num,hp⟩,Or.inl h⟩
    · exact ⟨⟨by rw [h]; norm_num,hp⟩,Or.inr (Or.inl h)⟩
    · exact ⟨⟨hp,by rw [h]; norm_num⟩,Or.inr (Or.inr (Or.inl h))⟩
    · exact ⟨⟨hp,by rw [h]; norm_num⟩,Or.inr (Or.inr (Or.inr h))⟩
  · rintro ⟨⟨hp,hq⟩,h|h|h|h⟩
    · exact Or.inl ⟨Or.inl h,hq⟩
    · exact Or.inl ⟨Or.inr h,hq⟩
    · exact Or.inr ⟨hp,Or.inl h⟩
    · exact Or.inr ⟨hp,Or.inr h⟩
theorem acl8 {t : ℝ} (ht : t = 0 ∨ t = 1) :
    dvC t ⊆ frontier source := by
  intro p hp
  apply (nd0 p).mpr
  refine ⟨ndZ (by rcases ht with rfl|rfl <;> norm_num) hp,?_⟩
  rcases ht with h|h
  · exact Or.inl (hp.1.trans h)
  · exact Or.inr (Or.inl (hp.1.trans h))
end PoincareMT.aY.dO.Annuli
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
local notation "I" => Icc (-(1 / 4 : ℝ)) (1 / 4)
local notation "Io" => Ioo (-(1 / 4 : ℝ)) (1 / 4)
variable {E : Type*} [Qb E] [Qd ℝ E]
  [FiniteDimensional ℝ E]
theorem acig {R D : Set E} {b : D2 ≃ₜ D}
    (P : bRe R b) (hb : b.f8)
    (F : (V2 × ℝ) → E) (hF : fF F (Q2 ×ˢ I))
    (hFi : InjOn F (Q2 ×ˢ I)) (hFm : MapsTo F (Q2 ×ˢ I) (frontier R))
    (hcenter : ∀ x ∈ Q2, F (x, 0) = P.map (x, 0))
    (hopen : IsOpen ((Subtype.val : frontier R → E) ⁻¹' (F '' (Q2 ×ˢ Io))))
    {w : ℝ} (hw : 0 < w) (hws : w ≤ 1 / 4)
    (sW : MapsTo F (Q2 ×ˢ Icc (-w) w)
      (P.map '' (D2 ×ˢ Ioo (-1 : ℝ) 1))) :
    ∃ g : (V2 × ℝ) → E,
      fF g (D2 ×ˢ Icc (-w) w) ∧
      InjOn g (D2 ×ˢ Icc (-w) w) ∧ MapsTo g (D2 ×ˢ Icc (-w) w) R ∧
      (∀ p ∈ D2 ×ˢ Icc (-w) w, g p ∈ frontier R ↔ p.1 ∈ Q2) ∧
      (∀ x ∈ Q2, ∀ t ∈ Icc (-w) w, g (x, t) = F (x, t)) ∧
      ∀ x : D2, g ((x : V2), 0) = b x := by
  have ax8 (Q : bRe R b)
      (hc : ∀ x ∈ Q2, F (x, 0) = Q.map (x, 0))
      (aq1 : MapsTo F (Q2 ×ˢ Icc (-w) w)
        (Q.map '' (D2 ×ˢ Ioo (-1 : ℝ) 1)))
      (hp : MapsTo F (Q2 ×ˢ Icc 0 w) (Q.map '' (Q2 ×ˢ Ico (0 : ℝ) 1)))
      (hn : MapsTo (F ∘ a9F) (Q2 ×ˢ Icc 0 w)
        (Q.reflected.map '' (Q2 ×ˢ Ico (0 : ℝ) 1))) :
      ∃ g : (V2 × ℝ) → E,
        fF g (D2 ×ˢ Icc (-w) w) ∧
        InjOn g (D2 ×ˢ Icc (-w) w) ∧ MapsTo g (D2 ×ˢ Icc (-w) w) R ∧
        (∀ p ∈ D2 ×ˢ Icc (-w) w, g p ∈ frontier R ↔ p.1 ∈ Q2) ∧
        (∀ x ∈ Q2, ∀ t ∈ Icc (-w) w, g (x, t) = F (x, t)) ∧
        ∀ x : D2, g ((x : V2), 0) = b x := by
    obtain ⟨fp, hpp, hpi, hpm, hpc, hpl, hpb⟩ :=
      knM Q hb F hF hFi hFm hc hw hws aq1 hp
    obtain ⟨hFn, m4Z, m40, hnc, _, m41⟩ :=
      rjV Q F hF hFi hFm hc hopen aq1
    obtain ⟨fn, hnp, hni, hnm, m42, hnl, hnb⟩ :=
      knM Q.reflected hb (F ∘ a9F)
        hFn m4Z m40 hnc hw hws m41 hn
    rw [Q.rjW] at hnm
    exact rjO Q F fp fn hw hpp hnp hpi hni hpm hnm
      hpc m42 hpb hnb hpl hnl
  rcases rjX P F hF hFi hFm hcenter hopen hw hws sW with
    ⟨hp, hn⟩ | ⟨hp, hn⟩
  · exact ax8 P hcenter sW hp hn
  · have hc : ∀ x ∈ Q2, F (x, 0) = P.reflected.map (x, 0) := by
      intro x hx
      change F (x, 0) = P.map (x, -(0 : ℝ))
      rw [neg_zero]
      exact hcenter x hx
    have aq1 : MapsTo F (Q2 ×ˢ Icc (-w) w)
        (P.reflected.map '' (D2 ×ˢ Ioo (-1 : ℝ) 1)) := by
      rw [P.rjY]
      exact sW
    have aEM : P.reflected.reflected.map = P.map := by
      funext p
      change P.map (p.1, - -p.2) = P.map p
      simp only [neg_neg, Prod.eta]
    apply ax8 P.reflected hc aq1 hp
    rwa [aEM]
end PoincareMT.aY.afP
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.aIt
variable {E F X : Type*} [Qb E] [Qd ℝ E]
  [Qb F] [Qd ℝ F]
  {Source : Set E} {Target : Set F} {f : E → X} {g : F → X} {rim : Set F}
theorem acc5
    (C : aIt Source Target f g rim) :
    g '' C.right.space = f '' Source ∩ g '' Target := by
  rw [C.bcY]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy.2, y, hy.1, rfl⟩
  · rintro ⟨hx, y, hy, rfl⟩
    exact ⟨y, ⟨hy, hx⟩, rfl⟩
open Classical in
theorem nci
    (C : aIt Source Target f g rim)
    (hgi : InjOn g Target) (mark : Set X) (p : X)
    (af9 : (f '' Source ∩ g '' Target) ∩ mark = {p})
    (e5g : ∀ i, ∃ y ∈ C.pieces i, g y ∈ mark)
    (lW : ∀ y ∈ C.right.space, g y ∈ mark → y ∈ rim) :
    ∃ (i : C.right.lJ.pZ.ConnectedComponent) (y₀ y₁ : F),
      (∀ k, k = i) ∧ C.right.space = C.pieces i ∧
      c8 ℝ C.right.space (C.right.space ∩ rim) ∧
      y₀ ≠ y₁ ∧ C.right.space ∩ rim = {y₀, y₁} ∧
      g y₀ = p ∧ g y₁ ∉ mark ∧ (C.right.space ∩ rim).ncard = 2 ∧
      f '' Source ∩ g '' Target = g '' C.pieces i := by
  classical
  have hp : p ∈ (f '' Source ∩ g '' Target) ∩ mark :=
    af9.symm ▸ mem_singleton p
  obtain ⟨y₀, hyT, hgp⟩ := hp.1.2
  have hyS : y₀ ∈ C.right.space := C.bcY.symm.subset
    ⟨hyT, hgp.symm ▸ hp.1.1⟩
  obtain ⟨i, hyi⟩ := mem_iUnion.mp (C.cover.subset hyS)
  have acc6 : g y₀ ∈ mark := hgp.symm ▸ hp.2
  have ruN : y₀ ∈ rim := lW y₀ hyS acc6
  have aqP (k) : C.pieces k ⊆ C.right.space :=
    (subset_iUnion C.pieces k).trans C.cover.symm.subset
  have huniq (k) : k = i := by
    obtain ⟨z, hzk, acc7⟩ := e5g k
    have hzS := aqP k hzk
    have ncj := C.bcY.subset hzS
    have hzp : g z = p := mem_singleton_iff.mp (af9.subset
      ⟨⟨ncj.2, z, ncj.1, rfl⟩, acc7⟩)
    have hzy : z = y₀ := hgi ncj.1 hyT (hzp.trans hgp.symm)
    by_contra hki
    exact disjoint_left.mp (C.disjoint hki) (hzy ▸ hzk) hyi
  have oD : C.right.space = C.pieces i := by
    rw [C.cover]
    apply Subset.antisymm
    · intro x hx
      obtain ⟨k, hk⟩ := mem_iUnion.mp hx
      exact huniq k ▸ hk
    · exact subset_iUnion C.pieces i
  have hball : c8 ℝ C.right.space (C.right.space ∩ rim) := by
    rcases C.models i with hball | ⟨n, P, _, _, _, hdisj⟩
    · exact oD.symm ▸ hball
    · exact (disjoint_left.mp hdisj hyi ruN).elim
  obtain ⟨a, b, hab, aHQ⟩ := hball.brT
  have acc8 : y₀ ∈ ({a, b} : Set F) := aHQ.subset ⟨hyS, ruN⟩
  obtain ⟨y₁, hyne, fq⟩ : ∃ y₁ : F, y₀ ≠ y₁ ∧
      C.right.space ∩ rim = {y₀, y₁} := by
    rcases acc8 with rfl | rfl
    · exact ⟨b, hab, aHQ⟩
    · exact ⟨a, hab.symm, aHQ.trans (pair_comm a y₀)⟩
  have hy₁S : y₁ ∈ C.right.space :=
    (fq.symm.subset (mem_insert_of_mem y₀ (mem_singleton y₁))).1
  have acda : g y₁ ∉ mark := by
    intro hm
    have nck := C.bcY.subset hy₁S
    have hgp₁ : g y₁ = p := mem_singleton_iff.mp (af9.subset
      ⟨⟨nck.2, y₁, nck.1, rfl⟩, hm⟩)
    exact hyne (hgi hyT nck.1 (hgp.trans hgp₁.symm))
  refine ⟨i, y₀, y₁, huniq, oD, hball, hyne, fq, hgp,
    acda, hball.i1y, ?_⟩
  rw [← C.acc5, oD]
theorem acdc
    (C : aIt Source Target f g rim)
    (hgi : InjOn g Target) (mark : Set X) (p : X)
    (af9 : (f '' Source ∩ g '' Target) ∩ mark = {p})
    (e5g : ∀ i, ∃ y ∈ C.pieces i, g y ∈ mark)
    (lW : ∀ y ∈ C.right.space, g y ∈ mark → y ∈ rim) :
    Nat.card (ConnectedComponents C.right.space) = 1 := by
  obtain ⟨i, _, _, huniq, _⟩ :=
    C.nci hgi mark p af9 e5g lW
  rw [Nat.card_congr C.intrinsic]
  exact Nat.card_eq_one_iff_exists.mpr ⟨i, huniq⟩
theorem acdd [FiniteDimensional ℝ F]
    (C : aIt Source Target f g rim)
    (hgi : InjOn g Target) (mark : Set X) (p : X)
    (af9 : (f '' Source ∩ g '' Target) ∩ mark = {p})
    (e5g : ∀ i, ∃ y ∈ C.pieces i, g y ∈ mark)
    (lW : ∀ y ∈ C.right.space, g y ∈ mark → y ∈ rim) :
    ∃ H : unitInterval ≃ₜ C.right.space,
      H.f8 ∧ H.symm.f8 ∧ g (H 0) = p ∧ g (H 1) ∉ mark ∧
      (∀ t : unitInterval, (H t : F) ∈ rim ↔ t = 0 ∨ t = 1) ∧
      (∀ t : unitInterval, g (H t) ∈ mark ↔ t = 0) := by
  obtain ⟨_, a, b, _, _, hball, hab, fq, hga, hgb, _⟩ :=
    C.nci hgi mark p af9 e5g lW
  have hpair : c8 ℝ C.right.space {a, b} := fq ▸ hball
  obtain ⟨H, hH, h0, h1⟩ := hpair.aDH hab
  have hzero (t : unitInterval) : (H t : F) = a ↔ t = 0 := by
    rw [← h0]
    exact ⟨fun h => H.injective (Subtype.ext h), fun h => h ▸ rfl⟩
  have hone (t : unitInterval) : (H t : F) = b ↔ t = 1 := by
    rw [← h1]
    exact ⟨fun h => H.injective (Subtype.ext h), fun h => h ▸ rfl⟩
  refine ⟨H, hH, hH.symm, ?_, ?_, ?_, ?_⟩
  · change g (H ⟨0, _⟩ : F) = p
    rw [h0, hga]
  · change g (H ⟨1, _⟩ : F) ∉ mark
    rw [h1]
    exact hgb
  · intro t
    have hm : (H t : F) ∈ rim ↔ (H t : F) ∈ C.right.space ∩ rim :=
      ⟨fun h => ⟨(H t).property, h⟩, fun h => h.2⟩
    rw [hm, fq]
    exact (or_congr (hzero t) (hone t))
  · intro t
    constructor
    · intro ht
      have ncm := C.bcY.subset (H t).property
      have hgp : g (H t) = p := mem_singleton_iff.mp (af9.subset
        ⟨⟨ncm.2, H t, ncm.1, rfl⟩, ht⟩)
      have acde := C.bcY.subset (H 0).property
      apply (hzero t).mp
      have ht0 : (H t : F) = H 0 := hgi ncm.1 acde.1
        ((hgp.trans hga.symm).trans (congrArg g h0.symm))
      exact ht0.trans h0
    · rintro rfl
      change g (H ⟨0, _⟩ : F) ∈ mark
      rw [h0, hga]
      exact (af9.symm.subset (mem_singleton p)).2
end PoincareMT.aY.aIt
namespace PoincareMT.aY.dO.afx
open Metric
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
local notation "Rim" => Set.prod (sphere (0 : V1) 1) (sphere (0 : V2) 1)
end PoincareMT.aY.dO.afx
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
private theorem riC {E : Type*}
    [Qb E] [Qd ℝ E] [FiniteDimensional ℝ E]
    (H : Qa E E)
    (hH : k7 H H.source)
    (hHi : k7 H.symm H.target)
    {p : E} (ell : E →ᴬ[ℝ] ℝ) (hzero : ell (H p) = 0) :
    ∃ G : Qa E E,
      G.source = H.source ∧ G p = 0 ∧
      k7 G G.source ∧
      k7 G.symm G.target ∧
      ∀ x, ell.toAffineMap.linear (G x) = ell (H x) := by
  let a : E ≃ᴬ[ℝ] E := ContinuousAffineEquiv.constVAdd ℝ E (-(H p))
  let G := H.trans a.toHomeomorph.toOpenPartialHomeomorph
  have hGs : G.source = H.source := by
    change H.source ∩ H ⁻¹' (univ : Set E) = H.source
    rw [preimage_univ, inter_univ]
  have hG : k7 G G.source :=
    (adV a.toContinuousAffineMap isOpen_univ).comp hH
  have hGi : k7 G.symm G.target :=
    hHi.comp (adV a.symm.toContinuousAffineMap isOpen_univ)
  refine ⟨G, hGs, ?_, hG, hGi, ?_⟩
  · change -H p + H p = 0
    exact neg_add_cancel _
  · intro x
    change ell.toAffineMap.linear (-H p + H x) = ell (H x)
    rw [show -H p + H x = H x - H p by abel]
    have h := ell.toAffineMap.linearMap_vsub (H x) (H p)
    change ell.toAffineMap.linear (H x - H p) = ell (H x) - ell (H p) at h
    rwa [hzero, sub_zero] at h
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem abE9 {R D : Set V3}
    (hR : j3
      (fun _ : Unit => (Homeomorph.refl V3).toOpenPartialHomeomorph) R)
    (hDR : D ⊆ R)
    (b : closedBall (0 : V2) 1 ≃ₜ D) (hb : b.f8)
    (kZ : ∀ x : closedBall (0 : V2) 1,
      (b x : V3) ∈ frontier R ↔ (x : V2) ∈ sphere (0 : V2) 1)
    {p : V3} (hpD : p ∈ D) (hpR : p ∈ frontier R) :
    ∃ K : Qa V3 ((ℝ × ℝ) × ℝ),
      p ∈ K.source ∧ K.target = interior (alF.box 1) ∧
      k7 K K.source ∧
      k7 K.symm K.target ∧ K p = 0 ∧
      (∀ x ∈ K.source, x ∈ R ↔ 0 ≤ (K x).1.1) ∧
      ∀ x ∈ K.source, x ∈ D ↔ 0 ≤ (K x).1.1 ∧ (K x).2 = 0 := by
  classical
  let z : closedBall (0 : V2) 1 := b.symm ⟨p, hpD⟩
  have hbz : (b z : V3) = p := congrArg Subtype.val (b.apply_symm_apply ⟨p, hpD⟩)
  have hz : (z : V2) ∈ sphere (0 : V2) 1 := (kZ z).mp (hbz.symm ▸ hpR)
  have bav : ap1 (Finset.univ : Finset (Fin 2)) =
      closedBall (0 : V2) 1 := by
    ext x
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
    simp only [ap1, mem_ofPred_eq, Finset.mem_univ, forall_const,
      Real.norm_eq_abs]
  have avH : (z : V2) ∈ frontier (ap1 (Finset.univ : Finset (Fin 2))) := by
    rw [bav, frontier_closedBall _ one_ne_zero]
    exact hz
  obtain ⟨ell, v, H0, hv, m3M, m3N, m3O, hH0, riD⟩ :=
    knl Finset.univ avH
  have hell : ell.toAffineMap.linear ≠ 0 := by
    intro he
    have hv' : ell.toAffineMap.linear v = 1 := hv
    rw [he] at hv'
    norm_num at hv'
  have fnA : ell (H0 z) = 0 := by rw [m3N]; exact m3O
  obtain ⟨H, hHs, hHz, _, hHi, anh⟩ :=
    riC H0 hH0.1 hH0.2 ell fnA
  have kF (x : V2) (hx : x ∈ H.source) :
      x ∈ closedBall (0 : V2) 1 ↔ 0 ≤ ell.toAffineMap.linear (H x) := by
    rw [anh, ← bav]
    exact riD x (hHs.subset hx)
  have cW := H0.aN7 (K := closedBall (0 : V2) 1) ell hell
    (fun x hx => by rw [← bav]; exact riD x hx)
  have fq (x : V2) (hx : x ∈ H.source) :
      x ∈ sphere (0 : V2) 1 ↔ ell.toAffineMap.linear (H x) = 0 := by
    rw [anh, ← frontier_closedBall (0 : V2) one_ne_zero]
    exact (cW.apply_mem_iff (hHs.subset hx)).symm
  obtain ⟨psi, w, G0, hw, hpG0, cG5, lV, crt⟩ := hR.halfspace p hpR
  have aad : psi.toAffineMap.linear ≠ 0 := by
    intro he
    have hw' : psi.toAffineMap.linear w = 1 := hw
    rw [he] at hw'
    norm_num at hw'
  have hG0 : k7 G0 G0.source := by
    have h := (lV ()).1
    exact (h.mono G0.open_source (fun _ hx => ⟨mem_univ _, hx⟩)).congr (fun _ _ => rfl)
  have m3P : k7 G0.symm G0.target := by
    have h := (lV ()).2
    exact (h.mono G0.open_target (fun _ hx => ⟨hx, mem_univ _⟩)).congr (fun _ _ => rfl)
  obtain ⟨G, hGs, hGp, hG, hGi, axV⟩ :=
    riC G0 hG0 m3P psi cG5
  have bpx := G0.aN7 psi aad crt
  have mo (x : closedBall (0 : V2) 1) (hx : (b x : V3) ∈ G.source) :
      0 ≤ psi.toAffineMap.linear (G (b x)) := by
    rw [axV]
    exact (crt (b x) (hGs.subset hx)).mp (hDR (b x).property)
  have hzero (x : closedBall (0 : V2) 1) (hx : (b x : V3) ∈ G.source) :
      psi.toAffineMap.linear (G (b x)) = 0 ↔ (x : V2) ∈ sphere (0 : V2) 1 := by
    rw [axV]
    exact (bpx.apply_mem_iff (hGs.subset hx)).trans (kZ x)
  obtain ⟨K, hpK, hKG, hKt, hK, hKi, hK0, hKA, hKD⟩ :=
    abGh (by simp) b hb z H
      (hHs.symm.subset m3M) hHz hHi ell.toAffineMap.linear hell kF fq G
      (by rw [hbz, hGs]; exact hpG0) (by rw [hbz, hGp]) hG hGi
      psi.toAffineMap.linear aad mo hzero
  refine ⟨K, hbz ▸ hpK, hKt, hK, hKi, ?_, ?_, hKD⟩
  · rwa [hbz] at hK0
  · intro x hx
    have hh : x ∈ R ↔ 0 ≤ psi.toAffineMap.linear (G x) := by
      rw [axV]
      exact crt x (hGs.subset (hKG hx))
    exact hh.trans (hKA x hx)
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "Cube" => closedBall (0 : V2) 1
theorem qOi {E : Type*}
    [Qb E] [Qd ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 3) {R D : Set E}
    (b : Cube ≃ₜ D) (hb : b.f8)
    (kZ : ∀ x : Cube,
      (b x : E) ∈ frontier R ↔ (x : V2) ∈ sphere (0 : V2) 1)
    {p : E} (hpD : p ∈ D) (hpR : p ∈ interior R) :
    ∃ H : Qa E ((ℝ × ℝ) × ℝ),
      p ∈ H.source ∧ H.source ⊆ interior R ∧
      H.target = interior (alF.box 1) ∧
      k7 H H.source ∧
      k7 H.symm H.target ∧ H p = 0 ∧
      ∀ x ∈ H.source, x ∈ D ↔ (H x).2 = 0 := by
  classical
  let z : Cube := b.symm ⟨p, hpD⟩
  have hbz : (b z : E) = p := congrArg Subtype.val (b.apply_symm_apply ⟨p, hpD⟩)
  have bi6 : (z : V2) ∉ sphere (0 : V2) 1 := by
    intro hz
    have cW : p ∈ frontier R := hbz ▸ (kZ z).mpr hz
    exact cW.2 hpR
  have hzint : (z : V2) ∈ interior Cube := by
    by_contra hn
    apply bi6
    rw [← frontier_closedBall (0 : V2) one_ne_zero]
    exact ⟨subset_closure z.property, hn⟩
  let a : V2 ≃ᴬ[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).toContinuousAffineEquiv
  let Q := a '' Cube
  let z0 : ℝ × ℝ := a z
  have hzQ : z0 ∈ Q := mem_image_of_mem a z.property
  have abGK : z0 ∈ interior Q := by
    change a.toHomeomorph z ∈ interior (a.toHomeomorph '' Cube)
    rw [← a.toHomeomorph.image_interior]
    exact mem_image_of_mem a hzint
  let τ : E ≃ᴬ[ℝ] E := ContinuousAffineEquiv.constVAdd ℝ E (-p)
  have hτp : τ p = 0 := by change -p + p = 0; exact neg_add_cancel p
  obtain ⟨u, hu, hbu⟩ := hb
  let f : (ℝ × ℝ) → E := τ ∘ (u ∘ a.symm)
  have hf : fF f Q :=
    (hu.b72 a.symm).postcomp τ.toContinuousAffineMap
  have hfu (x : Cube) : f (a x) = τ (b x) := by
    change τ (u (a.symm (a x))) = τ (b x)
    rw [a.symm_apply_apply, ← hbu x]
  have hfz : f z0 = 0 := by rw [hfu z, hbz, hτp]
  have hinj : InjOn f Q := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    have hval : (b ⟨x, hx⟩ : E) = b ⟨y, hy⟩ := τ.injective
      ((hfu ⟨x, hx⟩).symm.trans (hxy.trans (hfu ⟨y, hy⟩)))
    exact congrArg a (congrArg Subtype.val (b.injective (Subtype.ext hval)))
  obtain ⟨K, hK, hKQ, hfK⟩ := hf
  obtain ⟨L, hL, hLK, hzL⟩ := K.e1E hK {z0}
    (by simpa only [Finset.coe_singleton, singleton_subset_iff, hKQ] using hzQ)
  have hLQ : L.space = Q := hLK.aaN.trans hKQ
  have m3U : z0 ∈ L.vertices := hzL (by simp)
  have hfL : L.n9 f := hLK.a50 hfK
  have bjP : InjOn f L.space := hinj.mono hLQ.subset
  have hsource := L.f8D hL m3U
    (hLQ.symm ▸ abGK) (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  obtain ⟨n, P, hPi, hPe, hPb⟩ := hsource.bIv
  have bc1 : (L.link z0).space ⊆ L.space :=
    SimplicialComplex.zV (fun _ hs => hs.1)
  have hPQ : P.boundary ℝ ⊆ Q := hPb.subset.trans (bc1.trans hLQ.subset)
  obtain ⟨m, P0, fxz, m3V, m3W⟩ :=
    P.brO hPe hPi
      ⟨L, hL, hLQ, hfL⟩ hPQ (hinj.mono hPQ)
  let M := hfL.afc bjP
  have hM : M.faces.Finite := hfL.apx bjP hL
  have h0M : (0 : E) ∈ M.vertices := by
    rw [hfL.aTS]
    exact ⟨z0, m3U, hfz⟩
  have cVc : (M.link 0).space = f '' (L.link z0).space := by
    simpa only [hfz] using hfL.blI bjP m3U
  have m3X : P0.boundary ℝ = (M.link 0).space := by
    rw [m3W, hPb, ← cVc]
  have hMs : M.space = τ '' D := by
    rw [hfL.akX, hLQ]
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨b ⟨x, hx⟩, (b ⟨x, hx⟩).property, (hfu ⟨x, hx⟩).symm⟩
    · rintro ⟨x, hx, rfl⟩
      let t : Cube := b.symm ⟨x, hx⟩
      refine ⟨a t, mem_image_of_mem a t.property, ?_⟩
      rw [hfu t]
      exact congrArg τ (congrArg Subtype.val (b.apply_symm_apply ⟨x, hx⟩))
  let U : Set E := τ.symm ⁻¹' interior R
  have hU : IsOpen U := isOpen_interior.preimage τ.symm.continuous
  have h0U : (0 : E) ∈ U := by
    change τ.symm 0 ∈ interior R
    rw [← hτp, τ.symm_apply_apply]
    exact hpR
  let coords : E ≃L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simpa using hdim)
  obtain ⟨C, forms, J, hC, hcv, h0C, hCU, hdisj, ab8,
    cmr, hrep, hJ, hJC⟩ :=
    M.fuz hM h0M hU h0U coords
  obtain ⟨k, P1, iYA, m3Y, e4n⟩ :=
    M.knp hM P0 m3V fxz m3X
      hC hcv h0C hdisj forms cmr hrep
  have m3Z : ((M.jZ 0).space ∩ frontier C).Nonempty := by
    rw [← e4n]
    exact ⟨P1 0, P1.aWK 0⟩
  have hcone : M.space ∩ C = convexJoin ℝ {0} (P1.boundary ℝ) := by
    rw [e4n, M.gQA hC hcv h0C hdisj m3Z]
    exact ab8
  have gb4 : interior M.space = ∅ := by
    apply M.kcN hM
    intro s hs
    rw [hfL.aq0 bjP] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    have htcard := (L.indep ht).card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    have ht3 : t.card ≤ 3 := by simpa [Module.finrank_prod] using htcard
    rw [hdim]
    exact Finset.card_image_le.trans ht3
  obtain ⟨q, hq⟩ := M.m37 gb4
    (M.vertices_subset_space h0M) hC hcv h0C
  have m38 : P1.boundary ℝ ⊆ frontier C := e4n.subset.trans inter_subset_right
  have hqP : (q : E) ∉ P1.boundary ℝ := fun hx => hq (e4n.subset hx).1
  obtain ⟨d0, d1, hd0, hd1, hcover, hinter, _⟩ :=
    J.gRk hJ hC hcv ⟨0, h0C⟩ hJC hdim
      P1 m3Y iYA m38 q hqP
  obtain ⟨H, hHs, hHt, hH, hHi, hH0, hHD⟩ :=
    m39 hdim hC hcv h0C hd0 hd1 hcover hinter hcone
  let F := τ.toHomeomorph.toOpenPartialHomeomorph.trans H
  have hpF : p ∈ F.source := by
    change p ∈ (univ : Set E) ∧ τ p ∈ H.source
    exact ⟨mem_univ p, by rw [hτp, hHs]; exact h0C⟩
  have hFt : F.target = interior (alF.box 1) := by
    change H.target ∩ H.symm ⁻¹' (univ : Set E) = _
    simp only [preimage_univ, inter_univ, hHt]
  have hF : k7 F F.source :=
    hH.comp (adV τ.toContinuousAffineMap isOpen_univ)
  have hFi : k7 F.symm F.target :=
    (adV τ.symm.toContinuousAffineMap isOpen_univ).comp hHi
  refine ⟨F, hpF, ?_, hFt, hF, hFi, ?_, ?_⟩
  · intro x hx
    have hxU := hCU (interior_subset (hHs.subset hx.2))
    change τ.symm (τ x) ∈ interior R at hxU
    simpa only [τ.symm_apply_apply] using hxU
  · change H (τ p) = 0
    rw [hτp, hH0]
  · intro x hx
    have hτx : τ x ∈ M.space ↔ x ∈ D := by
      rw [hMs]
      constructor
      · rintro ⟨y, hy, heq⟩
        exact τ.injective heq ▸ hy
      · exact mem_image_of_mem τ
    exact hτx.symm.trans (hHD (τ x) hx.2)
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "V" => (V2 × ℝ)
local notation "I" => Icc (-1 : ℝ) 1
variable {E : Type*} [Qb E] [Qd ℝ E]
  [DecidableEq E] {R D : Set E} {b : closedBall (0 : V2) 1 ≃ₜ D}
noncomputable def aqk.apH
    (T : aqk R D b) (s : Finset E) : Set E :=
  T.ad3 s ∩ D
structure dZV
    (T : aqk R D b) {c : E ≃ᴬ[ℝ] V}
    (C : cdk T c) where
  map : Finset E → E × ℝ → E
  afd : ∀ s ∈ T.disk.faces, 2 ≤ s.card →
    fF (map s) (T.apH s ×ˢ I)
  injective : ∀ s ∈ T.disk.faces, 2 ≤ s.card →
    InjOn (map s) (T.apH s ×ˢ I)
  image_eq : ∀ s ∈ T.disk.faces, 2 ≤ s.card →
    map s '' (T.apH s ×ˢ I) = T.ad3 s
  central : ∀ s ∈ T.disk.faces, 2 ≤ s.card →
    ∀ x ∈ T.apH s, map s (x, 0) = x
  proper : ∀ s ∈ T.disk.faces, 2 ≤ s.card →
    ∀ x ∈ T.apH s ×ˢ I,
      map s x ∈ frontier R ↔ x.1 ∈ frontier R
  rim : ∀ s ∈ T.disk.faces, 2 ≤ s.card →
    ∀ x ∈ T.apH s ×ˢ I,
      map s x ∈ T.ak6 s ↔
        x.1 ∈ T.ak6 s ∩ D ∨ x.2 ∈ ({-1, 1} : Set ℝ)
  positive : ∀ s ∈ T.disk.faces, 2 ≤ s.card →
    ∀ p : T.disk.vertices, (p : E) ∈ s → ∀ x ∈ T.apH s ×ˢ I,
      0 ≤ C.labels.height p (map s x) ↔ 0 ≤ x.2
  negative : ∀ s ∈ T.disk.faces, 2 ≤ s.card →
    ∀ p : T.disk.vertices, (p : E) ∈ s → ∀ x ∈ T.apH s ×ˢ I,
      C.labels.height p (map s x) ≤ 0 ↔ x.2 ≤ 0
  restrict : ∀ s ∈ T.disk.faces, 2 ≤ s.card →
    ∀ t ∈ T.disk.faces, s ⊆ t → ∀ x ∈ T.apH t ×ˢ I,
      map s x = map t x
  agrees : ∀ s ∈ T.disk.faces, 2 ≤ s.card →
    ∀ t ∈ T.disk.faces, 2 ≤ t.card →
      ∀ x ∈ (T.apH s ∩ T.apH t) ×ˢ I,
        map s x = map t x
  cEu : ∀ s ∈ T.disk.faces, 2 ≤ s.card →
    ∀ t ∈ T.disk.faces, 2 ≤ t.card →
      map s '' ((T.apH s ∩ T.apH t) ×ˢ I) =
        T.ad3 s ∩ T.ad3 t
  bM0 : ∀ s ∈ T.disk.faces, s.card = 2 → s ∈ T.boundary.faces →
    (fun t : ℝ => map s (s.centroid ℝ id, t)) '' I =
      T.ad3 s ∩ frontier R
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "V" => ((ℝ × ℝ) × ℝ)
variable {E : Type*} [Qb E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  {R D : Set E} {b : closedBall (0 : V2) 1 ≃ₜ D}
theorem aqk.fwZ
    (T : aqk R D b) (p : T.disk.vertices)
    (w : ℝ) (hw : w ≠ 0) :
    c8 V
      (T.ad3 {(p : E)} ∩ {x | 0 ≤ w * ((T.aB3 p).chart x).2})
      ((T.ak6 {(p : E)} ∩ {x | 0 ≤ w * ((T.aB3 p).chart x).2}) ∪
        T.aV1 p) ∧
      (((T.ak6 {(p : E)} ∩
          {x | 0 ≤ w * ((T.aB3 p).chart x).2}) ∪ T.aV1 p) \
        T.aV1 p).Nonempty := by
  classical
  let N := T.aiQ p
  let Z : Set E := {x | 0 ≤ w * ((T.aB3 p).chart x).2}
  obtain ⟨hN, hpN, ab8, _, _⟩ := T.dhH p
  obtain ⟨boundary, g, hg, hgi, hgp, hgint, hnormal, wD, aj9, cW⟩ :=
    T.gbs p w hw
  let c : V ≃L[ℝ] (Fin 3 → ℝ) := ContinuousLinearEquiv.ofFinrankEq
    (by simp [Module.finrank_prod])
  obtain ⟨kF, o9⟩ :=
    hg.m1p hN hgi hpN ab8 hgp hgint c boundary
  have bc1 : (N.link p).space ⊆ N.space :=
    SimplicialComplex.zV (fun _ hs => hs.1)
  have hbase : T.aV1 p = N.space ∩ D := T.eEd p
  have hbody : SimplicialComplex.dhC N.space g boundary =
      T.ad3 {(p : E)} ∩ Z := by
    ext x
    change (x ∈ N.space ∧ (boundary = true → 0 ≤ (g x).1.1) ∧ 0 ≤ (g x).2) ↔
      ((x ∈ N.space ∧ x ∈ R) ∧ 0 ≤ w * ((T.aB3 p).chart x).2)
    by_cases hxN : x ∈ N.space
    · rw [← wD x hxN, hnormal]
      tauto
    · tauto
  have hout : SimplicialComplex.cWx (N.link p).space g boundary =
      ((N.link p).space ∩ R) ∩ Z := by
    ext x
    change (x ∈ (N.link p).space ∧
        (boundary = true → 0 ≤ (g x).1.1) ∧ 0 ≤ (g x).2) ↔
      ((x ∈ (N.link p).space ∧ x ∈ R) ∧ 0 ≤ w * ((T.aB3 p).chart x).2)
    by_cases hxL : x ∈ (N.link p).space
    · rw [← wD x (bc1 hxL), hnormal]
      tauto
    · tauto
  have aaD : SimplicialComplex.duW N.space g boundary =
      ((N.space ∩ frontier R) ∩ Z) ∪ T.aV1 p := by
    ext x
    constructor
    · rintro ⟨hxN, hr, hn, hF | hD⟩
      · have hn' : x ∈ Z := by
          change 0 ≤ w * ((T.aB3 p).chart x).2
          rwa [hnormal x] at hn
        exact Or.inl ⟨⟨hxN, (cW x hxN).mpr hF⟩, hn'⟩
      · exact Or.inr (hbase.symm.subset ⟨hxN, (aj9 x hxN).mpr ⟨hr, hD⟩⟩)
    · rintro (⟨⟨hxN, hxF⟩, hn⟩ | hxB)
      · have hxG := (cW x hxN).mp hxF
        refine ⟨hxN, ?_, (hnormal x).symm ▸ hn, Or.inl hxG⟩
        intro _
        exact hxG.2.ge
      · obtain ⟨hxN, hxD⟩ := hbase.subset hxB
        obtain ⟨hr, hz⟩ := (aj9 x hxN).mp hxD
        exact ⟨hxN, hr, hz.ge, Or.inr hz⟩
  have lW : SimplicialComplex.cWx (N.link p).space g boundary ∪
      SimplicialComplex.duW N.space g boundary =
      (T.ak6 {(p : E)} ∩ Z) ∪ T.aV1 p := by
    have hq : T.ak6 {(p : E)} =
        ((N.link p).space ∩ R) ∪ (N.space ∩ frontier R) := by
      simp only [aqk.ak6,
        Finset.centroid_singleton, id_eq, N,
        aqk.aiQ]
    rw [hout, aaD, hq]
    ext x
    simp only [mem_union, mem_inter_iff]
    tauto
  have hball : c8 V (T.ad3 {(p : E)} ∩ Z)
      ((T.ak6 {(p : E)} ∩ Z) ∪ T.aV1 p) := by
    rwa [hbody, lW] at kF
  refine ⟨hball, ?_⟩
  obtain ⟨x, hx, hnot⟩ := o9.sdiff_nonempty
  refine ⟨x, lW.subset (Or.inl hx), ?_⟩
  intro hxB
  exact hnot ⟨hx, aaD.symm.subset (Or.inr hxB)⟩
end PoincareMT.aY.afP
end
section
open Set Geometry
namespace PoincareMT.aY.afP
local notation "V" => ((ℝ × ℝ) × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem abNS {X : Type*} [Qc X]
    {R : Set X} (hR : IsClosed R) (hreg : closure (interior R) = R)
    {p : X} (hp : p ∈ frontier R) (H : Qa X V)
    (hpH : p ∈ H.source) (hT : H.target = interior (alF.box 1))
    (cW : ∀ x ∈ H.source, x ∈ frontier R ↔ (H x).2 = 0) :
    (∀ x ∈ H.source, x ∈ R ↔ 0 ≤ (H x).2) ∨
      (∀ x ∈ H.source, x ∈ R ↔ (H x).2 ≤ 0) := by
  let P : Set V := H.target ∩ (LinearMap.snd ℝ (ℝ × ℝ) ℝ) ⁻¹' Ioi 0
  let N : Set V := H.target ∩ (LinearMap.snd ℝ (ℝ × ℝ) ℝ) ⁻¹' Iio 0
  have hcv : Convex ℝ H.target := by
    rw [hT, alF.bUT]
    exact (convex_closedBall (0 : V) 1).interior
  have hP : IsPreconnected (H.symm '' P) :=
    (hcv.inter ((convex_Ioi (0 : ℝ)).linear_preimage
      (LinearMap.snd ℝ (ℝ × ℝ) ℝ))).isPreconnected.image H.symm
        (H.continuousOn_symm.mono inter_subset_left)
  have hN : IsPreconnected (H.symm '' N) :=
    (hcv.inter ((convex_Iio (0 : ℝ)).linear_preimage
      (LinearMap.snd ℝ (ℝ × ℝ) ℝ))).isPreconnected.image H.symm
        (H.continuousOn_symm.mono inter_subset_left)
  have baD (x : X) (hx : x ∈ H.source) :
      x ∈ H.symm '' P ↔ 0 < (H x).2 := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [H.right_inv hy.1]
      exact hy.2
    · intro ht
      exact ⟨H x, ⟨H.map_source hx, ht⟩, H.left_inv hx⟩
  have cEf (x : X) (hx : x ∈ H.source) :
      x ∈ H.symm '' N ↔ (H x).2 < 0 := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [H.right_inv hy.1]
      exact hy.2
    · intro ht
      exact ⟨H x, ⟨H.map_source hx, ht⟩, H.left_inv hx⟩
  have hcover : H.source \ frontier R = (H.symm '' P) ∪ (H.symm '' N) := by
    ext x
    constructor
    · rintro ⟨hx, hxf⟩
      have hne : (H x).2 ≠ 0 := fun heq => hxf ((cW x hx).mpr heq)
      rcases lt_or_gt_of_ne hne with ht | ht
      · exact Or.inr ((cEf x hx).mpr ht)
      · exact Or.inl ((baD x hx).mpr ht)
    · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
      · refine ⟨H.map_target hy.1, ?_⟩
        intro hf
        have heq := (cW (H.symm y) (H.map_target hy.1)).mp hf
        rw [H.right_inv hy.1] at heq
        exact (ne_of_gt hy.2) heq
      · refine ⟨H.map_target hy.1, ?_⟩
        intro hf
        have heq := (cW (H.symm y) (H.map_target hy.1)).mp hf
        rw [H.right_inv hy.1] at heq
        exact (ne_of_lt hy.2) heq
  have hzero (x : X) (hx : x ∈ H.source) (ht : (H x).2 = 0) : x ∈ R :=
    hR.frontier_subset ((cW x hx).mpr ht)
  rcases hR.kdL hreg hp H.open_source hpH hP hN hcover with h | h
  · left
    intro x hx
    constructor
    · intro hxR
      by_contra hn
      exact h.2 ((cEf x hx).mpr (lt_of_not_ge hn)) hxR
    · intro ht
      rcases eq_or_lt_of_le ht with heq | hlt
      · exact hzero x hx heq.symm
      · exact interior_subset (h.1 ((baD x hx).mpr hlt))
  · right
    intro x hx
    constructor
    · intro hxR
      by_contra hn
      exact h.2 ((baD x hx).mpr (lt_of_not_ge hn)) hxR
    · intro ht
      rcases eq_or_lt_of_le ht with heq | hlt
      · exact hzero x hx heq
      · exact interior_subset (h.1 ((cEf x hx).mpr hlt))
theorem rlq
    {R : Set V3} (hR : IsClosed R) (hreg : closure (interior R) = R)
    (K : SimplicialComplex ℝ V3) (hK : K.faces.Finite)
    (hKs : K.space = frontier R)
    (hlocal : ∀ x : K.space, ∃ d q : Set V3,
      c8 (ℝ × ℝ) d q ∧ d ⊆ K.space ∧ (x : V3) ∈ d \ q ∧
        IsOpen ((Subtype.val : K.space → V3) ⁻¹' (d \ q))) :
    j3 (fun _ : Unit => (Homeomorph.refl V3).toOpenPartialHomeomorph) R := by
  classical
  refine ⟨fun x => ⟨(), mem_univ x⟩, ?_, hR, ?_⟩
  · intro i j
    exact (Homeomorph.refl V3).toOpenPartialHomeomorph.kip
  · intro x hx
    obtain ⟨H, hxH, hHx, hHt, apQ, _, hHS⟩ :=
      q0p (by simp) K hK hlocal (hKs.symm ▸ hx)
    have cW : ∀ y ∈ H.source, y ∈ frontier R ↔ (H y).2 = 0 := by
      simpa only [hKs] using hHS
    let c : V3 ≃L[ℝ] V := ContinuousLinearEquiv.ofFinrankEq (by simp)
    let B := H.transHomeomorph c.symm.toHomeomorph
    have aXD : B ∈ jz V3 := by
      apply (amL B).mpr
      have h := (adV
        c.symm.toContinuousAffineEquiv.toContinuousAffineMap isOpen_univ).comp apQ
      change k7 (fun y => c.symm (H y)) H.source
      simpa only [preimage_univ, inter_univ, Function.comp_def,
        ContinuousLinearEquiv.coe_toContinuousAffineEquiv,
        ContinuousAffineEquiv.coe_toContinuousAffineMap] using h
    let ell : V3 →ᴬ[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).toContinuousAffineMap.comp
        c.toContinuousAffineEquiv.toContinuousAffineMap
    have hell (y : V3) : ell (B y) = (H y).2 := by
      change (c (c.symm (H y))).2 = (H y).2
      rw [c.apply_symm_apply]
    have hw : ell.contLinear (c.symm ((0 : ℝ × ℝ), 1)) = 1 := by
      change (c (c.symm ((0 : ℝ × ℝ), 1))).2 = 1
      rw [c.apply_symm_apply]
    have hxB : x ∈ B.source := hxH
    have hzero : ell (B x) = 0 := by rw [hell, hHx]; rfl
    have lV (i : Unit) :
        (Homeomorph.refl V3).toOpenPartialHomeomorph.symm.trans B ∈
          jz V3 := by
      exact (jz V3).trans (jz V3).id_mem aXD
    rcases abNS hR hreg hx H hxH hHt cW with h | h
    · refine ⟨ell, c.symm ((0 : ℝ × ℝ), 1), B, hw, hxB, hzero, lV, ?_⟩
      intro y hy
      rw [hell]
      exact h y hy
    · refine ⟨-ell, -(c.symm ((0 : ℝ × ℝ), 1)), B, ?_, hxB, ?_, lV, ?_⟩
      · change - (ell.contLinear (- (c.symm ((0 : ℝ × ℝ), 1)))) = 1
        rw [map_neg, neg_neg, hw]
      · change -ell (B x) = 0
        rw [hzero, neg_zero]
      · intro y hy
        change y ∈ R ↔ 0 ≤ -ell (B y)
        rw [hell, neg_nonneg]
        exact h y hy
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY
variable {E : Type*} [Qb E] [Qd ℝ E]
  [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem abIE {S C V : Set E}
    (aMn : bY7 S C)
    (hV : IsOpen V) (hVc : IsConnected V) (hVf : frontier V = S)
    (hVC : V ⊆ interior C) :
    c8 ((ℝ × ℝ) × ℝ) (closure V) S := by
  obtain ⟨U, hU, hUc, hUf, hUC, hUB, hUE⟩ := aMn
  have nZ : (U ∩ V).Nonempty := by
    by_contra nZ
    let Z := frontier (C ×ˢ Icc (-1 : ℝ) 1)
    let Q : Set Z := (Subtype.val : Z → E × ℝ) ⁻¹'
      ((Z \ U ×ˢ {1}) \ S ×ˢ {1})
    let W : Set Z := (Subtype.val : Z → E × ℝ) ⁻¹' (V ×ˢ {1})
    have hQ : IsPreconnected Q := by
      apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
      have hsubset : ((Z \ U ×ˢ {(1 : ℝ)}) \ S ×ˢ {1}) ⊆ Z :=
        sdiff_subset.trans sdiff_subset
      rw [image_preimage_eq_of_subset (by simpa using hsubset)]
      exact hUE.bnp.isPreconnected
    have hW : IsOpen W := gTs hV hVC
    have hWf : frontier W =
        (Subtype.val : Z → E × ℝ) ⁻¹' (S ×ˢ {1}) := by
      rw [mN8 hV hVC, hVf]
    have hdis : Disjoint (frontier W) Q := by
      rw [hWf]
      exact Set.disjoint_left.mpr fun _ hx hy => hy.2 hx
    obtain ⟨x, hx⟩ := hVc.nonempty
    have hxC : x ∈ C := interior_subset (hVC hx)
    have ci3 : (x, (1 : ℝ)) ∈ Z :=
      dgS (Subset.rfl : C ⊆ C) ⟨hxC, rfl⟩
    have abIF : x ∉ U := fun hxU => nZ ⟨x, hxU, hx⟩
    have m4K : x ∉ S := by
      rw [← hVf, frontier, hV.interior_eq]
      exact fun h => h.2 hx
    have hQW : (Q ∩ W).Nonempty := by
      refine ⟨⟨(x, 1), ci3⟩, ⟨⟨ci3, ?_⟩, ?_⟩, hx, rfl⟩
      · exact fun h => abIF h.1
      · exact fun h => m4K h.1
    have a1B : Q ⊆ W := hQ.aTT hW hdis hQW
    have fuB : (x, (-1 : ℝ)) ∈ Z := by
      dsimp [Z]
      rw [frontier_prod_eq, frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1)]
      exact Or.inl ⟨subset_closure hxC, by simp⟩
    have iQr : (⟨(x, -1), fuB⟩ : Z) ∈ Q := by
      refine ⟨⟨fuB, ?_⟩, ?_⟩ <;> intro h <;> norm_num at h
    have hbad := (a1B iQr).2
    norm_num at hbad
  have hUV : U ⊆ V := by
    apply hUc.isPreconnected.aTT hV
    · rw [hVf, ← hUf, frontier, hU.interior_eq]
      exact Set.disjoint_left.mpr fun _ hx hy => hx.2 hy
    · exact nZ
  have hVU : V ⊆ U := by
    apply hVc.isPreconnected.aTT hU
    · rw [hUf, ← hVf, frontier, hV.interior_eq]
      exact Set.disjoint_left.mpr fun _ hx hy => hx.2 hy
    · obtain ⟨x, hxU, hxV⟩ := nZ
      exact ⟨x, hxV, hxU⟩
  rwa [Subset.antisymm hUV hVU] at hUB
omit [FiniteDimensional ℝ E] in
theorem rjk
    (e : Qa (Fin 3 → ℝ) E)
    (hsource : closedBall (0 : Fin 3 → ℝ) 1 ⊆ e.source)
    {N : Set (Fin 3 → ℝ)} (hPL : k7 e N)
    (hN : sphere (0 : Fin 3 → ℝ) 1 ⊆ N) :
    (e.homeomorphOfImageSubsetSource
      (sphere_subset_closedBall.trans hsource) rfl).f8 := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKB, _⟩, _⟩, _⟩ :=
    (arl : c8 (Fin 3 → ℝ)
      (closedBall (0 : Fin 3 → ℝ) 1) (sphere (0 : Fin 3 → ℝ) 1))
  let L := K.aVZ (closedBall (0 : Fin 3 → ℝ) 1)
  have hL : L.faces.Finite := K.a8i _ hK
  have hLs : L.space = sphere (0 : Fin 3 → ℝ) 1 := by
    rw [K.a8j isClosed_closedBall (convex_closedBall _ _)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩ hKB,
      frontier_closedBall _ one_ne_zero]
  refine ⟨e, ?_, fun _ => rfl⟩
  rw [← hLs]
  exact hPL.afb L hL (hLs.subset.trans hN)
omit [FiniteDimensional ℝ E] in
theorem abIG
    (e : Qa (Fin 3 → ℝ) E)
    (hsource : closedBall (0 : Fin 3 → ℝ) 1 ⊆ e.source)
    {C : Set E} (hC : e '' closedBall (0 : Fin 3 → ℝ) 1 ⊆ interior C)
    (aMn : bY7 (e '' sphere (0 : Fin 3 → ℝ) 1) C) :
    c8 ((ℝ × ℝ) × ℝ)
      (e '' closedBall (0 : Fin 3 → ℝ) 1)
      (e '' sphere (0 : Fin 3 → ℝ) 1) := by
  let V := e '' ball (0 : Fin 3 → ℝ) 1
  have chN : ball (0 : Fin 3 → ℝ) 1 ⊆ e.source :=
    ball_subset_closedBall.trans hsource
  have hV : IsOpen V := e.isOpen_image_of_subset_source isOpen_ball chN
  have hVc : IsConnected V :=
    (isConnected_ball (x := (0 : Fin 3 → ℝ)) zero_lt_one).image e
      (e.continuousOn.mono chN)
  have hclosure : closure V = e '' closedBall (0 : Fin 3 → ℝ) 1 := by
    have hc : closure (ball (0 : Fin 3 → ℝ) 1) = closedBall 0 1 :=
      closure_ball _ one_ne_zero
    have hcompact : Qe (closure (ball (0 : Fin 3 → ℝ) 1)) := by
      rw [hc]
      exact isCompact_closedBall _ _
    have hcont : ContinuousOn e (closure (ball (0 : Fin 3 → ℝ) 1)) := by
      rw [hc]
      exact e.continuousOn.mono hsource
    simpa only [hc] using (image_closure_of_isCompact hcompact hcont).symm
  have cW : frontier V = e '' sphere (0 : Fin 3 → ℝ) 1 := by
    rw [frontier, hV.interior_eq, hclosure]
    rw [← (e.injOn.mono hsource).image_sdiff_subset ball_subset_closedBall]
    congr 1
    ext x
    simp only [mem_sdiff, mem_closedBall, mem_ball, mem_sphere,
      not_lt, le_antisymm_iff]
  have akj := abIE aMn hV hVc cW
    ((image_mono ball_subset_closedBall).trans hC)
  rwa [hclosure] at akj
theorem abIH
    (e : Qa (Fin 3 → ℝ) E)
    (hsource : closedBall (0 : Fin 3 → ℝ) 1 ⊆ e.source)
    {N : Set (Fin 3 → ℝ)} (hPL : k7 e N)
    (hN : sphere (0 : Fin 3 → ℝ) 1 ⊆ N)
    {C : Set E} (hC : e '' closedBall (0 : Fin 3 → ℝ) 1 ⊆ interior C)
    (aMn : bY7 (e '' sphere (0 : Fin 3 → ℝ) 1) C) :
    ∃ g : closedBall (0 : Fin 3 → ℝ) 1 ≃ₜ
        e '' closedBall (0 : Fin 3 → ℝ) 1,
      g.f8 ∧
      (∀ x : sphere (0 : Fin 3 → ℝ) 1,
        (g ⟨x, sphere_subset_closedBall x.property⟩ : E) = e x) ∧
      ∃ A : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ),
        (∀ x : closedBall (0 : Fin 3 → ℝ) 1, A x = e.symm (g x)) ∧
        (∀ x, 1 ≤ ‖x‖ → A x = x) ∧
        Nonempty (ContinuousMap.HomotopyWith
          (ContinuousMap.id (Fin 3 → ℝ)) ⟨A, A.continuous⟩
          (fun f => IsHomeomorph f ∧ ∀ x, 1 ≤ ‖x‖ → f x = x)) := by
  let h := e.homeomorphOfImageSubsetSource hsource rfl
  let eb := e.homeomorphOfImageSubsetSource
    (sphere_subset_closedBall.trans hsource) rfl
  have ht := abIG e hsource hC aMn
  have heb : eb.f8 := rjk e hsource hPL hN
  have fq (x : sphere (0 : Fin 3 → ℝ) 1) :
      h ⟨x, sphere_subset_closedBall x.property⟩ =
        ⟨eb x, ht.1 (eb x).property⟩ := Subtype.ext rfl
  obtain ⟨g, hg, hgb, A, hA, hfix, hHt⟩ :=
    Homeomorph.abII h ht eb heb fq
  refine ⟨g, hg, ?_, A, ?_, hfix, hHt⟩
  · intro x
    exact congrArg Subtype.val (hgb x)
  · intro x
    exact hA x
end PoincareMT.aY
end
section
open Set Geometry
namespace Homeomorph
variable {E F : Type*}
  [Qb E] [Qd ℝ E] [FiniteDimensional ℝ E]
  [Qb F] [Qd ℝ F] [FiniteDimensional ℝ F]
theorem f8.abEI
    {s : Set E} {T : Set F} {e : s ≃ₜ frontier T} (he : e.f8)
    (hT : Qe T) (bun : Convex ℝ T) (bqc : (interior T).Nonempty)
    (ci4 : Module.finrank ℝ F = 3) (ciK : Module.finrank ℝ E = 3)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {C : Set E} (hC : Qe C) (a3t : Convex ℝ C) (hKC : K.space = C)
    {p : E} (hpC : p ∈ interior C) (hps : p ∈ s)
    (A : E →ᵃ[ℝ] ℝ) (hA : A.linear ≠ 0)
    (hmax : ∀ x ∈ s, A x ≤ A p) (iX8 : s ∩ {x | A x = A p} = {p})
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c ∈ Ioo (A p - ε) (A p), ∃ d : Set E,
      c8 (ℝ × ℝ) d (s ∩ {x | A x = c}) ∧
      (∀ x ∈ d, A x = c) ∧ d ∩ s = s ∩ {x | A x = c} ∧
      c8 ((ℝ × ℝ) × ℝ) (convexJoin ℝ {p} d)
        (d ∪ (s ∩ {x | c ≤ A x})) ∧
      convexJoin ℝ {p} d ∩ s = s ∩ {x | c ≤ A x} ∧
      convexJoin ℝ {p} d ⊆ {x | A x ∈ Icc c (A p)} ∧
      convexJoin ℝ {p} d ∩ {x | A x = c} = d ∧
      convexJoin ℝ {p} d ∩ {x | A x = A p} = {p} ∧
      d ⊆ interior C ∧ convexJoin ℝ {p} d ⊆ interior C ∧
      c8 ((ℝ × ℝ) × ℝ)
        (frontier (C ×ˢ Icc (-1 : ℝ) 1) \ interior (convexJoin ℝ {p} d) ×ˢ {1})
        ((d ∪ (s ∩ {x | c ≤ A x})) ×ˢ {(1 : ℝ)}) := by
  let B := AffineMap.const ℝ E (A p) - A
  have hB : B.linear ≠ 0 := by simpa [B] using hA
  have hpB : B p = 0 := by simp [B]
  have abHu : ∀ x ∈ s, 0 ≤ B x := by
    intro x hx
    change 0 ≤ A p - A x
    exact sub_nonneg.mpr (hmax x hx)
  have bx7 : s ∩ {x | B x = 0} = {p} := by
    have hset : {x | B x = 0} = {x | A x = A p} := by
      ext x
      change A p - A x = 0 ↔ A x = A p
      rw [sub_eq_zero, eq_comm]
    rw [hset, iX8]
  obtain ⟨β, hβ, d, hd, aiW, cnE, hball, kS, sW, hdC, m4g,
      ayC⟩ :=
    he.rhJ hT bun bqc ci4 ciK K hK
      hC a3t hKC hpC hps B hB hpB abHu bx7 hε
  let c := A p - β
  have hc : c ∈ Ioo (A p - ε) (A p) := by
    constructor <;> dsimp [c] <;> linarith [hβ.1, hβ.2]
  have oW : {x | B x = β} = {x | A x = c} := by
    ext x
    change A p - A x = β ↔ A x = A p - β
    constructor <;> intro h <;> linarith
  have hsub : {x | B x ≤ β} = {x | c ≤ A x} := by
    ext x
    change A p - A x ≤ β ↔ A p - β ≤ A x
    constructor <;> intro h <;> linarith
  have iCQ : {x | B x ∈ Icc 0 β} = {x | A x ∈ Icc c (A p)} := by
    ext x
    change (0 ≤ A p - A x ∧ A p - A x ≤ β) ↔
      (A p - β ≤ A x ∧ A x ≤ A p)
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [oW] at hd cnE
  rw [hsub] at hball kS ayC
  rw [iCQ] at sW
  have hdA : ∀ x ∈ d, A x = c := by
    intro x hx
    have h := aiW x hx
    change A p - A x = β at h
    change A x = A p - β
    linarith
  have hbase : convexJoin ℝ {p} d ∩ {x | A x = c} = d :=
    A.abHv hc.2.ne' hdA
  have cMO : convexJoin ℝ {p} d ∩ {x | A x = A p} = {p} :=
    A.abHw hc.2.ne' hdA (hd.sdiff_nonempty.mono sdiff_subset)
  exact ⟨c, hc, d, hd, hdA, cnE, hball, kS, sW, hbase, cMO,
    hdC, m4g, ayC⟩
end Homeomorph
end
section
open Set Geometry alF
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qd ℝ E]
  [FiniteDimensional ℝ E]
theorem abR5
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {C S d : Set E} (hC : Qe C) (hcv : Convex ℝ C)
    (hKC : K.space = C) (hzero : (0 : E) ∈ interior C)
    (A : E →ₗ[ℝ] ℝ) (hA : A ≠ 0) (hdim : Module.finrank ℝ E = 3)
    {n : ℕ} (P : Polygon E (n + 3)) (hP : P.vH)
    (amM : Function.Injective P) (hPS : P.boundary ℝ = frontier C ∩ S)
    (p : Bool → E) (hp : p false ≠ p true)
    (a35 : P.boundary ℝ ∩ {x | A x = 0} = {p false, p true})
    (gb6 : ∃ x ∈ P.boundary ℝ, A x < 0)
    (iYD : ∃ x ∈ P.boundary ℝ, 0 < A x)
    (hd : c8 (ℝ × ℝ) d (S ∩ {x | A x = 0}))
    (aiW : d ⊆ {x | A x = 0})
    (ψ : Bool → (ℝ × ℝ) → E) (hinj : ∀ j, Function.Injective (ψ j))
    (aV4 : ∀ j, ψ j 0 = p j) (r : Bool → ℝ) (hr : ∀ j, 0 < r j)
    (ju : ∀ j x, A (ψ j x) = x.1)
    (axH : ∀ (i : Bool × Bool) (j : Bool),
      cjn (ψ j) (frontier C) S
        (frontier C ∩ (S ∪ {x | A x = 0})) (p j) (p (!j)) A
        (if i.1 then -r j else r j) (if i.2 then -r j else r j))
    (δ : Bool → ℝ) (hδ : ∀ j, 0 < δ j)
    (kH : ∀ j z, |z| ≤ δ j → (ψ j (0, z) ∈ d ↔ 0 ≤ z))
    (L : Bool → E ≃L[ℝ] ((ℝ × ℝ) × ℝ))
    (fO : ∀ j x, (L j (ψ j x)).1.1 = x.1)
    (hlast : ∀ j x, (L j (ψ j x)).2 = x.2)
    (T : SimplicialComplex ℝ ((ℝ × ℝ) × ℝ)) (hT : T.faces.Finite)
    {D : Set ((ℝ × ℝ) × ℝ)} (hD : Qe D) (brQ : Convex ℝ D)
    (hTD : T.space = D) (asP : (0 : (ℝ × ℝ) × ℝ) ∈ interior D)
    (σ : Bool → ℝ) (bKs : σ false < 0) (a6u : 0 < σ true)
    (hLp : ∀ j, L j (p j) = ((0, σ j), 0))
    (hpD : ∀ j, L j (p j) ∈ frontier D)
    (m6K : ∀ j, L j '' (ψ j '' base (r j)) ⊆ frontier D)
    (hdis : Disjoint (ψ false '' base (r false)) (ψ true '' base (r true)))
    (bc2 : Disjoint (L false '' (ψ false '' base (r false)))
      (L true '' (ψ true '' base (r true)))) :
    ∃ H : frontier C ≃ₜ frontier D, H.f8 ∧
      (∀ i j (x : frontier C), (x : E) ∈ ψ j '' c5P (r j) i →
        (H x : (ℝ × ℝ) × ℝ) = L j x) ∧
      (∀ x : frontier C, 0 ≤ A x ↔ 0 ≤ (H x : (ℝ × ℝ) × ℝ).1.1) ∧
      (∀ x : frontier C, A x ≤ 0 ↔ (H x : (ℝ × ℝ) × ℝ).1.1 ≤ 0) ∧
      ∀ x : frontier C, (x : E) ∈ S ↔ (H x : (ℝ × ℝ) × ℝ).2 = 0 := by
  have hPC : P.boundary ℝ ⊆ frontier C := hPS.subset.trans inter_subset_left
  obtain ⟨arc, disk, aPM, cxh, aSZ, kS, hpair, oL,
    r7, duH, ace, iZe⟩ :=
    K.abRF hK hC hcv hKC hdim A.toAffineMap
      hzero (map_zero A) P hP amM hPC hp a35 gb6 iYD
  have aar : (⋃ i, arc i) = frontier C ∩ (S ∪ {x | A x = 0}) := by
    rw [r7, hPS]
    ext x
    simp only [mem_inter_iff, mem_union, mem_ofPred_eq]
    tauto
  have e22 (i : Bool) : arc (true, i) =
      (frontier C ∩ S) ∩ {x | bc6.bHh i (A x)} := by
    rw [ace i, hPS]
    rfl
  have m6L (i : Bool × Bool) (j : Bool) :
      cjn (ψ j) (frontier C) S (⋃ k, arc k) (p j) (p (!j)) A
        (if i.1 then -r j else r j) (if i.2 then -r j else r j) := by
    rw [aar]
    exact axH i j
  exact abPJ A hA hdim arc disk p hp aPM cxh
    aSZ kS hpair oL duH e22 iZe hd aiW ψ hinj aV4
    r hr ju m6L δ hδ kH L fO hlast T hT hD brQ hTD asP σ
    bKs a6u hLp hpD m6K hdis bc2
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Set
variable {E : Type*} [Qb E] [Qd ℝ E]
  [FiniteDimensional ℝ E]
theorem bY7.abEo
    {B T s d C : Set E} (A : E → ℝ) {c : ℝ}
    (hdim : Module.finrank ℝ E = 3)
    (hB : c8 ((ℝ × ℝ) × ℝ) B (d ∪ (s ∩ {x | A x ≤ c})))
    (hT : c8 ((ℝ × ℝ) × ℝ) T (d ∪ (s ∩ {x | c ≤ A x})))
    (hBE : c8 ((ℝ × ℝ) × ℝ)
      (frontier (C ×ˢ Icc (-1 : ℝ) 1) \ interior B ×ˢ {1})
      ((d ∪ (s ∩ {x | A x ≤ c})) ×ˢ {(1 : ℝ)}))
    (hTE : c8 ((ℝ × ℝ) × ℝ)
      (frontier (C ×ˢ Icc (-1 : ℝ) 1) \ interior T ×ˢ {1})
      ((d ∪ (s ∩ {x | c ≤ A x})) ×ˢ {(1 : ℝ)}))
    (hd : c8 (ℝ × ℝ) d (s ∩ {x | A x = c}))
    (aiW : d ⊆ {x | A x = c}) (cnE : d ∩ s = s ∩ {x | A x = c})
    (gbR : B ⊆ {x | A x ≤ c}) (gbS : T ⊆ {x | c ≤ A x})
    (fxo : T ∩ {x | A x = c} = d)
    (jG : (s ∩ {x | A x < c}).Nonempty)
    (j4 : (s ∩ {x | c < A x}).Nonempty)
    (hBC : B ⊆ interior C) (hTC : T ⊆ interior C)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hC : Qe C) (a3t : Convex ℝ C) (aYC : (interior C).Nonempty)
    (hKC : K.space = C) : bY7 s C := by
  let b := s ∩ {x | A x ≤ c}
  let t := s ∩ {x | c ≤ A x}
  let q := s ∩ {x | A x = c}
  have oq : Module.finrank ℝ ((ℝ × ℝ) × ℝ) = Module.finrank ℝ E := by
    simp [Module.finrank_prod, hdim]
  have abR6 : Module.finrank ℝ ((ℝ × ℝ) × ℝ) = 3 := by
    simp [Module.finrank_prod]
  have hbd : b ∩ d = q := by
    apply Subset.antisymm
    · exact fun _ hx => cnE.subset ⟨hx.2, hx.1.1⟩
    · intro x hx
      have hxc : A x = c := hx.2
      exact ⟨⟨hx.1, hxc.le⟩, hd.1 hx⟩
  have htd : t ∩ d = q := by
    apply Subset.antisymm
    · exact fun _ hx => cnE.subset ⟨hx.2, hx.1.1⟩
    · intro x hx
      have hxc : A x = c := hx.2
      exact ⟨⟨hx.1, hxc.symm.le⟩, hd.1 hx⟩
  have hB' : c8 ((ℝ × ℝ) × ℝ) B (b ∪ d) := by
    simpa only [b, union_comm] using hB
  have hT' : c8 ((ℝ × ℝ) × ℝ) T (t ∪ d) := by
    simpa only [t, union_comm] using hT
  have bLM : ((b ∪ d) \ d).Nonempty := by
    obtain ⟨x, hxs, hxc⟩ := jG
    change A x < c at hxc
    exact ⟨x, Or.inl ⟨hxs, hxc.le⟩, fun hx => hxc.ne (aiW hx)⟩
  have fhJ : ((t ∪ d) \ d).Nonempty := by
    obtain ⟨x, hxs, hcx⟩ := j4
    change c < A x at hcx
    exact ⟨x, Or.inl ⟨hxs, hcx.le⟩, fun hx => hcx.ne' (aiW hx)⟩
  have kH {R w : Set E}
      (hR : c8 ((ℝ × ℝ) × ℝ) R (w ∪ d))
      (hwd : w ∩ d = q) (hout : ((w ∪ d) \ d).Nonempty) :
      c8 (ℝ × ℝ) w q := by
    have h := hR.cc1 abR6 hd subset_union_right hout
    change c8 (ℝ × ℝ) ((w ∪ d) \ (d \ q)) q at h
    have iEX : (w ∪ d) \ (d \ q) = w := by
      ext x
      have hwdx : (x ∈ w ∧ x ∈ d) ↔ x ∈ q := Set.ext_iff.mp hwd x
      change ((x ∈ w ∨ x ∈ d) ∧ ¬ (x ∈ d ∧ x ∉ q)) ↔ x ∈ w
      tauto
    rwa [iEX] at h
  have hb := kH hB' hbd bLM
  have ht := kH hT' htd fhJ
  have hBT : B ∩ T = d := abR7 A gbR gbS fxo
    (subset_union_left.trans hB.1)
  have cAJ : closure (interior B) = B := hB'.bJ9 oq
  have e1n : closure (interior T) = T := hT'.bJ9 oq
  have hBf : frontier (interior B) = b ∪ d := hB'.dYC oq
  have hTf : frontier (interior T) = t ∪ d := hT'.dYC oq
  have bLN : c8 ((ℝ × ℝ) × ℝ) (closure (interior B)) (b ∪ d) := by
    rwa [cAJ]
  have hTcl : c8 ((ℝ × ℝ) × ℝ) (closure (interior T)) (t ∪ d) := by
    rwa [e1n]
  have knc : c8 ((ℝ × ℝ) × ℝ)
      (frontier (C ×ˢ Icc (-1 : ℝ) 1) \ interior B ×ˢ {1}) ((b ∪ d) ×ˢ {(1 : ℝ)}) := by
    simpa only [b, union_comm] using hBE
  have hTE' : c8 ((ℝ × ℝ) × ℝ)
      (frontier (C ×ˢ Icc (-1 : ℝ) 1) \ interior T ×ˢ {1}) ((t ∪ d) ×ˢ {(1 : ℝ)}) := by
    simpa only [t, union_comm] using hTE
  have hcover : b ∪ t = s := by
    ext x
    have h := le_total (A x) c
    change ((x ∈ s ∧ A x ≤ c) ∨ (x ∈ s ∧ c ≤ A x)) ↔ x ∈ s
    tauto
  obtain ⟨hconn, cW, hbody, hext⟩ := rmS
    hdim hb ht hd hbd htd isOpen_interior isOpen_interior
    (cAJ.symm ▸ hBC) (e1n.symm ▸ hTC) hBf hTf
    (by rwa [cAJ, e1n]) bLN hTcl knc hTE' K hK hC a3t aYC hKC
  simp only [cAJ, e1n, hcover] at hconn cW hbody hext
  have aor : closure (interior (B ∪ T)) ⊆ interior C :=
    (closure_minimal interior_subset (hB.isCompact.isClosed.union hT.isCompact.isClosed)).trans
      (union_subset hBC hTC)
  exact ⟨interior (B ∪ T), isOpen_interior, hconn, cW, aor, hbody, hext⟩
end Set
end
section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
theorem qGu
    (c : ConnectedComponents (bDO F T hT P)) :
    ∃ x : azS F T hT,
      ConnectedComponents.mk (azT F T hT P x) = c := by
  let H := gPS F T hT P
  obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe (H.symm c)
  refine ⟨x, ?_⟩
  change H (ConnectedComponents.mk x) = c
  rw [hx, H.apply_symm_apply]
theorem aaaG
    (N : aKf.{u}) (hF : ayj F)
    (hepsilon : F.parameters.epsilon ≤ N.l8) :
    ∃ t : Set.Ico (F.event T hT).kQ T,
      (F.event T hT).aRp < t.val ∧ t.val ∈ F.vO ∧
      ∃ x : ConnectedComponents (bDO F T hT P) → azS F T hT,
      ∃ region : ConnectedComponents (bDO F T hT P) →
          Set (F.slice t.val).carrier,
        (∀ c, ConnectedComponents.mk (azT F T hT P (x c)) = c) ∧
        (∀ c, region c = (F.event T hT).abr t ''
          closure (connectedComponentIn (F.event T hT).acuᶜ (x c).val)) ∧
        (∀ c, IsConnected (region c)) ∧
        (∀ c, Qe (region c)) ∧
        (∀ c y, y ∈ region c →
          ajR F t.val y F.parameters.epsilon F.parameters.C) ∧
        (∀ c,
          (∃ H : avV (F.metric t.val),
            H.X = region c ∧ H.epsilon = F.parameters.epsilon ∧
            H.bIU = N.l8 ∧ H.aan = F.parameters.C ∧
            Nonempty (cIv (F.metric t.val) H)) ∨
          (∃ Q : aBD (F.metric t.val) (F.connection t.val) F.parameters.C,
            region c ⊆ Q.carrier) ∨
          (∃ Q : amn (F.metric t.val) F.parameters.epsilon,
            region c ⊆ Q.carrier)) := by
  classical
  obtain ⟨t, ht, f45, _, adh⟩ := qGv F hF T hT
  choose x hx using qGu F T hT P
  let region : ConnectedComponents (bDO F T hT P) →
      Set (F.slice t.val).carrier := fun c =>
    (F.event T hT).abr t ''
      closure (connectedComponentIn (F.event T hT).acuᶜ (x c).val)
  have hconnected (c) : IsConnected (region c) :=
    (isConnected_connectedComponentIn_iff.mpr (x c).property).closure.image _
      ((F.event T hT).abr t).continuous.continuousOn
  have hcompact (c) : Qe (region c) :=
    (f46 F T hT (x c).val).image
      ((F.event T hT).abr t).continuous
  have ae8 (c) : ∀ y ∈ region c,
      ajR F t.val y F.parameters.epsilon F.parameters.C := by
    rintro y ⟨z, hz, rfl⟩
    apply adh z
    rw [aaaH F T hT (x c).val (x c).property] at hz
    exact connectedComponentIn_subset _ _ hz
  refine ⟨t, ht, f45, x, region, hx, fun _ => rfl,
    hconnected, hcompact, ae8, ?_⟩
  intro c
  exact qGw N F t.val (hconnected c) (ae8 c) hepsilon
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
noncomputable local instance cappedRegionChartedSpace :
    ChartedSpace cZ (bDO F T hT P) :=
  f5a F T hT P
theorem qHm (i j : Fin (F.event T hT).w6) (hij : i ≠ j) :
    Disjoint (Set.range (bue F T hT P (.inr i)))
      (Set.range (bue F T hT P (.inr j))) := by
  apply Set.disjoint_left.mpr
  rintro q ⟨x, rfl⟩ ⟨y, hxy⟩
  have hrel := (dXh F T hT P).bZv (.inr i) (.inr j) x y |>.mp hxy.symm
  have hne : (Sum.inr i : ciE F T hT) ≠ .inr j :=
    fun h => hij (Sum.inr.inj h)
  have h := (c4h (a8g F T hT P) hne x y).mp hrel
  exact Set.disjoint_left.mp ((P i).qI8 (P j) hij)
    ((P i).aL8.map_source h.1)
    (h.2.2.symm ▸ (P j).aL8.map_source h.2.1)
theorem aafs (i : Fin (F.event T hT).w6) :
    (cUQ F T hT P i).closedBall ⊆
      Set.range (bue F T hT P (.inr i)) := by
  rw [mBz]
  exact Set.image_subset_range _ _
theorem aaft (i : Fin (F.event T hT).w6) :
    Disjoint (cUQ F T hT P i).closedBall
      (Set.range (azT F T hT P)) := by
  rw [mBz]
  apply Set.disjoint_left.mpr
  rintro q ⟨x, hx, rfl⟩ ⟨y, hy⟩
  let z : a9x F T hT (.inl y) :=
    ⟨chartAt cZ y y,
      (chartAt cZ y).map_source (mem_chart_source _ y)⟩
  have hz := dHC F T hT P y z
  rw [eBg] at hz
  have heq : bue F T hT P (.inr i) x =
      bue F T hT P (.inl y) z := hy.symm.trans hz
  have hrel := (dXh F T hT P).bZv (.inr i) (.inl y) x z |>.mp heq
  have h := (c4h (a8g F T hT P) (by simp) x z).mp hrel
  have hnorm : 1 < ‖x.val‖ := by
    have hsrc := h.1
    change x ∈ (P i).aL8.source at hsrc
    rwa [(P i).eZN] at hsrc
  exact (not_lt_of_ge hx) hnorm
theorem eZM :
    Set.range (azT F T hT P) =
      (⋃ i, (cUQ F T hT P i).closedBall)ᶜ := by
  apply Set.Subset.antisymm
  · intro q hq hcap
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hcap
    exact Set.disjoint_left.mp (aaft F T hT P i) hi hq
  · intro q
    induction q using Quotient.inductionOn with
    | h a =>
        rcases a with ⟨j, x⟩
        cases j with
        | inl y =>
            intro _
            exact ⟨a8g F T hT P (.inl y) x,
              dHC F T hT P y x⟩
        | inr i =>
            intro hx
            have hnorm : 1 < ‖x.val‖ := by
              by_contra h
              apply hx
              apply Set.mem_iUnion.mpr
              refine ⟨i, ?_⟩
              rw [mBz]
              exact ⟨x, le_of_not_gt h, rfl⟩
            exact ⟨(P i).aL8 x, gQh F T hT P i x hnorm⟩
noncomputable def aabZ :
    ak4
      (bcU (F.slice (F.event T hT).kQ) (azS F T hT))
      (aN6 F T hT P) Set.univ
      ((⋃ i, (cUQ F T hT P i).closedBall)ᶜ) where
  map := azT F T hT P
  inverse := dfM F T hT P
  aoi := by rw [Set.image_univ, eZM]
  axZ := by
    rw [← eZM]
    apply Set.eq_univ_of_forall
    intro y
    exact ⟨azT F T hT P y, Set.mem_range_self y,
      gP2 F T hT P y⟩
  tA := fun y _ => gP2 F T hT P y
  z7 := by
    rw [← eZM]
    exact fun _ hq => gP1 F T hT P hq
  agA := (mAR F T hT P).contMDiffOn
  yF := by
    rw [← eZM]
    exact qI9 F T hT P
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
noncomputable local instance afw7 :
    ChartedSpace cZ (by9 F T hT P ∅) :=
  fr9 F T hT P ∅
theorem qF3 :
    Function.Surjective (aNk F T hT P ∅) := by
  intro q
  induction q using Quotient.inductionOn with
  | h a =>
      rcases a with ⟨j, x⟩
      cases j with
      | inl y => exact ⟨a9w F T hT P ∅ (.inl y) x,
          cLk F T hT P ∅ y x⟩
      | inr a => exact (Set.notMem_empty a.1.val a.1.property).elim
noncomputable def iKP (x : (F.slice (F.event T hT).kQ).carrier) :
    aEE F T hT P ∅ :=
  ⟨x, by
    change x ∈ (aEE F T hT P ∅ : Set (F.slice (F.event T hT).kQ).carrier)
    rw [z9O]
    exact Set.mem_univ x⟩
@[simp] theorem z9P (x : (F.slice (F.event T hT).kQ).carrier) :
    (iKP F T hT P x).val = x := rfl
@[simp] theorem z9Q (x : aEE F T hT P ∅) :
    iKP F T hT P x.val = x := Subtype.ext rfl
theorem z9R :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (iKP F T hT P) :=
  (ContMDiff.subtypeVal_comp_iff (aEE F T hT P ∅) (iKP F T hT P)).mp
    contMDiff_id
theorem z9S :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (f4X F T hT P ∅) := by
  apply contMDiffOn_univ.mp
  have h := qF4 F T hT P ∅
  rwa [Set.range_eq_univ.mpr (qF3 F T hT P)] at h
noncomputable def z9h :
    Diffeomorph (𝓡 3) (𝓡 3) (aN5 F T hT P ∅).carrier
      (F.slice (F.event T hT).kQ).carrier ∞ where
  toFun := Subtype.val ∘ f4X F T hT P ∅
  invFun := aNk F T hT P ∅ ∘ iKP F T hT P
  left_inv := by
    intro q
    simp only [Function.comp_apply, z9Q]
    exact qF5 F T hT P ∅ (qF3 F T hT P q)
  right_inv := by
    intro x
    simp only [Function.comp_apply, iKQ, z9P]
  contMDiff_toFun := contMDiff_subtype_val.comp (z9S F T hT P)
  contMDiff_invFun := (qF6 F T hT P ∅).comp (z9R F T hT P)
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
  (S : Set (Fin (F.event T hT).w6))
noncomputable local instance partialRegionChartedSpace :
    ChartedSpace cZ (by9 F T hT P S) :=
  fr9 F T hT P S
theorem f41 (a b : S × Bool) (hab : a ≠ b) :
    Disjoint (Set.range (a5Z F T hT P S (.inr a)))
      (Set.range (a5Z F T hT P S (.inr b))) := by
  apply Set.disjoint_left.mpr
  rintro q ⟨x, rfl⟩ ⟨y, hxy⟩
  have hrel := (dXa F T hT P S).bZv (.inr a) (.inr b) x y
    |>.mp hxy.symm
  have hne : (Sum.inr a : cLl F T hT P S) ≠ .inr b :=
    fun h => hab (Sum.inr.inj h)
  have h := (c4h (a9w F T hT P S) hne x y).mp hrel
  exact Set.disjoint_left.mp (qFX F T hT P S a b hab)
    ((aL9 F T hT P S a).map_source h.1)
    (h.2.2.symm ▸ (aL9 F T hT P S b).map_source h.2.1)
theorem z92 (a : S × Bool) :
    (bYv F T hT P S a).closedBall ⊆
      Set.range (a5Z F T hT P S (.inr a)) := by
  rw [kat]
  exact Set.image_subset_range _ _
theorem qGb (a : S × Bool) :
    Disjoint (bYv F T hT P S a).closedBall
      (Set.range (aNk F T hT P S)) := by
  rw [kat]
  apply Set.disjoint_left.mpr
  rintro q ⟨x, hx, rfl⟩ ⟨y, hy⟩
  let z : blE F T hT P S (.inl y) :=
    ⟨chartAt cZ y y,
      (chartAt cZ y).map_source (mem_chart_source _ y)⟩
  have hz := cLk F T hT P S y z
  rw [eA9] at hz
  have heq : a5Z F T hT P S (.inr a) x =
      a5Z F T hT P S (.inl y) z := hy.symm.trans hz
  have hrel := (dXa F T hT P S).bZv (.inr a) (.inl y) x z
    |>.mp heq
  have h := (c4h (a9w F T hT P S) (by simp) x z).mp hrel
  have hnorm : 1 < ‖x.val‖ := by
    have hsrc := h.1
    change x ∈ (aL9 F T hT P S a).source at hsrc
    rwa [eA8] at hsrc
  exact (not_lt_of_ge hx) hnorm
theorem iKD :
    Set.range (aNk F T hT P S) =
      (⋃ a : S × Bool, (bYv F T hT P S a).closedBall)ᶜ := by
  apply Set.Subset.antisymm
  · intro q hq hcap
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hcap
    exact Set.disjoint_left.mp (qGb F T hT P S a) ha hq
  · intro q
    induction q using Quotient.inductionOn with
    | h a =>
        rcases a with ⟨j, x⟩
        cases j with
        | inl y =>
            intro _
            exact ⟨a9w F T hT P S (.inl y) x,
              cLk F T hT P S y x⟩
        | inr a =>
            intro hx
            have hnorm : 1 < ‖x.val‖ := by
              by_contra h
              apply hx
              apply Set.mem_iUnion.mpr
              refine ⟨a, ?_⟩
              rw [kat]
              exact ⟨x, le_of_not_gt h, rfl⟩
            exact ⟨aL9 F T hT P S a x,
              gPQ F T hT P S a x hnorm⟩
noncomputable def z8U :
    ak4
      (bcU (F.slice (F.event T hT).kQ) (aEE F T hT P S))
      (aN5 F T hT P S) Set.univ
      ((⋃ a : S × Bool, (bYv F T hT P S a).closedBall)ᶜ) where
  map := aNk F T hT P S
  inverse := f4X F T hT P S
  aoi := by rw [Set.image_univ, iKD]
  axZ := by
    rw [← iKD]
    apply Set.eq_univ_of_forall
    intro y
    exact ⟨aNk F T hT P S y, Set.mem_range_self y,
      iKQ F T hT P S y⟩
  tA := fun y _ => iKQ F T hT P S y
  z7 := by
    rw [← iKD]
    exact fun _ hq => qF5 F T hT P S hq
  agA := (qF6 F T hT P S).contMDiffOn
  yF := by
    rw [← iKD]
    exact qF4 F T hT P S
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
def dHD : Option (Fin (F.event T hT).w6) →
    TopologicalSpace.Opens (F.slice T).carrier
  | none => cwf F T hT
  | some i => ⟨(P i).ball.map '' Metric.ball 0 2, (P i).qJp⟩
theorem aaf3 (i j : Fin (F.event T hT).w6) (hij : i ≠ j)
    (x : (F.slice T).carrier)
    (hxi : x ∈ dHD F T hT P (some i))
    (hxj : x ∈ dHD F T hT P (some j)) :
    x ∈ cwf F T hT := by
  by_contra hnot
  have hcap (k : Fin (F.event T hT).w6)
      (hxk : x ∈ dHD F T hT P (some k)) :
      x ∈ ((F.event T hT).caps k).carrier := by
    obtain ⟨z, hz, rfl⟩ := hxk
    have hle : ‖z‖ ≤ 1 := by
      by_contra h
      exact hnot (((P k).iLz hz).mpr (lt_of_not_ge h))
    rw [← (P k).mBH]
    exact ⟨z, by simpa only [Metric.mem_closedBall, dist_zero_right] using hle, rfl⟩
  exact Set.disjoint_left.mp ((F.event T hT).dTJ i j hij)
    (hcap i hxi) (hcap j hxj)
theorem mBI (x : (F.slice T).carrier) :
    ∃ j, (dHD F T hT P j : Set (F.slice T).carrier) ∈ 𝓝 x := by
  by_cases hx : x ∈ cwf F T hT
  · exact ⟨none, (cwf F T hT).isOpen.mem_nhds hx⟩
  · have adJ : x ∈ ⋃ i, ((F.event T hT).caps i).carrier := by
      by_contra h
      exact hx h
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp adJ
    rw [← (P i).mBH] at hi
    obtain ⟨z, hz, rfl⟩ := hi
    refine ⟨some i, (P i).qJp.mem_nhds ?_⟩
    exact ⟨z, Metric.closedBall_subset_ball (by norm_num : (1 : ℝ) < 2) hz, rfl⟩
end PoincareMT.M38
end
