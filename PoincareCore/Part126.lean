/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Data.Finset.Powerset
import PoincareCore.Part120
import PoincareCore.Part119
import PoincareCore.Part122
import PoincareCore.Part121
local notation:max "Qa" => NormedAddCommGroup
local notation:max "Qb" => OpenPartialHomeomorph
local notation:max "Qc" => NormedSpace
local notation:max "Qd" => TopologicalSpace
local notation:max "Qe" => IsCompact
local notation:max "Qf" => DecidableEq
local notation:max "Qg" => Diffeomorph
local notation:max "Qh" => ContDiff
local notation:max "Qi" => Continuous
local notation:max "Qj" => EuclideanSpace
local notation:max "Qk" => LocallyCompactSpace
local notation:max "Ql" => ContinuousOn
local notation:max "Qm" => LocallyPathConnectedSpace
local notation:max "Qn" => HasCompactSupport
local notation:max "Qo" => AffineIndependent
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
private abbrev E2 := Qj Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
private abbrev coordinates := Complex.orthonormalBasisOneI.repr
open PoincareMT
private def msX : E2 ≃ₗᵢ[Real] E2 :=
  coordinates.symm.trans (Complex.conjLIE.trans coordinates)
private theorem zGK (s : Real) :
    msX (asV s) = (asV (-s) : E2) := by
  change coordinates (Complex.conjLIE
    (coordinates.symm (coordinates (Circle.exp ((2 * Real.pi) * s) : ℂ)))) =
    coordinates (Circle.exp ((2 * Real.pi) * (-s)) : ℂ)
  rw [coordinates.symm_apply_apply, mul_neg, Circle.exp_neg, Circle.coe_inv_eq_conj]
  rfl
private theorem zGL
    (q : Qg (𝓡 1) (𝓡 1) S1 S1 ∞) :
    ∃ G : E2 ≃ₘ[Real] E2, ∀ p : S1, G p = (q p : E2) := by
  obtain ⟨L, hL⟩ := zGM q
  have aap (s t : Real) (h : asV s = asV t) :
      asV (L s) = asV (L t) := by rw [hL, hL, h]
  have hinj (s t : Real) (h : asV (L s) = asV (L t)) :
      asV s = asV t := by
    rw [hL, hL] at h
    exact q.injective h
  rcases L.continuous.strictMono_of_inj L.injective with hm | hm
  · have p8 := j62 L.continuous hm
      (fun t => aap (t + 1) t (iIw t)) hinj
    obtain ⟨G, _, hG⟩ := qtc L hm p8
    refine ⟨G, fun p => ?_⟩
    obtain ⟨s, rfl⟩ := eSq p
    rw [hG, hL]
  · let N : Real ≃ₘ[Real] Real := {
      toEquiv := Equiv.neg Real
      contMDiff_toFun := contDiff_id.neg.contMDiff
      contMDiff_invFun := contDiff_id.neg.contMDiff }
    let L' := N.trans L
    have hL' (s : Real) : L' s = L (-s) := rfl
    have hm' : StrictMono L' := fun a b hab => hm (neg_lt_neg hab)
    have dl7 : ∀ t, asV (L' (t + 1)) = asV (L' t) := by
      intro t
      change asV (L (-(t + 1))) = asV (L (-t))
      apply aap
      exact dG2.mpr ⟨-1, by simp; ring⟩
    have hinj' (s t : Real) (h : asV (L' s) = asV (L' t)) :
        asV s = asV t := by
      obtain ⟨n, hn⟩ := dG2.mp (hinj (-s) (-t) h)
      exact dG2.mpr ⟨-n, by push_cast; linarith⟩
    have p8 := j62 L'.continuous hm' dl7 hinj'
    obtain ⟨G, _, hG⟩ := qtc L' hm' p8
    refine ⟨msX.toContinuousLinearEquiv.toDiffeomorph.trans G, fun p => ?_⟩
    obtain ⟨s, rfl⟩ := eSq p
    change G (msX (asV s)) = _
    rw [zGK, hG, hL', neg_neg, hL]
theorem j5t
    (q : Qg (𝓡 1) (𝓡 1)
      (sphere (0 : Qj Real (Fin 2)) 1)
      (sphere (0 : Qj Real (Fin 2)) 1) ∞) :
    ∃ G : Qg (𝓡 2) (𝓡 2)
        (Qj Real (Fin 2)) (Qj Real (Fin 2)) ∞,
      (∀ p : sphere (0 : Qj Real (Fin 2)) 1, G p = (q p : E2)) ∧
      G '' closedBall (0 : E2) 1 = closedBall (0 : E2) 1 ∧
      G '' ball (0 : E2) 1 = ball (0 : E2) 1 := by
  obtain ⟨G, hG⟩ := zGL q
  have aaW : G '' sphere (0 : E2) 1 = sphere (0 : E2) 1 := by
    apply Subset.antisymm
    · rintro y ⟨x, hx, rfl⟩
      rw [hG ⟨x, hx⟩]
      exact (q ⟨x, hx⟩).property
    · intro y hy
      refine ⟨q.symm ⟨y, hy⟩, (q.symm ⟨y, hy⟩).property, ?_⟩
      simpa using hG (q.symm ⟨y, hy⟩)
  have hdim : 1 < Module.rank Real E2 := by
    rw [← Module.finrank_eq_rank]
    norm_num
  have fq : G.toHomeomorph '' sphere (0 : E2) 1 =
      (Homeomorph.refl E2) '' sphere (0 : E2) 1 := by simpa using aaW
  refine ⟨G, hG, ?_, ?_⟩
  · simpa using G.toHomeomorph.eX9
      (Homeomorph.refl E2) hdim fq
  · simpa using G.toHomeomorph.f2G
      (Homeomorph.refl E2) hdim fq
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
variable {E : Type*} [Qa E] [Qc Real E]
  [FiniteDimensional Real E]
theorem qs5
    (f : E -> E) (hf : Qh Real ∞ f)
    (hbij : Function.Bijective (fderiv Real f 0)) :
    ∃ r : Real, 0 < r ∧
      ∃ e : Qb (Real × E) (Real × E),
      Icc (0 : Real) 1 ×ˢ closedBall 0 r ⊆ e.source ∧
      EqOn e (fun z => (z.1, (1 - z.1) • (f z.2 - f 0) + z.1 • fderiv Real f 0 z.2))
        e.source ∧
      ContMDiffOn 𝓘(Real, Real × E) 𝓘(Real, Real × E) ∞ e.symm e.target ∧
      ∀ s ∈ Icc (0 : Real) 1,
      InjOn (fun x => (1 - s) • (f x - f 0) + s • fderiv Real f 0 x)
        (closedBall 0 r) ∧
      ∀ x ∈ closedBall 0 r,
        IsLocalDiffeomorphAt 𝓘(Real, E) 𝓘(Real, E) ∞
          (fun y => (1 - s) • (f y - f 0) + s • fderiv Real f 0 y) x := by
  let A := fderiv Real f 0
  let F : Real × E -> E := fun z => (1 - z.1) • (f z.2 - f 0) + z.1 • A z.2
  have hF : Qh Real ∞ F :=
    ((contDiff_const.sub contDiff_fst).smul ((hf.comp contDiff_snd).sub contDiff_const)).add
      (contDiff_fst.smul (A.contDiff.comp contDiff_snd))
  let B : Real × E -> E →L[Real] E := fun z => (1 - z.1) • fderiv Real f z.2 + z.1 • A
  have hB : Qi B :=
    ((continuous_const.sub continuous_fst).smul
      ((hf.fderiv_right (m := ∞) (by simp)).continuous.comp continuous_snd)).add
      (continuous_fst.smul continuous_const)
  have hB0 (s : Real) : B (s, 0) = A := by
    simp only [B, ← add_smul, sub_add_cancel, one_smul, A]
  have sO (s : Real) (x : E) :
      fderiv Real (fun y => F (s, y)) x = B (s, x) := by
    exact ((((hf.differentiable (by simp) x).hasFDerivAt.sub_const (f 0)).const_smul
      (1 - s)).add (A.hasFDerivAt.const_smul s)).fderiv
  let H : Real × E -> Real × E := fun z => (z.1, F z)
  have hH : Qh Real ∞ H := contDiff_fst.prodMk hF
  let L : (Real × E) →L[Real] (Real × E) :=
    (ContinuousLinearMap.id Real Real).prodMap A
  have hL : Function.Bijective L := by
    exact Function.Bijective.prodMap Function.bijective_id hbij
  have ife (s : Real) : HasFDerivAt H L (s, 0) := by
    have hdf := (hf.differentiable (by simp) (0 : E)).hasFDerivAt.comp (s, (0 : E))
      (hasFDerivAt_snd (𝕜 := Real) (p := (s, (0 : E))))
    have hda := A.hasFDerivAt.comp (s, (0 : E))
      (hasFDerivAt_snd (𝕜 := Real) (p := (s, (0 : E))))
    have hds := hasFDerivAt_fst (𝕜 := Real) (p := (s, (0 : E)))
    have hd := hds.prodMk
      (((hasFDerivAt_const (1 : Real) (s, (0 : E))).sub hds).smul (hdf.sub_const (f 0)) |>.add
        (hds.smul hda))
    convert! hd using 1
    apply ContinuousLinearMap.ext
    intro z
    simp [L, A, ContinuousLinearMap.prodMap, sub_smul]
  let K : Set (Real × E) := Icc (0 : Real) 1 ×ˢ {0}
  have hK : Qe K := isCompact_Icc.prod isCompact_singleton
  have hinj : InjOn H K := by
    rintro ⟨s, x⟩ ⟨_, hx⟩ ⟨t, y⟩ ⟨_, hy⟩ heq
    have hst : s = t := congrArg Prod.fst heq
    simp only [mem_singleton_iff] at hx hy
    exact Prod.ext hst (hx.trans hy.symm)
  have hloc : ∀ z ∈ K, IsLocalDiffeomorphAt 𝓘(Real, Real × E)
      𝓘(Real, Real × E) ∞ H z := by
    rintro ⟨s, x⟩ ⟨_, hx⟩
    have hx0 : x = 0 := hx
    subst x
    apply gOp hH
    rw [(ife s).fderiv]
    exact hL
  obtain ⟨e, he, _, heq, _, hei⟩ :=
    Poincare.c0q hK hinj hloc
  let U : Set (Real × E) := e.source ∩ {z | IsUnit (B z)}
  have hU : IsOpen U := e.open_source.inter (Units.isOpen.preimage hB)
  have hKU : K ⊆ U := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    have hx0 : x = 0 := hx
    subst x
    refine ⟨he ⟨hs, mem_singleton 0⟩, ?_⟩
    change IsUnit (B (s, 0))
    rw [hB0]
    exact ContinuousLinearMap.isUnit_iff_bijective.mpr hbij
  obtain ⟨S, V, _, hV, hS, h0V, hSV⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hU hKU
  obtain ⟨r, hr, hrV⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hV.mem_nhds (h0V (mem_singleton 0)))
  refine ⟨r, hr, e, ?_, heq, hei, fun s hs => ⟨?_, ?_⟩⟩
  · rintro ⟨s, x⟩ ⟨hs, hx⟩
    exact (hSV (show (s, x) ∈ S ×ˢ V from ⟨hS hs, hrV hx⟩)).1
  · intro x hx y hy hxy
    have hxU : (s, x) ∈ U := hSV ⟨hS hs, hrV hx⟩
    have hyU : (s, y) ∈ U := hSV ⟨hS hs, hrV hy⟩
    have iIq : H (s, x) = H (s, y) := Prod.ext rfl hxy
    have zGh : e (s, x) = e (s, y) :=
      (heq hxU.1).trans (iIq.trans (heq hyU.1).symm)
    exact congrArg Prod.snd (e.injOn hxU.1 hyU.1 zGh)
  · intro x hx
    apply gOp
      (hF.comp (contDiff_const.prodMk contDiff_id))
    change Function.Bijective (fderiv Real (fun y => F (s, y)) x)
    rw [sO]
    have hxU : (s, x) ∈ U := hSV ⟨hS hs, hrV hx⟩
    exact ContinuousLinearMap.isUnit_iff_bijective.mp hxU.2
theorem zGi
    (f : E -> E) (hf : Qh Real ∞ f)
    (hbij : Function.Bijective (fderiv Real f 0)) :
    ∃ r : Real, 0 < r ∧
      ∃ Φ : Real -> Qg 𝓘(Real, E) 𝓘(Real, E) E E ∞,
      (∀ x, Φ 0 x = x) ∧
      Qh Real ∞ (fun z : Real × E => Φ z.1 z.2) ∧
      (∃ K : Set E, Qe K ∧ ∀ s x, x ∉ K -> Φ s x = x) ∧
      ∀ s ∈ Icc (0 : Real) 1, ∀ x ∈ closedBall 0 r,
        Φ s (f x - f 0) = (1 - s) • (f x - f 0) + s • fderiv Real f 0 x := by
  obtain ⟨r, hr, e, hsource, heq, hei, _⟩ := qs5 f hf hbij
  let A := fderiv Real f 0
  let F : Real × E -> E := fun z => (1 - z.1) • (f z.2 - f 0) + z.1 • A z.2
  have hF : Qh Real ∞ F :=
    ((contDiff_const.sub contDiff_fst).smul ((hf.comp contDiff_snd).sub contDiff_const)).add
      (contDiff_fst.smul (A.contDiff.comp contDiff_snd))
  obtain ⟨Φ, hi, hsmooth, hfix, aR1⟩ := j5A
    (isCompact_closedBall 0 r) F hF e hsource hei
    (fun s hs x hx => heq (hsource ⟨hs, hx⟩))
  refine ⟨r, hr, Φ, hi, hsmooth, hfix, ?_⟩
  intro s hs x hx
  simpa only [F, A, sub_zero, one_smul, zero_smul, add_zero] using aR1 s hs x hx
theorem zGj
    (f : E -> E) (hf : Qh Real ∞ f)
    (hbij : Function.Bijective (fderiv Real f 0))
    {U : Set E} (hU : IsOpen U) (h0U : (0 : E) ∈ U) :
    ∃ r : Real, 0 < r ∧ ∃ S : Set E, Qe S ∧ S ⊆ U ∧
      ∃ dQ : Real -> Qg 𝓘(Real, E) 𝓘(Real, E) E E ∞,
      (∀ x, dQ 0 x = x) ∧
      Qh Real ∞ (fun z : Real × E => dQ z.1 z.2) ∧
      (∀ s x, x ∉ S -> dQ s x = x) ∧
      ∀ s ∈ Icc (0 : Real) 1, ∀ x ∈ closedBall 0 r,
        dQ s (f x - f 0) = (1 - s) • (f x - f 0) + s • fderiv Real f 0 x := by
  obtain ⟨r0, hr0, e, hsource, heq, hei, _⟩ := qs5 f hf hbij
  let A := fderiv Real f 0
  let F : Real × E -> E := fun z => (1 - z.1) • (f z.2 - f 0) + z.1 • A z.2
  have hF : Qh Real ∞ F :=
    ((contDiff_const.sub contDiff_fst).smul ((hf.comp contDiff_snd).sub contDiff_const)).add
      (contDiff_fst.smul (A.contDiff.comp contDiff_snd))
  have hzero : Icc (0 : Real) 1 ×ˢ ({0} : Set E) ⊆ F ⁻¹' U := by
    rintro ⟨s, x⟩ ⟨_, hx⟩
    have hx0 : x = 0 := hx
    simpa [F, hx0] using h0U
  obtain ⟨J, V, _, hV, hIJ, h0V, hJV⟩ := generalized_tube_lemma
    isCompact_Icc isCompact_singleton (hU.preimage hF.continuous) hzero
  obtain ⟨delta, hdelta, ixY⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hV.mem_nhds (h0V (mem_singleton 0)))
  let r := min r0 delta
  have hr : 0 < r := lt_min hr0 hdelta
  have aQe : closedBall (0 : E) r ⊆ closedBall 0 r0 :=
    closedBall_subset_closedBall (min_le_left _ _)
  have hrV : closedBall (0 : E) r ⊆ V :=
    (closedBall_subset_closedBall (min_le_right _ _)).trans ixY
  have aUu : Icc (0 : Real) 1 ×ˢ closedBall (0 : E) r ⊆ e.source :=
    (prod_mono subset_rfl aQe).trans hsource
  obtain ⟨S, hS, hSU, dQ, hi, hs, hfix, aR1⟩ :=
    iIr (isCompact_closedBall 0 r) hU
      F hF e aUu hei (fun s hs x hx => heq (aUu ⟨hs, hx⟩))
      (fun s hs x hx => hJV ⟨hIJ hs, hrV hx⟩)
  refine ⟨r, hr, S, hS, hSU, dQ, hi, hs, hfix, ?_⟩
  intro s hs x hx
  simpa only [F, A, sub_zero, one_smul, zero_smul, add_zero] using aR1 s hs x hx
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E3 := Qj Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
theorem zQ3 (v : E3) (hv : ‖v‖ = 1) (p : S2) :
    1 ≤ aKu v p := by
  let h := inner Real v (p : E3)
  let a := Real.smoothTransition (4 * h ^ 2 - 2)
  have hh : h ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one h).mpr (by
    simpa [h, hv] using abs_real_inner_le_norm v (p : E3))
  have ha0 : 0 ≤ a := Real.smoothTransition.nonneg _
  have ha1 : a ≤ 1 := Real.smoothTransition.le_one _
  have hd : (1 - a) * (1 - h ^ 2) + a * h ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (sq_nonneg h),
      mul_nonneg ha0 (sub_nonneg.mpr hh)]
  have agR : 0 < Real.sqrt ((1 - a) * (1 - h ^ 2) + a * h ^ 2) := by
    have := ciu v p
    change 0 < (Real.sqrt ((1 - a) * (1 - h ^ 2) + a * h ^ 2))⁻¹ at this
    exact inv_pos.mp this
  have hsle : Real.sqrt ((1 - a) * (1 - h ^ 2) + a * h ^ 2) ≤ 1 := by
    have hnonneg := Real.sqrt_pos.mp agR
    nlinarith [Real.sq_sqrt hnonneg.le]
  change 1 ≤ (Real.sqrt ((1 - a) * (1 - h ^ 2) + a * h ^ 2))⁻¹
  rw [← one_div, le_div_iff₀ agR]
  simpa using hsle
private theorem zQ4 (v : E3) (hv : ‖v‖ = 1) (p : S2) :
    ‖(Hemisphere.Plane v).orthogonalProjectionOnto (p : E3)‖ ^ 2 =
      1 - inner Real v (p : E3) ^ 2 := by
  have hvv : inner Real v v = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have hpp : inner Real (p : E3) p = 1 := by simp
  change ‖((Hemisphere.Plane v).orthogonalProjectionOnto (p : E3) : E3)‖ ^ 2 = _
  rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_unit_singleton Real hv, ← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    hvv, hpp, real_inner_comm (p : E3) v]
  ring
theorem qys
    (v : E3) (hv : ‖v‖ = 1) (p : S2)
    (hp : |inner Real v (p : E3)| ≤ 1 / 2) :
    ‖(Hemisphere.Plane v).orthogonalProjectionOnto
      (aKu v p • (p : E3))‖ = 1 := by
  have hsq : inner Real v (p : E3) ^ 2 ≤ 1 / 4 := by
    nlinarith [sq_abs (inner Real v (p : E3)),
      (sq_le_sq₀ (abs_nonneg (inner Real v (p : E3)))
        (by norm_num : (0 : Real) ≤ 1 / 2)).mpr hp]
  have hpos : 0 < 1 - inner Real v (p : E3) ^ 2 := by linarith
  have hn : ‖(Hemisphere.Plane v).orthogonalProjectionOnto (p : E3)‖ =
      Real.sqrt (1 - inner Real v (p : E3) ^ 2) := by
    rw [← zQ4 v hv p, Real.sqrt_sq (norm_nonneg _)]
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (ciu v p),
    gOu v p hp, hn]
  exact inv_mul_cancel₀ (Real.sqrt_pos.mpr hpos).ne'
theorem qyt
    (v : E3) (hv : ‖v‖ = 1) (p : S2)
    (hp : |inner Real v (aKu v p • (p : E3))| ≤ 1 / 4) :
    ‖(Hemisphere.Plane v).orthogonalProjectionOnto
      (aKu v p • (p : E3))‖ = 1 := by
  apply qys v hv p
  rw [inner_smul_right, abs_mul, abs_of_pos (ciu v p)] at hp
  nlinarith [zQ3 v hv p,
    abs_nonneg (inner Real v (p : E3))]
theorem zI5
    (v : E3) (hv : ‖v‖ = 1) (y : E3)
    (hy : |inner Real v y| ≤ 1 / 4) :
    y ∈ range (fun p : S2 => aKu v p • (p : E3)) ↔
      ‖(Hemisphere.Plane v).orthogonalProjectionOnto y‖ = 1 := by
  constructor
  · rintro ⟨p, rfl⟩
    exact qyt v hv p hy
  · intro r8
    have hnorm : 1 ≤ ‖y‖ := by
      rw [← r8]
      exact (Hemisphere.Plane v).norm_orthogonalProjectionOnto_apply_le y
    have hypos : 0 < ‖y‖ := by linarith
    let p : S2 := ⟨‖y‖⁻¹ • y, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hypos), inv_mul_cancel₀ hypos.ne']⟩
    have hinv : ‖y‖⁻¹ ≤ 1 := by
      rw [← one_div, div_le_iff₀ hypos]
      simpa using hnorm
    have hp : |inner Real v (p : E3)| ≤ 1 / 2 := by
      change |inner Real v (‖y‖⁻¹ • y)| ≤ 1 / 2
      rw [inner_smul_right, abs_mul, abs_of_pos (inv_pos.mpr hypos)]
      nlinarith [abs_nonneg (inner Real v y)]
    have hb := qys v hv p hp
    have heq : aKu v p * ‖y‖⁻¹ = 1 := by
      change ‖(Hemisphere.Plane v).orthogonalProjectionOnto
        (aKu v p • (‖y‖⁻¹ • y))‖ = 1 at hb
      simpa only [map_smul, norm_smul, Real.norm_eq_abs,
        abs_of_pos (ciu v p), abs_of_pos (inv_pos.mpr hypos),
        r8, mul_one] using hb
    refine ⟨p, ?_⟩
    change aKu v p • (‖y‖⁻¹ • y) = y
    rw [smul_smul, heq, one_smul]
theorem zI6 (v : E3) (y : E3) :
    (Hemisphere.Plane v).reflection y ∈
        range (fun p : S2 => aKu v p • (p : E3)) ↔
      y ∈ range (fun p : S2 => aKu v p • (p : E3)) := by
  let R := (Hemisphere.Plane v).reflection
  have yI (x : E3)
      (hx : x ∈ range (fun p : S2 => aKu v p • (p : E3))) :
      R x ∈ range (fun p : S2 => aKu v p • (p : E3)) := by
    obtain ⟨p, rfl⟩ := hx
    let q : S2 := ⟨R p, by rw [mem_sphere_zero_iff_norm, R.norm_map, norm_eq_of_mem_sphere]⟩
    have hinner : inner Real v (q : E3) = -inner Real v (p : E3) := by
      have h := R.inner_map_map v (p : E3)
      rw [Submodule.reflection_orthogonalComplement_singleton_eq_neg, inner_neg_left] at h
      change inner Real v (R (p : E3)) = -inner Real v (p : E3)
      linarith
    have hr : aKu v q = aKu v p :=
      qt9 v (by rw [hinner, neg_sq])
    refine ⟨q, ?_⟩
    change aKu v q • R (p : E3) = R (aKu v p • p)
    rw [hr, map_smul]
  constructor
  · intro hy
    simpa only [R, Submodule.reflection_reflection] using yI (R y) hy
  · exact yI y
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle.af4.Closing
private abbrev E2 := Qj Real (Fin 2)
private abbrev E3 := Qj Real (Fin 3)
theorem zQe
    (Φ : Real → Real → Qg (𝓡 2) (𝓡 2) E2 E2 ∞)
    (hzero : ∀ z x, Φ 0 z x = x)
    (hΦ : Qh Real ∞ (fun q : Real × Real × E2 => Φ q.1 q.2.1 q.2.2))
    (hΦinv : Qh Real ∞ (fun q : Real × Real × E2 => (Φ q.1 q.2.1).symm q.2.2))
    (χ : Real → Real) (hχ : Qh Real ∞ χ)
    (H : Qg (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hH : ∀ y, H y = toE3 (Φ (χ (y 2)) (y 2) (toE2 y)) (y 2))
    {a b c d : Real} (hab : a < b) (hcd : c < d)
    {C : Set E3} (hC : Qe C) :
    ∃ τ : Real → Real, Qh Real ∞ τ ∧ EqOn τ χ (Icc b c) ∧
    ∃ L : Qg (𝓡 3) (𝓡 3) E3 E3 ∞,
      (∀ y, L y = toE3 (Φ (τ (y 2)) (y 2) (toE2 y)) (y 2)) ∧
      (∀ y, L y 2 = y 2) ∧
      (∀ y, y 2 ≤ a ∨ d ≤ y 2 → L y = y) ∧
      EqOn L H {y | y 2 ∈ Icc b c} ∧
      ∃ K : Set E3, Qe K ∧
        ∃ G : Qg (𝓡 3) (𝓡 3) E3 E3 ∞,
          (∀ y ∉ K, G y = y) ∧ EqOn G id {y | y 2 ∈ Icc b c} ∧
          (∀ y ∈ C, G (H y) = L y) ∧ G '' (H '' C) = L '' C := by
  let α : Real → Real := fun z => Real.smoothTransition ((z - a) / (b - a))
  let β : Real → Real := fun z => Real.smoothTransition ((d - z) / (d - c))
  have hα : Qh Real ∞ α := Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const (b - a))
  have hβ : Qh Real ∞ β := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub contDiff_id).div_const (d - c))
  have hα0 (z : Real) (hz : z ≤ a) : α z = 0 :=
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr hab).le)
  have hα1 (z : Real) (hz : b ≤ z) : α z = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr hab)).mpr (by linarith))
  have hβ0 (z : Real) (hz : d ≤ z) : β z = 0 :=
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr hcd).le)
  have hβ1 (z : Real) (hz : z ≤ c) : β z = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr hcd)).mpr (by linarith))
  let τ₁ : Real → Real := fun z => α z * χ z
  let τ₂ : Real → Real := fun z => β z * τ₁ z
  have hτ₁ : Qh Real ∞ τ₁ := hα.mul hχ
  have hτ₂ : Qh Real ∞ τ₂ := hβ.mul hτ₁
  obtain ⟨L₁, hL₁, _, hh₁, _⟩ := j6j (fun z => Φ (τ₁ z) z)
    (hΦ.comp ((hτ₁.comp contDiff_fst).prodMk contDiff_id))
    (hΦinv.comp ((hτ₁.comp contDiff_fst).prodMk contDiff_id))
  obtain ⟨L, hL, _, hh, _⟩ := j6j (fun z => Φ (τ₂ z) z)
    (hΦ.comp ((hτ₂.comp contDiff_fst).prodMk contDiff_id))
    (hΦinv.comp ((hτ₂.comp contDiff_fst).prodMk contDiff_id))
  have qya (y : E3) (hy : b ≤ y 2) : L₁ y = H y := by
    rw [hL₁, hH]
    simp only [τ₁, hα1 _ hy, one_mul]
  have qyb (y : E3) (hy : y 2 ≤ c) : L y = L₁ y := by
    rw [hL, hL₁]
    simp only [τ₂, hβ1 _ hy, one_mul]
  let v : E3 := EuclideanSpace.single 2 1
  let l : E3 →L[Real] Real := innerSL Real v
  have hl (y : E3) : l y = y 2 := by simp [l, v, EuclideanSpace.inner_single_left]
  have ju (y : E3) : l (H y) = l y := by rw [hl, hl, hH]; rfl
  obtain ⟨K₁, hK₁, G₁, eIR, bHG, zQf, _⟩ :=
    qtj l v (by rw [hl]; simp [v]) b
      H L₁ ju (fun y hy => qya y (by change b ≤ l y at hy; rwa [hl] at hy)) hC
  obtain ⟨K₂, hK₂, G₂, fEA, fDq, zQg, _⟩ :=
    qtj (-l) (-v)
      (by simp [hl, v]) (-c) L₁ L
      (fun y => by change -l (L₁ y) = -l y; rw [hl, hl, hh₁])
      (fun y hy => qyb y (by change -c ≤ -l y at hy; rw [hl] at hy; linarith))
      hC
  let G := G₁.trans G₂
  have hpoint (y : E3) (hy : y ∈ C) : G (H y) = L y := by
    change G₂ (G₁ (H y)) = L y
    rw [zQf y hy, zQg y hy]
  refine ⟨τ₂, hτ₂, ?_, L, hL, hh, ?_, ?_, K₁ ∪ K₂, hK₁.union hK₂,
    G, ?_, ?_, hpoint, ?_⟩
  · intro z hz
    simp only [τ₂, τ₁, hα1 z hz.1, hβ1 z hz.2, one_mul]
  · intro y hy
    have ht : τ₂ (y 2) = 0 := by
      rcases hy with hy | hy
      · simp only [τ₂, τ₁, hα0 _ hy, zero_mul, mul_zero]
      · simp only [τ₂, hβ0 _ hy, zero_mul]
    rw [hL, ht, hzero]
    ext i
    fin_cases i <;> rfl
  · intro y hy
    exact (qyb y hy.2).trans (qya y hy.1)
  · intro y hy
    have hn : y ∉ K₁ ∧ y ∉ K₂ := ⟨fun h => hy (Or.inl h), fun h => hy (Or.inr h)⟩
    change G₂ (G₁ y) = y
    rw [eIR _ hn.1, fEA _ hn.2]
  · intro y hy
    change G₂ (G₁ y) = y
    rw [bHG (by change b ≤ l y; rw [hl]; exact hy.1)]
    exact fDq (by change -c ≤ -l y; rw [hl]; linarith [hy.2])
  · rw [image_image]
    exact image_congr hpoint
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.af4.Closing
variable {E : Type*} [Qa E] [Qc Real E]
  [FiniteDimensional Real E]
theorem zNO
    {C : Set (E × Real)} (hC : Qe C) {Q : Set E} (hQ : Qe Q)
    {a d b k : Real} (hab : a < b) (hdb : d < b) (hk : 0 < k)
    (hbelow : ∀ p ∈ C, p.2 ≤ a) :
    ∃ c : Real, max a d < c ∧ c < b ∧
      ∃ S : Set (E × Real), Qe S ∧ S ⊆ {p | p.2 < c} ∧
      ∃ F : Qg 𝓘(Real, E × Real) 𝓘(Real, E × Real)
          (E × Real) (E × Real) ∞,
        (∀ p ∉ S, F p = p) ∧
        (∀ p, c ≤ p.2 → F p = p) ∧
        (∀ p, (F p).1 = p.1) ∧
        F '' (C ∪ Q ×ˢ Icc a b) =
          (fun p : E × Real => (p.1, d + k * (p.2 - a))) '' C ∪ Q ×ˢ Icc d b := by
  let c := (max a d + b) / 2
  have hmax : max a d < b := max_lt hab hdb
  have hmc : max a d < c := by dsimp [c]; linarith
  have hcb : c < b := by dsimp [c]; linarith
  let K := C ∪ Q ×ˢ ({a} : Set Real)
  have hK : Qe K := hC.union (hQ.prod isCompact_singleton)
  have hKa (p : E × Real) (hp : p ∈ K) : p.2 ≤ a := by
    rcases hp with hp | hp
    · exact hbelow p hp
    · exact (mem_singleton_iff.mp hp.2).le
  have htrace (p : E × Real) (hp : p ∈ K) (t : Real) (ht : t ∈ Icc (0 : Real) 1) :
      (p.1, (1 - t) * p.2 + t * ((d - k * a) + k * p.2)) ∈
        {p : E × Real | p.2 < c} := by
    have hpa := hKa p hp
    have hpd : d - k * a + k * p.2 ≤ d := by nlinarith
    have hpm : p.2 ≤ max a d := hpa.trans (le_max_left _ _)
    have hdm : d - k * a + k * p.2 ≤ max a d := hpd.trans (le_max_right _ _)
    have hh := add_le_add (mul_le_mul_of_nonneg_left hpm (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left hdm ht.1)
    change (1 - t) * p.2 + t * ((d - k * a) + k * p.2) < c
    nlinarith
  obtain ⟨S, hS, hSc, F, hfix, fO, axC, hmono⟩ :=
    Reverse.qwZ hK
      (isOpen_lt continuous_snd continuous_const) (d - k * a) k hk htrace
  have nT (p : E × Real) (hp : c ≤ p.2) : F p = p :=
    hfix p (fun hpS => (not_lt_of_ge hp) (hSc hpS))
  have acR (x : E) (hx : x ∈ Q) : F (x, a) = (x, d) := by
    simpa only [mul_add, sub_add_cancel] using axC (x, a) (Or.inr ⟨hx, rfl⟩)
  have htop (x : E) : F (x, b) = (x, b) := nT (x, b) hcb.le
  have a6w : F '' (Q ×ˢ Icc a b) = Q ×ˢ Icc d b := by
    apply Subset.antisymm
    · rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      refine ⟨(fO (x, t)).symm ▸ hx, ?_, ?_⟩
      · simpa only [acR x hx] using (hmono x).monotone ht.1
      · simpa only [htop x] using (hmono x).monotone ht.2
    · rintro ⟨x, z⟩ ⟨hx, hz⟩
      have hc : Continuous (fun t : Real => (F (x, t)).2) := by fun_prop
      have hz' : z ∈ Icc (F (x, a)).2 (F (x, b)).2 := by
        simpa only [acR x hx, htop x] using hz
      obtain ⟨t, ht, heq⟩ := intermediate_value_Icc hab.le hc.continuousOn hz'
      exact ⟨(x, t), ⟨hx, ht⟩, Prod.ext (fO (x, t)) heq⟩
  refine ⟨c, hmc, hcb, S, hS, hSc, F, hfix, nT, fO, ?_⟩
  rw [image_union, a6w]
  congr 1
  apply image_congr
  intro p hp
  rw [axC p (Or.inl hp)]
  congr 1
  ring
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Rounding
variable {E : Type*} [Qa E] [Qc Real E]
  [FiniteDimensional Real E]
  {H A M : Type*} [Qa A] [Qc Real A]
  [Qd H] [Qd M] [ChartedSpace H M] [T2Space M]
  {I : ModelWithCorners Real A H}
theorem zUF
    (C : Opens M) (e : Qg I 𝓘(Real, E × Real) C (E × Real) ∞)
    {B D W O : Set M} (hB : Qe B) (hW : IsOpen W) (hO : IsOpen O)
    (abC : B ∩ C = (fun p => (e.symm p : M)) ''
      {p : E × Real | 0 ≤ p.2 ∧ p.2 ≤ 1})
    (hzero : D ∩ C = (fun p => (e.symm p : M)) '' {p : E × Real | p.2 = 0})
    (u6 : B \ C ⊆ D) (hDW : D ⊆ W) (hBO : B \ D ⊆ O) :
    ∃ a : E → Real, Qh Real ∞ a ∧ Qn a ∧
      (∀ x, -1 < a x ∧ a x ≤ 0) ∧
      ∃ K : Set M, Qe K ∧ K ⊆ O ∧ Disjoint K D ∧
        ∃ F : Qg I I M M ∞,
          (∀ x ∉ K, F x = x) ∧ F '' B ⊆ B ∩ W ∧
          ∃ G : Qg 𝓘(Real, E × Real) 𝓘(Real, E × Real)
              (E × Real) (E × Real) ∞,
            (∀ p, (G p).1 = p.1) ∧
            (∀ x, G (x, 0) = (x, 0)) ∧
            (∀ x, G (x, 1) = (x, 1 + a x)) ∧
            (∀ p, F (e.symm p : M) = (e.symm (G p) : M)) := by
  obtain ⟨a, ha, hac, bzQ, _, _, _, _, F₀, _, zUG,
      G₀, j8m, zUH, zUI, zUJ⟩ :=
    zH8 C e hB hW isOpen_univ
      abC hzero u6 hDW (subset_univ B)
  let q : E × Real → M := fun p => (e.symm p : M)
  have hq : Qi q := continuous_subtype_val.comp e.symm.continuous
  have bMZ : Function.Injective q := Subtype.val_injective.comp e.symm.injective
  have hqB (p : E × Real) (hp : 0 ≤ p.2 ∧ p.2 ≤ 1) : q p ∈ B :=
    (show q p ∈ B ∩ C from abC.symm ▸ mem_image_of_mem q hp).1
  have iHg (p : E × Real) (hp : 0 < p.2) : q p ∉ D := by
    intro hD
    obtain ⟨z, hz, he⟩ :=
      (show q p ∈ q '' {p : E × Real | p.2 = 0} from
        hzero ▸ ⟨hD, (e.symm p).property⟩)
    have hep : z = p := bMZ he
    subst z
    exact hp.ne' hz
  have aG1 (x : E) (t : Real) (ht : t ∈ Icc 0 (1 + a x)) :
      q (x, t) ∈ B ∩ W := by
    have hc : Continuous (fun r : Real => (G₀ (x, r)).2) := by fun_prop
    have rP : t ∈ Icc (G₀ (x, 0)).2 (G₀ (x, 1)).2 := by
      simpa only [zUH, zUI] using ht
    obtain ⟨r, hr, he⟩ := intermediate_value_Icc (by norm_num : (0 : Real) ≤ 1)
      hc.continuousOn rP
    have hGr : G₀ (x, r) = (x, t) := Prod.ext (j8m (x, r)) he
    have hi := zUG (mem_image_of_mem F₀ (hqB (x, r) hr))
    rw [zUJ, hGr] at hi
    exact hi
  let U : Set (E × Real) := q ⁻¹' O ∩ {p | 0 < p.2}
  have hU : IsOpen U := (hO.preimage hq).inter
    (isOpen_lt continuous_const continuous_snd)
  have htrace (x : E) (_ : x ∈ tsupport a) (t : Real) (ht : t ∈ Icc (0 : Real) 1) :
      (x, 1 + t * a x) ∈ U := by
    have hx := bzQ x
    have nW : 0 < 1 + t * a x := by
      have hh := mul_le_mul_of_nonpos_right ht.2 hx.2
      linarith
    have apz : 1 + t * a x ≤ 1 := by
      linarith [mul_nonpos_of_nonneg_of_nonpos ht.1 hx.2]
    exact ⟨hBO ⟨hqB _ ⟨nW.le, apz⟩, iHg _ nW⟩, nW⟩
  obtain ⟨K₀, hK₀, eAc, G, cvQ, atp, eYk⟩ :=
    qyG (fun _ : E => (1 : Real)) a ha hac
      continuousOn_const hU htrace
  have aoQ (x : E) : G (x, 0) = (x, 0) := by
    apply atp
    intro hx
    exact (lt_irrefl (0 : Real)) (eAc hx).2
  have hmono (x : E) : Monotone (fun z : Real => (G (x, z)).2) :=
    (fqV G.toHomeomorph cvQ hK₀ atp x).monotone
  let K : Set M := q '' K₀
  have hK : Qe K := hK₀.image hq
  have hKO : K ⊆ O := by
    rintro _ ⟨p, hp, rfl⟩
    exact (eAc hp).1
  have hKC : K ⊆ C := by
    rintro _ ⟨p, _, rfl⟩
    exact (e.symm p).property
  have hKD : Disjoint K D := by
    apply disjoint_left.mpr
    rintro _ ⟨p, hp, rfl⟩ hD
    exact iHg p (eAc hp).2 hD
  let f : Qg I I C C ∞ := (e.trans G).trans e.symm
  have byU (x : C) (hx : (x : M) ∉ K) : f x = x := by
    have hn : e x ∉ K₀ := by
      intro hp
      exact hx ⟨e x, hp, by simp [q]⟩
    change e.symm (G (e x)) = x
    rw [atp _ hn, e.symm_apply_apply]
  obtain ⟨F, hF, arE⟩ :=
    Diffeomorph.fZg C f hK hKC byU
  have jU (p : E × Real) : F (q p) = q (G p) := by
    rw [hF]
    change (e.symm (G (e (e.symm p))) : M) = (e.symm (G p) : M)
    rw [e.apply_symm_apply]
  refine ⟨a, ha, hac, bzQ, K, hK, hKO, hKD, F, arE, ?_,
    G, cvQ, aoQ, eYk, jU⟩
  rintro _ ⟨y, hy, rfl⟩
  by_cases hyC : y ∈ C
  · obtain ⟨p, hp, rfl⟩ := (show y ∈ q '' {p : E × Real | 0 ≤ p.2 ∧ p.2 ≤ 1}
        from abC ▸ ⟨hy, hyC⟩)
    rw [jU]
    have hlo := hmono p.1 hp.1
    have hhi := hmono p.1 hp.2
    change (G (p.1, 0)).2 ≤ (G p).2 at hlo
    change (G p).2 ≤ (G (p.1, 1)).2 at hhi
    rw [aoQ] at hlo
    rw [eYk] at hhi
    have he : G p = (p.1, (G p).2) := Prod.ext (cvQ p) rfl
    rw [he]
    exact aG1 p.1 (G p).2 ⟨hlo, hhi⟩
  · rw [arE y (fun hk => hyC (hKC hk))]
    exact ⟨hy, hDW (u6 ⟨hy, hyC⟩)⟩
end Poincare.Manifold.kG.Rounding
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Reverse
variable {E : Type*} [Qa E] [Qc Real E]
  [FiniteDimensional Real E]
theorem qrY
    {D : E -> E} (hD : Qh Real ∞ D)
    {P K C U : Set E} (hP : Qe P) (hK : Qe K) (hKP : K ⊆ P)
    (hfix : ∀ x ∈ P, D x = x)
    (hder : ∀ t ∈ Icc (0 : Real) 1, ∀ x ∈ P,
      Function.Bijective (fderiv Real (fun y => (1 - t) • y + t • D y) x))
    (hU : IsOpen U) (hKU : K ⊆ U) (hUC : U ∩ C ⊆ P) :
    ∃ S : Set E, Qe S ∧ S ⊆ U ∧
      ∃ V : Set E, IsOpen V ∧ K ⊆ V ∧
        ∃ F : Qg 𝓘(Real, E) 𝓘(Real, E) E E ∞,
          (∀ x ∉ S, F x = x) ∧ EqOn F D V ∧ ∀ x ∈ C, F x = x := by
  let H : Real × E -> E := fun z => (1 - z.1) • z.2 + z.1 • D z.2
  have hH : Qh Real ∞ H :=
    ((contDiff_const.sub contDiff_fst).smul contDiff_snd).add
      (contDiff_fst.smul (hD.comp contDiff_snd))
  have hPz (t : Real) (x : E) (hx : x ∈ P) : H (t, x) = x := by
    simp only [H, hfix x hx, ← add_smul, sub_add_cancel, one_smul]
  obtain ⟨e, he, heq, _, hei⟩ :=
    f3B (a := 0) (b := 1) hP H hH
      (by intro t _ x hx y hy hxy; simpa only [hPz t x hx, hPz t y hy] using hxy)
      hder
  have hopen : IsOpen (e.source ∩ H ⁻¹' U) :=
    e.open_source.inter (hU.preimage hH.continuous)
  have htrace : Icc (0 : Real) 1 ×ˢ K ⊆ e.source ∩ H ⁻¹' U := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    refine ⟨he ⟨ht, hKP hx⟩, ?_⟩
    change H (t, x) ∈ U
    rw [hPz t x (hKP hx)]
    exact hKU hx
  obtain ⟨T₀, V₀, _, hV₀, qzI, g8y, hTV⟩ :=
    generalized_tube_lemma isCompact_Icc hK hopen htrace
  obtain ⟨δ, hδ, hδV⟩ := hK.exists_cthickening_subset_open hV₀ g8y
  let K₁ : Set E := cthickening δ K
  have hK₁ : Qe K₁ := hK.cthickening
  have zUT : Icc (0 : Real) 1 ×ˢ K₁ ⊆ e.source := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact (hTV ⟨qzI ht, hδV hx⟩).1
  have zUU (t : Real) (ht : t ∈ Icc (0 : Real) 1) (x : E) (hx : x ∈ K₁) :
      H (t, x) ∈ U := (hTV ⟨qzI ht, hδV hx⟩).2
  have hKe : Icc (0 : Real) 1 ×ˢ (K₁ ∪ P) ⊆ e.source := by
    rintro ⟨t, x⟩ ⟨ht, hx | hx⟩
    · exact zUT ⟨ht, hx⟩
    · exact he ⟨ht, hx⟩
  obtain ⟨W, hW, hWc, cIi⟩ := gOq
    (hK₁.union hP) H hH e hKe hei (fun t ht x hx => heq (hKe ⟨ht, hx⟩))
  let T := H '' (Icc (0 : Real) 1 ×ˢ K₁)
  have hT : Qe T := (isCompact_Icc.prod hK₁).image hH.continuous
  have hTU : T ⊆ U := by
    rintro _ ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩
    exact zUU t ht x hx
  obtain ⟨S, hS, hTS, hSU⟩ := exists_compact_between hT hU hTU
  obtain ⟨oF, alb, c7N, _⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(Real, E)
      hT.isClosed hTS (n := ⊤)
  let Z : Real × E -> E := fun p => oF p.2 • W p
  have hZ : Qh Real ∞ Z := (oF.contMDiff.contDiff.comp contDiff_snd).smul hW
  have hZc : Qn Z := by
    exact HasCompactSupport.smul_left (R := Real) (M := E)
      (f := fun p : Real × E => oF p.2) hWc
  have hzero (t : Real) (x : E) (hx : x ∉ S) : Z (t, x) = 0 := by
    simp only [Z, c7N x hx, zero_smul]
  have mwU (t : Real) (ht : t ∈ Icc (0 : Real) 1) (x : E) (hx : x ∈ K₁) :
      Z (t, H (t, x)) = fderiv Real H (t, x) (1, 0) := by
    have hp : H (t, x) ∈ T := ⟨(t, x), ⟨ht, hx⟩, rfl⟩
    change oF (H (t, x)) • W (t, H (t, x)) = _
    rw [alb.self_of_nhdsSet _ hp, one_smul, cIi t ht x (Or.inl hx)]
  have abf (s : Real) (x : E) : HasDerivAt (fun r => H (r, x))
      (fderiv Real H (s, x) (1, 0)) s :=
    (hH.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))
  have zUV (t : Real) (ht : t ∈ Icc (0 : Real) 1) (x : E) (hxC : x ∈ C) :
      Z (t, x) = 0 := by
    by_cases hx : x ∈ S
    · have hxP : x ∈ P := hUC ⟨hSU hx, hxC⟩
      have hd := abf t x
      have hconst : (fun r => H (r, x)) = fun _ : Real => x :=
        funext (fun r => hPz r x hxP)
      rw [hconst] at hd
      have hd0 := hd.unique (hasDerivAt_const t x)
      have hw := cIi t ht x (Or.inr hxP)
      rw [hPz t x hxP, hd0] at hw
      simp only [Z, hw, smul_zero]
    · exact hzero t x hx
  obtain ⟨dQ, hi, _, ho, zUW⟩ :=
    dr6 Z hZ hS hzero
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hZc hZ (by simp)
  have zO (s : Real) : LipschitzWith L (fun y => Z (s, y)) := by
    convert! hL.comp (LipschitzWith.prodMk_left s) using 1
    simp
  have hagree (x : E) (hx : x ∈ K₁) : dQ 0 1 x = D x := by
    have heq := ODE_solution_unique zO
      (HasDerivAt.continuousOn (fun s _ => ho 0 (H (0, x)) s))
      (fun s _ => (ho 0 (H (0, x)) s).hasDerivWithinAt)
      (hH.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      (fun s hs => by
        change HasDerivWithinAt (fun r => H (r, x)) (Z (s, H (s, x))) (Ici s) s
        rw [mwU s (Ico_subset_Icc_self hs) x hx]
        exact (abf s x).hasDerivWithinAt)
      (hi 0 (H (0, x)))
    simpa only [Function.comp_apply, id_eq, H, sub_zero, one_smul, zero_smul,
      add_zero, sub_self, zero_add]
      using heq (show (1 : Real) ∈ Icc 0 1 from ⟨by norm_num, le_rfl⟩)
  refine ⟨S, hS, hSU, thickening δ K, isOpen_thickening,
    self_subset_thickening hδ K, dQ 0 1, zUW 0 1, ?_, ?_⟩
  · intro x hx
    exact hagree x (thickening_subset_cthickening δ K hx)
  · intro x hxC
    have heq := ODE_solution_unique zO
      (HasDerivAt.continuousOn (fun s _ => ho 0 x s))
      (fun s _ => (ho 0 x s).hasDerivWithinAt)
      continuous_const.continuousOn
      (fun s hs => by
        change HasDerivWithinAt (fun _ : Real => x) (Z (s, x)) (Ici s) s
        rw [zUV s (Ico_subset_Icc_self hs) x hxC]
        exact (hasDerivAt_const s x).hasDerivWithinAt)
      (hi 0 x)
    exact heq ⟨by norm_num, le_rfl⟩
end Poincare.Manifold.kG.Reverse
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Reverse
variable {E V : Type*} [Qa E] [Qc Real E]
  [FiniteDimensional Real E] [Qa V] [Qc Real V]
theorem zUY
    (H : Qg 𝓘(Real, E × Real) 𝓘(Real, V) (E × Real) V ∞)
    (C : Set (E × Real)) (hC : Qe C) (Q : Set E)
    {b d k : Real} (hb : 0 < b) (hd : 0 ≤ d) (hk : 0 < k)
    (hbelow : ∀ p ∈ C, 0 ≤ p.2)
    (coo : ∀ x z, z ∈ Icc 0 b → ((x, z) ∈ C ↔ x ∈ Q))
    (P : Set V) (hP : IsClosed P)
    (kO : ∀ p ∈ C, b ≤ p.2 → ∀ t ∈ Icc (0 : Real) 1,
      H (p.1, (1 - t) * p.2 + t * (d + k * p.2)) ∉ P) :
    ∃ J : Set V, Qe J ∧ Disjoint J P ∧
      ∃ F : Qg 𝓘(Real, V) 𝓘(Real, V) V V ∞,
        (∀ y ∉ J, F y = y) ∧ (∀ y ∈ P, F y = y) ∧
        F '' (H '' C) = H '' ((fun p : E × Real => (p.1, d + k * p.2)) '' C) ∪
          H '' (Q ×ˢ Icc 0 d) := by
  let K := C ∩ {p : E × Real | b ≤ p.2}
  let O := (H ⁻¹' P)ᶜ ∩ {p : E × Real | 0 < p.2}
  have hK : Qe K := hC.inter_right (isClosed_le continuous_const continuous_snd)
  have hO : IsOpen O := (hP.preimage H.continuous).isOpen_compl.inter
    (isOpen_lt continuous_const continuous_snd)
  have htrace : ∀ p ∈ K, ∀ t ∈ Icc (0 : Real) 1,
      (p.1, (1 - t) * p.2 + t * (d + k * p.2)) ∈ O := by
    intro p hp t ht
    refine ⟨kO p hp.1 hp.2 t ht, ?_⟩
    have hp0 : 0 < p.2 := hb.trans_le hp.2
    have hp1 : 0 < d + k * p.2 := add_pos_of_nonneg_of_pos hd (mul_pos hk hp0)
    change 0 < (1 - t) * p.2 + t * (d + k * p.2)
    by_cases ht0 : t = 0
    · simpa only [ht0, sub_zero, one_mul, zero_mul, add_zero] using hp0
    · have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr ht.2) hp0.le) (mul_pos htp hp1)
  obtain ⟨J, hJ, hJO, G, atp, cvQ, cUC, iJw⟩ :=
    qwZ hK hO d k hk htrace
  have b0u := zUZ C Q (a := 0) hb.le hd hk
    hbelow coo G G.continuous cvQ (fun x => (iJw x).monotone)
    (fun x _ => atp (x, 0) (fun hx => lt_irrefl (0 : Real) (hJO hx).2))
    (fun p hp hh => by simpa only [sub_zero] using cUC p ⟨hp, hh⟩)
  let F := (H.symm.trans G).trans H
  have arE (y : V) (hy : y ∉ H '' J) : F y = y := by
    have hn : H.symm y ∉ J := fun hz => hy ⟨H.symm y, hz, H.apply_symm_apply y⟩
    change H (G (H.symm y)) = y
    rw [atp _ hn, H.apply_symm_apply]
  have hdisj : Disjoint (H '' J) P := by
    apply disjoint_left.mpr
    rintro y ⟨p, hp, rfl⟩ hy
    exact (hJO hp).1 hy
  refine ⟨H '' J, hJ.image H.continuous, hdisj, F, arE,
    fun y hy => arE y (fun hj => disjoint_left.mp hdisj hj hy), ?_⟩
  have hcomp : (F : V -> V) ∘ H = H ∘ G := by
    funext p
    change H (G (H.symm (H p))) = H (G p)
    rw [H.symm_apply_apply]
  rw [← image_comp, hcomp, image_comp, b0u, image_union]
  simp only [sub_zero]
end Poincare.Manifold.kG.Reverse
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Plane
variable {E : Type*} [Qa E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = 2)]
theorem zvt
    (e : ℂ ≃ₗᵢ[ℝ] E) (o : Orientation ℝ E (Fin 2))
    (R : sphere (0 : E) 1 → ℝ) (hR : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ R)
    (hpos : ∀ q, 0 < R q) :
    ∃ F : E ≃ₘ[ℝ] E,
      (∃ K : Set E, Qe K ∧ ∀ x ∉ K, F x = x) ∧
      F '' sphere (0 : E) 1 = range (fun q => R q • (q : E)) := by
  let r : ℝ → ℝ → ℝ := fun t s => 1 - t + t * R (aSl e s)
  let γ : ℝ → ℝ → E := fun t s => r t s • (aSl e s : E)
  have hr : Qh ℝ ∞ (fun x : ℝ × ℝ => r x.1 x.2) :=
    (contDiff_const.sub contDiff_fst).add
      (contDiff_fst.mul ((hR.comp (j5u e)).contDiff.comp contDiff_snd))
  have hq : Qh ℝ ∞ (fun s : ℝ => (aSl e s : E)) :=
    ((contMDiff_coe_sphere (E := E) (n := 1) (m := ∞)).comp
      (j5u e)).contDiff
  have hγ : Qh ℝ ∞ (fun x : ℝ × ℝ => γ x.1 x.2) :=
    hr.smul (hq.comp contDiff_snd)
  have hrpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (s : ℝ) : 0 < r t s := by
    dsimp [r]
    by_cases ht0 : t = 0
    · simp [ht0]
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have := mul_pos htpos (hpos (aSl e s))
      linarith [ht.2]
  have hper (t : ℝ) : Periodic (γ t) (2 * Real.pi) := by
    intro s
    simp only [γ, r, iGO e s]
  have hinj (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      InjOn (γ t) (Ico 0 (2 * Real.pi)) := by
    intro s hs u hu heq
    have hnorm (v : ℝ) : ‖γ t v‖ = r t v := by
      simp only [γ, norm_smul, Real.norm_eq_abs, abs_of_pos (hrpos t ht v),
        norm_eq_of_mem_sphere, mul_one]
    have aao : r t s = r t u := by
      simpa only [hnorm] using congrArg norm heq
    have aAW : aSl e s = aSl e u := by
      apply Subtype.ext
      change r t s • (aSl e s : E) =
        r t u • (aSl e u : E) at heq
      rw [← aao] at heq
      exact (smul_right_injective _ (hrpos t ht s).ne') heq
    exact j5v e (by simp) hs hu aAW
  have l7 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (s : ℝ) : deriv (γ t) s ≠ 0 := by
    have hrs : Qh ℝ ∞ (r t) :=
      hr.comp (f := fun v : ℝ => (t, v)) (contDiff_const.prodMk contDiff_id)
    have hd := (hrs.differentiable (by simp) s).hasDerivAt.smul
      (qoH e s)
    have hder : deriv (γ t) s = deriv (r t) s • (aSl e s : E) +
        r t s • e (Complex.I * (Circle.exp s : ℂ)) := by
      simpa only [γ, Pi.smul_def', add_comm] using hd.deriv
    intro hz
    rw [hder] at hz
    have bKX := congrArg e.symm hz
    change e.symm (deriv (r t) s • e (Circle.exp s : ℂ) +
      r t s • e (Complex.I * (Circle.exp s : ℂ))) = e.symm 0 at bKX
    simp only [map_add, map_smul, LinearIsometryEquiv.symm_apply_apply, map_zero,
      Complex.real_smul] at bKX
    have xg : (((deriv (r t) s : ℝ) : ℂ) + (r t s : ℂ) * Complex.I) *
        (Circle.exp s : ℂ) = 0 := by
      rw [add_mul, mul_assoc]
      exact bKX
    have hnonzero : (Circle.exp s : ℂ) ≠ 0 := Circle.coe_ne_zero _
    have hzero := (mul_eq_zero.mp xg).resolve_right hnonzero
    have him := congrArg Complex.im hzero
    have : r t s = 0 := by simpa using him
    exact (hrpos t ht s).ne' this
  obtain ⟨dQ, _, _, ⟨K, hK, hfix⟩, aR1⟩ :=
    mo1 e o (by positivity) zero_le_one γ
      hγ hper hinj l7
  have hzero : range (γ 0) = sphere (0 : E) 1 := by
    have hval : range (fun q : sphere (0 : E) 1 => (q : E)) = sphere (0 : E) 1 :=
      Subtype.range_coe_subtype
    rw [← hval, ← (fqJ e).range_comp]
    congr 1
    funext s
    simp [γ, r]
  have hone : range (γ 1) = range (fun q => R q • (q : E)) := by
    rw [← (fqJ e).range_comp (fun q => R q • (q : E))]
    congr 1
    funext s
    simp [γ, r]
  refine ⟨dQ 1, ⟨K, hK, hfix 1⟩, ?_⟩
  simpa only [hzero, hone] using aR1 1 (by simp)
end Poincare.Manifold.kG.Plane
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.akl.Compression
open Rounding
private abbrev E2 := Qj Real (Fin 2)
variable {E : Type*} [Qa E] [Qc Real E]
  [FiniteDimensional Real E]
private def zzb :
    Qg 𝓘(Real, E × Real) 𝓘(Real, E × Real) (E × Real) (E × Real) ∞ where
  toFun p := (p.1, p.2 + 1)
  invFun p := (p.1, p.2 - 1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  contMDiff_toFun := (contDiff_fst.prodMk (contDiff_snd.add contDiff_const)).contMDiff
  contMDiff_invFun := (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contMDiff
theorem zy8
    (C : Opens E2) (e : Qg (𝓡 2) 𝓘(Real, E × Real) C (E × Real) ∞)
    {B D W O : Set E2} (hB : Qe B) (hW : IsOpen W) (hO : IsOpen O)
    (abC : B ∩ C = (fun p => (e.symm p : E2)) ''
      {p : E × Real | 0 ≤ p.2 ∧ p.2 ≤ 1})
    (hzero : D ∩ C = (fun p => (e.symm p : E2)) '' {p : E × Real | p.2 = 0})
    (u6 : B \ C ⊆ D) (hDW : D ⊆ W) (hBO : B \ D ⊆ O) :
    ∃ K : Set E2, Qe K ∧ K ⊆ O ∧ Disjoint K D ∧
      ∃ dQ : Real → Qg (𝓡 2) (𝓡 2) E2 E2 ∞,
        (∀ x, dQ 0 x = x) ∧
        Qh Real ∞ (fun z : Real × E2 => dQ z.1 z.2) ∧
        Qh Real ∞ (fun z : Real × E2 => (dQ z.1).symm z.2) ∧
        (∀ t x, x ∉ K → dQ t x = x) ∧ dQ 1 '' B ⊆ B ∩ W := by
  let q : E × Real → E2 := fun p => (e.symm p : E2)
  have hq : Qi q := continuous_subtype_val.comp e.symm.continuous
  have bMZ : Function.Injective q := Subtype.val_injective.comp e.symm.injective
  have hqB (p : E × Real) (hp : 0 ≤ p.2 ∧ p.2 ≤ 1) : q p ∈ B :=
    (show q p ∈ B ∩ C from abC.symm ▸ mem_image_of_mem q hp).1
  have hqD (x : E) : q (x, 0) ∈ D :=
    (show q (x, 0) ∈ D ∩ C from
      hzero.symm ▸ mem_image_of_mem q (show (x, (0 : Real)).2 = 0 from rfl)).1
  have iHg (p : E × Real) (hp : 0 < p.2) : q p ∉ D := by
    intro h
    obtain ⟨z, hz, he⟩ :=
      (show q p ∈ q '' {p : E × Real | p.2 = 0} from
        hzero ▸ ⟨h, (e.symm p).property⟩)
    have he' := bMZ he
    exact (ne_of_gt hp) (he' ▸ hz)
  obtain ⟨χ, hχ, hχc, bn7, _, awy, _⟩ :=
    qpP C e.toHomeomorph hB hW abC (u6.trans hDW)
  have hLW : tsupport χ ×ˢ {0} ⊆ q ⁻¹' W := by
    rintro ⟨x, t⟩ ⟨_, ht⟩
    have ht0 : t = 0 := ht
    subst t
    exact hDW (hqD x)
  obtain ⟨U, V, _, hV, hLU, h0V, hUV⟩ :=
    generalized_tube_lemma hχc isCompact_singleton (hW.preimage hq) hLW
  obtain ⟨r, hr, hrV⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hV.mem_nhds (h0V (mem_singleton 0)))
  let δ : Real := min r (1 / 2)
  have hδ : 0 < δ := lt_min hr (by norm_num)
  have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have cQ (x : E) (hx : x ∈ tsupport χ) (t : Real) (ht : t ∈ Icc 0 δ) :
      q (x, t) ∈ W := by
    apply hUV
    refine ⟨hLU hx, hrV ?_⟩
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ht.2.trans (min_le_left _ _)
  let a : E → Real := fun x => (δ - 1) * χ x
  have ha : Qh Real ∞ a := contDiff_const.mul hχ
  have hac : Qn a := hχc.mul_left
  have bzQ (x : E) : δ - 1 ≤ a x ∧ a x ≤ 0 := by
    have hx := bn7 x
    dsimp [a]
    constructor
    · simpa only [mul_one] using
        mul_le_mul_of_nonpos_left hx.2 (sub_nonpos.mpr hδ1.le)
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hδ1.le) hx.1
  let e' := e.trans (zzb (E := E)).symm
  let q' : E × Real → E2 := fun p => (e'.symm p : E2)
  have hq' (p : E × Real) : q' p = q (p.1, p.2 + 1) := rfl
  have iHh : Qi q' := continuous_subtype_val.comp e'.symm.continuous
  let O' : Set (E × Real) := q' ⁻¹' O ∩ {p | 0 < p.2 + 1}
  have hO' : IsOpen O' := (hO.preimage iHh).inter
    (isOpen_lt continuous_const (continuous_snd.add continuous_const))
  have htrace (x : E) (_ : x ∈ tsupport a) (t : Real) (ht : t ∈ Icc (0 : Real) 1) :
      (x, t * a x) ∈ O' := by
    have hx := bzQ x
    have nW : δ ≤ t * a x + 1 := by
      have hh := mul_le_mul_of_nonpos_right ht.2 hx.2
      linarith [hx.1]
    have apz : t * a x + 1 ≤ 1 := by
      linarith [mul_nonpos_of_nonneg_of_nonpos ht.1 hx.2]
    have hpos := hδ.trans_le nW
    exact ⟨hBO ⟨hqB _ ⟨hpos.le, apz⟩, iHg _ hpos⟩, hpos⟩
  obtain ⟨K₀, hK₀, gNR, G, hG0, hGs, cvQ, atp, eYk⟩ :=
    zzc a ha hac hO' htrace
  have eeH (x : E) : G 1 (x, -1) = (x, -1) := by
    apply atp
    intro hx
    have hpos := (gNR hx).2
    norm_num at hpos
  have hmono (x : E) : Monotone (fun z : Real => (G 1 (x, z)).2) :=
    (fqV (G 1).toHomeomorph
      (cvQ 1) hK₀ (atp 1) x).monotone
  let K : Set E2 := q' '' K₀
  have hK : Qe K := hK₀.image iHh
  have hKO : K ⊆ O := by
    rintro _ ⟨p, hp, rfl⟩
    exact (gNR hp).1
  have hKC : K ⊆ C := by
    rintro _ ⟨p, _, rfl⟩
    exact (e'.symm p).property
  have hKD : Disjoint K D := by
    apply disjoint_left.mpr
    rintro y ⟨p, hp, rfl⟩ hy
    exact iHg (p.1, p.2 + 1) (gNR hp).2 hy
  let f (t : Real) : Qg (𝓡 2) (𝓡 2) C C ∞ := (e'.trans (G t)).trans e'.symm
  have byU (t : Real) (x : C) (hx : (x : E2) ∉ K) : f t x = x := by
    have hn : e' x ∉ K₀ := by
      intro hp
      exact hx ⟨e' x, hp, by simp [q']⟩
    change e'.symm (G t (e' x)) = x
    rw [atp t _ hn, e'.symm_apply_apply]
  have hGm : ContMDiff (𝓘(Real, Real).prod 𝓘(Real, E × Real)) 𝓘(Real, E × Real) ∞
      (fun z : Real × (E × Real) => G z.1 z.2) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hGs.contMDiff
  have hfs : ContMDiff (𝓘(Real, Real).prod (𝓡 2)) (𝓡 2) ∞
      (fun z : Real × C => f z.1 z.2) :=
    e'.symm.contMDiff.comp
      (hGm.comp (contMDiff_fst.prodMk (e'.contMDiff.comp contMDiff_snd)))
  obtain ⟨dQ, cDb, f20, aaV, b7n⟩ :=
    zzd C f hfs hK hKC byU
  have bi2 (x : E2) : dQ 0 x = x := by
    by_cases hx : x ∈ C
    · have h := aaV 0 ⟨x, hx⟩
      change dQ 0 x = (e'.symm (G 0 (e' ⟨x, hx⟩)) : E2) at h
      simpa only [hG0, e'.symm_apply_apply] using h
    · exact b7n 0 x (fun h => hx (hKC h))
  have jU (t : Real) (p : E × Real) : dQ t (q' p) = q' (G t p) := by
    rw [aaV]
    change (e'.symm (G t (e' (e'.symm p))) : E2) = (e'.symm (G t p) : E2)
    rw [e'.apply_symm_apply]
  refine ⟨K, hK, hKO, hKD, dQ, bi2, cDb, f20, b7n, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  by_cases hyC : y ∈ C
  · obtain ⟨p, hp, rfl⟩ := (show y ∈ q '' {p : E × Real | 0 ≤ p.2 ∧ p.2 ≤ 1}
        from abC ▸ ⟨hy, hyC⟩)
    let z : E × Real := (p.1, p.2 - 1)
    have hqr : q' z = q p := by simp [hq', z]
    rw [← hqr, jU, hq', cvQ]
    have hlo := hmono p.1 (show (-1 : Real) ≤ p.2 - 1 by linarith [hp.1])
    have hhi := hmono p.1 (show p.2 - 1 ≤ 0 by linarith [hp.2])
    change (G 1 (p.1, -1)).2 ≤ (G 1 z).2 at hlo
    change (G 1 z).2 ≤ (G 1 (p.1, 0)).2 at hhi
    rw [eeH] at hlo
    rw [eYk] at hhi
    change -1 ≤ (G 1 z).2 at hlo
    change (G 1 z).2 ≤ a p.1 at hhi
    have ju : 0 ≤ (G 1 z).2 + 1 ∧ (G 1 z).2 + 1 ≤ 1 := by
      have hh := (bzQ p.1).2
      constructor <;> linarith
    have hmem := hqB (p.1, (G 1 z).2 + 1) ju
    refine ⟨hmem, ?_⟩
    by_cases hχp : χ p.1 = 1
    · have hsupport : p.1 ∈ tsupport χ := subset_tsupport χ (by simp [hχp])
      apply cQ p.1 hsupport _ ⟨ju.1, ?_⟩
      dsimp [a] at hhi
      rw [hχp] at hhi
      linarith
    · by_contra hn
      exact hχp (awy (p.1, (G 1 z).2 + 1) ⟨hmem, hn⟩)
  · rw [b7n 1 y (fun hk => hyC (hKC hk))]
    exact ⟨hy, hDW (u6 ⟨hy, hyC⟩)⟩
end Poincare.Manifold.kG.akl.Compression
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.akl.Nested
private abbrev E2 := Qj Real (Fin 2)
private def zyJ
    (R : Qg (𝓡 2) (𝓡 2) E2 E2 ∞) :
    Qg 𝓘(Real, Real × Real) (𝓡 2) (Real × Real) E2 ∞ where
  toFun p := R (WithLp.toLp 2 ![p.1, p.2 + 1])
  invFun x := ((R.symm x) 0, (R.symm x) 1 - 1)
  left_inv p := by simp
  right_inv x := by
    change R (WithLp.toLp 2 ![(R.symm x) 0, (R.symm x) 1 - 1 + 1]) = x
    have h : WithLp.toLp 2 ![(R.symm x) 0, (R.symm x) 1 - 1 + 1] = R.symm x := by
      ext i
      fin_cases i <;> simp
    rw [h, R.apply_symm_apply]
  contMDiff_toFun := by
    apply ContDiff.contMDiff
    apply R.contDiff.comp
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · exact contDiff_fst
    · exact contDiff_snd.add contDiff_const
  contMDiff_invFun := by
    apply ContDiff.contMDiff
    exact ((EuclideanSpace.proj (𝕜 := Real) (0 : Fin 2)).contDiff.comp R.symm.contDiff).prodMk
      (((EuclideanSpace.proj (𝕜 := Real) (1 : Fin 2)).contDiff.comp R.symm.contDiff).sub contDiff_const)
theorem zyK
    (R : Qg (𝓡 2) (𝓡 2) E2 E2 ∞)
    {a w : Real} (_ha : 0 < a) (haw : a < w)
    {O W : Set E2} (hO : IsOpen O) (hW : IsOpen W)
    (htrace : ∀ u ∈ Ioo (-w) w, ∀ t ∈ Ioc (0 : Real) 1,
      R (WithLp.toLp 2 ![u, t]) ∈ O)
    (hbase : ∀ u ∈ Icc (-a) a, R (WithLp.toLp 2 ![u, 0]) ∈ W) :
    ∃ K : Set E2, Qe K ∧ K ⊆ O ∧
      Disjoint K (range (fun u : Real => R (WithLp.toLp 2 ![u, 0]))) ∧
      ∃ F : Qg (𝓡 2) (𝓡 2) E2 E2 ∞,
        (∀ x ∉ K, F x = x) ∧
        F '' ((fun p : Real × Real => R (WithLp.toLp 2 ![p.1, p.2])) ''
          (Icc (-a) a ×ˢ Icc (0 : Real) 1)) ⊆
          ((fun p : Real × Real => R (WithLp.toLp 2 ![p.1, p.2])) ''
            (Icc (-a) a ×ˢ Icc (0 : Real) 1)) ∩ W := by
  let q := zyJ R
  let rmap : Real × Real → E2 := fun p => R (WithLp.toLp 2 ![p.1, p.2])
  have aLk : Continuous rmap := R.continuous.comp (by fun_prop)
  have aYT : Icc (-a) a ×ˢ {(0 : Real)} ⊆ rmap ⁻¹' W := by
    rintro ⟨u, t⟩ ⟨hu, ht⟩
    have ht0 : t = 0 := ht
    subst t
    exact hbase u hu
  obtain ⟨U, V, _, hV, hIU, h0V, hUV⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton (hW.preimage aLk) aYT
  obtain ⟨ε, hε, hεV⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hV.mem_nhds (h0V (mem_singleton 0)))
  let δ := min ε (1 / 2)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have cQ (u : Real) (hu : u ∈ Icc (-a) a) (t : Real) (ht : t ∈ Icc 0 δ) :
      R (WithLp.toLp 2 ![u, t]) ∈ W := by
    change (u, t) ∈ rmap ⁻¹' W
    apply hUV
    refine ⟨hIU hu, hεV ?_⟩
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ht.2.trans (min_le_left _ _)
  obtain ⟨L, hL, hIL, hLw⟩ := exists_compact_between isCompact_Icc isOpen_Ioo
    (show Icc (-a) a ⊆ Ioo (-w) w from fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  obtain ⟨χ, awy, bsI, bn7⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(Real, Real)
      isClosed_Icc hIL (n := ⊤)
  have bZE : tsupport (χ : Real → Real) ⊆ L := by
    apply closure_minimal _ hL.isClosed
    intro u hu
    by_contra hn
    exact hu (bsI u hn)
  have b8R : Qn (χ : Real → Real) :=
    hL.of_isClosed_subset isClosed_closure bZE
  let α : Real → Real := fun u => (δ - 1) * χ u
  have hα : Qh Real ∞ α := contDiff_const.mul χ.contMDiff.contDiff
  have zyM : Qn α := b8R.mul_left
  have zyN : tsupport α ⊆ L := by
    apply closure_minimal _ hL.isClosed
    intro u hu
    by_contra hn
    exact hu (by simp [α, bsI u hn])
  have iG9 (u : Real) : δ - 1 ≤ α u ∧ α u ≤ 0 := by
    have hu := bn7 u
    constructor
    · simpa only [mul_one] using mul_le_mul_of_nonpos_left hu.2 (sub_nonpos.mpr hδ1.le)
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hδ1.le) hu.1
  let T : Set (Real × Real) := q ⁻¹' O ∩ {p | 0 < p.2 + 1}
  have hT : IsOpen T := (hO.preimage q.continuous).inter
    (isOpen_lt continuous_const (continuous_snd.add continuous_const))
  have zyO (u : Real) (hu : u ∈ tsupport α) (t : Real) (ht : t ∈ Icc (0 : Real) 1) :
      (u, t * α u) ∈ T := by
    have hrange := iG9 u
    have hlo : δ ≤ t * α u + 1 := by
      have hh := mul_le_mul_of_nonpos_right ht.2 hrange.2
      linarith [hrange.1]
    have hhi : t * α u + 1 ≤ 1 := by
      have hh := mul_nonpos_of_nonneg_of_nonpos ht.1 hrange.2
      linarith
    exact ⟨htrace u (hLw (zyN hu)) _ ⟨hδ.trans_le hlo, hhi⟩, hδ.trans_le hlo⟩
  obtain ⟨K₀, hK₀, mp3, G, cvQ, atp, eYk, _⟩ :=
    Rounding.mp4 α hα zyM hT zyO
  have eeH (u : Real) : G (u, -1) = (u, -1) := by
    apply atp
    intro h
    have hpos := (mp3 h).2
    norm_num at hpos
  have hmono (u : Real) : Monotone (fun t : Real => (G (u, t)).2) :=
    (fqV G.toHomeomorph cvQ hK₀ atp u).monotone
  let F := q.symm.trans (G.trans q)
  have jU (p : Real × Real) : F (q p) = q (G p) := by
    change q (G (q.symm (q p))) = q (G p)
    rw [q.symm_apply_apply]
  refine ⟨q '' K₀, hK₀.image q.continuous, ?_, ?_, F, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (mp3 hp).1
  · apply disjoint_left.mpr
    rintro _ ⟨p, hp, rfl⟩ ⟨u, hu⟩
    have fLg : R (WithLp.toLp 2 ![u, 0]) = q (u, -1) := by
      change R (WithLp.toLp 2 ![u, 0]) = R (WithLp.toLp 2 ![u, -1 + 1])
      norm_num
    have he := q.injective (fLg.symm.trans hu)
    have hpos := (mp3 hp).2
    rw [← he] at hpos
    norm_num at hpos
  · intro x hx
    change q (G (q.symm x)) = x
    rw [atp _ (fun h => hx ⟨q.symm x, h, q.apply_symm_apply x⟩), q.apply_symm_apply]
  · rintro _ ⟨_, ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩, rfl⟩
    have hq : R (WithLp.toLp 2 ![u, t]) = q (u, t - 1) := by
      change R (WithLp.toLp 2 ![u, t]) = R (WithLp.toLp 2 ![u, t - 1 + 1])
      rw [sub_add_cancel]
    have hlo := hmono u (show (-1 : Real) ≤ t - 1 by linarith [ht.1])
    have hhi := hmono u (show t - 1 ≤ 0 by linarith [ht.2])
    dsimp only at hlo hhi
    rw [eeH] at hlo
    rw [eYk] at hhi
    have hαu : α u = δ - 1 := by
      dsimp [α]
      rw [awy.self_of_nhdsSet u hu, mul_one]
    rw [hαu] at hhi
    have ju : (G (u, t - 1)).2 + 1 ∈ Icc (0 : Real) δ := by
      constructor <;> linarith
    dsimp only
    rw [hq, jU]
    change R (WithLp.toLp 2 ![(G (u, t - 1)).1, (G (u, t - 1)).2 + 1]) ∈ _
    rw [cvQ]
    exact ⟨⟨(u, (G (u, t - 1)).2 + 1),
      ⟨hu, ju.1, ju.2.trans hδ1.le⟩, rfl⟩, cQ u hu _ ju⟩
private theorem qpH
    (H : Qg (𝓡 2) (𝓡 2) E2 E2 ∞)
    {K S : Set E2} (hKS : K ⊆ S) (hfix : ∀ x ∉ K, H x = x) :
    H '' S = S := by
  have hc : H '' Sᶜ = Sᶜ := by
    calc
      H '' Sᶜ = id '' Sᶜ := image_congr (fun x hx => hfix x (fun h => hx (hKS h)))
      _ = Sᶜ := image_id _
  exact compl_injective ((image_compl_eq H.bijective).symm.trans hc)
theorem zyP
    (R : Qg (𝓡 2) (𝓡 2) E2 E2 ∞)
    {a w : Real} (ha : 0 < a) (haw : a < w)
    {A B O : Set E2} (hO : IsOpen O) (hOA : O ⊆ A) (hOB : O ⊆ B)
    (htrace : ∀ u ∈ Ioo (-w) w, ∀ t ∈ Ioc (0 : Real) 1,
      R (WithLp.toLp 2 ![u, t]) ∈ O)
    {K : Set E2} (hK : Qe K)
    (hbase : Disjoint K ((fun u : Real => R (WithLp.toLp 2 ![u, 0])) '' Icc (-a) a))
    (Φ : Real → Qg (𝓡 2) (𝓡 2) E2 E2 ∞)
    (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦs : Qh Real ∞ (fun z : Real × E2 => Φ z.1 z.2))
    (hΦi : Qh Real ∞ (fun z : Real × E2 => (Φ z.1).symm z.2))
    (bJO : ∀ t x, x ∉ K → Φ t x = x)
    (zyQ : Φ 1 '' A = B) :
    ∃ L : Set E2, Qe L ∧
      Disjoint L ((fun p : Real × Real => R (WithLp.toLp 2 ![p.1, p.2])) ''
        (Icc (-a) a ×ˢ Icc (0 : Real) 1)) ∧
      ∃ Ψ : Real → Qg (𝓡 2) (𝓡 2) E2 E2 ∞,
        (∀ x, Ψ 0 x = x) ∧
        Qh Real ∞ (fun z : Real × E2 => Ψ z.1 z.2) ∧
        Qh Real ∞ (fun z : Real × E2 => (Ψ z.1).symm z.2) ∧
        (∀ t x, x ∉ L → Ψ t x = x) ∧
        Ψ 1 '' A = B := by
  obtain ⟨J, hJ, hJO, _, H, auH, hHP⟩ :=
    zyK R ha haw hO hK.isClosed.isOpen_compl htrace
      (fun u hu hKu => disjoint_left.mp hbase hKu ⟨u, hu, rfl⟩)
  have hHA : H '' A = A := qpH H (hJO.trans hOA) auH
  have hHB : H '' B = B := qpH H (hJO.trans hOB) auH
  have zyR : H.symm '' B = B := by
    calc
      H.symm '' B = H.symm '' (H '' B) := congrArg (fun S => H.symm '' S) hHB.symm
      _ = B := by simp only [image_image, H.symm_apply_apply, image_id']
  let Ψ : Real → Qg (𝓡 2) (𝓡 2) E2 E2 ∞ :=
    fun t => H.trans ((Φ t).trans H.symm)
  have hΨ (t : Real) (x : E2) : Ψ t x = H.symm (Φ t (H x)) := rfl
  have hΨi (t : Real) (x : E2) : (Ψ t).symm x = H.symm ((Φ t).symm (H x)) := rfl
  refine ⟨H.symm '' K, hK.image H.symm.continuous, ?_, Ψ, ?_, ?_, ?_, ?_, ?_⟩
  · apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ hp
    have hn := (hHP (mem_image_of_mem H hp)).2
    exact hn (by simpa only [H.apply_symm_apply] using hx)
  · intro x
    rw [hΨ, hΦ0, H.symm_apply_apply]
  · exact H.symm.contDiff.comp
      (hΦs.comp (contDiff_fst.prodMk (H.contDiff.comp contDiff_snd)))
  · exact H.symm.contDiff.comp
      (hΦi.comp (contDiff_fst.prodMk (H.contDiff.comp contDiff_snd)))
  · intro t x hx
    rw [hΨ, bJO t (H x) (fun h => hx ⟨H x, h, H.symm_apply_apply x⟩),
      H.symm_apply_apply]
  · change (fun x => H.symm (Φ 1 (H x))) '' A = B
    calc
      _ = H.symm '' (Φ 1 '' (H '' A)) := by rw [image_image, image_image]
      _ = B := by rw [hHA, zyQ, zyR]
end Poincare.Manifold.kG.akl.Nested
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Plane
variable {E : Type*} [Qa E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = 2)] {n : ℕ} [NeZero n]
theorem zuS
    (e : ℂ ≃ₗᵢ[ℝ] E) (o : Orientation ℝ E (Fin 2))
    (p : ℝ → Polygon E n) (hp : ∀ i, Qh ℝ ∞ (fun t => p t i))
    {a b : ℝ} (hab : a ≤ b) (bFs : ∀ t ∈ Icc a b, amq (p t)) :
    ∃ d : ℝ, 0 < d ∧ d < 1 / 4 ∧
      ∀ δ : ℝ, 0 < δ → δ < d → ∀ ρ : ℝ → ℝ, Qh ℝ ∞ ρ →
        (∀ s, δ ≤ |s| → ρ s = |s|) →
        (∀ s, |s| ≤ ρ s ∧ ρ s ≤ |s| + δ) → (∀ s, |deriv ρ s| ≤ 1) →
        ∃ dQ : ℝ → E ≃ₘ[ℝ] E,
          (∀ x, dQ a x = x) ∧ Qh ℝ ∞ (fun x : ℝ × E => dQ x.1 x.2) ∧
          (∃ K : Set E, Qe K ∧ ∀ t x, x ∉ K → dQ t x = x) ∧
          ∀ t ∈ Icc a b,
            dQ t '' range (aL6 ρ (p a)) =
              range (aL6 ρ (p t)) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by
    rw [show Module.finrank ℝ E = 2 from Fact.out]
    norm_num)
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨d, hd, aZL, a2B⟩ := zuT isCompact_Icc
    p (fun i => (hp i).continuous) bFs (ε := 1) zero_lt_one
  refine ⟨d, hd, aZL, ?_⟩
  intro δ hδ hδd ρ hρ htail hbound hder
  obtain ⟨hinj, l7, _⟩ := a2B δ hδ hδd ρ hρ htail hbound hder
  exact mo1 e o hn hab
    (fun t => aL6 ρ (p t))
    (qnJ hδ (by linarith) htail hbound hρ hp)
    (fun _ => iGN _ _) hinj l7
end Poincare.Manifold.kG.Plane
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem abwo
    {X ι : Type*} [Qd X] [T2Space X]
    {e : ι → Qb X V3} {D W : Set X}
    (hD : Qe D) (heD : j3 e D)
    (hW : Qe W) (heW : j3 e W) (hne : (D ∪ W).Nonempty) :
    ∃ (s : Finset (D ∪ W : Set X)) (F : X → (s → ℝ × V3)) (C : Set X)
      (K : SimplicialComplex ℝ (s → ℝ × V3))
      (A : Fin 4 → SimplicialComplex ℝ (s → ℝ × V3))
      (H : C ≃ₜ K.space) (g : (s → ℝ × V3) → C),
      Qe C ∧ D ∪ W ⊆ interior C ∧ Qi F ∧
      (∀ i, k7 (F ∘ (e i).symm) (e i).target) ∧
      K.faces.Finite ∧
      (∀ i, A i ≤ K ∧ (A i).faces.Finite ∧
        ∀ t ∈ K.faces, (∀ v ∈ t, v ∈ (A i).vertices) → t ∈ (A i).faces) ∧
      K.space = F '' C ∧ (A 0).space = F '' W ∧
      (A 1).space = F '' frontier W ∧
      (A 2).space = F '' (frontier D ∩ W) ∧
      (A 3).space = F '' (frontier D ∩ frontier W) ∧
      (A 2).space ∩ (A 1).space = (A 3).space ∧
      (∀ x : C, (H x : s → ℝ × V3) = F x) ∧
      Ql g K.space ∧
      (∀ z : K.space, (g z : X) = (H.symm z : X)) ∧
      e5 e (fun z => (g z : X)) K.space ∧
      ∀ x ∈ C, ∃ (i : ι) (V : Set X) (a : (s → ℝ × V3) →ᴬ[ℝ] V3),
        IsOpen V ∧ x ∈ V ∧ V ⊆ (e i).source ∧ EqOn (a ∘ F) (e i) V := by
  classical
  let : Qk X := heD.locallyCompactSpace
  obtain ⟨s, F, C, K0, H0, hC, hDC, _, hK0, hFc, hF, hH0, r8⟩ :=
    OpenPartialHomeomorph.dgH
      e heD.compatible heD.cover (hD.union hW) isOpen_univ (subset_univ _)
  have fwS : D ⊆ C := fun x hx => interior_subset (hDC (Or.inl hx))
  have hWC : W ⊆ C := fun x hx => interior_subset (hDC (Or.inr hx))
  have awv : InjOn F C := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (H0.injective (Subtype.ext
      ((hH0 ⟨x, hx⟩).trans (hxy.trans (hH0 ⟨y, hy⟩).symm))))
  have aGr : K0.space = F '' C := by
    apply Subset.antisymm
    · intro z hz
      exact ⟨H0.symm ⟨z, hz⟩, (H0.symm ⟨z, hz⟩).property,
        (hH0 (H0.symm ⟨z, hz⟩)).symm.trans
          (congrArg Subtype.val (H0.apply_symm_apply ⟨z, hz⟩))⟩
    · rintro _ ⟨x, hx, rfl⟩
      rw [← hH0 ⟨x, hx⟩]
      exact (H0 ⟨x, hx⟩).property
  obtain ⟨_, BD, _, _, _, hBD, _, reD, _, _⟩ :=
    OpenPartialHomeomorph.egO
      e heD.cover hFc hF hD (awv.mono fwS) heD.halfspace
  obtain ⟨PW, BW, _, hPW, _, hBW, m1h, m1i, _, _⟩ :=
    OpenPartialHomeomorph.egO
      e heW.cover hFc hF hW (awv.mono hWC) heW.halfspace
  have hFD : frontier D ⊆ C := heD.closed.frontier_subset.trans fwS
  have hFW : frontier W ⊆ C := heW.closed.frontier_subset.trans hWC
  have himage (S T : Set X) (hS : S ⊆ C) (hT : T ⊆ C) :
      F '' (S ∩ T) = F '' S ∩ F '' T := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx.1, rfl⟩, ⟨x, hx.2, rfl⟩⟩
    · rintro _ ⟨⟨x, hx, rfl⟩, y, hy, hyx⟩
      exact ⟨x, ⟨hx, awv (hT hy) (hS hx) hyx ▸ hy⟩, rfl⟩
  obtain ⟨PS, hPS, hPSs⟩ := BD.a2f PW hBD hPW
  obtain ⟨PQ, hPQ, hPQs⟩ := BD.a2f BW hBD hBW
  have reG : PS.space = F '' (frontier D ∩ W) := by
    rw [hPSs, reD, m1h, ← himage _ _ hFD hWC]
  have reH : PQ.space = F '' (frontier D ∩ frontier W) := by
    rw [hPQs, reD, m1i, ← himage _ _ hFD hFW]
  let J : Fin 4 → SimplicialComplex ℝ (s → ℝ × V3) := ![PW, BW, PS, PQ]
  have hJ : ∀ i, (J i).faces.Finite := by
    intro i
    fin_cases i
    · exact hPW
    · exact hBW
    · exact hPS
    · exact hPQ
  have hJK : ∀ i, (J i).space ⊆ K0.space := by
    intro i
    rw [aGr]
    fin_cases i
    · exact m1h ▸ image_mono hWC
    · exact m1i ▸ image_mono hFW
    · exact reG ▸ image_mono (inter_subset_left.trans hFD)
    · exact reH ▸ image_mono (inter_subset_left.trans hFD)
  obtain ⟨K, A, hK, asp, hA⟩ :=
    K0.b27 hK0 J hJ hJK
  let H := H0.trans (Homeomorph.setCongr asp.aaN.symm)
  have hHF (x : C) : (H x : s → ℝ × V3) = F x := hH0 x
  obtain ⟨x, hx⟩ := hne
  let x0 : C := ⟨x, interior_subset (hDC hx)⟩
  obtain ⟨g, hgc, hg, abw⟩ :=
    c4w e K hK H F subset_rfl x0 hHF r8
  have hA0 : (A 0).space = F '' W := (hA 0).2.1.trans m1h
  have hA1 : (A 1).space = F '' frontier W := (hA 1).2.1.trans m1i
  have hA2 : (A 2).space = F '' (frontier D ∩ W) := (hA 2).2.1.trans reG
  have hA3 : (A 3).space = F '' (frontier D ∩ frontier W) := (hA 3).2.1.trans reH
  have nZ : (A 2).space ∩ (A 1).space = (A 3).space := by
    rw [hA2, hA1, hA3, ← himage _ _ (inter_subset_left.trans hFD) hFW]
    congr 1
    ext x
    exact ⟨fun hx => ⟨hx.1.1, hx.2⟩,
      fun hx => ⟨⟨hx.1, heW.closed.frontier_subset hx.2⟩, hx.2⟩⟩
  exact ⟨s, F, C, K, A, H, g, hC, hDC, hFc, hF, hK,
    fun i => ⟨(hA i).1, hK.subset (hA i).1, (hA i).2.2⟩,
    asp.aaN.trans aGr, hA0, hA1, hA2, hA3, nZ,
    hHF, hgc, hg, abw, r8⟩
end PoincareMT.aY
end
section
open Set
namespace Geometry.SimplicialComplex
variable (E : Type*) [Qa E] [Qc ℝ E]
  [Qf E]
local notation "C3" => ((ℝ × ℝ) × ℝ)
structure azB where
  ambient : SimplicialComplex ℝ E
  marked : Fin 4 → SimplicialComplex ℝ E
  finite : ambient.faces.Finite
  arG : ∀ i, marked i ≤ ambient
  cWv : ∀ i s, s ∈ ambient.faces →
    (∀ v ∈ s, v ∈ (marked i).vertices) → s ∈ (marked i).faces
  aoY_region : (marked 1).space ⊆ (marked 0).space
  eD1 : (marked 2).space ⊆ (marked 0).space
  iWG : (marked 2).space ∩ (marked 1).space = (marked 3).space
  chart : (marked 2).vertices → E → C3
  bBx : ∀ p : (marked 2).vertices, (ambient.jZ p).n9 (chart p)
  star_injective : ∀ p : (marked 2).vertices, InjOn (chart p) (ambient.jZ p).space
  dJG : ∀ p : (marked 2).vertices,
    chart p p ∈ interior (chart p '' (ambient.jZ p).space)
  duS : ∀ p : (marked 2).vertices,
    ((ambient.jZ p).space ⊆ (marked 0).space ∧
      Disjoint (ambient.jZ p).space (marked 1).space) ∨
    ((∀ x ∈ (ambient.jZ p).space,
        x ∈ (marked 0).space ↔ 0 ≤ (chart p x).1.1) ∧
      ∀ x ∈ (ambient.jZ p).space,
        x ∈ (marked 1).space ↔ (chart p x).1.1 = 0)
  e3X : ∀ (p : (marked 2).vertices) x, x ∈ (ambient.jZ p).space →
    (x ∈ (marked 2).space ↔ x ∈ (marked 0).space ∧ (chart p x).2 = 0)
  iWy : ∀ (p q : (marked 2).vertices) x, x ∈ (ambient.jZ p).space →
    x ∈ (ambient.jZ q).space →
    (0 ≤ (chart p x).2 ↔ 0 ≤ (chart q x).2)
  reK : ∀ (p q : (marked 2).vertices) x, x ∈ (ambient.jZ p).space →
    x ∈ (ambient.jZ q).space →
    ((chart p x).2 = 0 ↔ (chart q x).2 = 0)
namespace azB
variable {E} (T : azB E)
theorem aDd (i : Fin 4) : (T.marked i).faces.Finite :=
  T.finite.subset (T.arG i)
theorem mJH (p : (T.marked 2).vertices) :
    (T.ambient.jZ p).space ⊆ T.ambient.space :=
  zV (fun _ hs => hs.1)
theorem m1f (p q : (T.marked 2).vertices) {x : E}
    (hp : x ∈ (T.ambient.jZ p).space)
    (hq : x ∈ (T.ambient.jZ q).space) :
    (T.chart p x).2 ≤ 0 ↔ (T.chart q x).2 ≤ 0 := by
  have hpos := T.iWy p q x hp hq
  have hz := T.reK p q x hp hq
  constructor <;> intro h
  · by_cases he : (T.chart p x).2 = 0
    · exact (hz.mp he).le
    · have hn : ¬ 0 ≤ (T.chart p x).2 := fun hh => he (le_antisymm h hh)
      exact (lt_of_not_ge (fun hh => hn (hpos.mpr hh))).le
  · by_cases he : (T.chart q x).2 = 0
    · exact (hz.mpr he).le
    · have hn : ¬ 0 ≤ (T.chart q x).2 := fun hh => he (le_antisymm h hh)
      exact (lt_of_not_ge (fun hh => hn (hpos.mp hh))).le
end azB
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem j3.rfB
    {X ι : Type*} [Qd X] [T2Space X]
    {e : ι → Qb X V3} {L : Set X}
    (hL : j3 e L) {f : ℝ → X}
    (hf : e5 e f (Icc (0 : ℝ) 1))
    (hi : InjOn f (Icc (0 : ℝ) 1)) (cW : f 0 ∈ frontier L)
    (kZ : ∀ t ∈ Ioo (0 : ℝ) 1, f t ∉ L)
    {W : Set X} (hW : IsOpen W) (hxW : f 0 ∈ W) :
    ∃ (G : Qb X V3) (A : V3 →L[ℝ] ℝ) (v : V3),
      f 0 ∈ G.source ∧ G.source ⊆ W ∧ G (f 0) = 0 ∧ A v = 1 ∧
      (∀ i, (e i).symm.trans G ∈ jz V3) ∧
      (∀ y ∈ G.source, y ∈ L ↔ 0 ≤ A (G y)) ∧
      (∀ y ∈ G.source, y ∈ frontier L ↔ A (G y) = 0) ∧
      ∀ y ∈ G.source,
        y ∈ f '' Icc (0 : ℝ) 1 ↔ ∃ r : ℝ, r ≤ 0 ∧ G y = r • v := by
  obtain ⟨B, A, v, hxB, hzero, hv, lV, kF, fq,
    m, hm, δ, hδ, hmap, oA⟩ :=
    hL.abyl hf hi cW kZ
  have hd : m • v ≠ 0 := by
    intro h
    have hval := congrArg A h
    rw [map_smul, hv, smul_eq_mul, mul_one, map_zero] at hval
    exact hm.ne hval
  have acX (t : ℝ) (ht : t ∈ Icc 0 δ) : B (f t) = t • (m • v) := by
    rw [smul_smul]
    exact oA t ht
  obtain ⟨U, hU, hxU, hUB, afn⟩ := B.f7a
    hf.continuousOn hi hxB hzero hδ.1 hδ.2.le hd hmap acX hW hxW
  let G := B.restrOpen U hU
  refine ⟨G, A, v, ⟨hxB, hxU⟩, fun _ hy => (hUB hy.2).2,
    hzero, hv, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (e i).blG B (lV i) hU
  · intro y hy
    exact kF y hy.1
  · intro y hy
    exact fq y hy.1
  · intro y hy
    change y ∈ f '' Icc (0 : ℝ) 1 ↔ ∃ r : ℝ, r ≤ 0 ∧ B y = r • v
    rw [afn y hy.2]
    constructor
    · rintro ⟨t, ht, hyt⟩
      exact ⟨t * m, mul_nonpos_of_nonneg_of_nonpos ht hm.le,
        hyt.trans (smul_smul t m v)⟩
    · rintro ⟨r, hr, hyr⟩
      refine ⟨r / m, div_nonneg_of_nonpos hr hm.le, ?_⟩
      rw [smul_smul, div_mul_cancel₀ _ hm.ne]
      exact hyr
end PoincareMT.aY
end
section
open Set Metric
namespace Geometry
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem m0M (h k : Qb E E)
    (hh : h ∈ jz E) (hk : k ∈ jz E)
    (x : (h.trans k).source) :
    aIV (h.trans k) ((jz E).trans hh hk) x =
      aIV k hk ⟨h x, x.property.2⟩ *
        aIV h hh ⟨x, x.property.1⟩ := by
  let hhk := (jz E).trans hh hk
  obtain ⟨K, hK, hxK, hKs, hf, _, _⟩ :=
    gWn h hh x.property.1
  obtain ⟨L, hL, hxL, hLs, hg, _, _⟩ :=
    gWn k hk x.property.2
  obtain ⟨M, hM, hxM, hMs, hcomp, _, _⟩ :=
    gWn (h.trans k) hhk x.property
  obtain ⟨r, hr, eSz⟩ :=
    Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hxL)
  have hopen : IsOpen (interior K.space ∩
      (interior M.space ∩ (h.source ∩ h ⁻¹' ball (h x) r))) :=
    isOpen_interior.inter (isOpen_interior.inter (h.isOpen_inter_preimage isOpen_ball))
  have bcT : (x : E) ∈ interior K.space ∩
      (interior M.space ∩ (h.source ∩ h ⁻¹' ball (h x) r)) :=
    ⟨hxK, hxM, x.property.1, mem_ball_self hr⟩
  obtain ⟨q, hq, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds bcT)
  have hUK : ball (x : E) q ⊆ K.space := fun _ hy => interior_subset (hball hy).1
  have hUM : ball (x : E) q ⊆ M.space := fun _ hy => interior_subset (hball hy).2.1
  have hUs : ball (x : E) q ⊆ h.source := fun _ hy => (hball hy).2.2.1
  have hUV : MapsTo h (ball (x : E) q) (ball (h x) r) := fun _ hy => (hball hy).2.2.2
  obtain ⟨t, u, v, A, B, C, _, hA, hB, hC, _, _, _, _, _, _, _, m0N⟩ :=
    abun h k K L M hK hL hM hf hg hcomp
      isOpen_ball ⟨x, mem_ball_self hq⟩ hUK hUM hUs hUV eSz
      (fun _ hy => hLs (eSz hy))
  rw [gWo (h.trans k) hhk M hM hMs hcomp isOpen_ball
    (convex_ball (x : E) q) hUM x (mem_ball_self hq) v C hC]
  rw [gWo k hk L hL hLs hg isOpen_ball
    (convex_ball (h x) r) eSz ⟨h x, x.property.2⟩ (mem_ball_self hr) u B hB]
  rw [gWo h hh K hK hKs hf isOpen_ball
    (convex_ball (x : E) q) hUK ⟨x, x.property.1⟩ (mem_ball_self hq) t A hA]
  rw [m0N]
  change SignType.sign (LinearMap.det (B.toAffineMap.linear.comp A.toAffineMap.linear)) = _
  rw [LinearMap.det_comp, sign_mul]
private theorem abuo {a b : SignType} (h : a * b = 1) : a = b := by
  cases a <;> cases b <;> simp_all
theorem abup (h : Qb E E)
    (hh : h ∈ jz E) (x : h.source) :
    aIV h.symm ((jz E).symm hh)
      ⟨h x, h.map_source x.property⟩ = aIV h hh x := by
  let hi := (jz E).symm hh
  let hc := (jz E).trans hh hi
  let z : (h.trans h.symm).source := ⟨x, x.property, h.map_source x.property⟩
  let y : (OpenPartialHomeomorph.refl E).source := ⟨x, mem_univ _⟩
  have heq : aIV (h.trans h.symm) hc z =
      aIV (OpenPartialHomeomorph.refl E) (jz E).id_mem y :=
    e3h (h.trans h.symm) (OpenPartialHomeomorph.refl E)
      hc (jz E).id_mem z.property y.property
      h.open_source x.property (fun w hw => h.left_inv hw)
  have hprod : aIV h.symm hi ⟨h x, h.map_source x.property⟩ *
      aIV h hh x = 1 :=
    (m0M h h.symm hh hi z).symm.trans (heq.trans (kkg y))
  exact abuo hprod
theorem kl0 (h : Qb E E)
    (hh : h ∈ jz E) {U : Set E} (hU : IsOpen U)
    (x : (h.restr U).source) :
    aIV (h.restr U) (closedUnderRestriction' hh hU) x =
      aIV h hh ⟨x, x.property.1⟩ :=
  e3h (h.restr U) h (closedUnderRestriction' hh hU) hh
    x.property x.property.1 (h.restr U).open_source x.property (fun _ _ => rfl)
end Geometry
end
section
open Set Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY
open Classical in
theorem abtX
    {E V X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [TopologicalSpace X]
    (e : ι → OpenPartialHomeomorph X V)
    (K N D : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hNK : N ≤ K) (hDK : D ≤ K)
    {C L W : Set X} (hL : IsClosed L) (hLC : L ⊆ C)
    (H : C ≃ₜ K.space) (g : E → C) (hgc : ContinuousOn g K.space)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (F : X → E) (hHF : ∀ y : C, (H y : E) = F y)
    (hN : N.space = F '' (C \ interior L)) (hD : D.space = F '' frontier L)
    (A : Set E) {f : E → ℝ} (hf : K.n9 f)
    (hzero : ∀ v ∈ K.vertices, v ∉ A → f v = 0)
    (ac6 : ∀ p ∈ K.vertices, p ∈ A →
      ∃ G : OpenPartialHomeomorph X V,
        MapsTo (fun z => (g z : X)) (K.jZ p).space G.source ∧
        (K.jZ p).n9 (fun z => G (g z)) ∧
        (∀ i, (e i).symm.trans G ∈ jz V) ∧
        G.source ⊆ interior C ∩ W ∧
        (G.source ⊆ Lᶜ ∨ ∃ (psi : V →ᴬ[ℝ] ℝ) (u : V),
          psi.contLinear u = 1 ∧
          (∀ y ∈ G.source, y ∈ L ↔ 0 ≤ psi (G y)) ∧
          ∀ y ∈ G.source, y ∈ frontier L ↔ psi (G y) = 0))
    (x : K.space) (hxD : (x : E) ∈ D.space) (hpos : 0 < f x)
    (hreg : ∀ v ∈ K.vertices, f v ≠ f x) :
    let R := (fun z => (g z : X)) '' (N.space ∩ {z | f x ≤ f z})
    ∃ (a : V →ᴬ[ℝ] ℝ) (u : V) (P U : OpenPartialHomeomorph X V),
      a.contLinear u = 1 ∧ (-a).contLinear (-u) = 1 ∧
      (g x : X) ∈ P.source ∧ (g x : X) ∈ U.source ∧
      (-a) (P (g x)) = 0 ∧ a (U (g x)) = 0 ∧
      P.source = U.source ∧ P.source ⊆ interior C ∩ W ∧
      (∀ i, (e i).symm.trans P ∈ jz V) ∧
      (∀ i, (e i).symm.trans U ∈ jz V) ∧
      (∀ y ∈ P.source, y ∈ R ↔ 0 ≤ (-a) (P y)) ∧
      (∀ y ∈ U.source, y ∈ L ∪ R ↔ 0 ≤ a (U y)) ∧
      (∀ y ∈ P.source, y ∈ frontier R ↔
        (y ∈ frontier L ∧ f x ≤ f (F y)) ∨
          (y ∈ C \ interior L ∧ f (F y) = f x)) ∧
      ∀ y ∈ U.source, y ∈ frontier (L ∪ R) ↔
        (y ∈ frontier L ∧ f (F y) ≤ f x) ∨
          (y ∈ C \ interior L ∧ f (F y) = f x) := by
  classical
  let R := (fun z => (g z : X)) '' (N.space ∩ {z | f x ≤ f z})
  have hsupport : ∀ p ∈ K.vertices, p ∈ A →
      MapsTo (fun z => (g z : X)) (K.jZ p).space (interior C ∩ W) := by
    intro p hpK hpA
    obtain ⟨G, hsource, _, _, lU, _⟩ := ac6 p hpK hpA
    exact fun z hz => lU (hsource hz)
  obtain ⟨_, _, hR, _⟩ := m0C K N hK hNK hL hLC
    H g hgc hg F hHF hN A hf hzero hsupport hpos
  obtain ⟨a, b, u, w, Q, hau, hbw, haw, hxQ, haQ, hbQ, hsource,
    hQ, ju, kF, dGN⟩ := abvy
      e K D hK hDK hL hLC H g hg F hHF hD A hf hzero ac6 x hxD hpos.ne' hreg
  have hane : a.toAffineMap.linear ≠ 0 := by
    intro heq
    have hval : a.toAffineMap.linear u = 1 := hau
    rw [heq] at hval
    norm_num at hval
  have gFS : (-a).contLinear (-u) = 1 := by
    change -a.contLinear (-u) = 1
    rw [map_neg, neg_neg, hau]
  have iWk : (-a).toAffineMap.linear ≠ 0 := by
    change -a.toAffineMap.linear ≠ 0
    exact neg_ne_zero.mpr hane
  have hext := (Q.m01
    (fun y hy => (hsource hy).1) a hane kF).1
  have abvz : ∀ y ∈ Q.source, y ∈ R ↔ a (Q y) ≤ 0 ∧ 0 ≤ b (Q y) := by
    intro y hy
    change y ∈ (fun z => (g z : X)) '' (N.space ∩ {z | f x ≤ f z}) ↔ _
    rw [hR]
    change (y ∈ C \ interior L ∧ f x ≤ f (F y)) ↔ _
    rw [hext y hy, ju y hy]
    simp only [ContinuousAffineMap.neg_apply, neg_nonneg, sub_nonneg]
  obtain ⟨P, U, hPs, hUs, hP, hU, cK9, dtT, bpA, cLr⟩ :=
    Q.abvA e hQ a b u w hau hbw haw kF abvz
  have hxP : (g x : X) ∈ P.source := hPs.symm.subset hxQ
  have hxU : (g x : X) ∈ U.source := hUs.symm.subset hxQ
  have hxR : (g x : X) ∈ frontier R :=
    (bpA _ hxQ).mpr (Or.inl ⟨haQ, by rw [hbQ]⟩)
  have m02 : (g x : X) ∈ frontier (L ∪ R) :=
    (cLr _ hxQ).mpr (Or.inl ⟨haQ, by rw [hbQ]⟩)
  have a35 : (-a) (P (g x)) = 0 :=
    ((P.aN7 (-a) iWk cK9).apply_mem_iff hxP).mpr hxR
  have b5p : a (U (g x)) = 0 :=
    ((U.aN7 a hane dtT).apply_mem_iff hxU).mpr m02
  refine ⟨a, u, P, U, hau, gFS, hxP, hxU, a35, b5p,
    hPs.trans hUs.symm, (fun y hy => hsource (hPs.subset hy)),
    hP, hU, cK9, dtT, ?_, ?_⟩
  · intro y hy
    have hyQ : y ∈ Q.source := hPs.subset hy
    rw [bpA y hyQ, dGN y hyQ, hext y hyQ, ju y hyQ]
    simp only [ContinuousAffineMap.neg_apply, neg_nonneg, sub_nonneg, sub_eq_zero]
    tauto
  · intro y hy
    have hyQ : y ∈ Q.source := hUs.subset hy
    rw [cLr y hyQ, dGN y hyQ, hext y hyQ, ju y hyQ]
    simp only [ContinuousAffineMap.neg_apply, neg_nonneg, sub_nonpos, sub_eq_zero]
    tauto
end PoincareMT.aY
end
section
open Set Metric Geometry PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q" => sphere (0 : V2) 1
theorem abxF
    {E X ι : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qf E] [Qd X]
    (e : ι → Qb X V3)
    (A : SimplicialComplex ℝ E) (hA : A.faces.Finite)
    (C : A.lJ.pZ.ConnectedComponent)
    (hpure : ∀ s ∈ A.faces, ∃ t ∈ A.faces, s ⊆ t ∧ t.card = 3)
    (k9 : ∀ s ∈ A.faces, s.card = 2 →
      {t : Finset E | t ∈ A.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (abz : ∀ p ∈ A.vertices, IsConnected (A.aaQ {p}).space)
    {S F : Set X} (hSF : S ⊆ F)
    (xO : ∀ x ∈ S, connectedComponentIn F x = S)
    (HC : (A.abX C).space ≃ₜ S) (g : E → X)
    (hHC : ∀ z, (HC z : X) = g z)
    (abw : e5 e g (A.abX C).space)
    (mo : Nat.card (A.abX C).vertices +
      Nat.card (Triangle (A.abX C).lJ.toPreAbstractSimplicialComplex) <
      Nat.card (Edge (A.abX C).lJ.toPreAbstractSimplicialComplex) + 2) :
    ∃ (n : ℕ) (P : Polygon E (n + 3)) (a : Q ≃ₜ P.boundary ℝ)
      (d : V2 → E) (gamma : C(Q, F)),
      P.vH ∧ Function.Injective P ∧
      (∀ i, P.aq4 i ∈ (A.abX C).faces) ∧
      P.boundary ℝ ⊆ (A.abX C).space ∧
      a.f8 ∧ fF d Q ∧
      (∀ x : Q, d x = (a x : E)) ∧ d '' Q = P.boundary ℝ ∧
      (∀ x : Q, (gamma x : X) = g (d x)) ∧
      (∀ x : Q, (gamma x : X) ∈ S) ∧
      Topology.IsEmbedding gamma ∧ e5 e (g ∘ d) Q ∧
      FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (dO.acZ.map gamma.continuous)) ≠ 1 := by
  classical
  let J := A.abX C
  let : Fintype J.vertices :=
    (J.asy (hA.subset (A.aqj C))).fintype
  obtain ⟨z, hz, v, c, hc, hvalue, n, P, hbase, hsub, hlen, aeu,
    hinj, hP, q7, _⟩ :=
    A.abt8 hA C hpure k9 abz mo
  obtain ⟨a, d, rim, hzero, ha, hd, had, lW, himage, hemb, aM0⟩ :=
    dO.abxE J c P hlen aeu hbase hP hinj hsub
  let mark : C(J.space, S) := ⟨HC, HC.continuous⟩
  let c5p : C(Q, S) := mark.comp rim
  let gamma : C(Q, F) := (ContinuousMap.inclusion hSF).comp c5p
  have kN (x : Q) : (gamma x : X) = g (d x) := by
    exact (hHC (rim x)).trans (congrArg g (lW x))
  have hmap : MapsTo d Q J.space := by
    intro x hx
    rw [had ⟨x, hx⟩]
    exact hsub (a ⟨x, hx⟩).property
  have hPL : e5 e (g ∘ d) Q := by
    obtain ⟨K, hK, hKQ, hKd⟩ := hd
    have h := abw.afH K hK
      (hKd.afb hK) (hKQ ▸ hmap)
    exact hKQ ▸ h
  have hnontrivial : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (dO.acZ.map gamma.continuous)) ≠ 1 := by
    intro cii
    have aag : (dO.acZ.map gamma.continuous).Homotopic (Path.refl _) :=
      Path.Homotopic.Quotient.exact cii
    have iXs : ((dO.acZ.map c5p.continuous).map
        (continuous_inclusion hSF)).Homotopic
        ((Path.refl (c5p dO.ajf)).map (continuous_inclusion hSF)) := aag
    have abxG := Path.Homotopic.re3 hSF xO iXs
    have abxH : ((dO.acZ.map rim.continuous).map HC.continuous).Homotopic
        ((Path.refl (rim dO.ajf)).map HC.continuous) := abxG
    have abxI := Path.Homotopic.re4 HC abxH
    have ow := J.rdQ
      (ci9 J.lJ.toPreAbstractSimplicialComplex z hz)
      c (by rw [hvalue]; exact one_ne_zero)
    exact ow (aM0.symm.trans (abxI.cast_refl hzero.symm))
  refine ⟨n, P, a, d, gamma, hP, hinj, q7, hsub, ha, hd, had, himage,
    kN, (fun x => (HC (rim x)).property), ?_, hPL, hnontrivial⟩
  exact (Topology.IsEmbedding.inclusion hSF).comp (HC.isEmbedding.comp hemb)
end PoincareMT.aY
end
section
open AbstractSimplicialComplex
namespace PreAbstractSimplicialComplex.afK
theorem rg7 (s : ZMod 2) (i : Fin 3) :
    cpU s i =
      i.succAbove (if s + (i.val : ZMod 2) = 0 then 0 else 1) := by
  fin_cases s <;> fin_cases i <;> decide
theorem rg8 (s : ZMod 2) (i : Fin 3) :
    (cpU s).symm i =
      i.succAbove (if s + (i.val : ZMod 2) = 0 then 1 else 0) := by
  fin_cases s <;> fin_cases i <;> decide
private theorem abCN (s t : ZMod 2) (h : s + t = 1) :
    (if s = 0 then (0 : Fin 2) else 1) = (if t = 0 then 1 else 0) ∧
      (if s = 0 then (1 : Fin 2) else 0) = (if t = 0 then 0 else 1) := by
  fin_cases s <;> fin_cases t <;> revert h <;> decide
variable {V : Type*} [Fintype V] (A : PreAbstractSimplicialComplex V)
open Classical in
noncomputable def cdi (p : Triangle A → Fin 3 → V)
    (hp : ∀ t, Function.Injective (p t))
    (himage : ∀ t, Finset.univ.image (p t) = t.val)
    (sigma : Triangle A → ZMod 2) (d : br4 A) : V :=
  let a := (fxi A p hp himage).symm d
  p a.1 (cpU (sigma a.1) a.2)
open Classical in
noncomputable def gWN (p : Triangle A → Fin 3 → V)
    (hp : ∀ t, Function.Injective (p t))
    (himage : ∀ t, Finset.univ.image (p t) = t.val)
    (sigma : Triangle A → ZMod 2) (d : br4 A) : V :=
  let a := (fxi A p hp himage).symm d
  p a.1 ((cpU (sigma a.1)).symm a.2)
open Classical in
theorem fxj (p : Triangle A → Fin 3 → V)
    (hp : ∀ t, Function.Injective (p t))
    (himage : ∀ t, Finset.univ.image (p t) = t.val)
    (sigma : Triangle A → ZMod 2) (t : Triangle A) (i : Fin 3) :
    cdi A p hp himage sigma (eD9 A p hp himage t i) =
      p t (cpU (sigma t) i) := by
  let index := fxi A p hp himage
  change p (index.symm (index (t, i))).1
    (cpU (sigma (index.symm (index (t, i))).1)
      (index.symm (index (t, i))).2) = _
  rw [Equiv.symm_apply_apply]
open Classical in
theorem km5 (p : Triangle A → Fin 3 → V)
    (hp : ∀ t, Function.Injective (p t))
    (himage : ∀ t, Finset.univ.image (p t) = t.val)
    (sigma : Triangle A → ZMod 2) (t : Triangle A) (i : Fin 3) :
    gWN A p hp himage sigma (eD9 A p hp himage t i) =
      p t ((cpU (sigma t)).symm i) := by
  let index := fxi A p hp himage
  change p (index.symm (index (t, i))).1
    ((cpU (sigma (index.symm (index (t, i))).1)).symm
      (index.symm (index (t, i))).2) = _
  rw [Equiv.symm_apply_apply]
open Classical in
theorem rg9 (number : V ↪ ℕ)
    (p : Triangle A → Fin 3 → V) (hp : ∀ t, Function.Injective (p t))
    (himage : ∀ t, Finset.univ.image (p t) = t.val)
    (aj4 : ∀ t, StrictMono (number ∘ p t))
    (sigma : Triangle A → ZMod 2)
    (hcancel : ∀ t u : Triangle A, t ≠ u → ∀ s : Edge A,
      s.val ⊆ t.val → s.val ⊆ u.val →
      (sigma t + aqM number t.val s.val) +
        (sigma u + aqM number u.val s.val) = 1)
    (k9 : ∀ e : Edge A, (azV A e).card = 2)
    (d : br4 A) :
    cdi A p hp himage sigma (bKq A k9 d) =
        gWN A p hp himage sigma d ∧
      gWN A p hp himage sigma (bKq A k9 d) =
        cdi A p hp himage sigma d := by
  obtain ⟨⟨t, i⟩, hd⟩ := e4f A p hp himage d
  obtain ⟨⟨u, j⟩, hpair⟩ := e4f A p hp himage
    (bKq A k9 d)
  have ht : d.2.val = t := (congrArg (fun a : br4 A => a.2.val) hd).symm
  have hu : (bKq A k9 d).2.val = u :=
    (congrArg (fun a : br4 A => a.2.val) hpair).symm
  have htu : t ≠ u := by
    rw [← ht, ← hu]
    exact (m28 A k9 d).symm
  have hti : (Finset.univ.erase i).image (p t) = d.1.val :=
    congrArg (fun a : br4 A => a.1.val) hd
  have huj : (Finset.univ.erase j).image (p u) = d.1.val :=
    (congrArg (fun a : br4 A => a.1.val) hpair).trans
      (congrArg Subtype.val (m3a A k9 d))
  have hst : d.1.val ⊆ t.val := by
    rw [← ht]
    simpa only [azV, Finset.mem_filter, Finset.mem_univ, true_and] using d.2.property
  have hsu : d.1.val ⊆ u.val := by
    rw [← hu, ← m3a A k9 d]
    simpa only [azV, Finset.mem_filter, Finset.mem_univ, true_and] using
      (bKq A k9 d).2.property
  have hc := hcancel t u htu d.1 hst hsu
  have rha := gWM number (p t) (hp t) (aj4 t) i
  have rhb := gWM number (p u) (hp u) (aj4 u) j
  rw [himage t, hti] at rha
  rw [himage u, huj] at rhb
  rw [rha, rhb] at hc
  have horder := rgT number (p t) (p u)
    (aj4 t) (aj4 u) i j (hti.trans huj.symm)
  obtain ⟨hstart, j6⟩ := abCN (sigma t + (i.val : ZMod 2))
    (sigma u + (j.val : ZMod 2)) hc
  rw [← hpair, ← hd, fxj, km5,
    fxj, km5,
    rg7, rg7,
    rg8, rg8]
  constructor
  · rw [← j6]
    exact (congrFun horder _).symm
  · rw [← hstart]
    exact (congrFun horder _).symm
open Classical in
theorem rhc (p : Triangle A → Fin 3 → V)
    (hp : ∀ t, Function.Injective (p t))
    (himage : ∀ t, Finset.univ.image (p t) = t.val)
    (sigma : Triangle A → ZMod 2) (d : br4 A) :
    cdi A p hp himage sigma (cxd A p hp himage sigma d) =
      gWN A p hp himage sigma d := by
  obtain ⟨⟨t, i⟩, rfl⟩ := e4f A p hp himage d
  rw [rhd, fxj, km5]
  congr 1
  generalize hs : sigma t = s
  fin_cases s <;> fin_cases i <;> dsimp only [Prod.snd] <;> decide
open Classical in
theorem rhe (number : V ↪ ℕ)
    (p : Triangle A → Fin 3 → V) (hp : ∀ t, Function.Injective (p t))
    (himage : ∀ t, Finset.univ.image (p t) = t.val)
    (aj4 : ∀ t, StrictMono (number ∘ p t))
    (sigma : Triangle A → ZMod 2)
    (hcancel : ∀ t u : Triangle A, t ≠ u → ∀ s : Edge A,
      s.val ⊆ t.val → s.val ⊆ u.val →
      (sigma t + aqM number t.val s.val) +
        (sigma u + aqM number u.val s.val) = 1)
    (k9 : ∀ e : Edge A, (azV A e).card = 2)
    (d : br4 A) :
    cdi A p hp himage sigma
        ((cxd A p hp himage sigma * bKq A k9) d) =
      cdi A p hp himage sigma d := by
  change cdi A p hp himage sigma
    (cxd A p hp himage sigma (bKq A k9 d)) = _
  rw [rhc]
  exact (rg9 A number p hp himage aj4 sigma hcancel k9 d).2
open Classical in
theorem abCO (p : Triangle A → Fin 3 → V)
    (hp : ∀ t, Function.Injective (p t))
    (himage : ∀ t, Finset.univ.image (p t) = t.val)
    (sigma : Triangle A → ZMod 2)
    (k9 : ∀ e : Edge A, (azV A e).card = 2)
    (d : br4 A) :
    (cxd A p hp himage sigma * bKq A k9) d ≠ d := by
  intro he
  have ht := congrArg (fun a : br4 A => a.2.val) he
  change (cxd A p hp himage sigma (bKq A k9 d)).2.val = _ at ht
  rw [m3b] at ht
  exact m28 A k9 d ht
end PreAbstractSimplicialComplex.afK
end
section
open Set Metric
namespace Geometry
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem abBZ
    (h : Qb E E) (hh : h ∈ jz E)
    (ell : E →ᴬ[ℝ] ℝ) (v : E) (hv : ell.contLinear v = 1)
    (kH : ∀ y ∈ h.source, 0 ≤ ell (h y) ↔ 0 ≤ ell y)
    (hfix : ∀ y ∈ h.source, ell y = 0 → h y = y)
    (x : h.source) (hx : ell x = 0) : aIV h hh x = 1 := by
  classical
  let cbc : Set E := {y | 0 ≤ ell y}
  let ident := OpenPartialHomeomorph.ofSet h.source h.open_source
  have himage : h.IsImage cbc cbc := fun _ hy => kH _ hy
  have gqC : ident.IsImage cbc cbc := fun _ _ => Iff.rfl
  have hagree : EqOn h ident (h.source ∩ frontier cbc) := by
    intro y hy
    have hz := ell.continuous.frontier_preimage_subset (Ici 0) hy.2
    have hell : ell y = 0 := by simpa [frontier_Ici] using hz
    exact hfix y hy.1 hell
  let g := h.piecewise ident cbc cbc himage gqC rfl hagree
  have hgs : g.source = h.source := by
    ext y
    change (y ∈ h.source ∧ y ∈ cbc ∨ y ∈ h.source ∧ y ∉ cbc) ↔ _
    tauto
  have aQG (y : E) : g y = if 0 ≤ ell y then h y else y := rfl
  have hg : g ∈ jz E := by
    apply (amL g).mpr
    rw [hgs]
    exact ((amL h).mp hh).rgR
      (adV (ContinuousAffineMap.id ℝ E) h.open_source)
      ell.toAffineMap hfix
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (h.open_source.mem_nhds x.property)
  let t : ℝ := r / (2 * (‖v‖ + 1))
  have ht : 0 < t := div_pos hr (by positivity)
  have htr : t * ‖v‖ < r := by
    have heq : t * (2 * (‖v‖ + 1)) = r := by
      dsimp [t]
      exact div_mul_cancel₀ _ (by positivity)
    nlinarith [norm_nonneg v]
  have hpos : x.val + t • v ∈ ball x.val r := by
    simpa [mem_ball, dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos ht] using htr
  have hneg : x.val + (-t) • v ∈ ball x.val r := by
    simpa [mem_ball, dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos ht] using htr
  have ju (a : ℝ) : ell (x.val + a • v) = a := by
    rw [add_comm]
    change ell (a • v +ᵥ x.val) = a
    rw [ell.map_vadd]
    simp [hv, hx]
  let j : ball x.val r → h.source := fun z => ⟨z, hball z.property⟩
  let k : ball x.val r → g.source := fun z => ⟨z, hgs.symm ▸ hball z.property⟩
  have hj : Qi j := continuous_subtype_val.subtype_mk _
  have hk : Qi k := continuous_subtype_val.subtype_mk _
  have hhs := (iWf h hh).comp_continuous hj
  have hgg := (iWf g hg).comp_continuous hk
  let : PreconnectedSpace (ball x.val r) :=
    Subtype.preconnectedSpace (convex_ball x.val r).isPreconnected
  let xp : ball x.val r := ⟨x.val + t • v, hpos⟩
  let xn : ball x.val r := ⟨x.val + (-t) • v, hneg⟩
  let xc : ball x.val r := ⟨x.val, mem_ball_self hr⟩
  have hmatch : aIV h hh (j xp) = aIV g hg (k xp) := by
    apply e3h h g hh hg (j xp).property (k xp).property
      (isOpen_lt continuous_const ell.continuous)
      (show 0 < ell (x.val + t • v) by rw [ju]; exact ht)
    intro y hy
    rw [aQG, if_pos (le_of_lt hy)]
  have aro : aIV g hg (k xn) = 1 := by
    have heq := e3h g (OpenPartialHomeomorph.refl E)
      hg (jz E).id_mem (k xn).property (mem_univ _)
      (isOpen_lt ell.continuous continuous_const)
      (show ell (x.val + (-t) • v) < 0 by rw [ju]; exact neg_neg_of_pos ht)
      (fun y hy => by rw [aQG, if_neg (not_le.mpr hy)]; rfl)
    exact heq.trans (kkg _)
  exact (hhs.apply_eq_of_preconnectedSpace xc xp).trans
    (hmatch.trans ((hgg.apply_eq_of_preconnectedSpace xp xn).trans aro))
end Geometry
end
section
open Set
namespace Geometry.SimplicialComplex
theorem iVq
    {E : Type*} [Qa E] [Qc ℝ E]
    (K A D : SimplicialComplex ℝ E) [Fintype K.faces]
    (hAK : A ≤ K) (hDK : D ≤ K)
    (kL : ∀ t ∈ K.faces, (∀ p ∈ t, p ∈ D.vertices) → t ∈ D.faces)
    (hfinite : (A.space ∩ D.space).Finite)
    {s : Finset E} (hs : s ∈ A.faces) (hcard : s.card = 2) :
    Disjoint (K.m6 s).space D.space ∧ ∃ p ∈ s, p ∉ D.vertices := by
  classical
  let : Fintype D.faces := ((Set.toFinite K.faces).subset (fun _ hs => hDK hs)).fintype
  obtain ⟨p, hps, hpD⟩ :=
    m0O hAK kL hfinite hs hcard
  have hsD : s ∉ D.faces := fun h => hpD (D.ala h hps)
  refine ⟨?_, p, hps, hpD⟩
  rw [disjoint_iff_inter_eq_empty, K.aQO D hDK]
  exact D.bh1 (A.nonempty_of_mem_faces hs) hsD
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
theorem m0Q
    {E : Type*} [Qa E] [Qc ℝ E]
    (K A D : SimplicialComplex ℝ E) [Fintype K.faces] [Fintype D.faces]
    (hAK : A ≤ K) (hDK : D ≤ K)
    (kL : ∀ s ∈ K.faces, (∀ p ∈ s, p ∈ A.vertices) → s ∈ A.faces)
    {a b : E} (hab : a ≠ b) (kS : A.space ∩ D.space = {a, b}) :
    (K.ai9 A).space ∩ D.space =
        (D.m6 {a}).space ∪ (D.m6 {b}).space ∧
      (D.m6 {a}).space.Nonempty ∧
      (D.m6 {b}).space.Nonempty ∧
      Disjoint (D.m6 {a}).space (D.m6 {b}).space := by
  classical
  have hfinite : (A.space ∩ D.space).Finite := by
    rw [kS]
    exact (finite_singleton b).insert a
  have ha := kS.symm.subset (mem_insert a {b})
  have hb := kS.symm.subset (mem_insert_of_mem a (mem_singleton b))
  have haV := dZA hAK hDK hfinite ha.1 ha.2
  have hbV := dZA hAK hDK hfinite hb.1 hb.2
  have hne (p : E) (hp : p ∈ D.vertices) :
      (D.m6 {p}).space.Nonempty := by
    refine ⟨p, (D.m6 {p}).vertices_subset_space ?_⟩
    refine ⟨(D.cEE p).mpr
      ⟨{p}, hp, Finset.centroid_singleton ℝ id p⟩, ?_⟩
    intro v hv
    have hvp : v = p := Finset.mem_singleton.mp hv
    subst v
    exact ⟨{p}, hp, Subset.rfl, Finset.centroid_singleton ℝ id p⟩
  have bSu (p : E) (hp : p ∈ A.vertices) :
      (D.m6 {p}).space ⊆
        (K.ai9 A).space ∩ D.space := by
    intro x hx
    have hx' := (K.aQO D hDK {p}).symm.subset hx
    refine ⟨?_, hx'.2⟩
    rw [K.cVy]
    exact mem_iUnion₂.mpr ⟨p, hp, hx'.1⟩
  refine ⟨?_, hne a haV.2, hne b hbV.2, ?_⟩
  · apply Subset.antisymm
    · rintro x ⟨hx, hxD⟩
      rw [K.cVy] at hx
      obtain ⟨p, hpA, hxp⟩ := mem_iUnion₂.mp hx
      have eiJ := (K.aQO D hDK {p}).subset
        ⟨hxp, hxD⟩
      have hpD : p ∈ D.vertices := by
        by_contra hp
        have hempty := D.bh1
          (Finset.singleton_nonempty p) hp
        rw [hempty] at eiJ
        exact eiJ
      have dDT := kS.subset
        ⟨A.vertices_subset_space hpA, D.vertices_subset_space hpD⟩
      rcases mem_insert_iff.mp dDT with rfl | hp
      · exact Or.inl eiJ
      · obtain rfl := mem_singleton_iff.mp hp
        exact Or.inr eiJ
    · exact union_subset (bSu a haV.1) (bSu b hbV.1)
  · have hnot : ({a, b} : Finset E) ∉ D.faces := by
      intro hs
      have cyb : (D.space ∩ A.space).Finite := by
        simpa only [inter_comm] using hfinite
      obtain ⟨p, hp, hpA⟩ := m0O
        hDK kL cyb hs (by simp [hab])
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact hpA haV.1
      · exact hpA ((Finset.mem_singleton.mp hp).symm ▸ hbV.1)
    rw [disjoint_iff_inter_eq_empty, D.bYL,
      Finset.singleton_union]
    exact D.bh1
      (Finset.insert_nonempty a {b}) hnot
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qd X] [T2Space X]
  {e : ι → Qb X V3}
open Classical in
theorem j3.eiY
    {N : Set X} (he : j3 e N) (hN : Qe N) (bg0 : N.Nonempty) :
    ∃ (s : Finset N) (F : X → (s → ℝ × V3))
      (K A : SimplicialComplex ℝ (s → ℝ × V3))
      (H : N ≃ₜ K.space) (g : (s → ℝ × V3) → N)
      (HB : A.space ≃ₜ frontier N),
      Qi F ∧
      (∀ i, k7 (F ∘ (e i).symm) (e i).target) ∧
      K.faces.Finite ∧ A ≤ K ∧ A.faces.Finite ∧
      (∀ t ∈ K.faces, (∀ p ∈ t, p ∈ A.vertices) → t ∈ A.faces) ∧
      K.space = F '' N ∧ A.space = F '' frontier N ∧
      (∀ x : N, (H x : s → ℝ × V3) = F x) ∧
      Ql g K.space ∧
      (∀ z : K.space, (g z : X) = (H.symm z : X)) ∧
      e5 e (fun z => (g z : X)) K.space ∧
      (∀ z : A.space, (HB z : X) = (g z : X)) ∧
      (∀ x : frontier N, (HB.symm x : s → ℝ × V3) =
        (H ⟨x, he.closed.frontier_subset x.property⟩ : s → ℝ × V3)) ∧
      (∀ z ∈ K.space, (g z : X) ∈ frontier N ↔ z ∈ A.space) ∧
      (∀ p ∈ K.vertices, ∃ B : Qb X V3,
        (∀ i, (e i).symm.trans B ∈ jz V3) ∧
        MapsTo (fun z => (g z : X)) (K.jZ p).space B.source ∧
        (K.jZ p).n9 (fun z => B (g z)) ∧
        (B.source ⊆ N ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
          ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ N ↔ 0 ≤ ell (B y))) ∧
      (∀ t ∈ A.faces, ∃ u ∈ A.faces, t ⊆ u ∧ u.card = 3) ∧
      (∀ t ∈ A.faces, t.card = 2 →
        {u : Finset (s → ℝ × V3) | u ∈ A.faces ∧ u.card = 3 ∧ t ⊆ u}.ncard = 2) ∧
      ∀ p ∈ A.vertices, IsConnected (A.aaQ {p}).space := by
  classical
  let : Qk X := he.locallyCompactSpace
  obtain ⟨s, F, K0, A0, H0, hFc, akw, hK0, f8y, hA0, aGr,
    cyE, hH0, _, r8⟩ :=
    OpenPartialHomeomorph.dXB
      e he.compatible he.cover hN he.halfspace
  obtain ⟨x0, hx0⟩ := bg0
  obtain ⟨g, dJL, hg0, rhm⟩ :=
    c4w e K0 hK0 H0 F (Subset.refl N)
      ⟨x0, hx0⟩ hH0 r8
  choose B hpoint lV ayi using fun q : K0.space =>
    he.f6L (g q)
  obtain ⟨K, marks, hK, asp, hmarks, ac6⟩ :=
    rhm.egu K0 hK0 B lV hpoint
      (fun _ : Unit => A0) (fun _ => hA0)
      (fun _ => SimplicialComplex.zV f8y)
  let A := marks ()
  let H : N ≃ₜ K.space := H0.trans (Homeomorph.setCongr asp.aaN.symm)
  have hHF (x : N) : (H x : s → ℝ × V3) = F x := hH0 x
  have hAK : A ≤ K := (hmarks ()).1
  have hAs : A.space = F '' frontier N := (hmarks ()).2.1.trans cyE
  have hgc : Ql g K.space := by
    simpa only [asp.aaN] using dJL
  have abw : e5 e (fun z => (g z : X)) K.space := by
    simpa only [asp.aaN] using rhm
  have hg (z : K.space) : (g z : X) = (H.symm z : X) :=
    hg0 ⟨z, asp.aaN ▸ z.property⟩
  have fq (z : s → ℝ × V3) (hz : z ∈ K.space) :
      (g z : X) ∈ frontier N ↔ z ∈ A.space := by
    rw [hAs]
    exact bUK H F g hHF hg he.closed.frontier_subset ⟨z, hz⟩
  obtain ⟨HB, hHB, f3n⟩ := mNs
    (SimplicialComplex.zV hAK) he.closed.frontier_subset
    H g hg fq
  have abp : ∀ p ∈ K.vertices, ∃ C : Qb X V3,
      (∀ i, (e i).symm.trans C ∈ jz V3) ∧
      MapsTo (fun z => (g z : X)) (K.jZ p).space C.source ∧
      (K.jZ p).n9 (fun z => C (g z)) ∧
      (C.source ⊆ N ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
        ell.contLinear v = 1 ∧ ∀ y ∈ C.source, y ∈ N ↔ 0 ≤ ell (C y)) := by
    intro p hp
    obtain ⟨q, hsource, n8⟩ := ac6 p hp
    refine ⟨B q, lV q, hsource, n8, ?_⟩
    rcases ayi q with lU | ⟨ell, v, hv, _, kF⟩
    · exact Or.inl lU
    · exact Or.inr ⟨ell, v, hv, kF⟩
  obtain ⟨hpure, aKZ, abz⟩ := dtL
    K A hK hAK he.closed.frontier_subset H g hg fq
      (fun p hp => by
        obtain ⟨C, _, hsource, n8, ayi⟩ := abp p hp
        exact ⟨C, hsource, n8, ayi⟩)
  refine ⟨s, F, K, A, H, g, HB, hFc, akw, hK, hAK, hK.subset hAK,
    (hmarks ()).2.2, asp.aaN.trans aGr, hAs, hHF, hgc, hg,
    abw, hHB, f3n, fq, abp, hpure, ?_, abz⟩
  intro t ht htcard
  have ace : (A.aaQ t).vertices.ncard =
      {u : Finset (s → ℝ × V3) | u ∈ A.faces ∧ u.card = 3 ∧ t ⊆ u}.ncard := by
    simpa only [htcard] using A.a7d t
  exact ace.symm.trans (aKZ t ht htcard)
end PoincareMT.aY
end
section
open Set
namespace Geometry.SimplicialComplex
theorem eg9
    {E : Type*} [Qa E] [Qc ℝ E] [Qf E]
    (K : SimplicialComplex ℝ E) [Fintype K.faces]
    {s t : Finset E} (hs : s ∈ K.faces) (hst : s ⊂ t) :
    K.m6 t ≤ (K.m6 s).link (s.centroid ℝ id) := by
  intro f hf
  have hsf := K.a04 hst.le hf
  have hjoin : f ∈ ((K.m6 s).jZ (s.centroid ℝ id)).faces := by
    rw [K.bpt hs]
    exact hsf
  refine ⟨hsf, ?_, hjoin.2⟩
  intro hcenter
  obtain ⟨u, hu, htu, huc⟩ := hf.2 (s.centroid ℝ id) hcenter
  have heq : (⟨u, hu⟩ : K.faces) = ⟨s, hs⟩ := K.aGt huc
  have hus : u = s := congrArg Subtype.val heq
  have hts : t ⊆ s := hus ▸ htu
  exact hst.ne (Finset.Subset.antisymm hst.le hts)
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem abxN
    {X ι : Type*} [Qd X] [T2Space X]
    (e : ι → Qb X V3) {R : Set X}
    (hR : j3 e R) (hconn : IsConnected R) (hB : Qe (frontier R))
    {A : Set X} (hA : Qe A) (hAR : A ⊆ R) :
    ∃ C S : Set X, Qe C ∧ IsConnected C ∧ A ⊆ C ∧ C ⊆ R ∧ j3 e C ∧
      Qe S ∧ S ⊆ interior R ∧ Disjoint (frontier R) S ∧
      frontier C = frontier R ∪ S ∧
      (Subtype.val : R → X) ⁻¹' (A ∪ frontier R) ⊆
        interior ((Subtype.val : R → X) ⁻¹' C) ∧
      frontier ((Subtype.val : R → X) ⁻¹' C) = (Subtype.val : R → X) ⁻¹' S := by
  let : Qm R := hR.locallyPathConnectedSpace
  let : ConnectedSpace R := isConnected_iff_connectedSpace.mp hconn
  let : PathConnectedSpace R := PathConnectedSpace.of_locallyPathConnectedSpace
  have abf : IsPathConnected R := isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  obtain ⟨x, hxR⟩ := hconn.nonempty
  have hAXR : A ∪ {x} ⊆ R := union_subset hAR (singleton_subset_iff.mpr hxR)
  obtain ⟨P0, S0, hP0, rfd, hP0R, m1Q, _, _, _, _, abxT, _⟩ :=
    re9 e hR hB (hA.union isCompact_singleton) hAXR
  have gRo : x ∈ P0 := rfd (Or.inr (mem_singleton x))
  have hBP0 : frontier R ⊆ P0 := by
    intro y hy
    have hyR := hR.closed.frontier_subset hy
    have hyP0 : (⟨y, hyR⟩ : R) ∈ (Subtype.val : R → X) ⁻¹' P0 :=
      interior_subset (abxT (show (⟨y, hyR⟩ : R) ∈
        (Subtype.val : R → X) ⁻¹' ((A ∪ {x}) ∪ frontier R) from Or.inr hy))
    exact hyP0
  let : Qm P0 := m1Q.locallyPathConnectedSpace
  obtain ⟨T, hT, cYL, m1R, hTR⟩ :=
    Set.abxW hP0 ⟨x, gRo⟩ hP0R abf
  have hxT : x ∈ T := m1R gRo
  have hAT : A ⊆ T := fun _ hy => m1R (rfd (Or.inl hy))
  have hBT : frontier R ⊆ T := hBP0.trans m1R
  obtain ⟨P, S, hP, hTP, hPR, bpB, hS, hSi, hBS, cW, aHb, hrel⟩ :=
    re9 e hR hB hT hTR
  have hxP : x ∈ P := hTP hxT
  let C := connectedComponentIn P x
  have hC : Qe C := Set.bnk hP hxP
  have bgj : IsConnected C := isConnected_connectedComponentIn_iff.mpr hxP
  have hCP : C ⊆ P := connectedComponentIn_subset P x
  have hTC : T ⊆ C := cYL.isPreconnected.subset_connectedComponentIn hxT hTP
  let : Qm P := bpB.locallyPathConnectedSpace
  have hopen : IsOpen ((Subtype.val : P → X) ⁻¹' C) :=
    Set.bNc hxP
  have bao := Set.m1P bpB.closed hC.isClosed
    hCP hopen (hBT.trans hTC) cW hrel
  refine ⟨C, S ∩ C, hC, bgj, hAT.trans hTC, hCP.trans hPR,
    bpB.connectedComponentIn hP hxP, hS.inter_right hC.isClosed,
    inter_subset_left.trans hSi, hBS.mono_right inter_subset_left,
    bao.1, ?_, bao.2.1⟩
  rw [bao.2.2]
  intro y hy
  have hyT : (y : X) ∈ T := hy.elim (fun h => hAT h) (fun h => hBT h)
  exact ⟨hTC hyT, aHb (Or.inl hyT)⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace OpenPartialHomeomorph
theorem abxP
    {F X ι : Type*} [Qa F] [Qc ℝ F]
    [FiniteDimensional ℝ F] [Qd X] [T2Space X]
    (e : ι → Qb X F)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz F)
    (hcover : ∀ x : X, ∃ i, x ∈ (e i).source)
    {U : Set X} (hU : IsOpen U) (hconn : IsConnected U)
    {a b : X} (ha : a ∈ U) (hb : b ∈ U) :
    ∃ q : ℝ → X, e5 e q (Icc (0 : ℝ) 1) ∧
      q 0 = a ∧ q 1 = b ∧ MapsTo q (Icc (0 : ℝ) 1) U := by
  classical
  let := ChartedSpace.cwj e hcover
  let : Qk X := ChartedSpace.locallyCompactSpace F X
  let : Qm X := ChartedSpace.locallyPathConnectedSpace F X
  obtain ⟨p, hpU⟩ := (hU.isConnected_iff_isPathConnected.mp hconn).joinedIn a ha b hb
  have hI := aa2 (show (0 : ℝ) < 1 from zero_lt_one)
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hI
  obtain ⟨L, hL, hLs⟩ := ({0, 1} : Set ℝ).toFinite.rdS
  have hLK : L.space ⊆ K.space := by
    rw [hLs, hKs]
    intro x hx
    rcases mem_insert_iff.mp hx with rfl | hx
    · exact ⟨le_rfl, zero_le_one⟩
    · rcases mem_singleton_iff.mp hx with rfl
      exact ⟨zero_le_one, le_rfl⟩
  have hpK : Ql p.extend K.space := p.continuous_extend.continuousOn
  have hpL : e5 e p.extend L.space := by
    rw [hLs]
    exact abuu e hcover p.extend ({0, 1} : Set ℝ).toFinite
  have hpKU : MapsTo p.extend K.space U := by
    intro x hx
    have hxI : x ∈ Icc (0 : ℝ) 1 := hKs.subset hx
    rw [p.extend_apply hxI]
    exact hpU ⟨x, hxI⟩
  obtain ⟨q, hq, hfix, hqU, _⟩ := rdF
    e lV hcover K L hK hL hLK hpK hpL hU hpKU
  refine ⟨q, hKs ▸ hq, ?_, ?_, fun _ hx => hqU (hKs.symm.subset hx)⟩
  · exact (hfix (hLs.symm.subset (by simp))).trans p.extend_zero
  · exact (hfix (hLs.symm.subset (by simp))).trans p.extend_one
end OpenPartialHomeomorph
end
section
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V" => (V1 × V2)
theorem q7p (x : source)
    (hxr : (x : V).1 ∉ sphere (0 : V1) 1) :
    ∃ (q : Qb source V2) (O : Set V) (F : V → V2),
      x ∈ q.source ∧ IsOpen O ∧ q.source = Subtype.val ⁻¹' O ∧
      O ⊆ ball (0 : V1) 1 ×ˢ (univ : Set V2) ∧
      (∀ y : source, q y = F y) ∧ k7 F O ∧
      k7 (fun z ↦ (q.symm z : V)) q.target := by
  obtain ⟨H, B, hxH, _, hB, hHO, apQ, dgK, hsource⟩ :=
    abfY x.property hxr
  obtain ⟨a, r, hra, har, ha⟩ := B.toAffineMap.ccX
    hB (F := V2) (by simp [Module.finrank_prod])
  let ell : V →ᴬ[ℝ] ℝ := ⟨B.toAffineMap, B.continuous_of_finiteDimensional⟩
  have himage : H.IsImage source {z | ell z = 0} :=
    fun {y} hy ↦ (hsource y hy).symm
  obtain ⟨q, hqs, hqt, abR, bZr⟩ :=
    H.ftk ell himage a r hra har ha x
  have hF : k7 (r ∘ H) H.source :=
    ((adV r isOpen_univ).comp apQ).mono H.open_source
      (fun _ hz ↦ ⟨hz, mem_univ _⟩)
  have hi : k7 (H.symm ∘ a) q.target :=
    (dgK.comp (adV a isOpen_univ)).mono q.open_target
      (fun z hz ↦ ⟨mem_univ _, hqt.subset hz⟩)
  exact ⟨q, H.source, r ∘ H, hqs.symm.subset hxH, H.open_source, hqs, hHO,
    abR, hF, hi.congr (fun z hz ↦ (bZr z hz).symm)⟩
end PoincareMT.aY.dO.afx
end
section
open Set Geometry
namespace PoincareMT.aY.dO.Annuli
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
open Classical in
theorem kjZ
    (K L : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hLK : L ≤ K)
    (hne : L.space.Nonempty) (hdim : ∀ s ∈ L.faces, s.card ≤ 2) :
    ∃ J : SimplicialComplex ℝ (E × ℝ), J.faces.Finite ∧
      J.space = (fun x : E ↦ (x, (0 : ℝ))) '' K.space ∪ aU5 true L.space ∧
      J.aiu = K.aiu + 1 - L.aiu ∧
      ∀ s, s ∈ J.faces ↔
        (∃ t ∈ K.faces, s = t.image (fun x : E ↦ (x, (0 : ℝ)))) ∨
        s = {(0, (1 : ℝ))} ∨ ∃ t ∈ L.faces,
          s = insert (0, (1 : ℝ)) (t.image (fun x : E ↦ (x, (0 : ℝ)))) := by
  classical
  let z : E →ᴬ[ℝ] (E × ℝ) :=
    (ContinuousAffineMap.id ℝ E).prod (ContinuousAffineMap.const ℝ E 0)
  have hz : Function.Injective z := fun x y hxy ↦ congrArg Prod.fst hxy
  let hf := K.wY z
  let A := hf.afc hz.injOn
  have hA : A.faces.Finite := hf.apx _ hK
  have hAs : A.space = z '' K.space := hf.akX _
  have hL : L.faces.Finite := hK.subset hLK
  let lf := L.wY z
  let B := lf.afc hz.injOn
  have hBs : B.space = L.space ×ˢ ({0} : Set ℝ) := by
    rw [lf.akX]
    ext x
    exact ⟨fun ⟨y, hy, he⟩ ↦ he ▸ ⟨hy, rfl⟩,
      fun ⟨hx, hx0⟩ ↦ ⟨x.1, hx, Prod.ext rfl hx0.symm⟩⟩
  have hBA : B ≤ A := by
    intro s hs
    change s ∈ (lf.afc hz.injOn).faces at hs
    rw [lf.aq0] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    change t.image z ∈ A.faces
    rw [hf.aq0]
    exact ⟨t, hLK ht, rfl⟩
  obtain ⟨C, hC, hCs, _, kjP, b0P, mVx, kjQ⟩ :=
    q6E true L hL hne hdim
  have hBC : B ≤ C := by
    intro s hs
    change s ∈ (lf.afc hz.injOn).faces at hs
    rw [lf.aq0] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    exact b0P t ht
  have mVy {s : Finset (E × ℝ)} (hs : s ∈ A.faces) : ∀ x ∈ s, x.2 = 0 := by
    rw [hf.aq0] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    rfl
  have hAC : A ⊓ C = B := by
    apply SimplicialComplex.ext
    ext s
    constructor
    · rintro ⟨hsA, hsC⟩
      obtain ⟨t, ht, rfl⟩ := mVx s hsC (mVy hsA)
      rw [lf.aq0]
      exact ⟨t, ht, rfl⟩
    · exact fun hs ↦ ⟨hBA hs, hBC hs⟩
  have kS : A.space ∩ C.space ⊆ B.space := by
    intro x hx
    have hx0 : x.2 = 0 := by obtain ⟨y, hy, rfl⟩ := hAs.subset hx.1; rfl
    rw [hBs]
    exact (eh7 true L.space).subset
      ⟨hCs.subset hx.2, mem_univ _, hx0⟩
  let J := A.cEB C (fun _ hs _ ht ↦
    A.kjR C B hBA hBC kS hs ht)
  refine ⟨J, hA.union hC, ?_, ?_, ?_⟩
  · rw [A.dIM, hAs, hCs]
    rfl
  · have hc := A.dgO C J hA hC rfl
    rw [hAC, kjP, hf.f9E,
      lf.f9E] at hc
    omega
  · intro s
    have hAf : s ∈ A.faces ↔
        ∃ t ∈ K.faces, s = t.image (fun x : E ↦ (x, (0 : ℝ))) := by
      rw [hf.aq0]
      exact ⟨fun ⟨t, ht, he⟩ ↦ ⟨t, ht, he.symm⟩,
        fun ⟨t, ht, he⟩ ↦ ⟨t, ht, he.symm⟩⟩
    change (s ∈ A.faces ∨ s ∈ C.faces) ↔ _
    rw [hAf, kjQ]
    simp only [a6a, if_true]
    constructor
    · rintro (h | ⟨t, ht, he⟩ | h)
      · exact Or.inl h
      · exact Or.inl ⟨t, hLK ht, he⟩
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
end PoincareMT.aY.dO.Annuli
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [Qf E] (K : SimplicialComplex ℝ E) [Fintype K.faces]
theorem q6W
    (L : SimplicialComplex ℝ E) (hLK : L ≤ K) {t : Finset E} :
    t ∈ (K.ai9 L).faces ↔
      ∃ v ∈ L.vertices, t ∈ (K.aaB.jZ v).faces := by
  classical
  constructor
  · intro ht
    obtain ⟨a, ha, q7, hchain, heq⟩ :=
      (K.bD8 t).mp ht.1
    obtain ⟨s, hs, hmin⟩ := a.exists_min_image Finset.card ha
    have hst (u : Finset E) (hu : u ∈ a) : s ⊆ u := by
      rcases hchain s hs u hu with hsu | hus
      · exact hsu
      · exact (Finset.eq_of_subset_of_card_le hus (hmin u hu)).symm.subset
    have hcs : s.centroid ℝ id ∈ t := heq.symm ▸ Finset.mem_image_of_mem _ hs
    obtain ⟨r, hr, ⟨v, hvr, hvL⟩, hrs⟩ := ht.2 _ hcs
    have mVH : r = s := congrArg Subtype.val (K.aGt
      (a₁ := ⟨r, hr⟩) (a₂ := ⟨s, q7 s hs⟩) hrs)
    subst r
    refine ⟨v, hvL, ?_⟩
    rw [← K.bNp (hLK hvL)]
    refine ⟨ht.1, ?_⟩
    intro y hy
    obtain ⟨u, hu, huy⟩ := Finset.mem_image.mp (heq ▸ hy)
    exact ⟨u, q7 u hu, Finset.singleton_subset_iff.mpr (hst u hu hvr), huy⟩
  · rintro ⟨v, hvL, ht⟩
    rw [← K.bNp (hLK hvL)] at ht
    refine ⟨ht.1, ?_⟩
    intro y hy
    obtain ⟨s, hs, hvs, hsy⟩ := ht.2 y hy
    exact ⟨s, hs, ⟨v, hvs (Finset.mem_singleton_self _), hvL⟩, hsy⟩
theorem abd0
    (L : SimplicialComplex ℝ E) (hLK : L ≤ K)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t) :
    ∀ s ∈ (K.ai9 L).faces,
      ∃ t ∈ (K.ai9 L).faces, t.card = 3 ∧ s ⊆ t := by
  classical
  intro s hs
  obtain ⟨v, hvL, hsv⟩ := (K.q6W L hLK).mp hs
  obtain ⟨t, ht, htc, dJn⟩ := K.eCS hpure
    (insert v s) hsv.2
  have hvt : v ∈ t := dJn (Finset.mem_insert_self _ _)
  have htv : t ∈ (K.aaB.jZ v).faces := by
    refine ⟨ht, ?_⟩
    simpa only [Finset.insert_eq_of_mem hvt] using ht
  exact ⟨t, (K.q6W L hLK).mpr ⟨v, hvL, htv⟩,
    htc, (Finset.subset_insert _ _).trans dJn⟩
omit [Qf E] in
theorem abd8
    (L : SimplicialComplex ℝ E) {v : E} (hv : v ∈ K.vertices) :
    v ∈ (K.ai9 L).vertices ↔ v ∈ L.vertices := by
  classical
  constructor
  · intro h
    obtain ⟨s, hs, ⟨w, hws, hwL⟩, hsv⟩ := h.2 v (Finset.mem_singleton_self _)
    have hvs : (⟨s, hs⟩ : K.faces) = ⟨{v}, hv⟩ := K.aGt
      (hsv.trans (Finset.centroid_singleton ℝ id v).symm)
    have hs' : s = {v} := congrArg Subtype.val hvs
    exact (Finset.mem_singleton.mp (hs' ▸ hws)) ▸ hwL
  · intro hvL
    refine ⟨K.gRC hv, ?_⟩
    intro y hy
    have hyv := Finset.mem_singleton.mp hy
    exact ⟨{v}, hv, ⟨v, Finset.mem_singleton_self _, hvL⟩,
      (Finset.centroid_singleton ℝ id v).trans hyv.symm⟩
theorem iTI
    (L : SimplicialComplex ℝ E)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    {v : E} (hv : v ∈ K.vertices) (hvL : v ∉ L.vertices) :
    K.aaB.jZ v ≤
      K.aaB.auK (K.ai9 L) := by
  classical
  intro s hs
  obtain ⟨t, ht, htc, dJn⟩ := K.eCS hpure
    (insert v s) hs.2
  have htN : t ∉ (K.ai9 L).faces := by
    intro htN
    have hvN := (K.ai9 L).down_closed htN
      (Finset.singleton_subset_iff.mpr (dJn (Finset.mem_insert_self _ _)))
      (Finset.singleton_nonempty v)
    exact hvL ((K.abd8 L hv).mp hvN)
  exact ⟨hs.1, t, ht, htN, (Finset.subset_insert _ _).trans dJn⟩
theorem q6U
    (L : SimplicialComplex ℝ E)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    {s : Finset E} :
    s ∈ (K.aaB.auK (K.ai9 L)).faces ↔
      ∃ v ∈ K.vertices, v ∉ L.vertices ∧
        s ∈ (K.aaB.jZ v).faces := by
  classical
  constructor
  · rintro ⟨hs, t, ht, htN, hst⟩
    obtain ⟨a, ha, q7, hchain, heq⟩ :=
      (K.bD8 t).mp ht
    obtain ⟨m, hm, hmin⟩ := a.exists_min_image Finset.card ha
    have hmu (u : Finset E) (hu : u ∈ a) : m ⊆ u := by
      rcases hchain m hm u hu with h | h
      · exact h
      · exact (Finset.eq_of_subset_of_card_le h (hmin u hu)).symm.subset
    obtain ⟨v, hvm⟩ := K.nonempty_of_mem_faces (q7 m hm)
    have hvK : v ∈ K.vertices := K.down_closed (q7 m hm)
      (Finset.singleton_subset_iff.mpr hvm) (Finset.singleton_nonempty v)
    have htv : t ∈ (K.m6 {v}).faces := by
      refine ⟨ht, ?_⟩
      intro y hy
      obtain ⟨u, hu, huy⟩ := Finset.mem_image.mp (heq ▸ hy)
      exact ⟨u, q7 u hu, Finset.singleton_subset_iff.mpr (hmu u hu hvm), huy⟩
    have hvL : v ∉ L.vertices := by
      intro hvL
      apply htN
      refine ⟨ht, ?_⟩
      intro y hy
      obtain ⟨u, hu, hvu, huy⟩ := htv.2 y hy
      exact ⟨u, hu, ⟨v, hvu (Finset.mem_singleton_self _), hvL⟩, huy⟩
    refine ⟨v, hvK, hvL, ?_⟩
    have ab8 : t ∈ (K.aaB.jZ v).faces :=
      (K.bNp hvK) ▸ htv
    exact (K.aaB.jZ v).down_closed ab8 hst
      (K.aaB.nonempty_of_mem_faces hs)
  · rintro ⟨v, hv, hvL, hs⟩
    exact K.iTI L hpure hv hvL hs
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY.dO.Annuli
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
open Classical in
theorem abdz
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (e1U : ∀ s ∈ K.faces, s.card ≤ 3)
    (L : Bool → SimplicialComplex ℝ E) (hLK : ∀ b, L b ≤ K)
    (hne : ∀ b, (L b).space.Nonempty)
    (dw5 : ∀ b s, s ∈ (L b).faces → s.card ≤ 2)
    (hdis : Disjoint (L false).space (L true).space) :
    ∃ J : SimplicialComplex ℝ (E × ℝ), J.faces.Finite ∧
      J.space = ((fun x : E ↦ (x, (0 : ℝ))) '' K.space ∪
        aU5 false (L false).space) ∪ aU5 true (L true).space ∧
      (∀ s ∈ J.faces, s.card ≤ 3) ∧
      J.aiu = K.aiu + 2 -
        (L false).aiu - (L true).aiu ∧
      (∀ s ∈ K.faces, s.image (fun x : E ↦ (x, (0 : ℝ))) ∈ J.faces) ∧
      ∀ s, s ∈ J.faces ↔
        (∃ t ∈ K.faces, s = t.image (fun x : E ↦ (x, (0 : ℝ)))) ∨
        ∃ b : Bool, s = {(0, a6a b)} ∨
          ∃ t ∈ (L b).faces, s = insert (0, a6a b)
            (t.image (fun x : E ↦ (x, (0 : ℝ)))) := by
  classical
  let z : E →ᴬ[ℝ] (E × ℝ) :=
    (ContinuousAffineMap.id ℝ E).prod (ContinuousAffineMap.const ℝ E 0)
  have hz : Function.Injective z := fun x y hxy ↦ congrArg Prod.fst hxy
  let hf := K.wY z
  let A := hf.afc hz.injOn
  have hA : A.faces.Finite := hf.apx _ hK
  have hAs : A.space = z '' K.space := hf.akX _
  have abdA : ∀ s ∈ A.faces, s.card ≤ 3 := by
    intro s hs
    rw [hf.aq0] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    exact Finset.card_image_le.trans (e1U t ht)
  have eDt (b : Bool) : (L b).faces.Finite := hK.subset (hLK b)
  let lf := fun b ↦ (L b).wY z
  let B := fun b ↦ (lf b).afc hz.injOn
  have hB (b : Bool) : (B b).faces.Finite := (lf b).apx _ (eDt b)
  have hBs (b : Bool) : (B b).space = (L b).space ×ˢ ({0} : Set ℝ) := by
    rw [(lf b).akX]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, rfl⟩
    · rintro ⟨hx, hx0⟩
      exact ⟨x.1, hx, Prod.ext rfl hx0.symm⟩
  have hBA (b : Bool) : B b ≤ A := by
    intro s hs
    change s ∈ ((lf b).afc hz.injOn).faces at hs
    rw [(lf b).aq0] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    change t.image z ∈ A.faces
    rw [hf.aq0]
    exact ⟨t, hLK b ht, rfl⟩
  choose C hC hCs fvM kjP b0P mVx kjQ using
    fun b ↦ q6E b (L b) (eDt b) (hne b) (dw5 b)
  have hBC (b : Bool) : B b ≤ C b := by
    intro s hs
    change s ∈ ((lf b).afc hz.injOn).faces at hs
    rw [(lf b).aq0] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    exact b0P b t ht
  have mVy {s : Finset (E × ℝ)} (hs : s ∈ A.faces) : ∀ x ∈ s, x.2 = 0 := by
    rw [hf.aq0] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    rfl
  have hAC (b : Bool) : A ⊓ C b = B b := by
    apply SimplicialComplex.ext
    ext s
    constructor
    · rintro ⟨hsA, hsC⟩
      obtain ⟨t, ht, rfl⟩ := mVx b s hsC (mVy hsA)
      rw [(lf b).aq0]
      exact ⟨t, ht, rfl⟩
    · exact fun hs ↦ ⟨hBA b hs, hBC b hs⟩
  have kS (b : Bool) : A.space ∩ (C b).space ⊆ (B b).space := by
    intro x hx
    have hx0 : x.2 = 0 := by
      obtain ⟨y, hy, rfl⟩ := hAs.subset hx.1
      rfl
    rw [hBs]
    exact (eh7 b (L b).space).subset
      ⟨(hCs b).subset hx.2, mem_univ _, hx0⟩
  let U := A.cEB (C false) (fun _ hs _ ht ↦
    A.kjR (C false) (B false)
      (hBA false) (hBC false) (kS false) hs ht)
  have hU : U.faces.Finite := hA.union (hC false)
  have hUs : U.space = A.space ∪ (C false).space := A.dIM _ _
  have hBU : B true ≤ U := fun s hs ↦ Or.inl (hBA true hs)
  have bgc : Disjoint (C false).space (C true).space := by
    rw [hCs false, hCs true]
    exact q6F hdis
  have cQY : U.space ∩ (C true).space ⊆ (B true).space := by
    intro x hx
    rcases hUs.subset hx.1 with hxA | hxC
    · exact kS true ⟨hxA, hx.2⟩
    · exact (disjoint_left.mp bgc hxC hx.2).elim
  let J := U.cEB (C true) (fun _ hs _ ht ↦
    U.kjR (C true) (B true)
      hBU (hBC true) cQY hs ht)
  have hUC : U ⊓ C true = B true := by
    apply SimplicialComplex.ext
    ext s
    constructor
    · rintro ⟨hsU, hsC⟩
      rcases hsU with hsA | hs0
      · exact (show s ∈ (A ⊓ C true).faces from ⟨hsA, hsC⟩) |> (hAC true ▸ ·)
      · obtain ⟨p, hp⟩ := (C false).nonempty_of_mem_faces hs0
        exact (disjoint_left.mp bgc ((C false).subset_space hs0 hp)
          ((C true).subset_space hsC hp)).elim
    · exact fun hs ↦ ⟨hBU hs, hBC true hs⟩
  refine ⟨J, hU.union (hC true), ?_, ?_, ?_, ?_, ?_⟩
  · rw [U.dIM, hUs, hAs, hCs false, hCs true]
    rfl
  · rintro s ((hs | hs) | hs)
    · exact abdA s hs
    · exact fvM false s hs
    · exact fvM true s hs
  · have kjS := A.dgO (C false) U hA (hC false) rfl
    have q6G := U.dgO (C true) J hU (hC true) rfl
    rw [hAC false, kjP false] at kjS
    rw [hUC, kjP true] at q6G
    have hAE : A.aiu = K.aiu := hf.f9E _
    have hBE (b : Bool) : (B b).aiu = (L b).aiu :=
      (lf b).f9E _
    rw [hAE, hBE false] at kjS
    rw [hBE true] at q6G
    omega
  · intro s hs
    apply Or.inl (Or.inl ?_)
    rw [hf.aq0]
    exact ⟨s, hs, rfl⟩
  · intro s
    have mVz : s ∈ A.faces ↔
        ∃ t ∈ K.faces, s = t.image (fun x : E ↦ (x, (0 : ℝ))) := by
      rw [hf.aq0]
      exact ⟨fun ⟨t, ht, he⟩ ↦ ⟨t, ht, he.symm⟩,
        fun ⟨t, ht, he⟩ ↦ ⟨t, ht, he.symm⟩⟩
    change (s ∈ A.faces ∨ s ∈ (C false).faces) ∨ s ∈ (C true).faces ↔ _
    rw [mVz, kjQ false, kjQ true]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · rcases h with ⟨t, ht, he⟩ | h
        · exact Or.inl ⟨t, hLK false ht, he⟩
        · exact Or.inr ⟨false, h⟩
      · rcases h with ⟨t, ht, he⟩ | h
        · exact Or.inl ⟨t, hLK true ht, he⟩
        · exact Or.inr ⟨true, h⟩
    · rintro (h | ⟨b, h⟩)
      · exact Or.inl (Or.inl h)
      · cases b
        · exact Or.inl (Or.inr (Or.inr h))
        · exact Or.inr (Or.inr h)
end PoincareMT.aY.dO.Annuli
end
section
open Set Metric Geometry
namespace dO
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "R" => sphere (0 : V2) 1
def eiu {A : Bool → Type*} [∀ i, Qd (A i)]
    (e : A false ≃ₜ A true) : (i : Bool) → A (!i) ≃ₜ A i
  | false => e.symm
  | true => e
theorem kkt {m n : Bool → ℕ}
    (P : (i : Bool) → Polygon V2 (m i + 3)) (I : (i : Bool) → Polygon V2 (n i + 3))
    (hP : ∀ i, (P i).vH) (amM : ∀ i, Function.Injective (P i))
    (hI : ∀ i, (I i).vH) (b71 : ∀ i, Function.Injective (I i))
    (bh7 : ∀ i, (P i).boundary ℝ ⊆ ball 0 1)
    (hIP : ∀ i, closure (I i).inside ⊆ (P i).inside)
    (hdis : Disjoint (closure (P false).inside) (closure (P true).inside)) :
    let S := fun i => closure (I i).inside
    let C := fun i => closure (P i).inside \ (I i).inside
    let O := D \ ((P false).inside ∪ (P true).inside)
    ((S false ∪ S true) ∪ O) ∪ (C false ∪ C true) = D ∧
      (∀ i, S i ∩ C i = (I i).boundary ℝ) ∧
      (∀ i, C i ∩ O = (P i).boundary ℝ) ∧
      Disjoint (S false) (S true) ∧ Disjoint (S false ∪ S true) O ∧
      Disjoint (C false) (C true) ∧
      (∀ i, Disjoint (S (!i)) (C i)) ∧
      (∀ i, IsClosed (C i)) ∧ IsClosed O ∧
      (∀ i, S i ⊆ ball 0 1) ∧ (∀ i, C i ⊆ ball 0 1) ∧ R ⊆ O := by
  dsimp
  have wD (i : Bool) := cET (P i)
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) (hP i) (amM i) (convex_ball _ _) (bh7 i)
  have hpart (i : Bool) := gVp (P i) (I i)
    (hP i) (amM i) (hI i) (b71 i) (bh7 i) (hIP i)
  have hSP (i : Bool) : closure (I i).inside ⊆ closure (P i).inside := (hIP i).trans subset_closure
  have hO (i : Bool) : D \ ((P false).inside ∪ (P true).inside) ⊆ D \ (P i).inside := by
    intro x hx
    cases i
    · exact ⟨hx.1, fun hi => hx.2 (Or.inl hi)⟩
    · exact ⟨hx.1, fun hi => hx.2 (Or.inr hi)⟩
  have fMK (i : Bool) : Disjoint (closure (P (!i)).inside) (closure (P i).inside) := by
    cases i
    · exact hdis.symm
    · exact hdis
  have hbdC (i : Bool) : (P i).boundary ℝ ⊆ closure (P i).inside \ (I i).inside :=
    fun _ hx => ((hpart i).2.2.1.symm ▸ hx).1
  refine ⟨?_, fun i => (hpart i).2.1, ?_, hdis.mono (hSP false) (hSP true), ?_,
    hdis.mono sdiff_subset sdiff_subset, ?_, fun i => (hpart i).2.2.2.2.1, ?_,
    fun i => (hSP i).trans (wD i).2.2.2, fun i => sdiff_subset.trans (wD i).2.2.2, ?_⟩
  · apply Subset.antisymm
    · exact union_subset
        (union_subset (union_subset
          ((hSP false).trans ((wD false).2.2.2.trans ball_subset_closedBall))
          ((hSP true).trans ((wD true).2.2.2.trans ball_subset_closedBall))) sdiff_subset)
        (union_subset (sdiff_subset.trans ((wD false).2.2.2.trans ball_subset_closedBall))
          (sdiff_subset.trans ((wD true).2.2.2.trans ball_subset_closedBall)))
    · intro x hx
      by_cases hp0 : x ∈ (P false).inside
      · by_cases hi0 : x ∈ (I false).inside
        · exact Or.inl (Or.inl (Or.inl (subset_closure hi0)))
        · exact Or.inr (Or.inl ⟨subset_closure hp0, hi0⟩)
      by_cases hp1 : x ∈ (P true).inside
      · by_cases hi1 : x ∈ (I true).inside
        · exact Or.inl (Or.inl (Or.inr (subset_closure hi1)))
        · exact Or.inr (Or.inr ⟨subset_closure hp1, hi1⟩)
      exact Or.inl (Or.inr ⟨hx, fun h => h.elim hp0 hp1⟩)
  · intro i
    ext x
    constructor
    · exact fun hx => (hpart i).2.2.1 ▸ ⟨hx.1, hO i hx.2⟩
    · intro hx
      have hxC := hbdC i hx
      have hxnot : x ∉ (P i).inside := ((hpart i).2.2.1.symm ▸ hx).2.2
      have bcD : x ∉ (P (!i)).inside := fun ho =>
        Set.disjoint_left.mp (fMK i) (subset_closure ho) hxC.1
      refine ⟨hxC, (wD i).2.2.2.trans ball_subset_closedBall hxC.1, ?_⟩
      cases i <;> exact fun h => h.elim (by assumption) (by assumption)
  · apply Set.disjoint_left.mpr
    rintro x (hx | hx) ho
    · exact (hO false ho).2 (hIP false hx)
    · exact (hO true ho).2 (hIP true hx)
  · intro i
    exact (fMK i).mono (hSP (!i)) sdiff_subset
  · exact isClosed_closedBall.sdiff
      (((wD false).2.1 ▸ isOpen_interior).union ((wD true).2.1 ▸ isOpen_interior))
  · intro x hx
    exact ⟨sphere_subset_closedBall hx, fun h => h.elim
      ((hpart false).2.2.2.2.2.2 hx).2 ((hpart true).2.2.2.2.2.2 hx).2⟩
end dO
end
section
open Set Metric Geometry
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
theorem q3f
    {E : Type*} [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {S Q : Set E} (hS : c8 (ℝ × ℝ) S Q)
    {a b : E} (ha : a ∈ Q) (hb : b ∈ Q) (hab : a ≠ b) :
    ∃ W : Set E, c8 ℝ W {a, b} ∧
      W ⊆ S ∧ W ∩ Q = {a, b} ∧ W \ {a, b} ⊆ S \ Q := by
  obtain ⟨U, V, hU, hV, hUV, hIV⟩ := hS.b3g ha hb hab
  obtain ⟨p, hp, hp0, hp1⟩ := hU.aDH hab
  obtain ⟨q, hq, hq0, hq1⟩ := hV.aDH hab
  obtain ⟨H, d, _hH, hd, hdi, hdS, _hdH, aa7W, hd0, _hd1, _⟩ :=
    mJZ (hUV.symm ▸ hS) hab hIV p q hp hq hp0 hp1 hq0 hq1
  let A : ℝ →L[ℝ] V2 := ContinuousLinearMap.pi (fun _ ↦ ContinuousLinearMap.id ℝ ℝ)
  have a53 (t : ℝ) : A t = fun _ ↦ t := rfl
  have hnorm (t : ℝ) : ‖A t‖ = |t| := by simp [a53]
  have dmc : Function.Injective A := by
    intro s t h
    exact congrFun h 0
  have hAD : A '' Icc (-1 : ℝ) 1 ⊆ D2 := by
    rintro z ⟨t, ht, rfl⟩
    rw [mem_closedBall_zero_iff, hnorm, abs_le]
    exact ht
  have hball := (aa2 (show (-1 : ℝ) < 1 by norm_num)).affine_image
    A.toContinuousAffineMap dmc.injOn
  have f84 : InjOn d D2 := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (hdi.injective (show
      (fun z : D2 ↦ d z) ⟨x, hx⟩ = (fun z : D2 ↦ d z) ⟨y, hy⟩ from hxy))
  have hAm : A (-1) = (ajf : V2) := by
    ext j
    fin_cases j <;> rfl
  have hAp : A 1 = (bQS 2 : V2) := by
    ext j
    fin_cases j <;> rfl
  have hdm : d (A (-1)) = a := by
    have h := (hd0 (0 : unitInterval)).trans hp0
    change d (cVv false 0) = a at h
    simpa only [gSt, hAm] using h
  have hdp : d (A 1) = b := by
    have h := (hd0 (1 : unitInterval)).trans hp1
    change d (cVv false 1) = b at h
    simpa only [mSH, hAp] using h
  have hW : c8 ℝ (d '' (A '' Icc (-1 : ℝ) 1)) {a, b} := by
    have h := hball.aqT hd hAD f84
    change c8 ℝ (d '' (A '' Icc (-1 : ℝ) 1)) (d '' (A '' {-1, 1})) at h
    simpa only [image_pair, hdm, hdp] using h
  have hWS : d '' (A '' Icc (-1 : ℝ) 1) ⊆ S := image_mono hAD |>.trans hdS.subset
  have kZ : d '' (A '' Icc (-1 : ℝ) 1) \ {a, b} ⊆ S \ Q := by
    rintro w ⟨⟨z, ⟨t, ht, rfl⟩, rfl⟩, hnot⟩
    refine ⟨hWS ⟨A t, ⟨t, ht, rfl⟩, rfl⟩, ?_⟩
    intro hq'
    have hh := (aa7W ⟨A t, hAD ⟨t, ht, rfl⟩⟩).mp (hUV.symm ▸ hq')
    rw [mem_sphere_zero_iff_norm, hnorm, abs_eq (by norm_num : (0 : ℝ) ≤ 1)] at hh
    rcases hh with hh | hh
    · exact hnot (Or.inr (hh ▸ hdp))
    · exact hnot (Or.inl (hh ▸ hdm))
  refine ⟨_, hW, hWS, ?_, kZ⟩
  apply Subset.antisymm
  · intro w hw
    by_contra hnot
    exact (kZ ⟨hw.1, hnot⟩).2 hw.2
  · intro w hw
    exact ⟨hW.1 hw, by rcases hw with rfl | rfl <;> assumption⟩
end PoincareMT.aY.dO
end
section
open Set Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qf E]
theorem mSY
    (A : SimplicialComplex ℝ E) [Fintype A.faces] {v : E} (hv : v ∈ A.vertices) :
    ∃ e : (A.link v).space ≃ₜ (A.aaB.link v).space,
      e.f8 ∧ ∀ (s : Finset E) (hs : s ∈ (A.link v).faces),
        (e ⟨s.centroid ℝ id, (A.link v).convexHull_subset_space hs
          (s.centroid_mem_convexHull ((A.link v).nonempty_of_mem_faces hs))⟩ : E) =
            (insert v s).centroid ℝ id := by
  classical
  obtain ⟨f, e, he, aWL, hvalue⟩ := A.kgL hv
  have hdom := A.aYo v
  have jdZ : ((A.m6 {v}).link (({v} : Finset E).centroid ℝ id)) =
      A.aaB.link v := by
    rw [Finset.centroid_singleton, id_eq, A.bNp hv]
    ext s
    change ((s ∈ A.aaB.faces ∧
      insert v s ∈ A.aaB.faces) ∧ v ∉ s ∧
      insert v s ∈ A.aaB.faces ∧
      insert v (insert v s) ∈ A.aaB.faces) ↔
      s ∈ A.aaB.faces ∧ v ∉ s ∧
        insert v s ∈ A.aaB.faces
    simp only [Finset.insert_idem]
    tauto
  let e' := (Homeomorph.setCongr (congrArg SimplicialComplex.space hdom).symm).trans
    (e.trans (Homeomorph.setCongr (congrArg SimplicialComplex.space jdZ)))
  refine ⟨e', he.setCongr (congrArg SimplicialComplex.space hdom)
    (congrArg SimplicialComplex.space jdZ), ?_⟩
  intro s hs
  have hs' : s ∈ (A.aaQ {v}).faces := hdom.symm ▸ hs
  change (e _ : E) = (insert v s).centroid ℝ id
  rw [hvalue]
  change f (s.centroid ℝ id) = (insert v s).centroid ℝ id
  rw [aWL s hs', Finset.singleton_union]
theorem aa8G
    (A : SimplicialComplex ℝ E) [Fintype A.faces] {v a b : E}
    (hva : v ≠ a) (hvb : v ≠ b) (hab : a ≠ b)
    (ha : {v, a} ∈ A.faces) (hb : {v, b} ∈ A.faces)
    (U V : Set E) (hU : IsClosed U) (hV : IsClosed V)
    (hcover : U ∪ V = (A.aaB.link v).space)
    (hinter : U ∩ V ⊆
      {({v, a} : Finset E).centroid ℝ id, ({v, b} : Finset E).centroid ℝ id})
    (hconn : IsPreconnected U)
    (haU : ({v, a} : Finset E).centroid ℝ id ∈ U)
    (hbU : ({v, b} : Finset E).centroid ℝ id ∈ U) :
    ∃ (n : ℕ) (p : ℕ → E), 0 < n ∧ p 0 = a ∧ p n = b ∧
      InjOn p (Icc 0 n) ∧ (∀ k ≤ n, v ≠ p k) ∧
      ∀ k < n, p k ≠ p (k + 1) ∧ {v, p k, p (k + 1)} ∈ A.faces ∧
        ({v, p k, p (k + 1)} : Finset E).card = 3 ∧
        ({v, p k, p (k + 1)} : Finset E).centroid ℝ id ∈ U := by
  classical
  have hv : v ∈ A.vertices := A.down_closed ha (by simp) (by simp)
  have haL : a ∈ (A.link v).vertices := by
    refine ⟨A.down_closed ha (by simp) (by simp), ?_, ?_⟩
    · simpa only [Finset.mem_singleton] using hva
    · exact ha
  have hbL : b ∈ (A.link v).vertices := by
    refine ⟨A.down_closed hb (by simp) (by simp), ?_, ?_⟩
    · simpa only [Finset.mem_singleton] using hvb
    · exact hb
  obtain ⟨e, _, aWL⟩ := mSY A hv
  have hca : (e ⟨a, (A.link v).vertices_subset_space haL⟩ : E) =
      ({v, a} : Finset E).centroid ℝ id := by
    simpa only [Finset.centroid_singleton, id_eq] using aWL {a} haL
  have hcb : (e ⟨b, (A.link v).vertices_subset_space hbL⟩ : E) =
      ({v, b} : Finset E).centroid ℝ id := by
    simpa only [Finset.centroid_singleton, id_eq] using aWL {b} hbL
  obtain ⟨n, p, hn, hp0, hpn, hpi, _, hpe⟩ :=
    q3G (A.link v)
      (bGT (Set.toFinite A.faces) v) e U V hU hV hcover hconn
      haL hbL hab (hca.symm ▸ haU) (hcb.symm ▸ hbU) (by rwa [hca, hcb])
  have hpv (k : ℕ) (hk : k ≤ n) : p k ∈ (A.link v).vertices := by
    rcases hk.eq_or_lt with h | h
    · simpa only [h, hpn] using hbL
    · exact (A.link v).down_closed (hpe k h).1 (by simp) (by simp)
  have hvp (k : ℕ) (hk : k ≤ n) : v ≠ p k := by
    exact fun h ↦ (hpv k hk).2.1 (Finset.mem_singleton.mpr h)
  refine ⟨n, p, hn, hp0, hpn, hpi, hvp, ?_⟩
  intro k hk
  have hne : p k ≠ p (k + 1) := by
    intro h
    have he := hpi ⟨Nat.zero_le _, hk.le⟩ ⟨Nat.zero_le _, by omega⟩ h
    omega
  have n8 := (hpe k hk).1
  have hc := aWL {p k, p (k + 1)} n8
  refine ⟨hne, n8.2.2, ?_, ?_⟩
  · simp [hvp k hk.le, hvp (k + 1) (by omega), hne]
  · rw [← hc]
    apply (hpe k hk).2
    simpa only [Finset.coe_pair] using
      ({p k, p (k + 1)} : Finset E).centroid_mem_convexHull (Finset.insert_nonempty _ _)
end PoincareMT.aY.dO
end
section
open Set Metric Geometry Topology Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
open Classical in
theorem aa7F
    {R S : Set V3} (hR : Qe R)
    (he : j3 (fun _ : Unit => (Homeomorph.refl V3).toOpenPartialHomeomorph) R)
    (hS : S ⊆ frontier R) (gamma : Q2 ≃ₜ S) (kN : gamma.f8) :
    ∃ K A L : SimplicialComplex ℝ V3,
      K.faces.Finite ∧ A ≤ K ∧ L ≤ A ∧
      K.space = R ∧ A.space = frontier R ∧ L.space = S ∧
      (∀ t ∈ K.faces, (∀ v ∈ t, v ∈ A.vertices) → t ∈ A.faces) ∧
      (∀ t ∈ K.faces, (∀ v ∈ t, v ∈ L.vertices) → t ∈ L.faces) ∧
      ∀ p ∈ K.vertices, ∃ B : Qb V3 V3,
        B ∈ jz V3 ∧ (K.jZ p).space ⊆ B.source ∧
        (K.jZ p).n9 B ∧
        (B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
          ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)) := by
  classical
  let e := fun _ : Unit => (Homeomorph.refl V3).toOpenPartialHomeomorph
  have hid : ∀ j : Unit, k7 (id ∘ (e j).symm) (e j).target := by
    intro j
    exact adV (ContinuousAffineMap.id ℝ V3) isOpen_univ
  obtain ⟨K0, A0, _, hK0, f8y, hA0, aGr, cyE, _, _⟩ :=
    OpenPartialHomeomorph.egO e he.cover continuous_id hid
      hR (fun _ _ _ _ h => h) he.halfspace
  simp only [image_id] at aGr cyE
  obtain ⟨g, hg, hgv⟩ := kN
  obtain ⟨L0, hL0, e0r⟩ := hg.a9z
  have hgS : g '' Q2 = S := by
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact (hgv ⟨q, hq⟩) ▸ (gamma ⟨q, hq⟩).property
    · intro hz
      let q := gamma.symm ⟨z, hz⟩
      exact ⟨q, q.property, (hgv q).symm.trans
        (congrArg Subtype.val (gamma.apply_symm_apply ⟨z, hz⟩))⟩
  have q3a : L0.space = S := e0r.trans hgS
  have aa7G : e5 e id K0.space := by
    refine ⟨continuousOn_id, ?_⟩
    intro q
    exact ⟨(), K0, univ, hK0, subset_rfl, isOpen_univ, mem_univ _,
      fun _ hz => by obtain ⟨x, _, rfl⟩ := hz; exact x.property,
      fun _ _ => mem_univ _,
      (K0.wY (ContinuousAffineMap.id ℝ V3)).afb hK0⟩
  choose B hpoint lV ayi using fun q : K0.space =>
    he.f6L ⟨q, aGr ▸ q.property⟩
  let marks : Bool → SimplicialComplex ℝ V3 := fun b => if b then L0 else A0
  have hmarks (b : Bool) : (marks b).faces.Finite := by cases b <;> assumption
  have aa7H (b : Bool) : (marks b).space ⊆ K0.space := by
    cases b
    · exact zV f8y
    · change L0.space ⊆ K0.space
      rw [q3a, aGr]
      exact hS.trans he.closed.frontier_subset
  obtain ⟨K, M, hK, asp, hM, ac6⟩ := aa7G.egu
    K0 hK0 B lV hpoint marks hmarks aa7H
  have hAs : (M false).space = frontier R := (hM false).2.1.trans cyE
  have hLs : (M true).space = S := (hM true).2.1.trans q3a
  have hLA : M true ≤ M false := by
    intro t ht
    apply (hM false).2.2 t ((hM true).1 ht)
    intro v hv
    have hvL := (M true).ala ht hv
    have hvA : v ∈ (M false).space := hAs.symm ▸ hS (hLs ▸ (M true).vertices_subset_space hvL)
    obtain ⟨u, hu, hvu⟩ := mem_space_iff.mp hvA
    exact (M false).ala hu
      ((K.vertex_mem_convexHull_iff ((hM true).1 hvL) ((hM false).1 hu)).mp hvu)
  refine ⟨K, M false, M true, hK, (hM false).1, hLA,
    asp.aaN.trans aGr, hAs, hLs, (hM false).2.2, (hM true).2.2, ?_⟩
  intro p hp
  obtain ⟨q, hsource, n8⟩ := ac6 p hp
  have hB : B q ∈ jz V3 := by
    simpa only [e, Homeomorph.refl_toOpenPartialHomeomorph, OpenPartialHomeomorph.refl_symm,
      OpenPartialHomeomorph.refl_trans] using lV q ()
  refine ⟨B q, hB, hsource, n8, ?_⟩
  rcases ayi q with lU | ⟨ell, v, hv, _, kF⟩
  · exact Or.inl lU
  · exact Or.inr ⟨ell, v, hv, kF⟩
end PoincareMT.aY.dO
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qf E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]
theorem aa3W
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (abz : ∀ p ∈ K.vertices, IsConnected (K.link p).space)
    {p : E} (hp : p ∈ K.aaB.vertices) :
    (K.aaB.link p).lJ.pZ.Connected := by
  obtain ⟨s, hs, rfl⟩ := (K.cEE p).mp hp
  unfold aaB
  exact K.q1E _ _ hpure abz ⟨s, hs⟩
theorem khN
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (abz : ∀ p ∈ K.vertices, IsConnected (K.link p).space)
    {p : E} (hp : p ∈ K.aaB.vertices) :
    IsConnected (K.aaB.link p).space :=
  ((K.aaB.link p).f8K
    (K.aa3W hpure abz hp)).isConnected
theorem iQv
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ e ∈ K.faces, e.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2)
    {p : E} (hp : p ∈ K.vertices) (ace : IsConnected (K.link p).space) :
    c8 (ℝ × ℝ) (K.m6 {p}).space
      (K.aaB.link p).space := by
  have hbound (s : Finset E) (hs : s ∈ K.faces) : s.card ≤ 3 := by
    obtain ⟨t, _, ht, hst⟩ := hpure s hs
    exact (Finset.card_le_card hst).trans_eq ht
  have hpM := K.gRC hp
  have hconn := K.q1F hp ace
  have r7 := (K.aaB.link p).bns
    (bGT K.buk p) hconn
  obtain ⟨n, P, hPi, hPe, ccS⟩ :=
    K.aaB.iRq K.buk
      (K.eCS hpure)
      (K.fuY hbound k9) p r7
  rw [K.bNp hp]
  exact K.aaB.khO
    K.buk hpM P hPe hPi ccS
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
private theorem abn8
    {E X ι : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qd X]
    {e : ι → Qb X V3} {R : Set X} (he : j3 e R)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {g : E → X} (hg : e5 e g K.space) :
    ∃ P B : SimplicialComplex ℝ E, P.faces.Finite ∧ B.faces.Finite ∧
      P.space = K.space ∩ g ⁻¹' R ∧ B.space = K.space ∩ g ⁻¹' frontier R := by
  classical
  have lC (x : K.space) : ∃ Q : Qb X V3,
      g x ∈ Q.source ∧
      (∀ i, (e i).symm.trans Q ∈ jz V3) ∧
      (Q.source ⊆ interior R ∨ Q.source ⊆ Rᶜ ∨
        ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3), ell.contLinear v = 1 ∧
          ∀ y ∈ Q.source, y ∈ R ↔ 0 ≤ ell (Q y)) := by
    by_cases hx : g x ∈ R
    · obtain ⟨Q, hxQ, hQ, ayi⟩ := he.f6L ⟨g x, hx⟩
      refine ⟨Q, hxQ, hQ, ?_⟩
      rcases ayi with hin | ⟨ell, v, hv, _, kF⟩
      · exact Or.inl (interior_maximal hin Q.open_source)
      · exact Or.inr (Or.inr ⟨ell, v, hv, kF⟩)
    · obtain ⟨i, hi⟩ := he.cover (g x)
      let Q := (e i).restrOpen Rᶜ he.closed.isOpen_compl
      refine ⟨Q, ⟨hi, hx⟩, ?_, Or.inr (Or.inl (fun _ hy => hy.2))⟩
      intro j
      apply (amL _).mpr
      exact ((amL _).mp (he.compatible j i)).mono
        ((e j).symm.trans Q).open_source (fun _ hy => ⟨hy.1, hy.2.1⟩)
  have hlocal (x : K.space) :
      ∃ (N P B : SimplicialComplex ℝ E) (W : Set K.space),
        N.space ⊆ K.space ∧ IsOpen W ∧ x ∈ W ∧ Subtype.val '' W ⊆ N.space ∧
        P.faces.Finite ∧ B.faces.Finite ∧
        P.space = N.space ∩ g ⁻¹' R ∧ B.space = N.space ∩ g ⁻¹' frontier R := by
    obtain ⟨Q, hxQ, hQ, ayi⟩ := lC x
    obtain ⟨N, W, hN, hNK, hW, hxW, hWN, hNQ, aae⟩ :=
      hg.eBY K hK Q hQ x hxQ
    have hbot : (⊥ : SimplicialComplex ℝ E).faces.Finite := by
      rw [SimplicialComplex.faces_bot]
      exact finite_empty
    rcases ayi with hin | hout | ⟨ell, v, hv, kF⟩
    · refine ⟨N, N, ⊥, W, hNK, hW, hxW, hWN, hN, hbot, ?_, ?_⟩
      · apply Subset.antisymm
        · intro z hz
          exact ⟨hz, show g z ∈ R from interior_subset (hin (hNQ hz))⟩
        · exact inter_subset_left
      · rw [SimplicialComplex.space_bot]
        apply Eq.symm
        apply eq_empty_iff_forall_notMem.mpr
        intro z hz
        exact disjoint_left.mp disjoint_interior_frontier (hin (hNQ hz.1)) hz.2
    · refine ⟨N, ⊥, ⊥, W, hNK, hW, hxW, hWN, hbot, hbot, ?_, ?_⟩
      · rw [SimplicialComplex.space_bot]
        apply Eq.symm
        exact eq_empty_iff_forall_notMem.mpr (fun z hz => hout (hNQ hz.1) hz.2)
      · rw [SimplicialComplex.space_bot]
        apply Eq.symm
        exact eq_empty_iff_forall_notMem.mpr
          (fun z hz => hout (hNQ hz.1) (he.closed.frontier_subset hz.2))
    · let a : V3 →ᵃ[ℝ] ℝ := ell.toAffineMap
      obtain ⟨P, hP, hPs⟩ := aae.f73 {-a}
      obtain ⟨B, hB, hBs⟩ := aae.f73 {a, -a}
      have ha : ell.toAffineMap.linear ≠ 0 := by
        intro hz
        have hzero : ell.contLinear v = 0 := congrFun (congrArg DFunLike.coe hz) v
        exact zero_ne_one (hzero.symm.trans hv)
      have cW := Q.aN7 ell ha kF
      refine ⟨N, P, B, W, hNK, hW, hxW, hWN, hP, hB, ?_, ?_⟩
      · rw [hPs]
        ext z
        simp only [mem_inter_iff, mem_ofPred_eq, Finset.mem_singleton, forall_eq,
          mem_preimage]
        change (z ∈ N.space ∧ -ell (Q (g z)) ≤ 0) ↔ (z ∈ N.space ∧ g z ∈ R)
        exact and_congr_right fun hz => by rw [neg_nonpos, kF _ (hNQ hz)]
      · rw [hBs]
        ext z
        simp only [mem_inter_iff, mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton,
          forall_eq_or_imp, forall_eq, mem_preimage]
        change (z ∈ N.space ∧ ell (Q (g z)) ≤ 0 ∧ -ell (Q (g z)) ≤ 0) ↔
          (z ∈ N.space ∧ g z ∈ frontier R)
        apply and_congr_right
        intro hz
        rw [neg_nonpos, ← cW.apply_mem_iff (hNQ hz)]
        exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩
  choose N P B W hNK hW hxW hWN hP hB hPs hBs using hlocal
  let : CompactSpace K.space := isCompact_iff_compactSpace.mp (K.adC hK)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W hW
    (fun x _ => mem_iUnion.mpr ⟨x, hxW x⟩)
  obtain ⟨P0, hP0, bgh, _⟩ :=
    SimplicialComplex.bcW (fun x : t => P x) (fun x => hP x)
  obtain ⟨B0, hB0, bQJ, _⟩ :=
    SimplicialComplex.bcW (fun x : t => B x) (fun x => hB x)
  have hunion (J : K.space → SimplicialComplex ℝ E) (Z : Set X)
      (hJ : ∀ x, (J x).space = (N x).space ∩ g ⁻¹' Z) :
      (⋃ x : t, (J x).space) = K.space ∩ g ⁻¹' Z := by
    ext z
    constructor
    · intro hz
      obtain ⟨x, hx⟩ := mem_iUnion.mp hz
      rw [hJ x] at hx
      exact ⟨hNK x hx.1, hx.2⟩
    · intro hz
      obtain ⟨x, hxt, hx⟩ := mem_iUnion₂.mp (ht (mem_univ (⟨z, hz.1⟩ : K.space)))
      refine mem_iUnion.mpr ⟨⟨x, hxt⟩, ?_⟩
      rw [hJ x]
      exact ⟨hWN x (mem_image_of_mem Subtype.val hx), hz.2⟩
  exact ⟨P0, B0, hP0, hB0, bgh.trans (hunion P R hPs),
    bQJ.trans (hunion B (frontier R) hBs)⟩
private theorem abn9
    {E F : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F]
    [FiniteDimensional ℝ F] {S : Set E} {f : E → F}
    (hf : fF f S)
    (K : SimplicialComplex ℝ F) (hK : K.faces.Finite) :
    ∃ T : SimplicialComplex ℝ E, T.faces.Finite ∧ T.space = S ∩ f ⁻¹' K.space := by
  classical
  let : Finite K.faces := hK.to_subtype
  have aqP (s : K.faces) : ∃ T : SimplicialComplex ℝ E,
      T.faces.Finite ∧ T.space = S ∩ f ⁻¹' convexHull ℝ (s.val : Set F) := by
    obtain ⟨cuts, ahw⟩ := s.val.cLO (K.indep s.property)
    obtain ⟨T, hT, hTs⟩ := hf.f73 cuts
    refine ⟨T, hT, hTs.trans ?_⟩
    rw [ahw]
    rfl
  choose T hT hTs using aqP
  obtain ⟨L, hL, hLs, _⟩ := SimplicialComplex.bcW T hT
  refine ⟨L, hL, hLs.trans ?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨s, hs⟩ := mem_iUnion.mp hz
    rw [hTs s] at hs
    exact ⟨hs.1, K.convexHull_subset_space s.property hs.2⟩
  · intro hz
    obtain ⟨s, hs, hzs⟩ := SimplicialComplex.mem_space_iff.mp hz.2
    exact mem_iUnion.mpr ⟨⟨s, hs⟩, (hTs ⟨s, hs⟩).symm ▸ ⟨hz.1, hzs⟩⟩
open Classical in
theorem iTf
    {X ι κ : Type*} [Qd X] [T2Space X] [Finite κ]
    {e : ι → Qb X V3} {R : Set X} (he : j3 e R)
    {A O : Set X} (hA : Qe A) (hne : A.Nonempty)
    (hO : IsOpen O) (hAO : A ⊆ O)
    (E : κ → Type*) [∀ i, Qa (E i)] [∀ i, Qc ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    (P : ∀ i, SimplicialComplex ℝ (E i)) (hP : ∀ i, (P i).faces.Finite)
    (f : ∀ i, E i → X) (hf : ∀ i, e5 e (f i) (P i).space) :
    ∃ (s : Finset A) (F : X → (s → ℝ × V3)) (C : Set X)
      (K : SimplicialComplex ℝ (s → ℝ × V3))
      (M : Sum Bool κ → SimplicialComplex ℝ (s → ℝ × V3))
      (H : C ≃ₜ K.space) (g : (s → ℝ × V3) → C)
      (T : ∀ i, SimplicialComplex ℝ (E i)),
      Qe C ∧ A ⊆ interior C ∧ C ⊆ O ∧ Qi F ∧
      (∀ i, k7 (F ∘ (e i).symm) (e i).target) ∧
      (∀ x ∈ C, ∀ y : X, F x = F y → x = y) ∧ K.faces.Finite ∧
      (∀ i, M i ≤ K ∧ (M i).faces.Finite ∧
        ∀ t ∈ K.faces, (∀ v ∈ t, v ∈ (M i).vertices) → t ∈ (M i).faces) ∧
      K.space = F '' C ∧
      (M (.inl false)).space = F '' (C ∩ R) ∧
      (M (.inl true)).space = F '' (C ∩ frontier R) ∧
      (∀ i, (M (.inr i)).space = F '' (C ∩ (f i '' (P i).space))) ∧
      (∀ i, (T i).faces.Finite ∧ (T i).space = (P i).space ∩ (f i) ⁻¹' C ∧
        fF (F ∘ f i) (T i).space ∧
        (F ∘ f i) '' (T i).space = (M (.inr i)).space) ∧
      (∀ x : C, (H x : s → ℝ × V3) = F x) ∧
      Ql g K.space ∧
      (∀ z : K.space, (g z : X) = (H.symm z : X)) ∧
      e5 e (fun z => (g z : X)) K.space ∧
      ∀ x ∈ C, ∃ (i : ι) (V : Set X) (a : (s → ℝ × V3) →ᴬ[ℝ] V3),
        IsOpen V ∧ x ∈ V ∧ V ⊆ (e i).source ∧ EqOn (a ∘ F) (e i) V := by
  classical
  let : Qk X := he.locallyCompactSpace
  obtain ⟨s, c, Q, F, _, hQe, hAQ, hFc, hF, r8, hsep⟩ :=
    OpenPartialHomeomorph.mY0
      e he.compatible he.cover hA hO hAO
  let V : Set X := ⋃ i, interior (Q i)
  have hV : IsOpen V := isOpen_iUnion (fun _ => isOpen_interior)
  have hVQ : V ⊆ ⋃ i, Q i := by
    intro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i, interior_subset hxi⟩
  have hVO : V ⊆ O := by
    intro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hVQ hx)
    exact (hQe i hxi).2
  have hinj : InjOn F V := fun x hx _ _ hxy => hsep x (hVQ hx) _ hxy
  obtain ⟨C, K0, H0, hC, hAC, hCV, hK0, _, hHF⟩ :=
    OpenPartialHomeomorph.mY1
      e F hFc he.cover hF hA hV hAQ hinj
  have aDB : ∀ x ∈ C, ∀ y : X, F x = F y → x = y :=
    fun x hx => hsep x (hVQ (hCV hx))
  have rbA (x : X) (hx : x ∈ C) :
      ∃ (i : ι) (U : Set X) (a : (s → ℝ × V3) →ᴬ[ℝ] V3),
        IsOpen U ∧ x ∈ U ∧ U ⊆ (e i).source ∧ EqOn (a ∘ F) (e i) U := by
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hCV hx)
    let a : (s → ℝ × V3) →ᴬ[ℝ] V3 :=
      ((ContinuousLinearMap.snd ℝ ℝ V3).comp (ContinuousLinearMap.proj i)).toContinuousAffineMap
    exact ⟨c i, interior (Q i), a, isOpen_interior, hxi,
      fun y hy => (hQe i (interior_subset hy)).1,
      fun y hy => congrArg Prod.snd (r8 i (interior_subset hy))⟩
  obtain ⟨x0, hx0⟩ := hne
  let z0 : C := ⟨x0, interior_subset (hAC hx0)⟩
  obtain ⟨g, hgc, hg, abw⟩ :=
    c4w e K0 hK0 H0 F (Subset.refl C) z0 hHF rbA
  have aGr : K0.space = F '' C := by
    apply Subset.antisymm
    · intro z hz
      refine ⟨H0.symm ⟨z, hz⟩, (H0.symm ⟨z, hz⟩).property, ?_⟩
      exact (hHF (H0.symm ⟨z, hz⟩)).symm.trans
        (congrArg Subtype.val (H0.apply_symm_apply ⟨z, hz⟩))
    · rintro _ ⟨x, hx, rfl⟩
      rw [← hHF ⟨x, hx⟩]
      exact (H0 ⟨x, hx⟩).property
  have hFmem (x : X) : F x ∈ K0.space ↔ x ∈ C := by
    rw [aGr]
    constructor
    · rintro ⟨y, hy, hyx⟩
      exact aDB y hy x hyx ▸ hy
    · exact fun hx => ⟨x, hx, rfl⟩
  obtain ⟨P0, B0, hP0, hB0, bgh, bQJ⟩ :=
    abn8 he K0 hK0 abw
  have htrace (Z : Set X) : K0.space ∩ (fun z => (g z : X)) ⁻¹' Z = F '' (C ∩ Z) := by
    ext z
    constructor
    · intro hz
      refine ⟨g z, ⟨(g z).property, hz.2⟩, ?_⟩
      have h := congrArg F (hg ⟨z, hz.1⟩)
      exact h.trans ((hHF (H0.symm ⟨z, hz.1⟩)).symm.trans
        (congrArg Subtype.val (H0.apply_symm_apply ⟨z, hz.1⟩)))
    · rintro ⟨x, hx, rfl⟩
      have hxK := (hFmem x).mpr hx.1
      refine ⟨hxK, ?_⟩
      have h := hg (H0 ⟨x, hx.1⟩)
      have hgFx : (g (F x) : X) = x := by
        simpa only [hHF, H0.symm_apply_apply] using h
      change (g (F x) : X) ∈ Z
      rw [hgFx]
      exact hx.2
  have hmarks (i : κ) : ∃ (T : SimplicialComplex ℝ (E i))
      (J : SimplicialComplex ℝ (s → ℝ × V3)),
      T.faces.Finite ∧ T.space = (P i).space ∩ (f i) ⁻¹' C ∧
      fF (F ∘ f i) T.space ∧ J.faces.Finite ∧
      J.space = (F ∘ f i) '' T.space ∧ J.space = F '' (C ∩ (f i '' (P i).space)) := by
    have aae := (hf i).aQN (P i) (hP i) hF
    obtain ⟨T, hT, hTs⟩ := abn9 aae K0 hK0
    have czz : T.space = (P i).space ∩ (f i) ⁻¹' C := by
      rw [hTs]
      ext z
      exact and_congr_right fun _ => hFmem (f i z)
    have bfc : T.space ⊆ (P i).space := czz.subset.trans inter_subset_left
    have hFT := aae.restrict T hT bfc
    obtain ⟨J, hJ, hJs⟩ := hFT.a9z
    refine ⟨T, J, hT, czz, hFT, hJ, hJs, hJs.trans ?_⟩
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [czz] at hy
      exact ⟨f i y, ⟨hy.2, ⟨y, hy.1, rfl⟩⟩, rfl⟩
    · rintro ⟨x, ⟨hxC, y, hy, hyx⟩, hFx⟩
      have hyC : f i y ∈ C := hyx.symm ▸ hxC
      refine ⟨y, czz.symm ▸ ⟨hy, hyC⟩, ?_⟩
      exact (congrArg F hyx).trans hFx
  choose T J hT hTs hFT hJ hJs bQh using hmarks
  let marks : Sum Bool κ → SimplicialComplex ℝ (s → ℝ × V3) :=
    Sum.elim (fun b => if b then B0 else P0) J
  have abob : ∀ i, (marks i).faces.Finite := by
    intro i
    rcases i with b | i
    · cases b <;> assumption
    · exact hJ i
  have aboc : ∀ i, (marks i).space ⊆ K0.space := by
    intro i
    rcases i with b | i
    · cases b
      · change P0.space ⊆ K0.space
        exact bgh.subset.trans inter_subset_left
      · change B0.space ⊆ K0.space
        exact bQJ.subset.trans inter_subset_left
    · change (J i).space ⊆ K0.space
      rw [bQh, aGr]
      exact image_mono inter_subset_left
  obtain ⟨K, M, hK, asp, hM⟩ :=
    K0.b27 hK0 marks abob aboc
  let H : C ≃ₜ K.space := H0.trans (Homeomorph.setCongr asp.aaN.symm)
  refine ⟨s, F, C, K, M, H, g, T, hC, hAC, hCV.trans hVO, hFc, hF,
    aDB, hK, ?_, asp.aaN.trans aGr, ?_, ?_, ?_, ?_, hHF,
    asp.aaN.symm ▸ hgc, ?_, asp.aaN.symm ▸ abw, rbA⟩
  · exact fun i => ⟨(hM i).1, hK.subset (hM i).1, (hM i).2.2⟩
  · exact (hM (.inl false)).2.1.trans (bgh.trans (htrace R))
  · exact (hM (.inl true)).2.1.trans (bQJ.trans (htrace (frontier R)))
  · exact fun i => (hM (.inr i)).2.1.trans (bQh i)
  · exact fun i => ⟨hT i, hTs i, hFT i, (hJs i).symm.trans (hM (.inr i)).2.1.symm⟩
  · exact fun z => hg ⟨z, asp.aaN.subset z.property⟩
end PoincareMT.aY.dO
end
section
open Set
namespace Geometry
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qf E]
theorem fF.aa3b
    {f : ℝ → E} (hf : fF f (Icc (0 : ℝ) 1)) :
    ∃ (K : SimplicialComplex ℝ E) (hzero : f 0 ∈ K.vertices) (hone : f 1 ∈ K.vertices)
      (hm : MapsTo f (Icc (0 : ℝ) 1) K.space),
      K.faces.Finite ∧ K.space = f '' Icc (0 : ℝ) 1 ∧
      (∀ s ∈ K.faces, s.card ≤ 2) ∧
      ∃ w : K.lJ.pZ.Walk ⟨f 0, hzero⟩ ⟨f 1, hone⟩,
        (K.bBq w).Homotopic
          (Path.gTR K.space f hf.continuousOn hm) := by
  classical
  obtain ⟨n, t, ht, ht0, ht1, oA⟩ := hf.mQA
  have u7 (i : Fin (n + 4)) : t i ∈ Icc (0 : ℝ) 1 := by
    constructor
    · rw [← ht0]
      exact ht.monotone (Fin.zero_le i)
    · rw [← ht1]
      exact ht.monotone (Fin.le_last i)
  let P : Finset E := Finset.univ.image (fun i => f (t i))
  have hP : (P : Set E) ⊆ f '' Icc (0 : ℝ) 1 := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact mem_image_of_mem f (u7 i)
  obtain ⟨K, hK, oD, hdim, aeu⟩ := hf.q1t P hP
  have hv (i : Fin (n + 4)) : f (t i) ∈ K.vertices :=
    aeu (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hzero : f 0 ∈ K.vertices := congrArg f ht0 ▸ hv 0
  have hone : f 1 ∈ K.vertices := congrArg f ht1 ▸ hv (Fin.last (n + 3))
  have hm : MapsTo f (Icc (0 : ℝ) 1) K.space := fun x hx =>
    oD.symm.subset (mem_image_of_mem f hx)
  refine ⟨K, hzero, hone, hm, hK, oD, hdim, ?_⟩
  exact K.aa3c hK hdim f hf.continuousOn hm hzero hone
    (n := n + 2) t ht ht0 ht1 hv oA
end Geometry
end
section
open Set Geometry
namespace OpenPartialHomeomorph
variable {M E ι : Type*} [Qd M] [T2Space M]
  [Qk M] [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem q0U
    (e : ι → Qb M E)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz E)
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source)
    {R A : Set M} (hR : IsClosed R) (hA : Qe A) (hAR : A ⊆ R)
    (fq : ∀ x ∈ frontier R,
      ∃ (ell : E →ᴬ[ℝ] ℝ) (v : E) (B : Qb M E),
        ell.contLinear v = 1 ∧ x ∈ B.source ∧ ell (B x) = 0 ∧
        (∀ i, (e i).symm.trans B ∈ jz E) ∧
        ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)) :
    ∃ (s : Finset A) (G : M → (s → ℝ × E) × ℝ) (C : Set M)
      (P Z : SimplicialComplex ℝ ((s → ℝ × E) × ℝ))
      (H : (C ∩ R : Set M) ≃ₜ P.space),
      Qe C ∧ A ⊆ interior C ∧ P.faces.Finite ∧ Z ≤ P ∧
      Qi G ∧
      (∀ i, k7 (G ∘ (e i).symm) (e i).target) ∧
      P.space = G '' (C ∩ R) ∧ Z.space = G '' (C ∩ frontier R) ∧
      (∀ x : (C ∩ R : Set M), (H x : (s → ℝ × E) × ℝ) = G x) ∧
      (∀ x : (C ∩ R : Set M), (H x : (s → ℝ × E) × ℝ) ∈ Z.space ↔
        (x : M) ∈ frontier R) ∧
      ∀ x ∈ C, ∃ (i : ι) (V : Set M) (a : ((s → ℝ × E) × ℝ) →ᴬ[ℝ] E),
        IsOpen V ∧ x ∈ V ∧ V ⊆ (e i).source ∧ EqOn (a ∘ G) (e i) V := by
  classical
  obtain ⟨r, W, hW, hAW, hr, aYp, j8⟩ :=
    q0B e lV hcover hA hAR fq
  obtain ⟨s, G, C, K, H₀, hC, hAC, hCW, hK, hG, anu, hscalar,
      hKG, hHG, abp⟩ :=
    mW4 e lV hcover hr aYp hA hW hAW
  let ell : ((s → ℝ × E) × ℝ) →ᵃ[ℝ] ℝ :=
    (LinearMap.snd ℝ (s → ℝ × E) ℝ).toAffineMap
  have hell (x : M) : ell (G x) = r x := hscalar x
  obtain ⟨P, Z, hP, hZP, hPs, hZs⟩ := K.q07 hK ell
  have hPi : P.space = G '' (C ∩ R) := by
    rw [hPs, hKG]
    ext z
    constructor
    · rintro ⟨⟨x, hxC, rfl⟩, hx⟩
      change 0 ≤ ell (G x) at hx
      rw [hell] at hx
      have hxR : x ∈ R := (j8 x (hCW hxC)).1.mpr hx
      exact ⟨x, ⟨hxC, hxR⟩, rfl⟩
    · rintro ⟨x, ⟨hxC, hxR⟩, rfl⟩
      refine ⟨mem_image_of_mem G hxC, ?_⟩
      change 0 ≤ ell (G x)
      rw [hell]
      exact (j8 x (hCW hxC)).1.mp hxR
  have hZi : Z.space = G '' (C ∩ frontier R) := by
    rw [hZs, hKG]
    ext z
    constructor
    · rintro ⟨⟨x, hxC, rfl⟩, hx⟩
      change ell (G x) = 0 at hx
      rw [hell] at hx
      have hxR : x ∈ frontier R := (j8 x (hCW hxC)).2.1.mpr hx
      exact ⟨x, ⟨hxC, hxR⟩, rfl⟩
    · rintro ⟨x, ⟨hxC, hxR⟩, rfl⟩
      refine ⟨mem_image_of_mem G hxC, ?_⟩
      change ell (G x) = 0
      rw [hell]
      exact (j8 x (hCW hxC)).2.1.mp hxR
  have bqU : InjOn G C := by
    intro x hx y hy hxy
    have he : H₀ ⟨x, hx⟩ = H₀ ⟨y, hy⟩ := Subtype.ext
      ((hHG ⟨x, hx⟩).trans (hxy.trans (hHG ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (H₀.injective he)
  let : CompactSpace (C ∩ R : Set M) := isCompact_iff_compactSpace.mp (hC.inter_right hR)
  let H₁ : (C ∩ R : Set M) ≃ₜ G '' (C ∩ R) := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn G (C ∩ R) (bqU.mono inter_subset_left))
    ((hG.comp continuous_subtype_val).subtype_mk _)
  let H : (C ∩ R : Set M) ≃ₜ P.space := H₁.trans (Homeomorph.setCongr hPi.symm)
  have hH (x : (C ∩ R : Set M)) : (H x : (s → ℝ × E) × ℝ) = G x := rfl
  refine ⟨s, G, C, P, Z, H, hC, hAC, hP, hZP, hG, anu, hPi, hZi,
    hH, ?_, abp⟩
  intro x
  rw [hH, hZi]
  constructor
  · rintro ⟨y, hy, hyx⟩
    exact bqU hy.1 x.property.1 hyx ▸ hy.2
  · exact fun hx => ⟨x, ⟨x.property.1, hx⟩, rfl⟩
end OpenPartialHomeomorph
end
section
open Set
namespace AffineMap
variable {E : Type*} [Qa E] [Qc ℝ E]
theorem abHv (A : E →ᵃ[ℝ] ℝ) {p : E} {d : Set E} {c : ℝ}
    (hpc : A p ≠ c) (hd : ∀ x ∈ d, A x = c) :
    convexJoin ℝ {p} d ∩ {x | A x = c} = d := by
  apply Subset.antisymm
  · rintro x ⟨hx, hAx⟩
    obtain ⟨u, hu, y, hy, hxy⟩ := mem_convexJoin.mp hx
    have hup : u = p := hu
    subst u
    rw [segment_eq_image_lineMap] at hxy
    obtain ⟨r, _, rfl⟩ := hxy
    change A (AffineMap.lineMap p y r) = c at hAx
    rw [A.apply_lineMap, hd y hy, AffineMap.lineMap_apply_ring'] at hAx
    have hmul : (r - 1) * (c - A p) = 0 := by nlinarith
    have hr : r = 1 := sub_eq_zero.mp
      ((mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hpc.symm))
    simpa only [hr, AffineMap.lineMap_apply_one] using hy
  · intro x hx
    exact ⟨mem_convexJoin.mpr ⟨p, mem_singleton p, x, hx, right_mem_segment ℝ p x⟩,
      hd x hx⟩
theorem abHw (A : E →ᵃ[ℝ] ℝ) {p : E} {d : Set E} {c : ℝ}
    (hpc : A p ≠ c) (hd : ∀ x ∈ d, A x = c) (hne : d.Nonempty) :
    convexJoin ℝ {p} d ∩ {x | A x = A p} = {p} := by
  apply Subset.antisymm
  · rintro x ⟨hx, hAx⟩
    obtain ⟨u, hu, y, hy, hxy⟩ := mem_convexJoin.mp hx
    have hup : u = p := hu
    subst u
    rw [segment_eq_image_lineMap] at hxy
    obtain ⟨r, _, rfl⟩ := hxy
    change A (AffineMap.lineMap p y r) = A p at hAx
    rw [A.apply_lineMap, hd y hy, AffineMap.lineMap_apply_ring'] at hAx
    have hmul : r * (c - A p) = 0 := by linarith
    have hr : r = 0 := (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hpc.symm)
    simpa only [hr, AffineMap.lineMap_apply_zero] using (mem_singleton p)
  · intro x hx
    have hxp : x = p := hx
    subst x
    obtain ⟨y, hy⟩ := hne
    exact ⟨mem_convexJoin.mpr ⟨p, mem_singleton p, y, hy, left_mem_segment ℝ p y⟩, rfl⟩
end AffineMap
end
section
open Set aoI
namespace Polygon
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem acPi {ι : Type*}
    [Finite ι] [Nonempty ι] (n : ι → ℕ) (P : ∀ i, Polygon (ℝ × ℝ) (n i + 3))
    (hP : ∀ i, (P i).vH) (hinj : ∀ i, Function.Injective (P i))
    (q : ℝ × ℝ)
    (hinter : Pairwise (fun i j => (P i).boundary ℝ ∩ (P j).boundary ℝ ⊆ {q}))
    (a : (ℝ × ℝ) →ᴬ[ℝ] E) (ha : Function.Injective a) (S : Set E)
    (adi : a ⁻¹' S = ⋃ i, (P i).boundary ℝ) :
    ∃ (i : ι) (e : (a '' closure (P i).inside) ≃ₜ disk),
      c8 (ℝ × ℝ) (a '' closure (P i).inside) (a '' (P i).boundary ℝ) ∧
      e.f8 ∧
      (∀ x : a '' closure (P i).inside,
        (x : E) ∈ a '' (P i).boundary ℝ ↔ (e x : (ℝ × ℝ) × ℝ) ∈ rim) ∧
      (a '' closure (P i).inside) ∩ S = a '' (P i).boundary ℝ ∧
      Disjoint (a '' (P i).inside) S := by
  obtain ⟨i, aj9, nZ, aso⟩ :=
    acQk n P hP hinj q hinter
  obtain ⟨e, he, hb⟩ := (P i).ac1j (hP i) (hinj i) a ha
  refine ⟨i, e, aj9.affine_image a ha.injOn, he, hb, ?_, ?_⟩
  · apply Subset.antisymm
    · rintro _ ⟨⟨x, hx, rfl⟩, hxS⟩
      exact ⟨x, nZ ▸ (show x ∈ closure (P i).inside ∩ ⋃ j, (P j).boundary ℝ from
        ⟨hx, adi ▸ hxS⟩), rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨⟨x, aj9.1 hx, rfl⟩, ?_⟩
      change x ∈ a ⁻¹' S
      rw [adi]
      exact mem_iUnion.mpr ⟨i, hx⟩
  · apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ hxS
    exact Set.disjoint_left.mp aso hx (adi ▸ hxS)
end Polygon
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F]
  [FiniteDimensional ℝ F]
theorem ac0Q
    (K : SimplicialComplex ℝ (E × ℝ)) (hK : K.faces.Finite)
    {Q C : Set E} (hQ : Qe Q) (hC : Qe C)
    (bNr : Convex ℝ Q) (a3t : Convex ℝ C)
    (hQ0 : (0 : E) ∈ interior Q) (hQC : Q ⊆ interior C)
    (oD : K.space = frontier (C ×ˢ Icc (-1 : ℝ) 1))
    {ι : Type*} [Finite ι] (L : ι → E →ₗ[ℝ] ℝ)
    (hL : ∀ i, L i ≠ 0) (hrep : Q = {x | ∀ i, L i x ≤ 1})
    (nl6 : Module.finrank ℝ E = Module.finrank ℝ F) :
    c8 F
      (frontier (C ×ˢ Icc (-1 : ℝ) 1) \ interior Q ×ˢ {1})
      (frontier Q ×ˢ {(1 : ℝ)}) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let S := frontier (C ×ˢ Icc (-1 : ℝ) 1)
  let T := Q ×ˢ Icc (-1 : ℝ) 2
  let U := Q ×ˢ {(1 : ℝ)}
  let V := S \ interior Q ×ˢ {(1 : ℝ)}
  let P := frontier T ∩ {x | 1 ≤ x.2}
  let N := frontier T ∩ {x | x.2 ≤ 1}
  let R := frontier T ∩ {x | x.2 = 1}
  obtain ⟨f, e, hf, he, hef, j4, jG⟩ :=
    K.ac0R hK hQ hC bNr a3t
      hQ0 hQC oD L hL hrep
  have hUs : U ⊆ S := dgS
    (hQC.trans interior_subset)
  have hVs : V ⊆ S := sdiff_subset
  have hclosure : closure (interior Q) = Q :=
    (bNr.closure_interior_eq_closure_of_nonempty_interior ⟨0, hQ0⟩).trans
      hQ.isClosed.closure_eq
  have hUV : U ∪ V = S := by
    have h := kon (U := interior Q) (D := C)
      (by rw [hclosure]; exact hQC.trans interior_subset)
    simpa only [hclosure] using h
  have ac0S : U ∩ V = frontier Q ×ˢ {(1 : ℝ)} := by
    ext x
    constructor
    · intro hx
      exact ⟨⟨subset_closure hx.1.1, fun hi => hx.2.2 ⟨hi, hx.1.2⟩⟩, hx.1.2⟩
    · intro hx
      have hxU : x ∈ U := ⟨hQ.isClosed.frontier_subset hx.1, hx.2⟩
      exact ⟨hxU, hUs hxU, fun hi => hx.1.2 hi.1⟩
  have htarget (x : E × ℝ) (hx : x ∈ S) : f x ∈ frontier T :=
    hef ⟨x, hx⟩ ▸ (e ⟨x, hx⟩).property
  have hfinj : InjOn f S := by
    intro x hx y hy hxy
    have heq : e ⟨x, hx⟩ = e ⟨y, hy⟩ :=
      Subtype.ext ((hef ⟨x, hx⟩).trans (hxy.trans (hef ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (e.injective heq)
  have hfS : f '' S = frontier T := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact htarget x hx
    · intro y hy
      obtain ⟨x, hx⟩ := e.surjective ⟨y, hy⟩
      exact ⟨x, x.property, (hef x).symm.trans (congrArg Subtype.val hx)⟩
  have hfP : MapsTo f U P := fun x hx => ⟨htarget x (hUs hx), j4 hx⟩
  have hfN : MapsTo f V N := fun x hx => ⟨htarget x (hVs hx), jG hx⟩
  let M := LinearMap.i41 L
  let H := Finset.univ.image
    (fun i : ι ⊕ Bool => (M i).toAffineMap - AffineMap.const ℝ (E × ℝ) 1)
  have hTH : T = {x | ∀ A ∈ H, A x ≤ 0} := by
    rw [show T = {x | ∀ i, M i x ≤ 1} from LinearMap.rMM L hrep]
    ext x
    constructor
    · intro hx A hA
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
      change M i x - 1 ≤ 0
      exact sub_nonpos.mpr (hx i)
    · intro hx i
      have h := hx ((M i).toAffineMap - AffineMap.const ℝ (E × ℝ) 1)
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      change M i x - 1 ≤ 0 at h
      exact sub_nonpos.mp h
  have hTc : Qe T := hQ.prod isCompact_Icc
  have bun : Convex ℝ T := bNr.prod (convex_Icc _ _)
  obtain ⟨J, hJ, hJT⟩ := hTc.b3f H hTH
  let A : (E × ℝ) →ᵃ[ℝ] ℝ :=
    (LinearMap.snd ℝ E ℝ).toAffineMap - AffineMap.const ℝ (E × ℝ) 1
  have hdim : Module.finrank ℝ (E × ℝ) = Module.finrank ℝ F + 1 := by
    simp only [Module.finrank_prod, Module.finrank_self, nl6]
  have adH : ∃ w ∈ interior T, A w = 0 := by
    refine ⟨(0, 1), ?_, ?_⟩
    · rw [interior_prod_eq, interior_Icc]
      exact ⟨hQ0, by norm_num, by norm_num⟩
    · change (1 : ℝ) - 1 = 0
      ring
  have hP : c8 F P R := by
    have hneg : ∃ q ∈ interior T, A q < 0 := by
      refine ⟨(0, 0), ?_, ?_⟩
      · rw [interior_prod_eq, interior_Icc]
        exact ⟨hQ0, by norm_num, by norm_num⟩
      · change (0 : ℝ) - 1 < 0
        norm_num
    have h := J.ciR hJ hTc bun hJT A
      hneg adH hdim
    change c8 F (frontier T ∩ {x | 0 ≤ x.2 - 1})
      (frontier T ∩ {x | x.2 - 1 = 0}) at h
    simpa only [sub_nonneg, sub_eq_zero] using h
  have hN : c8 F N R := by
    have hneg : ∃ q ∈ interior T, (-A) q < 0 := by
      refine ⟨(0, 3 / 2), ?_, ?_⟩
      · rw [interior_prod_eq, interior_Icc]
        exact ⟨hQ0, by norm_num, by norm_num⟩
      · change -((3 / 2 : ℝ) - 1) < 0
        norm_num
    have mxF : ∃ w ∈ interior T, (-A) w = 0 := by
      obtain ⟨w, hw, hAw⟩ := adH
      exact ⟨w, hw, by change -A w = 0; rw [hAw, neg_zero]⟩
    have h := J.ciR hJ hTc bun hJT (-A)
      hneg mxF hdim
    change c8 F (frontier T ∩ {x | 0 ≤ -(x.2 - 1)})
      (frontier T ∩ {x | -(x.2 - 1) = 0}) at h
    simpa only [neg_nonneg, sub_nonpos, neg_eq_zero, sub_eq_zero] using h
  have hPN : P ∩ N = R := by
    ext x
    constructor
    · intro hx
      exact ⟨hx.1.1, le_antisymm hx.2.2 hx.1.2⟩
    · intro hx
      exact ⟨⟨hx.1, hx.2.ge⟩, ⟨hx.1, hx.2.le⟩⟩
  have ac0T : closure (P \ N) = P := by
    have hdiff : P \ N = P \ R := by
      rw [← hPN]
      ext x
      simp only [mem_sdiff, mem_inter_iff]
      tauto
    rw [hdiff]
    exact hP.closure_sdiff
  have ac0U : closure (N \ P) = N := by
    have hdiff : N \ P = N \ R := by
      rw [← hPN]
      ext x
      simp only [mem_sdiff, mem_inter_iff]
      tauto
    rw [hdiff]
    exact hN.closure_sdiff
  have hfU : f '' U = P := (hQ.prod isCompact_singleton).rLG
    (hf.continuousOn.mono hUs) (by rw [hUV, hfS]; exact inter_subset_left)
    hfP hfN ac0T
  have hfV : f '' V = N := (acT0 hC isOpen_interior
    (interior_subset.trans hQC)).rLG
      (hf.continuousOn.mono hVs)
      (by rw [union_comm V U, hUV, hfS]; exact inter_subset_left)
      hfN hfP ac0U
  have ac0V : S ∩ f ⁻¹' P = U := by
    rw [← hfU, inter_comm]
    exact hfinj.preimage_image_inter hUs
  have rMN : S ∩ f ⁻¹' N = V := by
    rw [← hfV, inter_comm]
    exact hfinj.preimage_image_inter hVs
  have ac0W : S ∩ f ⁻¹' R = frontier Q ×ˢ {(1 : ℝ)} := by
    rw [← ac0S, ← ac0V, ← rMN, ← hPN]
    ext x
    simp only [mem_inter_iff, mem_preimage]
    tauto
  have h := he.dHT hN (show N ⊆ frontier T from inter_subset_left) hef
  change c8 F (S ∩ f ⁻¹' N) (S ∩ f ⁻¹' R) at h
  rwa [rMN, ac0W] at h
end Geometry.SimplicialComplex
end
section
open Set AffineMap alF
namespace ContinuousAffineEquiv
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem ac1L
    (f : ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E) (A : E →ₗ[ℝ] ℝ)
    {a b : E} (hab : a ≠ b) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hf0 : f 0 = lineMap a b t) {r : ℝ} (hr : 0 < r)
    (yI : ∀ x ∈ box r, f x ∈ lineMap a b '' Icc t 1 →
      x.1.1 = 0 ∧ x.2 = 0 ∧ 0 ≤ x.1.2)
    (ju : ∀ x, A (f x) = x.1.1) {σ : ℝ}
    (kH : (a = 0 ∧ 0 < σ) ∨ (b = 0 ∧ σ < 0)) :
    ∃ (k : ℝ) (e : E ≃L[ℝ] ((ℝ × ℝ) × ℝ)),
      k = σ / (-(f.symm 0).1.2) ∧ 0 < k ∧
      e (lineMap a b t) = ((0, σ), 0) ∧
      (∀ x : (ℝ × ℝ) × ℝ,
        e (f x) = ((x.1.1, k * (x.1.2 - (f.symm 0).1.2)), x.2)) ∧
      (∀ x : E, (e x).1.1 = A x) ∧
      ∀ t z : ℝ, e (f ((t, 0), z)) = ((t, σ), z) := by
  obtain ⟨_, ac1M, _, ac1N, ac1O, ac1P, _⟩ :=
    f.ac1H hab ht hf0 hr yI
  have cMO : (f.symm 0).2 = 0 := by
    rcases kH with ⟨ha, _⟩ | ⟨hb, _⟩
    · simpa only [ha] using ac1M
    · simpa only [hb] using ac1N
  have hsign : ((f.symm 0).1.2 < 0 ∧ 0 < σ) ∨
      (0 < (f.symm 0).1.2 ∧ σ < 0) := by
    rcases kH with ⟨ha, hσ⟩ | ⟨hb, hσ⟩
    · exact Or.inl ⟨by simpa only [ha] using ac1O, hσ⟩
    · exact Or.inr ⟨by simpa only [hb] using ac1P, hσ⟩
  have hs : (f.symm 0).1.2 ≠ 0 := by
    rcases hsign with ⟨h, _⟩ | ⟨h, _⟩
    · exact h.ne
    · exact h.ne'
  have hσ : σ ≠ 0 := by
    rcases hsign with ⟨_, h⟩ | ⟨_, h⟩
    · exact h.ne'
    · exact h.ne
  have hquot : 0 < σ / (-(f.symm 0).1.2) := by
    rcases hsign with ⟨hsign, nmd⟩ | ⟨hsign, nmd⟩
    · exact div_pos nmd (neg_pos.mpr hsign)
    · exact div_pos_of_neg_of_neg nmd (neg_lt_zero.mpr hsign)
  have j8 : lineMap a b t ≠ 0 := by
    intro h
    have hzero : f.symm (lineMap a b t) = 0 := by
      rw [← hf0, f.symm_apply_apply]
    rw [h] at hzero
    exact hs (congrArg (fun x : (ℝ × ℝ) × ℝ => x.1.2) hzero)
  obtain ⟨k, e, hk, _, hp, oA, a5D, ahi⟩ :=
    f.ac1Q A hf0 j8 ju cMO hσ
  refine ⟨k, e, hk, ?_, hp, oA, a5D, ahi⟩
  rw [hk]
  exact hquot
end ContinuousAffineEquiv
namespace Polygon
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}
theorem ac0Z
    (P : Polygon E (n + 3)) (hinj : Function.Injective P)
    (t : Fin (n + 3) → ℝ) (ht : ∀ i, t i ∈ Ioo (0 : ℝ) 1)
    (i : Fin (n + 3)) (f : ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E)
    (hf0 : f 0 = P.atc t i) {r : ℝ} (hr : 0 < r)
    (afn : ∀ x ∈ box r, f x ∈ P.aT2 t i ↔
      x.1.1 = 0 ∧ x.2 = 0 ∧ 0 ≤ x.1.2)
    (A : E →ₗ[ℝ] ℝ) (ju : ∀ x, A (f x) = x.1.1) {σ : ℝ}
    (kH : (P i = 0 ∧ 0 < σ) ∨ (P (finRotate (n + 3) i) = 0 ∧ σ < 0)) :
    ∃ (k : ℝ) (e : E ≃L[ℝ] ((ℝ × ℝ) × ℝ)),
      k = σ / (-(f.symm 0).1.2) ∧ 0 < k ∧
      e (P.atc t i) = ((0, σ), 0) ∧
      (∀ x : (ℝ × ℝ) × ℝ,
        e (f x) = ((x.1.1, k * (x.1.2 - (f.symm 0).1.2)), x.2)) ∧
      (∀ x : E, (e x).1.1 = A x) ∧
      ∀ t z : ℝ, e (f ((t, 0), z)) = ((t, σ), z) := by
  apply f.ac1L A
    (P.c6i hinj i) (ht i) hf0 hr ?_ ju kH
  intro x hx htail
  exact (afn x hx).mp (Or.inl htail)
end Polygon
end
section
open Set Geometry
namespace aoI
private theorem nl1 {m₁ m₂ c : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hc : c ∈ Ioo 0 (min m₁ m₂)) :
    ∃ p ∈ interior base, m₁ * p.1 + m₂ * p.2 = c := by
  let x := c / (m₁ + m₂)
  have hs : 0 < m₁ + m₂ := add_pos hm₁ hm₂
  have hx : 0 < x := div_pos hc.1 hs
  have hsum : x + x < 1 := by
    dsimp [x]
    rw [← add_div, div_lt_one hs]
    have hcm₁ := hc.2.trans_le (min_le_left _ _)
    have hcm₂ := hc.2.trans_le (min_le_right _ _)
    linarith
  refine ⟨(x, x), ?_, ?_⟩
  · rw [njJ]
    change 0 < min x (min x (1 - x - x))
    exact lt_min hx (lt_min hx (by linarith))
  · change m₁ * x + m₂ * x = c
    dsimp [x]
    field_simp [hs.ne']
theorem acYY {m₁ m₂ c : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hc : c ∈ Ioo 0 (min m₁ m₂)) :
    c8 ℝ (frontier base ∩ {p | m₁ * p.1 + m₂ * p.2 ≤ c})
      (frontier base ∩ {p | m₁ * p.1 + m₂ * p.2 = c}) ∧
    c8 ℝ (frontier base ∩ {p | c ≤ m₁ * p.1 + m₂ * p.2})
      (frontier base ∩ {p | m₁ * p.1 + m₂ * p.2 = c}) := by
  obtain ⟨p, hp, hpc⟩ := nl1 hm₁ hm₂ hc
  obtain ⟨l, hl, hlc⟩ := nl1 hm₁ hm₂
    (show c / 2 ∈ Ioo 0 (min m₁ m₂) from
      ⟨half_pos hc.1, (half_lt_self hc.1).trans hc.2⟩)
  obtain ⟨u, hu, huc⟩ := nl1 hm₁ hm₂
    (show (c + min m₁ m₂) / 2 ∈ Ioo 0 (min m₁ m₂) from
      ⟨half_pos (add_pos hc.1 (lt_min hm₁ hm₂)), by linarith [hc.2]⟩)
  let L := m₁ • LinearMap.fst ℝ ℝ ℝ + m₂ • LinearMap.snd ℝ ℝ ℝ
  let A : (ℝ × ℝ) →ᵃ[ℝ] ℝ := L.toAffineMap - AffineMap.const ℝ (ℝ × ℝ) c
  have hAp : A p = 0 := sub_eq_zero.mpr hpc
  have hAl : A l < 0 := by change m₁ * l.1 + m₂ * l.2 - c < 0; rw [hlc]; linarith [hc.1]
  have hAu : 0 < A u := by
    change 0 < m₁ * u.1 + m₂ * u.2 - c
    rw [huc]
    linarith [hc.2]
  have hcopy := bNf
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, oD, _⟩, _⟩, _⟩ := hcopy
  have hcv : Convex ℝ base := by rw [bD3]; exact convex_convexHull ℝ _
  have tW := K.ciR (F := ℝ) hK
    d0X hcv oD A ⟨l, hl, hAl⟩ ⟨p, hp, hAp⟩ (by simp)
  have nW := K.ciR (F := ℝ) hK
    d0X hcv oD (-A) ⟨u, hu, neg_neg_of_pos hAu⟩
      ⟨p, hp, by change -A p = 0; rw [hAp, neg_zero]⟩ (by simp)
  have acYZ : {p | 0 ≤ (-A) p} = {p | m₁ * p.1 + m₂ * p.2 ≤ c} := by
    ext p
    change 0 ≤ -(m₁ * p.1 + m₂ * p.2 - c) ↔ m₁ * p.1 + m₂ * p.2 ≤ c
    constructor <;> intro h <;> linarith
  have acY0 : {p | 0 ≤ A p} = {p | c ≤ m₁ * p.1 + m₂ * p.2} := by
    ext p
    change 0 ≤ m₁ * p.1 + m₂ * p.2 - c ↔ c ≤ m₁ * p.1 + m₂ * p.2
    exact sub_nonneg
  have rMi : {p | A p = 0} = {p | m₁ * p.1 + m₂ * p.2 = c} := by
    ext p
    change m₁ * p.1 + m₂ * p.2 - c = 0 ↔ m₁ * p.1 + m₂ * p.2 = c
    exact sub_eq_zero
  have acY1 : {p | (-A) p = 0} = {p | A p = 0} := by
    ext p
    exact neg_eq_zero
  rw [acYZ, acY1, rMi] at nW
  rw [acY0, rMi] at tW
  exact ⟨nW, tW⟩
theorem acY2 {f : (ℝ × ℝ) → ℝ}
    (hf : fF f (frontier base)) (hzero : f (0, 0) = 0)
    (hpos : ∀ p ∈ frontier base, p ≠ (0, 0) → 0 < f p) :
    ∃ η : ℝ, 0 < η ∧ ∀ c ∈ Ioo 0 η,
      c8 ℝ (frontier base ∩ {p | f p ≤ c})
        (frontier base ∩ {p | f p = c}) ∧
      c8 ℝ (frontier base ∩ {p | c ≤ f p})
        (frontier base ∩ {p | f p = c}) := by
  obtain ⟨m₁, m₂, η, hm₁, hm₂, hη, gnJ, hcmp⟩ :=
    acRU hf hzero hpos
  refine ⟨η, hη, fun c hc => ?_⟩
  have hsub : frontier base ∩ {p | f p ≤ c} =
      frontier base ∩ {p | m₁ * p.1 + m₂ * p.2 ≤ c} := by
    ext p
    by_cases hp : p ∈ frontier base
    · simp only [mem_inter_iff, mem_ofPred_eq, hp, true_and]
      exact (hcmp c ⟨hc.1.le, hc.2.le⟩ p hp).1
    · simp only [mem_inter_iff, hp, false_and]
  have oW : frontier base ∩ {p | f p = c} =
      frontier base ∩ {p | m₁ * p.1 + m₂ * p.2 = c} := by
    ext p
    by_cases hp : p ∈ frontier base
    · simp only [mem_inter_iff, mem_ofPred_eq, hp, true_and]
      exact (hcmp c ⟨hc.1.le, hc.2.le⟩ p hp).2.1
    · simp only [mem_inter_iff, hp, false_and]
  have ceK : frontier base ∩ {p | c ≤ f p} =
      frontier base ∩ {p | c ≤ m₁ * p.1 + m₂ * p.2} := by
    ext p
    by_cases hp : p ∈ frontier base
    · simp only [mem_inter_iff, mem_ofPred_eq, hp, true_and]
      exact (hcmp c ⟨hc.1.le, hc.2.le⟩ p hp).2.2
    · simp only [mem_inter_iff, hp, false_and]
  rw [hsub, oW, ceK]
  exact acYY hm₁ hm₂ ⟨hc.1, hc.2.trans gnJ⟩
end aoI
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [Qf E] (K : SimplicialComplex ℝ E) [Fintype K.faces]
theorem gWx
    {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    (hst : s ⊆ t) (hne : s ≠ t) :
    t.centroid ℝ id ∈ ((K.m6 s).link (s.centroid ℝ id)).space := by
  classical
  let N := K.m6 s
  have htN : t.centroid ℝ id ∈ N.vertices := by
    refine ⟨(K.cEE _).mpr ⟨t, ht, rfl⟩, ?_⟩
    intro x hx
    exact ⟨t, ht, hst, (Finset.mem_singleton.mp hx).symm⟩
  have bcP : {t.centroid ℝ id} ∈ (N.jZ (s.centroid ℝ id)).faces :=
    (K.bpt hs).symm ▸ htN
  apply (N.link (s.centroid ℝ id)).vertices_subset_space
  refine ⟨htN, ?_, bcP.2⟩
  intro he
  have heq : (⟨s, hs⟩ : K.faces) = ⟨t, ht⟩ :=
    K.aGt (Finset.mem_singleton.mp he)
  exact hne (congrArg Subtype.val heq)
omit [Qf E] [Fintype K.faces] in
theorem mP1
    [Finite K.faces]
    (L M : SimplicialComplex ℝ E) [Fintype L.faces] [Fintype M.faces]
    (hL : L ≤ K) (hM : M ≤ K) {s : Finset E}
    (hsL : s ∈ L.faces) (hsM : s ∈ M.faces)
    (agh : ∀ t ∈ L.faces, t ∈ M.faces → s ⊆ t → t = s) :
    (L.m6 s).space ∩ (M.m6 s).space =
      {s.centroid ℝ id} := by
  classical
  let : Fintype K.faces := Fintype.ofFinite K.faces
  apply Subset.antisymm
  · intro x hx
    obtain ⟨a, haL, haM, hxa⟩ := K.aaB.gU6
      (L.m6 s) (M.m6 s)
      ((K.bG0 L hL s).trans
        (K.bbp s))
      ((K.bG0 M hM s).trans
        (K.bbp s)) hx
    have am4 : (a : Set E) ⊆ {s.centroid ℝ id} := by
      intro y hy
      obtain ⟨t, ht, hst, hty⟩ := haL.2 y hy
      obtain ⟨u, hu, _, huy⟩ := haM.2 y hy
      have he : (⟨t, hL ht⟩ : K.faces) = ⟨u, hM hu⟩ :=
        K.aGt (hty.trans huy.symm)
      have htu : t = u := congrArg Subtype.val he
      have hts : t = s := agh t ht (htu.symm ▸ hu) hst
      exact hty.symm.trans (congrArg (fun v : Finset E => v.centroid ℝ id) hts)
    simpa only [convexHull_singleton] using convexHull_mono am4 hxa
  · rintro x rfl
    exact ⟨(L.m6 s).vertices_subset_space
      (L.blJ hsL),
      (M.m6 s).vertices_subset_space
        (M.blJ hsM)⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Set
variable {X : Type*} [Qa X] [Qc ℝ X]
  [FiniteDimensional ℝ X]
theorem c8.acSt
    {s C b d e q : Set X}
    (hs : c8 ((ℝ × ℝ) × ℝ) s (b ∪ d))
    (hC : c8 ((ℝ × ℝ) × ℝ) C (b ∪ e))
    (hb : c8 (ℝ × ℝ) b q)
    (hd : c8 (ℝ × ℝ) d q)
    (he : c8 (ℝ × ℝ) e q)
    (hbd : b ∩ d = q) (hbe : b ∩ e = q) (hsC : s ∩ C = b) :
    ∃ H : (s ∪ C : Set X) ≃ₜ C, H.f8 ∧
      (∀ x : e, (H ⟨x, Or.inr (hC.1 (Or.inr x.property))⟩ : X) = x) ∧
      (∀ x : (s ∪ C : Set X), (x : X) ∈ d ↔ (H x : X) ∈ b) ∧
      ∀ x : (s ∪ C : Set X), (x : X) ∈ e ↔ (H x : X) ∈ e := by
  have hs' : c8 ((ℝ × ℝ) × ℝ) s (d ∪ b) := by
    simpa only [union_comm] using hs
  have hC' : c8 ((ℝ × ℝ) × ℝ) C (e ∪ b) := by
    simpa only [union_comm] using hC
  have hdb : d ∩ b = q := (inter_comm _ _).trans hbd
  have heb : e ∩ b = q := (inter_comm _ _).trans hbe
  have hde : d ∩ e = q := by
    apply Subset.antisymm
    · intro x hx
      have hxb : x ∈ b := hsC.subset
        ⟨hs.1 (Or.inr hx.1), hC.1 (Or.inr hx.2)⟩
      exact hbd.subset ⟨hxb, hx.1⟩
    · exact subset_inter hd.1 he.1
  have hunion := hs'.gbU hC' hd he hb hdb heb hsC
  have bjN := he
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKe, _⟩, _⟩, _⟩ := bjN
  have hid : (Homeomorph.refl e).f8 :=
    ⟨id, ⟨K, hK, hKe, K.wY (ContinuousAffineMap.id ℝ X)⟩,
      fun _ => rfl⟩
  obtain ⟨H, hH, hHe, hHd, aYL⟩ := hunion.c42
    hC hd hb hde hbe (Homeomorph.refl e) hid (fun _ => Iff.rfl)
  exact ⟨H, hH, fun x => congrArg Subtype.val (hHe x), hHd, aYL⟩
end Set
end
section
open Set Geometry
namespace AffineMap
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem acTg (A : E →ᵃ[ℝ] ℝ) {s : Finset E}
    (hi : Qo ℝ ((↑) : s → E)) (hs : s.card = 3) {α β : ℝ}
    (hαβ : α < β) (hreg : ∀ z ∈ s, A z < α ∨ β < A z)
    (nZ : (convexHull ℝ (s : Set E) ∩ {x | A x ∈ Icc α β}).Nonempty) :
    ∃ H : ((convexHull ℝ (s : Set E) ∩ {x | A x = α}) ×ˢ Icc α β : Set (E × ℝ)) ≃ₜ
        (convexHull ℝ (s : Set E) ∩ {x | A x ∈ Icc α β} : Set E),
      H.f8 ∧
      (∀ p, A (H p) = (p : E × ℝ).2) ∧
      (∀ (x : E) (hx : x ∈ convexHull ℝ (s : Set E) ∩ {x | A x = α}),
        (H ⟨(x, α), ⟨hx, ⟨le_rfl, hαβ.le⟩⟩⟩ : E) = x) ∧
      ∀ (e : Finset E), e.card = 2 → e ⊆ s →
        ∀ p : ((convexHull ℝ (s : Set E) ∩ {x | A x = α}) ×ˢ Icc α β : Set (E × ℝ)),
          (p : E × ℝ).1 ∈ convexHull ℝ (e : Set E) ↔
            (H p : E) ∈ convexHull ℝ (e : Set E) := by
  classical
  obtain ⟨v, u, w, ae0, hvu, hvw, huw, kH⟩ := A.acTm hs hreg nZ
  have hvec : Function.Injective ![v, u, w] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hrange : range ![v, u, w] ⊆ (s : Set E) := by
    rintro z ⟨i, rfl⟩
    rw [ae0]
    fin_cases i <;> simp
  have hind : Qo ℝ ![v, u, w] := (hi.mono hrange).of_set_of_injective hvec
  obtain ⟨adi, hlocal⟩ := A.acTn hind hαβ kH
  rw [← adi] at hlocal
  subst s
  have hset : (({v, u, w} : Finset E) : Set E) = {v, u, w} := by simp
  rw [hset]
  exact hlocal
end AffineMap
end
section
open Set alF
namespace Homeomorph
variable {E ι : Type*} [Qd E]
theorem abEZ
    (F : ι → ((ℝ × ℝ) × ℝ) → E) {B S : Set E} {r : ℝ}
    (e : (B ×ˢ base r : Set (E × (ℝ × ℝ))) ≃ₜ (⋃ i, F i '' box r))
    (yQ : ∀ (i : ι) (x : box r),
      (e.symm ⟨F i x, mem_iUnion.mpr ⟨i, mem_image_of_mem (F i) x.property⟩⟩ :
        E × (ℝ × ℝ)) =
          (F i ((0, (x : (ℝ × ℝ) × ℝ).1.2), 0),
            ((x : (ℝ × ℝ) × ℝ).1.1, (x : (ℝ × ℝ) × ℝ).2)))
    (A : E → ℝ) (c : ℝ)
    (ju : ∀ i x, x ∈ box r → A (F i x) = c + x.1.1)
    (awY : ∀ i x, x ∈ box r → (F i x ∈ S ↔ x.2 = 0)) :
    (∀ p, A (e p) = c + (p : E × (ℝ × ℝ)).2.1) ∧
    (∀ p, (e p : E) ∈ S ↔ (p : E × (ℝ × ℝ)).2.2 = 0) ∧
    ∀ p : (B ×ˢ base r : Set (E × (ℝ × ℝ))),
      (p : E × (ℝ × ℝ)).2 = 0 → (e p : E) = (p : E × (ℝ × ℝ)).1 := by
  have fzp (p : (B ×ˢ base r : Set (E × (ℝ × ℝ)))) :
      ∃ (i : ι) (x : box r), (e p : E) = F i x ∧
        (p : E × (ℝ × ℝ)) =
          (F i ((0, (x : (ℝ × ℝ) × ℝ).1.2), 0),
            ((x : (ℝ × ℝ) × ℝ).1.1, (x : (ℝ × ℝ) × ℝ).2)) := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (e p).property
    obtain ⟨x, hx, hxe⟩ := hi
    have hpoint :
        (⟨F i x, mem_iUnion.mpr ⟨i, mem_image_of_mem (F i) hx⟩⟩ : ⋃ j, F j '' box r) =
          e p := Subtype.ext hxe
    have h := yQ i ⟨x, hx⟩
    rw [hpoint, e.symm_apply_apply] at h
    exact ⟨i, ⟨x, hx⟩, hxe.symm, h⟩
  refine ⟨?_, ?_, ?_⟩
  · intro p
    obtain ⟨i, x, hvalue, aae⟩ := fzp p
    have hu : (p : E × (ℝ × ℝ)).2.1 = (x : (ℝ × ℝ) × ℝ).1.1 :=
      congrArg (fun q : E × (ℝ × ℝ) => q.2.1) aae
    rw [hvalue, ju i x x.property, hu]
  · intro p
    obtain ⟨i, x, hvalue, aae⟩ := fzp p
    have hz : (p : E × (ℝ × ℝ)).2.2 = (x : (ℝ × ℝ) × ℝ).2 :=
      congrArg (fun q : E × (ℝ × ℝ) => q.2.2) aae
    rw [hvalue, awY i x x.property, hz]
  · intro p hzero
    obtain ⟨i, x, hvalue, aae⟩ := fzp p
    have hu : (x : (ℝ × ℝ) × ℝ).1.1 = 0 :=
      (congrArg (fun q : E × (ℝ × ℝ) => q.2.1) aae).symm.trans
        (congrArg Prod.fst hzero)
    have hz : (x : (ℝ × ℝ) × ℝ).2 = 0 :=
      (congrArg (fun q : E × (ℝ × ℝ) => q.2.2) aae).symm.trans
        (congrArg Prod.snd hzero)
    have lP : (p : E × (ℝ × ℝ)).1 = F i ((0, (x : (ℝ × ℝ) × ℝ).1.2), 0) :=
      congrArg Prod.fst aae
    rw [hvalue, lP]
    exact congrArg (F i) (Prod.ext (Prod.ext hu rfl) hz)
end Homeomorph
end
section
open Set Geometry aoI
namespace Set
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem c8.acPo {d b : Set E}
    (hd : c8 (ℝ × ℝ) d b) :
    ∃ r : E → ℝ, fF r d ∧
      (∀ x ∈ d, 0 ≤ r x ∧ (r x = 0 ↔ x ∈ b)) ∧
      (∃ p ∈ d \ b, r p = 1 / 3 ∧
        ∀ x ∈ d, r x ≤ 1 / 3 ∧ (r x = 1 / 3 ↔ x = p)) ∧
      ∀ t : ℝ, 0 ≤ t → t < 1 / 3 →
        c8 (ℝ × ℝ) (d ∩ {x | t ≤ r x}) (d ∩ {x | r x = t}) := by
  classical
  obtain ⟨e, he, heb⟩ := hd.buh bNf
  obtain ⟨g, hg, heval⟩ := he
  have hmap : MapsTo g d base := by
    intro x hx
    rw [← heval ⟨x, hx⟩]
    exact (e ⟨x, hx⟩).property
  let r : E → ℝ := avx ∘ g
  have hr : fF r d := i35.comp hg hmap
  have hzero (x : E) (hx : x ∈ d) : r x = 0 ↔ x ∈ b := by
    have hb := heb ⟨x, hx⟩
    rw [heval, cVA] at hb
    exact hb.symm
  have hcenter : ((1 / 3, 1 / 3) : ℝ × ℝ) ∈ base :=
    (b76 _).mp (by norm_num [avx])
  let p : d := e.symm ⟨(1 / 3, 1 / 3), hcenter⟩
  have hp : r p = 1 / 3 := by
    change avx (g p) = 1 / 3
    rw [← heval p]
    change avx (e (e.symm ⟨(1 / 3, 1 / 3), hcenter⟩)) = 1 / 3
    rw [e.apply_symm_apply]
    norm_num [avx]
  refine ⟨r, hr, fun x hx => ⟨(b76 _).mpr (hmap hx), hzero x hx⟩,
    ⟨p, ⟨p.property, ?_⟩, hp, fun x hx => ⟨rI4 _, ?_⟩⟩, ?_⟩
  · intro hb
    have hz := (hzero p p.property).mpr hb
    linarith
  · constructor
    · intro hmax
      have heq : e ⟨x, hx⟩ = ⟨(1 / 3, 1 / 3), hcenter⟩ := by
        apply Subtype.ext
        rw [heval]
        exact (rI5 _).mp hmax
      exact congrArg Subtype.val (e.injective (heq.trans (e.apply_symm_apply _).symm))
    · rintro rfl
      exact hp
  · intro t ht htmax
    exact (show e.f8 from ⟨g, hg, heval⟩).dHT
      (acQc htmax) (acQd ht) heval
end Set
end
section
open Set Geometry
namespace Geometry
theorem e5.congr
    {E F M ι : Type*} [Qa E] [Qc ℝ E]
    [Qa F] [Qc ℝ F] [Qd M]
    {e : ι → Qb M F} {f g : E → M} {S : Set E}
    (hf : e5 e f S) (hfg : EqOn f g S) :
    e5 e g S := by
  refine ⟨hf.continuousOn.congr hfg.symm, ?_⟩
  intro x
  obtain ⟨i, J, V, hJ, hJS, hV, hxV, hVJ, hfJ, aae⟩ := hf.coordinates x
  refine ⟨i, J, V, hJ, hJS, hV, hxV, hVJ, ?_, ?_⟩
  · intro y hy
    rw [← hfg (hJS hy)]
    exact hfJ hy
  · exact aae.congr (fun y hy => congrArg (e i) (hfg (hJS hy)))
end Geometry
namespace OpenPartialHomeomorph
end OpenPartialHomeomorph
end
section
open Set
namespace Set
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem acKC
    {s₀ s₁ T₀ T₁ : Set E} (hs₀ : IsClosed s₀) (hs₁ : IsClosed s₁)
    (A : E →ᵃ[ℝ] ℝ) (j8 : s₀ ∩ s₁ ⊆ {x | A x = 0})
    (m : ℝ → ℕ) (n : ∀ c, Fin (m c) → ℕ)
    (P : ∀ c i, Polygon E (n c i + 3)) (r : ℝ → Set E)
    (hP : ∀ c i, Function.Injective (P c i) ∧ (P c i).vH)
    (hr : ∀ c, (r c).Subsingleton)
    (hcover : ∀ c, (s₀ ∪ s₁) ∩ {x | A x = c} = r c ∪ ⋃ i, (P c i).boundary ℝ)
    (hpair : ∀ c, Pairwise (fun i j => (P c i).boundary ℝ ∩ (P c j).boundary ℝ ⊆ r c))
    (hfinite : (Function.support
      (fun c => aJW (fun i => (P c i).boundary ℝ))).Finite)
    (ao2 : ∀ c : ℝ, c ≠ 0 →
      (aP9 (T₀ ∩ {x | A x = c}) 0 ∧
        aP9 (T₁ ∩ {x | A x = c}) 0) ∨
      ((∃ F : (s₀ ∩ {x | A x = c} : Set E) ≃ₜ (T₀ ∩ {x | A x = c} : Set E),
        F.f8) ∧
       (∃ F : (s₁ ∩ {x | A x = c} : Set E) ≃ₜ (T₁ ∩ {x | A x = c} : Set E),
        F.f8)))
    (a₀ a₁ : ℕ) (cAQ : aP9 (T₀ ∩ {x | A x = 0}) a₀)
    (bIb : aP9 (T₁ ∩ {x | A x = 0}) a₁)
    (hzero : a₀ + a₁ < aJW (fun i => (P 0 i).boundary ℝ)) :
    ∃ a b : ℝ → ℕ,
      (∀ c, aP9 (T₀ ∩ {x | A x = c}) (a c)) ∧
      (∀ c, aP9 (T₁ ∩ {x | A x = c}) (b c)) ∧
      ∃ ha : (Function.support a).Finite, ∃ hb : (Function.support b).Finite,
        (∑ c ∈ ha.toFinset, a c) + (∑ c ∈ hb.toFinset, b c) <
            ∑ c ∈ hfinite.toFinset, aJW (fun i => (P c i).boundary ℝ) ∧
          (∑ c ∈ ha.toFinset, a c) <
            ∑ c ∈ hfinite.toFinset, aJW (fun i => (P c i).boundary ℝ) ∧
          (∑ c ∈ hb.toFinset, b c) <
            ∑ c ∈ hfinite.toFinset, aJW (fun i => (P c i).boundary ℝ) ∧
          a 0 = a₀ ∧ b 0 = a₁ ∧
          ∀ c, a c + b c ≤ aJW (fun i => (P c i).boundary ℝ) := by
  classical
  have hex (c : ℝ) : ∃ a b : ℕ,
      aP9 (T₀ ∩ {x | A x = c}) a ∧
      aP9 (T₁ ∩ {x | A x = c}) b ∧
      a + b ≤ aJW (fun i => (P c i).boundary ℝ) ∧
      (c = 0 → a + b < aJW (fun i => (P c i).boundary ℝ)) ∧
      (c = 0 → a = a₀ ∧ b = a₁) := by
    by_cases hc : c = 0
    · subst c
      exact ⟨a₀, a₁, cAQ, bIb, hzero.le, fun _ => hzero, fun _ => ⟨rfl, rfl⟩⟩
    · rcases ao2 c hc with l7 | mK
      · exact ⟨0, 0, l7.1, l7.2, Nat.zero_le _,
          fun h => (hc h).elim, fun h => (hc h).elim⟩
      · obtain ⟨⟨e₀, he₀⟩, ⟨e₁, he₁⟩⟩ := mK
        obtain ⟨I, f₀, f₁, N₀, Q₀, N₁, Q₁, _, _, hQ₀, hQ₁,
            a5N, a8F, djI, i3U, hbound⟩ :=
          Polygon.acKD (n c) (P c)
            (fun i => (hP c i).2) (fun i => (hP c i).1)
            hs₀ hs₁ A j8 hc (hcover c) (hpair c) e₀ he₀ e₁ he₁
        refine ⟨aJW (fun i => (Q₀ i).boundary ℝ),
          aJW (fun i => (Q₁ i).boundary ℝ), ?_, ?_, hbound,
          (fun h => (hc h).elim), (fun h => (hc h).elim)⟩
        · exact i3V N₀ Q₀
            (fun i => ⟨(hQ₀ i).1, (hQ₀ i).2.1⟩)
            (((hr c).anti (inter_subset_left : r c ∩ s₀ ⊆ r c)).image f₀) a5N djI
        · exact i3V N₁ Q₁
            (fun i => ⟨(hQ₁ i).1, (hQ₁ i).2.1⟩)
            (((hr c).anti (inter_subset_left : r c ∩ s₁ ⊆ r c)).image f₁) a8F i3U
  choose a b ha hb hbound hstrict rGR using hex
  obtain ⟨hfa, hfb, hsum, hsum₀, hsum₁⟩ := Nat.acKE
    (fun c => aJW (fun i => (P c i).boundary ℝ)) a b hfinite
    hbound 0 (hstrict 0 rfl)
  exact ⟨a, b, ha, hb, hfa, hfb, hsum, hsum₀, hsum₁,
    (rGR 0 rfl).1, (rGR 0 rfl).2, hbound⟩
end Set
end
section
open Set
namespace Geometry
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem aml.rGp
    {S s s' b d : Set E} {A : E →ᵃ[ℝ] ℝ} {q : E} {β : ℝ}
    (M : aml S A q β)
    (hs : IsClosed s) (hs' : IsClosed s') (hunion : s ∪ s' = S)
    (hinter : s ∩ s' ⊆ b) (hqs : q ∈ s)
    (N Ks : SimplicialComplex ℝ E) (hN : N.faces.Finite)
    (hKs : Ks.faces.Finite) (blV : Ks.space = s)
    (hB : S ∩ {x | A x = 0} = b ∪ N.space) (ayF : b ∩ N.space ⊆ {q})
    (abZ : ∀ p : {p : E × ℝ | p.1 ∈ S ∩ {x | A x = 0} ∧
        p.2 ∈ Icc 0 (M.upper p.1)},
      (p : E × ℝ).1 ∈ b → ((M.chart p : E) ∈ s ↔ (p : E × ℝ).2 = 0))
    (hd : d ⊆ {x | A x = 0}) (H : E ≃ₜ E)
    (aRe : ∀ x, A (H x) ≤ A x)
    (hfix : ∀ x ∈ s, 0 < A x → H x = x)
    (hzero : (H '' (s ∪ d)) ∩ {x | A x = 0} = (N.space ∩ s) ∪ {q}) :
    Nonempty (aml (H '' (s ∪ d)) A q β) := by
  classical
  let X : Set E := (N.space ∩ s) ∪ {q}
  have hsS : s ⊆ S := subset_union_left.trans hunion.subset
  have aDA : b ⊆ {x | A x = 0} :=
    (subset_union_left.trans hB.symm.subset).trans inter_subset_right
  have hkB : N.space ⊆ S ∩ {x | A x = 0} := subset_union_right.trans hB.symm.subset
  have hXB : X ⊆ S ∩ {x | A x = 0} := by
    rintro x (hx | hx)
    · exact hkB hx.1
    · exact (mem_singleton_iff.mp hx).symm ▸ And.intro M.cWE M.cpV
  have hqX : q ∈ X := Or.inr rfl
  obtain ⟨J₀, hJ₀, dgJ⟩ := N.a2f Ks hN hKs
  rw [blV] at dgJ
  obtain ⟨Jq, hJq, nji, _⟩ := SimplicialComplex.dtt
    (fun _ : Unit => ({q} : Finset E)) (fun _ => affineIndependent_of_subsingleton ℝ _)
  have njj : Jq.space = {q} := by simpa using nji
  obtain ⟨KX, hKX, c6g⟩ := J₀.a8k Jq hJ₀ hJq
  rw [dgJ, njj] at c6g
  obtain ⟨TX, hTX, C, hC, aMK, hCX⟩ :=
    M.bG9.gZ0 M.anr
      (fun x hx => (M.bzr x hx).2) hXB KX hKX c6g
  have hT : M.collar ⊆ S ∩ {x | A x ∈ Icc 0 β} :=
    subset_union_left.trans M.cover.subset
  have hR : M.residual ⊆ S ∩ {x | A x ∈ Icc 0 β} :=
    subset_union_right.trans M.cover.subset
  have aiS := M.chart.fy7 M.height M.bottom hs hs'
    ((hT.trans inter_subset_left).trans hunion.symm.subset) hinter aDA
  have rIs : TX ⊆ s := by
    intro x hx
    let p := M.chart.symm ⟨x, hTX hx⟩
    have hp : (M.chart p : E) = x := congrArg Subtype.val (M.chart.apply_symm_apply _)
    rcases (hCX p).mp (hp.symm ▸ hx) with hxk | hxq
    · by_cases hpb : (p : E × ℝ).1 ∈ b
      · have hpq : (p : E × ℝ).1 = q := ayF ⟨hpb, hxk.1⟩
        have hxq : x = q := hp.symm.trans (M.i3T p hpq)
        exact hxq.symm ▸ hqs
      · exact hp ▸ (aiS p hpb).1.mpr hxk.2
    · have hxq' : x = q := hp.symm.trans (M.i3T p hxq)
      exact hxq'.symm ▸ hqs
  have rIt : X ⊆ TX := by
    intro x hx
    let p : {p : E × ℝ | p.1 ∈ X ∧ p.2 ∈ Icc 0 (M.upper p.1)} :=
      ⟨(x, 0), hx, le_rfl, (M.bzr x (hXB hx)).1⟩
    have hp : (C p : E) = x := (aMK p).trans (M.bottom _ rfl)
    have hmem : (C p : E) ∈ TX := (C p).property
    rwa [hp] at hmem
  have acOk : TX ∩ {x | A x = 0} ⊆ X :=
    M.rGZ hTX (fun p hp => (hCX p).mp hp)
  have acOl (x : E) (hxT : x ∈ M.collar) (hxs : x ∈ s)
      (hxA : 0 < A x) : x ∈ TX := by
    let p := M.chart.symm ⟨x, hxT⟩
    have hp : (M.chart p : E) = x := congrArg Subtype.val (M.chart.apply_symm_apply _)
    have hpb : (p : E × ℝ).1 ∉ b := by
      intro hpb
      have hpzero := (abZ p hpb).mp (hp.symm ▸ hxs)
      have amE : A x = 0 := (congrArg A hp).symm.trans ((M.height p).trans hpzero)
      exact hxA.ne' amE
    have hpk : (p : E × ℝ).1 ∈ N.space := (hB.subset p.property.1).resolve_left hpb
    have hps : (p : E × ℝ).1 ∈ s := (aiS p hpb).1.mp (hp.symm ▸ hxs)
    exact hp ▸ (hCX p).mpr (Or.inl ⟨hpk, hps⟩)
  have cCE (x : E) (hxA : 0 < A x) : x ∈ H '' (s ∪ d) ↔ x ∈ s := by
    constructor
    · rintro ⟨y, hys | hyd, hyx⟩
      · have hbound := aRe y
        rw [hyx] at hbound
        have hypos : 0 < A y := hxA.trans_le hbound
        have hyx' : y = x := (hfix y hys hypos).symm.trans hyx
        exact hyx' ▸ hys
      · have hbound := aRe y
        rw [hyx, show A y = 0 from hd hyd] at hbound
        exact (not_le_of_gt hxA hbound).elim
    · exact fun hxs => ⟨x, Or.inl hxs, hfix x hxs hxA⟩
  have hcover : TX ∪ (M.residual ∩ s) =
      (H '' (s ∪ d)) ∩ {x | A x ∈ Icc 0 β} := by
    ext x
    constructor
    · rintro (hx | hx)
      · have aYU := (hT (hTX hx)).2
        refine ⟨?_, aYU⟩
        by_cases hz : A x = 0
        · exact (hzero.symm.subset (acOk ⟨hx, hz⟩)).1
        · exact (cCE x (lt_of_le_of_ne aYU.1 (fun h => hz h.symm))).mpr (rIs hx)
      · have aYU := (hR hx.1).2
        refine ⟨?_, aYU⟩
        by_cases hz : A x = 0
        · have hxq : x = q := M.cWF ⟨hx.1, hz⟩
          exact (hzero.symm.subset (Or.inr hxq)).1
        · exact (cCE x (lt_of_le_of_ne aYU.1 (fun h => hz h.symm))).mpr hx.2
    · intro hx
      by_cases hz : A x = 0
      · exact Or.inl (rIt (hzero.subset ⟨hx.1, hz⟩))
      · have hxpos := lt_of_le_of_ne hx.2.1 (fun h => hz h.symm)
        have hxs := (cCE x hxpos).mp hx.1
        rcases M.cover.symm.subset ⟨hsS hxs, hx.2⟩ with hxT | hxR
        · exact Or.inl (acOl x hxT hxs hxpos)
        · exact Or.inr ⟨hxR, hxs⟩
  obtain ⟨J, hJ, hJs⟩ := M.b3I.a2f Ks
    M.cpW hKs
  rw [M.cpX, blV] at hJs
  have njr : fF M.upper X := by
    simpa only [X, c6g] using
      M.cE1.restrict KX hKX (c6g.subset.trans hXB)
  have hdomain : {p : E × ℝ | p.1 ∈ X ∧ p.2 ∈ Icc 0 (M.upper p.1)} =
      {p : E × ℝ | p.1 ∈ (H '' (s ∪ d)) ∩ {x | A x = 0} ∧
        p.2 ∈ Icc 0 (M.upper p.1)} := by rw [hzero]
  let D := (Homeomorph.setCongr hdomain.symm).trans (C.trans (Homeomorph.setCongr rfl))
  refine ⟨{
    anr := M.anr
    cWE := (hzero.symm.subset hqX).1
    cpV := M.cpV
    upper := M.upper
    collar := TX
    residual := M.residual ∩ s
    b3I := J
    chart := D
    bG9 := hC.setCongr hdomain rfl
    cpW := hJ
    cpX := hJs
    cover := hcover
    cWF := fun _ hx => M.cWF ⟨hx.1.1, hx.2⟩
    avx_contact := ?_
    cE1 := hzero.symm ▸ njr
    bzr := fun x hx => M.bzr x (hXB (hzero.subset hx))
    cpY := M.cpY
    bVb := fun x hx => M.bVb x (hXB (hzero.subset hx))
    height := ?_
    bottom := ?_
    du4 := hzero.subset.trans rIt }⟩
  · intro p
    have hval : (D p : E) = M.chart ⟨p,
        hXB (hzero.subset p.property.1), p.property.2⟩ :=
      aMK ⟨p, hdomain.symm ▸ p.property⟩
    have kS : (D p : E) ∈ M.residual ↔
        (p : E × ℝ).2 = M.upper (p : E × ℝ).1 := by
      rw [hval]
      exact M.avx_contact _
    constructor
    · exact fun hp => kS.mp hp.1
    · exact fun hp => ⟨kS.mpr hp, rIs (D p).property⟩
  · intro p
    change A (C ⟨p, hdomain.symm ▸ p.property⟩) = _
    rw [aMK]
    exact M.height _
  · intro p hp
    change (C ⟨p, hdomain.symm ▸ p.property⟩ : E) = _
    rw [aMK]
    exact M.bottom _ hp
end Geometry
end
section
open Set
namespace Geometry
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem aml.acM4
    {S s s' rim : Set E} {A : E →ᵃ[ℝ] ℝ} {q : E} {β : ℝ}
    (M : aml S A q β)
    (hs : IsClosed s) (hs' : IsClosed s') (hunion : s ∪ s' = S)
    (hinter : s ∩ s' ⊆ rim) (apy : rim ⊆ s) (mXT : rim ⊆ {x | A x = 0})
    (aeG : ∀ p : {p : E × ℝ | p.1 ∈ S ∩ {x | A x = 0} ∧
        p.2 ∈ Icc 0 (M.upper p.1)},
      (p : E × ℝ).1 ∈ rim → (M.chart p : E) ∈ s)
    (Ks : SimplicialComplex ℝ E) (hKs : Ks.faces.Finite) (blV : Ks.space = s)
    {g : E → ℝ} (hg : fF g M.collar)
    (aUM : ∀ x ∈ s ∩ {x | A x = 0}, g x ≤ 1)
    (hgR : ∀ x ∈ M.residual, g x = 0) (v : E) (hv : A.linear v = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → |t| < δ → ∀ H : E ≃ₜ E,
      (∀ (L : SimplicialComplex ℝ E), L.faces.Finite →
        fF (H : E → E) L.space) →
      (∀ x, H x = x + (t * g x) • v) →
      (∀ x ∈ s, A x ≤ A (H x)) →
      (∀ x ∈ s, A x < 0 → H x = x) →
      ∀ d : Set E, (∀ x ∈ d, A (H x) ≤ t) →
      ∀ a b : ℝ, t < a → b ≤ β →
        ∃ G : (s ∩ {x | A x ∈ Icc a b} : Set E) ≃ₜ
            ((H '' (s ∪ d)) ∩ {x | A x ∈ Icc a b} : Set E),
          G.f8 ∧ ∀ x, A (G x) = A x := by
  have hsS : s ⊆ S := subset_union_left.trans hunion.subset
  obtain ⟨C, hC, aMK, hCA, hCR⟩ := M.rGC
    hs hs' hunion hinter apy mXT aeG Ks hKs blV
  have hcopy := hC.symm
  obtain ⟨_, ⟨KT, hKT, njP, _⟩, _⟩ := hcopy
  have hgT : fF g (M.collar ∩ s) :=
    njP ▸ hg.restrict KT hKT (njP.subset.trans inter_subset_left)
  have cFp (p : {p : E × ℝ | p.1 ∈ s ∩ {x | A x = 0} ∧
      p.2 ∈ Icc 0 (M.upper p.1)}) (hp : (p : E × ℝ).2 = 0) :
      g (C p) = g (p : E × ℝ).1 := by
    rw [aMK, M.bottom _ hp]
  have j4 (x : E) (hx : x ∈ s ∩ {x | A x = 0}) : 0 ≤ M.upper x :=
    (M.bzr x ⟨hsS hx.1, hx.2⟩).1
  obtain ⟨JR, hJR, iYb⟩ := M.b3I.a2f
    Ks M.cpW hKs
  rw [M.cpX, blV] at iYb
  obtain ⟨δ, hδ, yP⟩ := hC.acM5
    j4 aUM A hCA hCR hgT cFp (fun x hx => hgR x hx.1)
    JR hJR iYb v hv
  refine ⟨δ, hδ, fun t ht htδ H hH oA aD3 hneg d hcap a b hta hb => ?_⟩
  obtain ⟨F, hF, hFA, _⟩ := yP t ht htδ H (njP ▸ hH KT hKT)
    oA a b hta
  have coT (x : E) (hx : x ∈ M.residual) : H x = x := by
    rw [oA, hgR x hx, mul_zero, zero_smul, add_zero]
  have hsrc := acM6 hsS M.cover (ht.trans hta).le hb
  have aKg := (acM7 hsS M.cover H aD3 hneg coT
    (ht.trans hta) hb (fun x hx => (hcap x hx).trans_lt hta)).symm
  let G := (Homeomorph.setCongr hsrc.symm).trans (F.trans (Homeomorph.setCongr aKg))
  exact ⟨G, hF.setCongr hsrc aKg, fun x => hFA ⟨x, hsrc.symm ▸ x.property⟩⟩
end Geometry
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qf E]
theorem abHC
    {ι : Type*} [Finite ι] [Nonempty ι]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (abz : ∀ p ∈ K.vertices, IsConnected (K.link p).space)
    {s : Finset E} (hs : s ∈ K.faces) (hscard : s.card = 3)
    {S U : Set E} (hS : IsCompact S) (i3N : Convex ℝ S)
    (e5v : S ⊆ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    {q : E} (hqS : q ∈ S) (e : E ≃ᴬ[ℝ] E) (heq : e q = 0)
    (hU : IsOpen U) (hSU : S ⊆ U) (c : E ≃L[ℝ] (ι → ℝ)) :
    let K0 := (K.wY e.toContinuousAffineMap).afc e.injective.injOn
    ∃ (M : SimplicialComplex ℝ E) (C : Set E)
      (L : Finset (E →ₗ[ℝ] ℝ)) (J : SimplicialComplex ℝ E),
      K0.faces.Finite ∧ K0.space = e '' K.space ∧
      (∀ t ∈ K0.faces, t.card ≤ 3) ∧
      M.faces.Finite ∧ M.space = K0.space ∧ (0 : E) ∈ M.vertices ∧
      (∀ t ∈ M.faces, ∃ u ∈ M.faces, u.card = 3 ∧ t ⊆ u) ∧
      (∀ t ∈ M.faces, t.card = 2 →
        {u : Finset E | u ∈ M.faces ∧ u.card = 3 ∧ t ⊆ u}.ncard = 2) ∧
      (M.link 0).lJ.pZ.Connected ∧
      (M.jZ 0).space = e '' convexHull ℝ (s : Set E) ∧
      (M.link 0).space = e '' intrinsicFrontier ℝ (convexHull ℝ (s : Set E)) ∧
      IsCompact C ∧ Convex ℝ C ∧ (0 : E) ∈ interior C ∧
      e '' S ⊆ interior C ∧ C ⊆ e '' U ∧ Disjoint C (M.link 0).space ∧
      M.space ∩ C = (M.jZ 0).space ∩ C ∧
      (∀ t ∈ K0.faces, (convexHull ℝ (t : Set E) ∩ C).Nonempty →
        (0 : E) ∈ convexHull ℝ (t : Set E)) ∧
      L.Nonempty ∧ (∀ A ∈ L, A ≠ 0) ∧ C = {x | ∀ A ∈ L, A x ≤ 1} ∧
      J.faces.Finite ∧ J.space = frontier C ∧
      IsCompact (e.symm '' C) ∧ Convex ℝ (e.symm '' C) ∧
      q ∈ interior (e.symm '' C) ∧ S ⊆ interior (e.symm '' C) ∧ e.symm '' C ⊆ U ∧
      ∀ t ∈ K.faces, (convexHull ℝ (t : Set E) ∩ (e.symm '' C)).Nonempty →
        q ∈ convexHull ℝ (t : Set E) := by
  classical
  let hf := K.wY e.toContinuousAffineMap
  let K0 := hf.afc e.injective.injOn
  let s0 := s.image e
  have hK0 : K0.faces.Finite := hf.apx e.injective.injOn hK
  have fxD : K0.space = e '' K.space := hf.akX e.injective.injOn
  have i3O : ∀ t ∈ K0.faces, ∃ u ∈ K0.faces, u.card = 3 ∧ t ⊆ u := by
    intro t ht
    obtain ⟨u, hu, htu, hcard⟩ := hf.koK e.injective.injOn
      (fun t ht => (hpure t ht).imp fun _ h => ⟨h.1, h.2.2, h.2.1⟩) t ht
    exact ⟨u, hu, hcard, htu⟩
  have iNO : ∀ t ∈ K0.faces, t.card = 2 →
      {u : Finset E | u ∈ K0.faces ∧ u.card = 3 ∧ t ⊆ u}.ncard = 2 :=
    hf.ni5 e.injective.injOn k9
  have nja : ∀ p ∈ K0.vertices, IsConnected (K0.link p).space := by
    intro p hp
    rw [hf.aTS e.injective.injOn] at hp
    obtain ⟨v, hv, rfl⟩ := hp
    rw [hf.blI e.injective.injOn hv]
    exact (abz v hv).image e e.continuous.continuousOn
  have aYE (t : Finset E) (ht : t ∈ K0.faces) : t.card ≤ 3 := by
    obtain ⟨u, _, huc, htu⟩ := i3O t ht
    exact (Finset.card_le_card htu).trans_eq huc
  have hs0 : s0 ∈ K0.faces := by
    rw [hf.aq0 e.injective.injOn]
    exact mem_image_of_mem _ hs
  have hcard0 : s0.card = 3 :=
    (Finset.card_image_iff.mpr e.injective.injOn).trans hscard
  have aJQ : convexHull ℝ (s0 : Set E) = e '' convexHull ℝ (s : Set E) := by
    dsimp only [s0]
    rw [Finset.coe_image]
    exact (hf.image_convexHull hs).symm
  have rGI : e '' S ⊆ intrinsicInterior ℝ (convexHull ℝ (s0 : Set E)) := by
    rw [aJQ, e.intrinsicInterior_image]
    exact image_mono e5v
  have cAY : (0 : E) ∈ e '' S := ⟨q, hqS, heq⟩
  obtain ⟨M, hM, gXa, dZ0, b3d, cWH, njb, aJE⟩ :=
    K0.rGJ hK0 i3O iNO nja
      ⟨s0, hs0⟩ (rGI cAY)
  obtain ⟨ab8, ace⟩ := aJE hcard0
  have cbd (t : Finset E) (ht : t ∈ K0.faces) (hst : s0 ⊆ t) : t = s0 :=
    (Finset.eq_of_subset_of_card_le hst (by simpa only [hcard0] using aYE t ht)).symm
  obtain ⟨C, L, J, hC, hcv, cac, hSC, hCU, hdisj, hlocal, dZ7,
      dEB, hL, hrep, hJ, hJC⟩ :=
    K0.acKh hK0 hs0 cbd
      (hS.image e.continuous) (i3N.affine_image e.toAffineEquiv.toAffineMap)
      cAY rGI (e.toHomeomorph.isOpenMap U hU) (image_mono hSU)
      M gXa ab8 ace c
  have acKi : (M.jZ 0).space = e '' convexHull ℝ (s : Set E) :=
    ab8.trans aJQ
  have acKj : (M.link 0).space =
      e '' intrinsicFrontier ℝ (convexHull ℝ (s : Set E)) := by
    rw [ace, aJQ, e.intrinsicFrontier_image]
  have rGK : S ⊆ interior (e.symm '' C) := by
    intro x hx
    exact (e.symm.toHomeomorph.image_interior C).subset
      ⟨e x, hSC (mem_image_of_mem e hx), e.symm_apply_apply x⟩
  have i3P : e.symm '' C ⊆ U := by
    rintro x ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hzy⟩ := hCU hy
    change e z = y at hzy
    rwa [← hzy, e.symm_apply_apply]
  refine ⟨M, C, L, J, hK0, fxD, aYE, hM, gXa, dZ0, b3d,
    cWH, njb, acKi, acKj, hC, hcv, cac, hSC,
    hCU, hdisj, hlocal, dZ7, dEB, hL, hrep, hJ, hJC,
    hC.image e.symm.continuous, hcv.affine_image e.symm.toAffineEquiv.toAffineMap,
    rGK hqS, rGK, i3P, ?_⟩
  intro t ht nZ
  obtain ⟨x, hxt, y, hy, hyx⟩ := nZ
  have hexy : e x = y := by rw [← hyx, e.apply_symm_apply]
  have ht0 : t.image e ∈ K0.faces := by
    rw [hf.aq0 e.injective.injOn]
    exact mem_image_of_mem _ ht
  have hext : e x ∈ convexHull ℝ ((t.image e : Finset E) : Set E) := by
    have njc : e '' convexHull ℝ (t : Set E) = convexHull ℝ (e '' (t : Set E)) :=
      hf.image_convexHull ht
    rw [Finset.coe_image, ← njc]
    exact mem_image_of_mem e hxt
  have hz := dZ7 (t.image e) ht0 ⟨e x, hext, hexy.symm ▸ hy⟩
  have njc : e '' convexHull ℝ (t : Set E) = convexHull ℝ (e '' (t : Set E)) :=
    hf.image_convexHull ht
  rw [Finset.coe_image, ← njc] at hz
  obtain ⟨z, hzt, hze⟩ := hz
  exact (e.injective (hze.trans heq.symm)) ▸ hzt
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qf E]
theorem acK6
    {ι : Type*} [Finite ι] [Nonempty ι]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (abz : ∀ p ∈ K.vertices, IsConnected (K.link p).space)
    (cla : (0 : E) ∈ K.space) {U : Set E} (hU : IsOpen U)
    (aO7 : (0 : E) ∈ U) (c : E ≃L[ℝ] (ι → ℝ)) :
    ∃ (M : SimplicialComplex ℝ E) (C : Set E)
      (L : (ι ⊕ ι) → E →ₗ[ℝ] ℝ) (J : SimplicialComplex ℝ E),
      M.faces.Finite ∧ M.space = K.space ∧ (0 : E) ∈ M.vertices ∧
      (∀ s ∈ M.faces, ∃ t ∈ M.faces, t.card = 3 ∧ s ⊆ t) ∧
      (∀ s ∈ M.faces, s.card = 2 →
        {t : Finset E | t ∈ M.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2) ∧
      (M.link 0).lJ.pZ.Connected ∧
      Qe C ∧ Convex ℝ C ∧ (0 : E) ∈ interior C ∧ C ⊆ U ∧
      Disjoint C (M.link 0).space ∧
      M.space ∩ C = (M.jZ 0).space ∩ C ∧
      (∀ s ∈ K.faces, (convexHull ℝ (s : Set E) ∩ C).Nonempty →
        (0 : E) ∈ convexHull ℝ (s : Set E)) ∧
      (∀ i, L i ≠ 0) ∧ C = {x | ∀ i, L i x ≤ 1} ∧
      J.faces.Finite ∧ J.space = frontier C := by
  obtain ⟨M, hM, hMK, dZ0, b3d, cWH, i2r⟩ :=
    K.ryY hK hpure k9 abz cla
  obtain ⟨V, hV, aNU, acK7⟩ := K.kdx hK 0
  obtain ⟨C, L, J, hC, hconv, cac, rG4, acK8, acK9, hL, hrep, hJ, hJC⟩ :=
    M.fuz hM dZ0
      (hU.inter hV) ⟨aO7, aNU⟩ c
  refine ⟨M, C, L, J, hM, hMK, dZ0, b3d, cWH, i2r,
    hC, hconv, cac, fun _ hx => (rG4 hx).1, acK8, acK9, ?_,
    hL, hrep, hJ, hJC⟩
  intro s hs nZ
  obtain ⟨x, hxs, hxC⟩ := nZ
  exact acK7 s hs ⟨x, hxs, (rG4 hxC).2⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry unitInterval
namespace OpenPartialHomeomorph
theorem abDq
    {E F M ι : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F]
    [FiniteDimensional ℝ F] [Qd M] [T2Space M] [Qk M]
    (e : ι → Qb M F)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz F)
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source)
    (K L : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hL : L.faces.Finite)
    (hLK : L.space ⊆ K.space) {f : E → M} (hf : Ql f K.space)
    (hfL : e5 e f L.space)
    {W : Set M} (hW : IsOpen W) (hfW : MapsTo f K.space W)
    {B : Set E} (hB : Qe B) (hBK : B ⊆ K.space)
    {V : Set M} (hV : IsOpen V) (hfV : MapsTo f B V) :
    ∃ q : E → M, e5 e q K.space ∧ EqOn q f L.space ∧
      MapsTo q K.space W ∧
      ∃ R : C(I × K.space, M), (∀ z, R z ∈ W) ∧
        (∀ x : K.space, R (0, x) = f x) ∧
        (∀ x : K.space, R (1, x) = q x) ∧
        (∀ (t : I) (x : K.space), (x : E) ∈ L.space → R (t, x) = f x) ∧
        ∀ (t : I) (x : K.space), (x : E) ∈ B → R (t, x) ∈ V := by
  classical
  have hA : Qe (f '' K.space) :=
    (K.adC hK).image_of_continuousOn hf
  obtain ⟨s, Fmap, C, J, H, _, hAC, hCW, hJ, hFc, akw, hH, abp⟩ :=
    dgH e lV hcover hA hW hfW.image_subset
  have hfC : MapsTo f K.space C := fun x hx =>
    interior_subset (hAC (mem_image_of_mem f hx))
  have hfJ : MapsTo (Fmap ∘ f) K.space J.space := by
    intro x hx
    rw [Function.comp_apply, ← hH ⟨f x, hfC hx⟩]
    exact (H ⟨f x, hfC hx⟩).property
  have ni0 : fF (Fmap ∘ f) L.space :=
    hfL.aQN L hL akw
  let O : Set J.space := (fun z => (H.symm z : M)) ⁻¹' V
  have hO : IsOpen O := hV.preimage (continuous_subtype_val.comp H.symm.continuous)
  obtain ⟨V0, hV0, iPc⟩ := isOpen_induced_iff.mp hO
  have hfV0 : MapsTo (Fmap ∘ f) B V0 := by
    intro x hx
    have hz : (⟨Fmap (f x), hfJ (hBK hx)⟩ : J.space) = H ⟨f x, hfC (hBK hx)⟩ :=
      Subtype.ext (hH ⟨f x, hfC (hBK hx)⟩).symm
    change (⟨Fmap (f x), hfJ (hBK hx)⟩ : J.space) ∈ Subtype.val ⁻¹' V0
    rw [iPc]
    change (H.symm ⟨Fmap (f x), hfJ (hBK hx)⟩ : M) ∈ V
    rw [hz, H.symm_apply_apply]
    exact hfV hx
  obtain ⟨g, hg, a5W, hgJ, T, hTJ, hT0, hT1, bUC, acJZ⟩ :=
    K.acJ0 J hK hJ
      (hFc.comp_continuousOn hf) hfJ hLK ni0 hB hBK hV0 hfV0
  let q : E → M := fun x => if hx : x ∈ K.space then
    (H.symm ⟨g x, hgJ hx⟩ : M) else f x
  have hq (x : E) (hx : x ∈ K.space) :
      q x = (H.symm ⟨g x, hgJ hx⟩ : M) := by simp only [q, dif_pos hx]
  have hgc : Qi (fun x : K.space => (⟨g x, hgJ x.property⟩ : J.space)) :=
    (hg.continuousOn.comp_continuous continuous_subtype_val
      (fun x => x.property)).subtype_mk _
  have hqc : Ql q K.space := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (continuous_subtype_val.comp (H.symm.continuous.comp hgc)).congr
      (fun x => (hq x x.property).symm)
  have hqC : MapsTo q K.space C := by
    intro x hx
    rw [hq x hx]
    exact (H.symm ⟨g x, hgJ hx⟩).property
  have hFq : EqOn (Fmap ∘ q) g K.space := by
    intro x hx
    change Fmap (q x) = g x
    rw [hq x hx]
    exact (hH (H.symm ⟨g x, hgJ hx⟩)).symm.trans
      (congrArg Subtype.val (H.apply_symm_apply ⟨g x, hgJ hx⟩))
  have akv : e5 e q K.space :=
    fuR e Fmap C abp K hK hqc hqC hg hFq
  have aNc (x : E) (hx : x ∈ K.space) (z : J.space)
      (hz : (z : s → ℝ × F) = Fmap (f x)) : (H.symm z : M) = f x := by
    have hzH : z = H ⟨f x, hfC hx⟩ :=
      Subtype.ext (hz.trans (hH ⟨f x, hfC hx⟩).symm)
    rw [hzH, H.symm_apply_apply]
  let R : C(I × K.space, M) :=
    ⟨fun z => (H.symm ⟨T z, hTJ z⟩ : M),
      continuous_subtype_val.comp (H.symm.continuous.comp
        (T.continuous.subtype_mk hTJ))⟩
  refine ⟨q, akv, ?_, fun x hx => hCW (hqC hx), R, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [hq x (hLK hx)]
    exact aNc x (hLK hx) ⟨g x, hgJ (hLK hx)⟩ (a5W hx)
  · intro z
    exact hCW (H.symm ⟨T z, hTJ z⟩).property
  · intro x
    exact aNc x x.property ⟨T (0, x), hTJ (0, x)⟩ (hT0 x)
  · intro x
    change (H.symm ⟨T (1, x), hTJ (1, x)⟩ : M) = q x
    rw [hq x x.property]
    exact congrArg (fun z : J.space => (H.symm z : M)) (Subtype.ext (hT1 x))
  · intro t x hx
    exact aNc x x.property ⟨T (t, x), hTJ (t, x)⟩ (bUC t x hx)
  · intro t x hx
    have hz : (⟨T (t, x), hTJ (t, x)⟩ : J.space) ∈ Subtype.val ⁻¹' V0 :=
      acJZ t x hx
    rw [iPc] at hz
    exact hz
end OpenPartialHomeomorph
end
section
open Set Geometry
namespace Set
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem c8.qXy {s q d e r : Set E}
    (hs : c8 (ℝ × ℝ) s q)
    (hd : c8 (ℝ × ℝ) d r)
    (he : c8 (ℝ × ℝ) e r) (hds : d ⊆ s) (hes : e ⊆ s) : d = e := by
  obtain ⟨_, C, _, _, _, H, hH, _⟩ := hs
  obtain ⟨f, hf, hHf⟩ := hH
  have hfi : InjOn f s := by
    intro x hx y hy hxy
    have iIq : H ⟨x, hx⟩ = H ⟨y, hy⟩ := Subtype.ext
      ((hHf ⟨x, hx⟩).trans (hxy.trans (hHf ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (H.injective iIq)
  have hfd := hd.aqT hf hds hfi
  have hfe := he.aqT hf hes hfi
  exact (hfi.image_eq_image_iff hds hes).mp (hfd.mNF hfe)
end Set
end
section
open Set Geometry alF
namespace Homeomorph
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem f8.abHr
    {S surface : Set E} {T : Set ((ℝ × ℝ) × ℝ)} {e : S ≃ₜ T}
    (he : e.f8) (hdim : Module.finrank ℝ E = 3)
    (A : E → ℝ) (ju : ∀ x : S, (e x : (ℝ × ℝ) × ℝ).1.1 = A x)
    (adH : ∀ x : S, (e x : (ℝ × ℝ) × ℝ).2 = 0 ↔ (x : E) ∈ surface)
    (σ : Bool → ℝ) (hσ : σ false < σ true)
    (mJ : ∀ s ∈ Icc (σ false) (σ true), ((0, s), 0) ∈ interior T)
    (f : Bool → ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E)
    (L : Bool → E ≃L[ℝ] ((ℝ × ℝ) × ℝ))
    {r : ℝ} (hr : 0 < r) (agg : ∀ j, f j '' box r ⊆ interior S)
    (aas : ∀ j (x : S), (x : E) ∈ f j '' box r →
      (e x : (ℝ × ℝ) × ℝ) = L j x)
    (ahi : ∀ j t z, L j (f j ((t, 0), z)) = ((t, σ j), z)) :
    ∃ (H : Qb E ((ℝ × ℝ) × ℝ)) (δ : ℝ)
      (F : ((ℝ × ℝ) × ℝ) → E),
      δ ∈ Ioo 0 r ∧ H.source = interior S ∧ H.target = interior T ∧
      (∀ x : S, H x = (e x : (ℝ × ℝ) × ℝ)) ∧
      (∀ y : T, H.symm y = (e.symm y : E)) ∧
      F = H.symm ∘ aYr δ (σ false) (σ true) ∧
      (Icc (-δ) δ ×ˢ Icc (σ false) (σ true)) ×ˢ Icc (-δ) δ ⊆ H.target ∧
      fF F (box δ) ∧ InjOn F (box δ) ∧
      F '' box δ =
        H.symm '' ((Icc (-δ) δ ×ˢ Icc (σ false) (σ true)) ×ˢ Icc (-δ) δ) ∧
      F '' cpZ δ =
        H.symm '' frontier ((Icc (-δ) δ ×ˢ Icc (σ false) (σ true)) ×ˢ Icc (-δ) δ) ∧
      c8 ((ℝ × ℝ) × ℝ) (F '' box δ) (F '' cpZ δ) ∧
      (∀ j, f j '' box δ ⊆ H.source) ∧
      (∀ j x, x ∈ box δ → H (f j x) = L j (f j x)) ∧
      (∀ x ∈ box δ, A (F x) = x.1.1) ∧
      (∀ x ∈ box δ, F x ∈ surface ↔ x.2 = 0) ∧
      ∀ j t z, t ∈ Icc (-δ) δ → z ∈ Icc (-δ) δ →
        F ((t, if j then δ else -δ), z) = f j ((t, 0), z) := by
  obtain ⟨H, δ, hδ, hsource, htarget, _, _, _, _, hHe, i38,
    hPT, kuu, kuw, acMS, kux, yI,
    acMT, acMU, rHK⟩ :=
    he.acMV hdim A ju adH σ hσ
      mJ f L hr agg aas ahi
  let N := aYr δ (σ false) (σ true)
  let F : ((ℝ × ℝ) × ℝ) → E := H.symm ∘ N
  obtain ⟨hF, awv, bhU, daT⟩ :=
    acMW hδ.1 hσ kuu kuw
  obtain ⟨_, dsp, acMX, acMY⟩ :=
    e4q hδ.1 hσ
  have cEf (x : (ℝ × ℝ) × ℝ) (hx : x ∈ box δ) :
      N x ∈ (Icc (-δ) δ ×ˢ Icc (σ false) (σ true)) ×ˢ Icc (-δ) δ :=
    dsp.subset (mem_image_of_mem _ hx)
  have rHL : Module.finrank ℝ ((ℝ × ℝ) × ℝ) = Module.finrank ℝ E := by
    rw [hdim]
    simp [Module.finrank_prod]
  have fq : F '' cpZ δ =
      H.symm '' frontier ((Icc (-δ) δ ×ˢ Icc (σ false) (σ true)) ×ˢ Icc (-δ) δ) := by
    rw [← daT.aGR rHL, bhU,
      acMS.aGR rHL]
  refine ⟨H, δ, F, hδ, hsource, htarget, hHe, i38, rfl, hPT, hF, awv,
    bhU, fq, daT, kux, yI, ?_, ?_, ?_⟩
  · intro x hx
    exact acMT (N x) (cEf x hx)
  · intro x hx
    exact acMU (N x) (cEf x hx)
  · intro j t z ht hz
    cases j
    · change H.symm (N ((t, -δ), z)) = f false ((t, 0), z)
      rw [acMX]
      exact rHK false t z ht hz
    · change H.symm (N ((t, δ), z)) = f true ((t, 0), z)
      rw [acMY]
      exact rHK true t z ht hz
end Homeomorph
end
section
open Set
namespace Set
variable {E F : Type*} [Qa E] [Qc ℝ E]
  [Qa F] [Qc ℝ F]
def asa (S : Set E) : Prop :=
  ∃ (m : ℕ) (n : Fin m → ℕ) (P : ∀ i, Polygon E (n i + 3)),
    (∀ i, Function.Injective (P i) ∧ (P i).vH) ∧
    S = ⋃ i, (P i).boundary ℝ ∧
    Pairwise (fun i j => Disjoint ((P i).boundary ℝ) ((P j).boundary ℝ))
theorem egz {ι : Type*} [Finite ι]
    (n : ι → ℕ) (P : ∀ i, Polygon E (n i + 3))
    (hP : ∀ i, Function.Injective (P i) ∧ (P i).vH)
    {S : Set E} (hcover : S = ⋃ i, (P i).boundary ℝ)
    (hpair : Pairwise (fun i j => Disjoint ((P i).boundary ℝ) ((P j).boundary ℝ))) :
    asa S := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, fun i => n (e i), fun i => P (e i),
    fun i => hP (e i), ?_, ?_⟩
  · change S = ⋃ i : Fin (Fintype.card ι), (P (e i)).boundary ℝ
    rw [e.surjective.iUnion_comp (fun i => (P i).boundary ℝ)]
    exact hcover
  · intro i j hij
    exact hpair (fun h => hij (e.injective h))
theorem asa.dIe
    {S : Set E} (h : asa S) :
    aP9 S 0 := by
  obtain ⟨m, n, P, hP, hcover, hpair⟩ := h
  exact kus n P hP hpair
    (r := ∅) subsingleton_empty (by simpa only [empty_union] using hcover)
variable [FiniteDimensional ℝ E]
theorem asa.mK6
    {S : Set E} {T : Set F} (h : asa S)
    (e : S ≃ₜ T) (he : e.f8) : asa T := by
  obtain ⟨m, n, P, hP, hcover, hpair⟩ := h
  obtain ⟨N, Q, hQ, htarget, b1I⟩ := Polygon.rHf
    n P (fun i => (hP i).2) (fun i => (hP i).1) hpair hcover e he
  exact ⟨m, N, Q, hQ, htarget, b1I⟩
theorem asa.iOm
    {S T : Set E} (h : asa (S ∪ T))
    (hS : IsClosed S) (hT : IsClosed T) (hsep : Disjoint S T) :
    asa S ∧ asa T := by
  obtain ⟨m, n, P, hP, hcover, hpair⟩ := h
  obtain ⟨I, hI, hIc, hpI, hpIc⟩ := Polygon.mIF
    n P (fun i => (hP i).2) (fun i => (hP i).1) hpair hS hT hsep hcover
  exact ⟨egz (fun i : I => n i)
      (fun i => P i) (fun i => hP i) hI hpI,
    egz (fun i : (Iᶜ : Set (Fin m)) => n i)
      (fun i => P i) (fun i => hP i) hIc hpIc⟩
theorem asa.acMn
    {b X : Set E} {Y : Set F} (h : asa (b ∪ X))
    (hb : IsClosed b) (hsep : Disjoint b X) (e : X ≃ₜ Y) (he : e.f8) :
    asa Y := by
  obtain ⟨m, n, P, hP, hcover, hpair⟩ := h
  obtain ⟨I, N, Q, hQ, htarget, b1I⟩ :=
    Polygon.acLB n P
      (fun i => (hP i).2) (fun i => (hP i).1) hpair hb hsep hcover e he
  exact egz N Q hQ htarget b1I
end Set
end
section
open Set
namespace Set
variable {V E : Type*} [Qa V] [Qc ℝ V]
  [FiniteDimensional ℝ V] [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] in
theorem acOy
    {D : Set E} (A : E → ℝ) {c : ℝ}
    (hD : c8 V (D ∩ {x | A x ≤ c}) (D ∩ {x | A x = c}))
    {x : E} (hx : x ∈ D ∩ {x | A x = c}) :
    x ∈ closure (D ∩ {y | A y < c}) := by
  have hdiff : (D ∩ {y | A y ≤ c}) \ (D ∩ {y | A y = c}) =
      D ∩ {y | A y < c} := by
    ext y
    constructor
    · rintro ⟨⟨hy, hle⟩, hn⟩
      exact ⟨hy, lt_of_le_of_ne hle (fun heq => hn ⟨hy, heq⟩)⟩
    · rintro ⟨hy, hlt⟩
      change A y < c at hlt
      exact ⟨⟨hy, hlt.le⟩, fun heq => hlt.ne heq.2⟩
  have h := hD.closure_sdiff
  rw [hdiff] at h
  exact h.symm ▸ hD.1 hx
theorem c8.acOz
    {D B : Set E} (hD : c8 V D B)
    (A : E → ℝ) {t : ℝ}
    (j4 : ∀ x ∈ D, A x ≤ t)
    (htop : c8 V (D ∩ {x | A x ≤ t}) (D ∩ {x | A x = t})) :
    B = D ∩ {x | A x = t} := by
  have o7 : D ∩ {x | A x ≤ t} = D :=
    inter_eq_left.mpr j4
  rw [o7] at htop
  exact hD.fus htop
theorem acNi
    {D B S : Set E} (A : E → ℝ) {t : ℝ} (ht : 0 < t)
    (hD : c8 V D B) (hDS : D ⊆ S)
    (hempty : ∀ c : ℝ, c < t * (2 / 3) ∨ t < c → D ∩ {x | A x = c} = ∅)
    (ao2 : ∀ a : ℝ, a ∈ Ioc (2 / 3) 1 →
      c8 V (D ∩ {x | A x ≤ t * a}) (D ∩ {x | A x = t * a}))
    (lW : ∀ x ∈ B, x ∈ closure (S ∩ {y | t < A y}))
    {x : E} (hx : x ∈ D) (hne : A x ≠ t * (2 / 3)) :
    x ∈ closure (S ∩ {y | A y < A x}) ∧
      x ∈ closure (S ∩ {y | A x < A y}) := by
  have j4 (y : E) (hy : y ∈ D) : A y ≤ t := by
    by_contra hn
    have hf : y ∈ D ∩ {z | A z = A y} := ⟨hy, rfl⟩
    rw [hempty (A y) (Or.inr (lt_of_not_ge hn))] at hf
    exact hf
  have jG : t * (2 / 3) < A x := by
    apply lt_of_le_of_ne _ hne.symm
    by_contra hn
    have hf : x ∈ D ∩ {y | A y = A x} := ⟨hx, rfl⟩
    rw [hempty (A x) (Or.inl (lt_of_not_ge hn))] at hf
    exact hf
  by_cases hxt : A x < t
  · obtain ⟨hlo, hhi⟩ := njT A ht ao2
      ⟨jG, hxt⟩ ⟨hx, rfl⟩
    exact ⟨closure_mono (inter_subset_inter_left _ hDS) hlo,
      closure_mono (inter_subset_inter_left _ hDS) hhi⟩
  · have heq : A x = t := le_antisymm (j4 x hx) (le_of_not_gt hxt)
    have htop := ao2 1 ⟨by norm_num, le_rfl⟩
    simp only [mul_one] at htop
    have hxb : x ∈ B := by
      rw [hD.acOz A j4 htop]
      exact ⟨hx, heq⟩
    rw [heq]
    exact ⟨closure_mono (inter_subset_inter_left _ hDS)
      (acOy A htop ⟨hx, heq⟩), lW x hxb⟩
end Set
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
theorem acJW (K : SimplicialComplex ℝ E)
    (A : E →ᵃ[ℝ] ℝ) {q : E} (hAq : A q = 0) {β : ℝ} (hβ : 0 ≤ β)
    (hreg : ∀ z ∈ K.vertices, A z ∈ Icc 0 β → z = q)
    {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    (hsc : s.card = 3) (htc : t.card = 3) (hst : s ≠ t) (hqs : q ∈ s)
    {w : E} (hw : w ∈ convexHull ℝ ((s : Set E) \ {q})) (hAw : A w = 0)
    {x : E} (hxs : x ∈ convexHull ℝ (s : Set E))
    (hxt : x ∈ convexHull ℝ (t : Set E)) (hAx : A x = 0) (hxq : x ≠ q) : x = w := by
  classical
  have hxA : A x ∈ Icc 0 β := by rw [hAx]; exact ⟨le_rfl, hβ⟩
  obtain ⟨e, he, _, hes, _, hxe, hAe⟩ :=
    K.i3K A hreg hs ht hsc htc hst hxs hxt hxA hxq
  have hqe : q ∉ e := fun h => hxq (hAe hxe (subset_convexHull ℝ (e : Set E) h)
    (hAx.trans hAq.symm))
  have heq : e = s.erase q := Finset.eq_of_subset_of_card_le
    (fun z hz => Finset.mem_erase.mpr ⟨fun h => hqe (h ▸ hz), hes hz⟩)
    (by rw [Finset.card_erase_of_mem hqs, hsc, he])
  have hwe : w ∈ convexHull ℝ (e : Set E) := by
    rw [heq, Finset.coe_erase]
    exact hw
  exact hAe hxe hwe (hAx.trans hAw.symm)
theorem rGy [Qf E] (K : SimplicialComplex ℝ E)
    (A : E →ᵃ[ℝ] ℝ) {q : E} (hqK : q ∈ K.vertices) (hAq : A q = 0)
    {β : ℝ} (hβ : 0 ≤ β) (hreg : ∀ z ∈ K.vertices, A z ∈ Icc 0 β → z = q)
    {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    (hsc : s.card = 3) (htc : t.card = 3) (hst : s ≠ t)
    (a : E →ᴬ[ℝ] ℝ)
    (aZf : (q ∉ s ∧ a = ContinuousAffineMap.const ℝ E β) ∨
      ∃ w : E, q ∈ s ∧ q ≠ w ∧ w ∈ convexHull ℝ ((s : Set E) \ {q}) ∧
        (convexHull ℝ (s : Set E) ∩ {x | A x = 0} = segment ℝ q w) ∧
        a q = 0 ∧ a w = β)
    {x : E} (hxs : x ∈ convexHull ℝ (s : Set E) ∩ {x | A x = 0})
    (hxt : x ∈ convexHull ℝ (t : Set E) ∩ {x | A x = 0}) :
    a x = if x = q then 0 else β := by
  classical
  by_cases hxq : x = q
  · rw [if_pos hxq, hxq]
    rcases aZf with ⟨hqs, _⟩ | ⟨_, _, _, _, _, haq, _⟩
    · exact (hqs ((K.vertex_mem_convexHull_iff hqK hs).mp (hxq ▸ hxs.1))).elim
    · exact haq
  · rw [if_neg hxq]
    rcases aZf with ⟨_, rfl⟩ | ⟨w, hqs, _, hw, hsec, _, haw⟩
    · rfl
    · have hwA : A w = 0 := (show w ∈ convexHull ℝ (s : Set E) ∩ {x | A x = 0} from
        hsec.symm ▸ right_mem_segment ℝ q w).2
      have hxw := K.acJW A hAq hβ hreg hs ht
        hsc htc hst hqs hw hwA hxs.1 hxt.1 hxs.2 hxq
      rw [hxw, haw]
end Geometry.SimplicialComplex
end
section
open Set
namespace wZ
private theorem acMI {L s t : ℝ} (hs : s ∈ Icc 0 L) :
    aRz L (s, t) = (coordinate L s t, t) := by
  simp only [aRz, hs.2, if_true]
private theorem acMJ {L s t : ℝ}
    (ht : 4 * |t| < L) (hs : s ∈ Icc 0 L) :
    aRz L (s + L, t) = (L - t, coordinate L s t) := by
  have hL : 0 < L := by linarith [abs_nonneg t]
  by_cases hs0 : s = 0
  · subst s
    simp only [zero_add, aRz, le_refl, if_true,
      (bHg ht).1, (bHg ht).2]
  · have agR : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
    have h₁ : ¬ s + L ≤ L := by linarith
    have h₂ : s + L ≤ 2 * L := by linarith [hs.2]
    simp only [aRz, h₁, h₂, if_false, if_true, add_sub_cancel_right]
private theorem acMK {L s t : ℝ}
    (ht : 4 * |t| < L) (hs : s ∈ Icc 0 L) :
    aRz L (s + 2 * L, t) = (L - coordinate L s t, L - t) := by
  have hL : 0 < L := by linarith [abs_nonneg t]
  have h₁ : ¬ s + 2 * L ≤ L := by linarith [hs.1]
  by_cases hs0 : s = 0
  · subst s
    have h₂ : (0 : ℝ) + 2 * L ≤ 2 * L := by linarith
    have hsub : (0 : ℝ) + 2 * L - L = L := by ring
    simp only [aRz, h₁, h₂, if_false, if_true, hsub,
      (bHg ht).1, (bHg ht).2]
  · have agR : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
    have h₂ : ¬ s + 2 * L ≤ 2 * L := by linarith
    have h₃ : s + 2 * L ≤ 3 * L := by linarith [hs.2]
    simp only [aRz, h₁, h₂, h₃, if_false, if_true, add_sub_cancel_right]
private theorem acML {L s t : ℝ}
    (ht : 4 * |t| < L) (hs : s ∈ Icc 0 L) :
    aRz L (s + 3 * L, t) = (t, L - coordinate L s t) := by
  have hL : 0 < L := by linarith [abs_nonneg t]
  have h₁ : ¬ s + 3 * L ≤ L := by linarith [hs.1]
  have h₂ : ¬ s + 3 * L ≤ 2 * L := by linarith [hs.1]
  by_cases hs0 : s = 0
  · subst s
    have h₃ : (0 : ℝ) + 3 * L ≤ 3 * L := by linarith
    have hsub : (0 : ℝ) + 3 * L - 2 * L = L := by ring
    simp only [aRz, h₁, h₂, h₃, if_false, if_true, hsub,
      (bHg ht).1, (bHg ht).2, sub_sub_cancel]
  · have agR : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
    have h₃ : ¬ s + 3 * L ≤ 3 * L := by linarith
    simp only [aRz, h₁, h₂, h₃, if_false, add_sub_cancel_right]
theorem dZo {L s t : ℝ}
    (ht : 4 * |t| < L) (hs : s ∈ Icc 0 L) (i : Fin 4) :
    aRz L (s + (i.val : ℝ) * L, t) =
      bNI L i (aZk L (s, t)) := by
  fin_cases i
  · simpa [bNI, aZk] using acMI (t := t) hs
  · simpa [bNI, aZk] using acMJ ht hs
  · simpa [bNI, aZk] using acMK ht hs
  · simpa [bNI, aZk] using acML ht hs
theorem i37 {L s : ℝ} (hs : s ∈ Icc 0 (4 * L)) :
    ∃ i : Fin 4, ∃ r ∈ Icc 0 L, s = r + (i.val : ℝ) * L := by
  by_cases h₁ : s ≤ L
  · exact ⟨0, s, ⟨hs.1, h₁⟩, by simp⟩
  by_cases h₂ : s ≤ 2 * L
  · refine ⟨1, s - L, ⟨by linarith, by linarith⟩, ?_⟩
    norm_num
  by_cases h₃ : s ≤ 3 * L
  · refine ⟨2, s - 2 * L, ⟨by linarith, by linarith⟩, ?_⟩
    norm_num
  · refine ⟨3, s - 3 * L, ⟨by linarith, by linarith [hs.2]⟩, ?_⟩
    norm_num
end wZ
end
section
open Set Geometry
namespace aJT
theorem rHB {a b : ℝ} (ha : 0 < a)
    {p : ℝ × ℝ} (hp : p ∈ ab0 a b) (i j : Fin 4) :
    rotation i p ∈ cNc a b j ↔
      ![![True, p.1 = -p.2, False, p.1 = p.2],
        ![p.1 = p.2, True, p.1 = -p.2, False],
        ![False, p.1 = p.2, True, p.1 = -p.2],
        ![p.1 = -p.2, False, p.1 = p.2, True]] i j := by
  rcases hp with ⟨⟨hpa, hpb⟩, hpl, hpr⟩
  fin_cases i <;> fin_cases j
  all_goals
    first
    | change (p.2 ∈ Icc a b ∧ p.1 ∈ Icc (-p.2) p.2) ↔ True
    | change (-p.1 ∈ Icc a b ∧ p.2 ∈ Icc p.1 (-p.1)) ↔ p.1 = -p.2
    | change (-p.2 ∈ Icc a b ∧ p.1 ∈ Icc p.2 (-p.2)) ↔ False
    | change (p.1 ∈ Icc a b ∧ p.2 ∈ Icc (-p.1) p.1) ↔ p.1 = p.2
    | change (p.1 ∈ Icc a b ∧ -p.2 ∈ Icc (-p.1) p.1) ↔ p.1 = p.2
    | change (- -p.2 ∈ Icc a b ∧ p.1 ∈ Icc (-p.2) (- -p.2)) ↔ True
    | change (-p.1 ∈ Icc a b ∧ -p.2 ∈ Icc p.1 (-p.1)) ↔ p.1 = -p.2
    | change (-p.2 ∈ Icc a b ∧ p.1 ∈ Icc (- -p.2) (-p.2)) ↔ False
    | change (-p.2 ∈ Icc a b ∧ -p.1 ∈ Icc (- -p.2) (-p.2)) ↔ False
    | change (- -p.1 ∈ Icc a b ∧ -p.2 ∈ Icc (-p.1) (- -p.1)) ↔ p.1 = p.2
    | change (- -p.2 ∈ Icc a b ∧ -p.1 ∈ Icc (-p.2) (- -p.2)) ↔ True
    | change (-p.1 ∈ Icc a b ∧ -p.2 ∈ Icc (- -p.1) (-p.1)) ↔ p.1 = -p.2
    | change (-p.1 ∈ Icc a b ∧ p.2 ∈ Icc (- -p.1) (-p.1)) ↔ p.1 = -p.2
    | change (-p.2 ∈ Icc a b ∧ -p.1 ∈ Icc p.2 (-p.2)) ↔ False
    | change (- -p.1 ∈ Icc a b ∧ p.2 ∈ Icc (-p.1) (- -p.1)) ↔ p.1 = p.2
    | change (p.2 ∈ Icc a b ∧ -p.1 ∈ Icc (-p.2) p.2) ↔ True
  all_goals
    constructor
    · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
      first | trivial | linarith
    · intro h
      first
      | contradiction
      | exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
theorem acIY {a b c d : ℝ} (ha : 0 < a) (hc : 0 < c)
    {p q : ℝ × ℝ} (hp : p ∈ ab0 a b) (hq : q ∈ ab0 c d)
    (hleft : p.1 = -p.2 ↔ q.1 = -q.2) (hright : p.1 = p.2 ↔ q.1 = q.2)
    (i j : Fin 4) :
    rotation i p ∈ cNc a b j ↔ rotation i q ∈ cNc c d j := by
  rw [rHB ha hp, rHB hc hq]
  rw [propext hleft, propext hright]
theorem acIZ {a b : ℝ} (ha : 0 < a)
    (e : ab0 a b → ℝ × ℝ) (R : ℝ → ℝ)
    (he : ∀ x : ab0 a b,
      (e x).2 = R (x : ℝ × ℝ).2 ∧
      ((x : ℝ × ℝ).1 = -(x : ℝ × ℝ).2 → (e x).1 = -(e x).2) ∧
      ((x : ℝ × ℝ).1 = (x : ℝ × ℝ).2 → (e x).1 = (e x).2))
    (i j : Fin 4) (x y : ab0 a b)
    (hxy : rotation i x = rotation j y) : rotation i (e x) = rotation j (e y) := by
  by_cases hij : i = j
  · subst j
    have hval : (x : ℝ × ℝ) = y := rotation_injective i hxy
    exact congrArg (fun z => rotation i (e z)) (Subtype.ext hval)
  have aao : (x : ℝ × ℝ).2 = (y : ℝ × ℝ).2 := by
    calc
      (x : ℝ × ℝ).2 = ‖rotation i x‖ :=
        ((i3E i x).trans (i3F x.property)).symm
      _ = ‖rotation j y‖ := congrArg norm hxy
      _ = (y : ℝ × ℝ).2 :=
        (i3E j y).trans (i3F y.property)
  have hnew : (e x).2 = (e y).2 :=
    (he x).1.trans ((congrArg R aao).trans (he y).1.symm)
  have hxa : a ≤ (x : ℝ × ℝ).2 := x.property.1.1
  have h₁ := congrArg Prod.fst hxy
  have h₂ := congrArg Prod.snd hxy
  fin_cases i <;> fin_cases j <;> norm_num at hij
  all_goals dsimp [rotation] at h₁ h₂ ⊢
  all_goals
    first
    | (exfalso; linarith)
    | (have hxl : (x : ℝ × ℝ).1 = -(x : ℝ × ℝ).2 := by linarith
       have hyr : (y : ℝ × ℝ).1 = (y : ℝ × ℝ).2 := by linarith
       have hxe := (he x).2.1 hxl
       have hye := (he y).2.2 hyr
       apply Prod.ext <;> dsimp <;> linarith)
    | (have hxr : (x : ℝ × ℝ).1 = (x : ℝ × ℝ).2 := by linarith
       have hyl : (y : ℝ × ℝ).1 = -(y : ℝ × ℝ).2 := by linarith
       have hxe := (he x).2.2 hxr
       have hye := (he y).2.1 hyl
       apply Prod.ext <;> dsimp <;> linarith)
end aJT
end
section
open Set Geometry
namespace aoI
theorem rIO {t : ℝ} (ht : t ∈ Ioo 0 2) :
    c8 ℝ (frontier base ∩ {p | aK6 p ≤ t})
      (frontier base ∩ {p | aK6 p = t}) := by
  have hmid : (t + 2) / 2 ∈ Ioo (0 : ℝ) 2 := by
    constructor <;> linarith [ht.1, ht.2]
  obtain ⟨p, hp, hpt⟩ := gfo hmid
  obtain ⟨q, hq, hqt⟩ := gfo ht
  let A := AffineMap.const ℝ (ℝ × ℝ) t - aK6.toAffineMap
  have hneg : ∃ p ∈ interior base, A p < 0 := by
    refine ⟨p, hp, ?_⟩
    change t - aK6 p < 0
    change aK6 p = (t + 2) / 2 at hpt
    linarith [ht.2]
  have adH : ∃ q ∈ interior base, A q = 0 := by
    exact ⟨q, hq, sub_eq_zero.mpr hqt.symm⟩
  have hcopy := bNf
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, oD, _⟩, _⟩, _⟩ := hcopy
  have hcv : Convex ℝ base := by rw [bD3]; exact convex_convexHull ℝ _
  have h := K.ciR (F := ℝ) hK d0X
    hcv oD A hneg adH (by simp)
  have hcap : {p : ℝ × ℝ | 0 ≤ A p} = {p | aK6 p ≤ t} := by
    ext p
    change 0 ≤ t - aK6 p ↔ aK6 p ≤ t
    exact sub_nonneg
  have lW : {p : ℝ × ℝ | A p = 0} = {p | aK6 p = t} := by
    ext p
    exact sub_eq_zero.trans eq_comm
  rwa [hcap, lW] at h
theorem acPb {t : ℝ} (ht : t ∈ Ioo 0 2) :
    c8 ℝ (frontier base ∩ {p | t ≤ aK6 p})
      (frontier base ∩ {p | aK6 p = t}) := by
  have hmid : t / 2 ∈ Ioo (0 : ℝ) 2 := by
    constructor <;> linarith [ht.1, ht.2]
  obtain ⟨p, hp, hpt⟩ := gfo hmid
  obtain ⟨q, hq, hqt⟩ := gfo ht
  let A := aK6.toAffineMap - AffineMap.const ℝ (ℝ × ℝ) t
  have hneg : ∃ p ∈ interior base, A p < 0 := by
    refine ⟨p, hp, ?_⟩
    change aK6 p - t < 0
    change aK6 p = t / 2 at hpt
    linarith [ht.1]
  have adH : ∃ q ∈ interior base, A q = 0 :=
    ⟨q, hq, sub_eq_zero.mpr hqt⟩
  have hcopy := bNf
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, oD, _⟩, _⟩, _⟩ := hcopy
  have hcv : Convex ℝ base := by rw [bD3]; exact convex_convexHull ℝ _
  have h := K.ciR (F := ℝ) hK d0X
    hcv oD A hneg adH (by simp)
  have hcap : {p : ℝ × ℝ | 0 ≤ A p} = {p | t ≤ aK6 p} := by
    ext p
    change 0 ≤ aK6 p - t ↔ t ≤ aK6 p
    exact sub_nonneg
  have lW : {p : ℝ × ℝ | A p = 0} = {p | aK6 p = t} := by
    ext p
    exact sub_eq_zero
  rwa [hcap, lW] at h
end aoI
end
section
open Set Geometry
namespace Set
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem c8.ciP
    {s q U V W : Set E} {a b : E}
    (hs : c8 (ℝ × ℝ) s q)
    (hU : c8 ℝ U {a, b})
    (hV : c8 ℝ V {a, b})
    (hW : c8 ℝ W {a, b}) (hab : a ≠ b)
    (hUV : U ∩ V ⊆ {a, b}) (lW : U ∪ V = q)
    (kZ : W \ {a, b} ⊆ s \ q) :
    ∃ d₀ d₁ : Set E,
      c8 (ℝ × ℝ) d₀ (U ∪ W) ∧
      c8 (ℝ × ℝ) d₁ (W ∪ V) ∧
      d₀ ∪ d₁ = s ∧ d₀ ∩ d₁ = W ∧ d₀ ∩ q = U ∧ d₁ ∩ q = V := by
  obtain ⟨hqs, C, hC, hcv, hne, e, he, heb⟩ := hs
  have hUs : U ⊆ s := (subset_union_left.trans lW.subset).trans hqs
  have hVs : V ⊆ s := (subset_union_right.trans lW.subset).trans hqs
  have habs : ({a, b} : Set E) ⊆ s := hU.1.trans hUs
  have hWs : W ⊆ s := by
    intro x hx
    by_cases hm : x ∈ ({a, b} : Set E)
    · exact habs hm
    · exact (kZ ⟨hx, hm⟩).1
  have has : a ∈ s := habs (by simp)
  have hbs : b ∈ s := habs (by simp)
  have bjN := he
  obtain ⟨f, hf, heval⟩ := bjN
  obtain ⟨g, hg, ag6⟩ := he.symm
  have hgf : LeftInvOn g f s := by
    intro x hx
    rw [← heval ⟨x, hx⟩, ← ag6, e.symm_apply_apply]
  have hfg : LeftInvOn f g C := by
    intro y hy
    rw [← ag6 ⟨y, hy⟩, ← heval, e.apply_symm_apply]
  have aEP (x : E) (hx : x ∈ s) : f x ∈ C := by
    rw [← heval ⟨x, hx⟩]
    exact (e ⟨x, hx⟩).property
  have aQG (y : ℝ × ℝ) (hy : y ∈ C) : g y ∈ s := by
    rw [← ag6 ⟨y, hy⟩]
    exact (e.symm ⟨y, hy⟩).property
  have hbound (x : E) (hx : x ∈ s) : x ∈ q ↔ f x ∈ frontier C := by
    simpa only [heval] using heb ⟨x, hx⟩
  have aDS : f '' q = frontier C := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hbound x (hqs hx)).mp hx
    · intro hy
      have hyC := hC.isClosed.frontier_subset hy
      refine ⟨g y, (hbound _ (aQG y hyC)).mpr ?_, hfg hyC⟩
      rwa [hfg hyC]
  have fzi {t : Set E} (ht : t ⊆ s) : g '' (f '' t) = t := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, hyx⟩
      rw [hgf (ht hy)] at hyx
      exact hyx ▸ hy
    · intro hx
      exact ⟨f x, mem_image_of_mem f hx, hgf (ht hx)⟩
  have hgC : g '' C = s := by
    apply Subset.antisymm
    · rintro _ ⟨y, hy, rfl⟩
      exact aQG y hy
    · intro x hx
      exact ⟨f x, aEP x hx, hgf hx⟩
  have aUM : g '' frontier C = q := by
    rw [← aDS]
    exact fzi hqs
  have hUi : c8 ℝ (f '' U) {f a, f b} := by
    simpa only [image_pair] using hU.aqT hf hUs hgf.injOn
  have hVi : c8 ℝ (f '' V) {f a, f b} := by
    simpa only [image_pair] using hV.aqT hf hVs hgf.injOn
  have hWi : c8 ℝ (f '' W) {f a, f b} := by
    simpa only [image_pair] using hW.aqT hf hWs hgf.injOn
  have habi : f a ≠ f b := fun h => hab (hgf.injOn has hbs h)
  have cpE : (f '' U) ∩ (f '' V) ⊆ {f a, f b} := by
    rw [← hgf.injOn.image_inter hUs hVs, ← image_pair]
    exact image_mono hUV
  have eEA : (f '' U) ∪ (f '' V) = frontier C := by
    rw [← image_union, lW, aDS]
  have acRe : (f '' W) \ {f a, f b} ⊆ interior C := by
    rintro _ ⟨⟨x, hx, rfl⟩, hnot⟩
    have hxnot : x ∉ ({a, b} : Set E) := by
      intro hx'
      apply hnot
      rw [← image_pair]
      exact mem_image_of_mem f hx'
    have nkK := kZ ⟨hx, hxnot⟩
    by_contra hni
    exact nkK.2 ((hbound x nkK.1).mpr
      ⟨subset_closure (aEP x nkK.1), hni⟩)
  obtain ⟨D₀, D₁, hD₀, hD₁, oL, agh, bjM, bKd⟩ :=
    hC.acRf hcv hne hUi hVi hWi habi cpE eEA acRe
  have nkL : D₀ ⊆ C := subset_union_left.trans oL.subset
  have nkM : D₁ ⊆ C := subset_union_right.trans oL.subset
  have hd₀ := hD₀.aqT hg nkL hfg.injOn
  have hd₁ := hD₁.aqT hg nkM hfg.injOn
  rw [image_union, fzi hUs, fzi hWs] at hd₀
  rw [image_union, fzi hWs, fzi hVs] at hd₁
  refine ⟨g '' D₀, g '' D₁, hd₀, hd₁, ?_, ?_, ?_, ?_⟩
  · rw [← image_union, oL, hgC]
  · rw [← hfg.injOn.image_inter nkL nkM, agh, fzi hWs]
  · rw [← aUM, ← hfg.injOn.image_inter nkL hC.isClosed.frontier_subset,
      bjM, fzi hUs]
  · rw [← aUM, ← hfg.injOn.image_inter nkM hC.isClosed.frontier_subset,
      bKd, fzi hVs]
end Set
end
section
open Set Geometry alF
namespace gVE
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem acPI
    {f : ((ℝ × ℝ) × ℝ) → E} {r c t : ℝ} (hr : 0 < r)
    (hf : fF f (box r)) (hinj : InjOn f (box r))
    (ht : t ∈ Icc (-r) r) (A : E →ᵃ[ℝ] ℝ) (hA : A.linear ≠ 0)
    (hdim : Module.finrank ℝ E = 3)
    (ju : ∀ p ∈ box r, A (f p) = c + p.1.1)
    {S d : Set E} (adH : ∀ p ∈ box r, f p ∈ S ↔ p.2 = 0)
    (hd : c8 (ℝ × ℝ) d (S ∩ {x | A x = c + t}))
    (aiW : d ⊆ {x | A x = c + t}) :
    d ∩ (f '' slice r (-r) r t) = f '' slice r (-r) 0 t ∨
      d ∩ (f '' slice r (-r) r t) = f '' slice r 0 r t := by
  have hmap : MapsTo (aTH t) (base r) (box r) :=
    fun _ hx => ⟨⟨ht, hx.1⟩, hx.2⟩
  have hcopy := b22 hr
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hcopy
  have sO : fF (aTH t) (base r) :=
    ⟨K, hK, hKs, K.wY (aTH t)⟩
  have hcomp : fF (f ∘ aTH t) (base r) := hf.comp sO hmap
  have iR8 : InjOn (f ∘ aTH t) (base r) := by
    intro x hx y hy heq
    exact acQt t (hinj (hmap hx) (hmap hy) heq)
  let B := A - AffineMap.const ℝ E (c + t)
  have hB : B.linear ≠ 0 := by simpa [B] using hA
  have hdB : d ⊆ {x | B x = 0} := by
    intro x hx
    change A x - (c + t) = 0
    rw [aiW hx, sub_self]
  have hfB : MapsTo (f ∘ aTH t) (base r) {x | B x = 0} := by
    intro x hx
    change A (f (aTH t x)) - (c + t) = 0
    rw [ju _ (hmap hx)]
    exact sub_self (c + t)
  have lW : ∀ x ∈ base r,
      (f ∘ aTH t) x ∈ S ∩ {x | A x = c + t} ↔ x.2 = 0 := by
    intro x hx
    constructor
    · intro hxq
      exact (adH _ (hmap hx)).mp hxq.1
    · intro hx0
      exact ⟨(adH _ (hmap hx)).mpr hx0, ju _ (hmap hx)⟩
  have akj := hcomp.acRT hr iR8
    hd B hB hdim hdB hfB lW
  have himage (a b : ℝ) :
      (f ∘ aTH t) '' (Icc (-r) r ×ˢ Icc a b) = f '' slice r a b t := by
    calc
      (f ∘ aTH t) '' (Icc (-r) r ×ˢ Icc a b) =
          f '' (aTH t '' rectangle r a b) :=
        (image_image f (aTH t) (rectangle r a b)).symm
      _ = f '' slice r a b t := congrArg (f '' ·) (acQu r a b t)
  simpa only [base, himage] using akj
end gVE
end
section
open Set
namespace Set
variable {E : Type*} [Qa E] [Qc ℝ E]
theorem acWd {c : Set E} (A : E → ℝ)
    (hneg : c8 ℝ (c ∩ {x | A x ≤ 0}) (c ∩ {x | A x = 0}))
    (hpos : c8 ℝ (c ∩ {x | 0 ≤ A x}) (c ∩ {x | A x = 0})) :
    IsConnected (c ∩ {x | A x < 0}) ∧ IsConnected (c ∩ {x | 0 < A x}) ∧
      ∀ x ∈ c, A x = 0 →
        x ∈ closure (c ∩ {y | A y < 0}) ∧ x ∈ closure (c ∩ {y | 0 < A y}) := by
  have g0l : (c ∩ {x | A x ≤ 0}) \ (c ∩ {x | A x = 0}) =
      c ∩ {x | A x < 0} := by
    ext x
    constructor
    · intro hx
      exact ⟨hx.1.1, lt_of_le_of_ne hx.1.2 (fun h => hx.2 ⟨hx.1.1, h⟩)⟩
    · intro hx
      have hxA : A x < 0 := hx.2
      exact ⟨⟨hx.1, hxA.le⟩, fun h => hxA.ne h.2⟩
  have g0m : (c ∩ {x | 0 ≤ A x}) \ (c ∩ {x | A x = 0}) =
      c ∩ {x | 0 < A x} := by
    ext x
    constructor
    · intro hx
      exact ⟨hx.1.1, lt_of_le_of_ne hx.1.2 (fun h => hx.2 ⟨hx.1.1, h.symm⟩)⟩
    · intro hx
      have hxA : 0 < A x := hx.2
      exact ⟨⟨hx.1, hxA.le⟩, fun h => hxA.ne' h.2⟩
  refine ⟨g0l ▸ hneg.bnp, g0m ▸ hpos.bnp, ?_⟩
  intro x hx hxA
  constructor
  · rw [← g0l, hneg.closure_sdiff]
    exact ⟨hx, hxA.le⟩
  · rw [← g0m, hpos.closure_sdiff]
    exact ⟨hx, hxA.ge⟩
end Set
namespace Polygon
theorem mHf {E : Type*}
    [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} (P : Polygon E (n + 3)) (hP : P.vH)
    (hinj : Function.Injective P) (A : E → ℝ) (hA : Ql A (P.boundary ℝ))
    (hzero : (P.boundary ℝ ∩ {x | A x = 0}).ncard = 2)
    (hneg : ∃ x ∈ P.boundary ℝ, A x < 0)
    (hpos : ∃ x ∈ P.boundary ℝ, 0 < A x) :
    IsConnected (P.boundary ℝ ∩ {x | A x < 0}) ∧
      IsConnected (P.boundary ℝ ∩ {x | 0 < A x}) ∧
      ∀ x ∈ P.boundary ℝ, A x = 0 →
        x ∈ closure (P.boundary ℝ ∩ {y | A y < 0}) ∧
          x ∈ closure (P.boundary ℝ ∩ {y | 0 < A y}) := by
  obtain ⟨a, b, hab, hmarks⟩ := ncard_eq_two.mp hzero
  obtain ⟨hn, hp⟩ := P.kk4 hP hinj A hA hab hmarks hneg hpos
  rw [← hmarks] at hn hp
  exact Set.acWd A hn hp
end Polygon
end
section
open Set Geometry alF cwG
namespace Geometry
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
structure cjn (ψ : (ℝ × ℝ) → E) (F S g : Set E)
    (p q : E) (A : E →ₗ[ℝ] ℝ) (t z : ℝ) : Prop where
  disk : c8 (ℝ × ℝ) (ψ '' (uIcc 0 t ×ˢ uIcc 0 z))
    ((ψ '' aZg 0 t 0 z) ∪ (ψ '' aZg t 0 z 0))
  inner : c8 ℝ (ψ '' aZg 0 t 0 z) {ψ (0, z), ψ (t, 0)}
  outer : c8 ℝ (ψ '' aZg t 0 z 0) {ψ (0, z), ψ (t, 0)}
  kou : (ψ '' aZg 0 t 0 z) ∩ (ψ '' aZg t 0 z 0) =
    {ψ (0, z), ψ (t, 0)}
  vertical : c8 ℝ (ψ '' ({0} ×ˢ uIcc 0 z)) {p, ψ (0, z)}
  horizontal : c8 ℝ (ψ '' (uIcc 0 t ×ˢ {0})) {p, ψ (t, 0)}
  acVP : (ψ '' ({0} ×ˢ uIcc 0 z)) ∩ (ψ '' (uIcc 0 t ×ˢ {0})) = {p}
  c1g : ψ '' (uIcc 0 t ×ˢ uIcc 0 z) ⊆ F
  gXv : (ψ '' (uIcc 0 t ×ˢ uIcc 0 z)) ∩ g = ψ '' aZg 0 t 0 z
  nly : ψ '' ({0} ×ˢ uIcc 0 z) ⊆ F ∩ {x | A x = 0}
  nlz : ψ '' (uIcc 0 t ×ˢ {0}) ⊆ F ∩ S
  iZf : ψ (0, z) ∈ ((ψ '' ({0} ×ˢ uIcc 0 z)) ∩ g) \ {p, q}
  koq : ψ (t, 0) ∈ ((ψ '' (uIcc 0 t ×ˢ {0})) ∩ g) \ {p, q}
  rl7 : ψ (0, z) ≠ ψ (t, 0)
  acVQ : (ψ '' aZg t 0 z 0) \ {ψ (0, z), ψ (t, 0)} ⊆ gᶜ
  acVR : q ∉ ψ '' (uIcc 0 t ×ˢ uIcc 0 z)
  i4r : q ∉ ψ '' ({0} ×ˢ uIcc 0 z)
  acVS : q ∉ ψ '' (uIcc 0 t ×ˢ {0})
theorem fF.acVT
    {ψ : (ℝ × ℝ) → E} {F S g : Set E} {p q : E} {r : ℝ}
    (hψ : fF ψ (base r)) (hinj : Function.Injective ψ)
    (aV4 : ψ 0 = p) (hr : 0 < r) (hq : q ∉ ψ '' base r)
    (A : E →ₗ[ℝ] ℝ) (r7 : g = F ∩ (S ∪ {x | A x = 0}))
    (cW : ψ '' base r ⊆ F) (ju : ∀ x : ℝ × ℝ, A (ψ x) = x.1)
    (awY : ∀ x ∈ base r, ψ x ∈ S ↔ x.2 = 0)
    {t z : ℝ} (ht : t ≠ 0) (hz : z ≠ 0) (htr : |t| ≤ r) (hzr : |z| ≤ r) :
    cjn ψ F S g p q A t z := by
  have hzero : (0 : ℝ × ℝ) ∈ base r :=
    ⟨⟨neg_nonpos.mpr hr.le, hr.le⟩, neg_nonpos.mpr hr.le, hr.le⟩
  have afm : (uIcc 0 t ×ˢ uIcc 0 z) ⊆ base r :=
    prod_mono (uIcc_subset_Icc ⟨neg_nonpos.mpr hr.le, hr.le⟩ (abs_le.mp htr))
      (uIcc_subset_Icc ⟨neg_nonpos.mpr hr.le, hr.le⟩ (abs_le.mp hzr))
  have nlA : ψ '' (uIcc 0 t ×ˢ uIcc 0 z) ⊆ F :=
    (image_mono afm).trans cW
  have rLg (x : ℝ × ℝ) (hx : x ∈ uIcc 0 t ×ˢ uIcc 0 z) :
      ψ x ∈ S ↔ x.2 = 0 := awY x (afm hx)
  have hmarks : ({p} : Set E) ⊆ S ∩ {x | A x = 0} := by
    intro x hx
    have hxp : x = p := hx
    rw [hxp]
    refine ⟨aV4 ▸ (awY 0 hzero).mpr rfl, ?_⟩
    change A p = 0
    rw [← aV4, ju]
    rfl
  obtain ⟨hd, hu, hw, huw⟩ := hψ.acJQ hinj ht.symm hz.symm afm
  obtain ⟨hv, hh, hvh⟩ := hψ.acJS hinj ht hz afm
  obtain ⟨hvF, hhF, b0S, dQo, o9⟩ :=
    acVC hinj A ht hz r7 nlA
      ju rLg hmarks
  have hvD : ψ '' ({0} ×ˢ uIcc 0 z) ⊆ ψ '' (uIcc 0 t ×ˢ uIcc 0 z) := by
    apply image_mono
    rintro x ⟨hx, hy⟩
    exact ⟨hx ▸ left_mem_uIcc, hy⟩
  have hhD : ψ '' (uIcc 0 t ×ˢ {0}) ⊆ ψ '' (uIcc 0 t ×ˢ uIcc 0 z) := by
    apply image_mono
    rintro x ⟨hx, hy⟩
    exact ⟨hx, hy ▸ left_mem_uIcc⟩
  have hqD : q ∉ ψ '' (uIcc 0 t ×ˢ uIcc 0 z) := fun hx => hq (image_mono afm hx)
  have hqV : q ∉ ψ '' ({0} ×ˢ uIcc 0 z) := fun hx => hqD (hvD hx)
  have hqH : q ∉ ψ '' (uIcc 0 t ×ˢ {0}) := fun hx => hqD (hhD hx)
  refine {
    disk := hd
    inner := hu
    outer := hw
    kou := huw
    vertical := by simpa only [aV4] using hv
    horizontal := by simpa only [aV4] using hh
    acVP := by simpa only [aV4] using hvh
    c1g := nlA
    gXv := rK3 A r7 nlA ju rLg
    nly := hvF
    nlz := hhF
    iZf := ⟨b0S.1, ?_⟩
    koq := ⟨dQo.1, ?_⟩
    rl7 := ?_
    acVQ := o9
    acVR := hqD
    i4r := hqV
    acVS := hqH }
  · rintro (heq | heq)
    · exact b0S.2 heq
    · exact hqV (heq ▸ b0S.1.1)
  · rintro (heq | heq)
    · exact dQo.2 heq
    · exact hqH (heq ▸ dQo.1.1)
  · intro heq
    exact ht (congrArg Prod.fst (hinj heq)).symm
theorem acVV
    {ψ : (ℝ × ℝ) → E} (hinj : Function.Injective ψ) {p : E}
    (aV4 : ψ 0 = p) {r : ℝ} (hr : 0 ≤ r) :
    (ψ '' ({0} ×ˢ uIcc 0 (-r))) ∩ (ψ '' ({0} ×ˢ uIcc 0 r)) = {p} ∧
    (ψ '' (uIcc 0 (-r) ×ˢ {0})) ∩ (ψ '' (uIcc 0 r ×ˢ {0})) = {p} := by
  have hv : ({(0 : ℝ)} ×ˢ uIcc 0 (-r)) ∩ ({0} ×ˢ uIcc 0 r) = {(0 : ℝ × ℝ)} := by
    rw [uIcc_of_ge (neg_nonpos.mpr hr), uIcc_of_le hr]
    ext x
    constructor
    · rintro ⟨⟨hx, _, hx0⟩, _, h0x, _⟩
      exact Prod.ext hx (le_antisymm hx0 h0x)
    · rintro rfl
      exact ⟨⟨rfl, neg_nonpos.mpr hr, le_rfl⟩, rfl, le_rfl, hr⟩
  have hh : (uIcc 0 (-r) ×ˢ {(0 : ℝ)}) ∩ (uIcc 0 r ×ˢ {0}) = {(0 : ℝ × ℝ)} := by
    rw [uIcc_of_ge (neg_nonpos.mpr hr), uIcc_of_le hr]
    ext x
    constructor
    · rintro ⟨⟨⟨_, hx0⟩, hx⟩, ⟨h0x, _⟩, _⟩
      exact Prod.ext (le_antisymm hx0 h0x) hx
    · rintro rfl
      exact ⟨⟨⟨neg_nonpos.mpr hr, le_rfl⟩, rfl⟩, ⟨le_rfl, hr⟩, rfl⟩
  constructor
  · rw [← image_inter hinj, hv, image_singleton, aV4]
  · rw [← image_inter hinj, hh, image_singleton, aV4]
end Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem acMA
    {C S : Set E} (H : Finset (E →ₗ[ℝ] ℝ))
    (hC : C = {x | ∀ A ∈ H, A x ≤ 1})
    (e : E ≃L[ℝ] ((ℝ × ℝ) × ℝ)) (A : E →ₗ[ℝ] ℝ)
    (ju : ∀ x : E, (e x).1.1 = A x)
    {p q : E} (hp : p ∈ frontier C) (hpq : p ≠ q) {σ : ℝ} (hσ : σ ≠ 0)
    (hep : e p = ((0, σ), 0))
    {U : Set E} (hU : IsOpen U) (hpU : p ∈ U)
    (hS : ∀ x ∈ U, x ∈ S ↔ (e x).2 = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : (ℝ × ℝ) → ℝ) (ψ : (ℝ × ℝ) → E) (V : Set E) (r : ℝ),
      Qi f ∧ f 0 = 1 ∧ Qi ψ ∧ Function.Injective ψ ∧
      ψ 0 = p ∧ IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧ q ∉ V ∧ r ∈ Ioo 0 ε ∧
      fF ψ (base r) ∧ ψ '' base r ⊆ frontier C ∩ V ∧
      (∀ x, e (ψ x) = ((x.1, σ * f x), x.2)) ∧
      (∀ x, A (ψ x) = x.1) ∧
      (∀ x ∈ base r, ψ x ∈ S ↔ x.2 = 0) ∧
      c8 (ℝ × ℝ) (ψ '' base r) (ψ '' bgk r) ∧
      (∀ T ⊆ base r,
        (frontier C ∩ V) ∩ (fun x => ((e x).1.1, (e x).2)) ⁻¹' T = ψ '' T) ∧
      (∃ O : Set E, IsOpen O ∧ p ∈ O ∧ frontier C ∩ O ⊆ ψ '' base r) ∧
      ∀ t z : ℝ, t ≠ 0 → z ≠ 0 → |t| ≤ r → |z| ≤ r →
        cjn ψ (frontier C) S (frontier C ∩ (S ∪ {x | A x = 0}))
          p q A t z := by
  have dAL : p ∈ U ∩ ({q} : Set E)ᶜ := ⟨hpU, hpq⟩
  obtain ⟨f, ψ, V, r, hf, hfzero, hψ, hinj, aV4, hV, hpV, hVU, hr,
    i4M, gfx, aae, dJW, rLh, hball, adD, bUS⟩ :=
    acVW H hC e A ju hp hσ hep
      (hU.inter isClosed_singleton.isOpen_compl) dAL
      (fun x hx => hS x hx.1) hε
  have hqV : q ∉ V := fun hx => (hVU hx).2 rfl
  have cZY : q ∉ ψ '' base r := fun hx => hqV (gfx hx).2
  refine ⟨f, ψ, V, r, hf, hfzero, hψ, hinj, aV4, hV, hpV,
    fun x hx => (hVU hx).1, hqV, hr, i4M, gfx, aae, dJW,
    rLh, hball, adD, bUS, ?_⟩
  intro t z ht hz htr hzr
  exact i4M.acVT hinj aV4 hr.1 cZY A rfl
    (fun x hx => (gfx hx).1) dJW rLh ht hz htr hzr
end Geometry.SimplicialComplex
end
section
open Set Geometry unitInterval
namespace OpenPartialHomeomorph
theorem mPn
    {M E D ι : Type*} [TopologicalSpace M] [T2Space M] [LocallyCompactSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    (e : ι → OpenPartialHomeomorph M E)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz E)
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source)
    (S : SimplicialComplex ℝ D) (hS : S.faces.Finite)
    {f : D → M} (hf : e5 e f S.space)
    {W : Set M} (hW : IsOpen W) (hfW : MapsTo f S.space W)
    {r : M → ℝ} (hr : Continuous r)
    (aYp : ∀ i, k7 (r ∘ (e i).symm) (e i).target) :
    ∃ (z : M → ℝ) (Q : Set M), IsCompact Q ∧ Q ⊆ W ∧
      Continuous z ∧ (∀ x, x ∉ Q → z x = 0) ∧
      (∀ i, k7 (z ∘ (e i).symm) (e i).target) ∧
      (∀ x ∈ f '' S.space, z x = 1) ∧
      ∀ c : ℝ, 0 < c → c < 1 →
        let P : Set M := {x | c ≤ z x}
        let O : Set M := {x | c < z x}
        IsCompact P ∧ IsOpen O ∧ f '' S.space ⊆ O ∧ O ⊆ P ∧ P ⊆ W ∧
          ∃ (a : C(O, O))
            (H : (ContinuousMap.id O).HomotopyRel a {x : O | (x : M) ∈ f '' S.space}),
            range a = {x : O | (x : M) ∈ f '' S.space} ∧
            (∀ (t : I) (x : O), 0 ≤ r x → 0 ≤ r (H (t, x))) ∧
            (∀ (t : I) (x : O), r x = 0 → r (H (t, x)) = 0) ∧
            ∀ (t : I) (x : O), z (H (t, x)) =
              (1 - (t : ℝ)) * z x + (t : ℝ) := by
  classical
  let A : Set M := f '' S.space
  have hA : IsCompact A :=
    (S.adC hS).image_of_continuousOn hf.continuousOn
  have hAW : A ⊆ W := by
    rintro _ ⟨x, hx, rfl⟩
    exact hfW hx
  obtain ⟨s, G, C, K, B, hC, hAC, hCW, hK, hG, anu, hGr, _, hBG, _⟩ :=
    mW4 e lV hcover hr aYp hA hW hAW
  let ell : ((s → ℝ × E) × ℝ) →ᵃ[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (s → ℝ × E) ℝ).toContinuousAffineMap.toAffineMap
  have gfz (x : M) : ell (G x) = r x := hGr x
  let n := hK.toFinset.sup Finset.card
  have hn (b : Finset ((s → ℝ × E) × ℝ)) (hb : b ∈ K.faces) : b.card ≤ n + 1 :=
    (Finset.le_sup (hK.mem_toFinset.mpr hb)).trans (Nat.le_succ n)
  obtain ⟨L, hL, hLK, _, nlF⟩ := K.i4S hK hn ell
  let B' : C ≃ₜ L.space := B.trans (Homeomorph.setCongr hLK.aaN.symm)
  have hBG' (x : C) : (B' x : (s → ℝ × E) × ℝ) = G x := hBG x
  have hGf : fF (G ∘ f) S.space :=
    hf.aQN S hS anu
  obtain ⟨J, hJ, hJs⟩ := hGf.a9z
  have hJA : J.space = G '' A := hJs.trans (image_image G f S.space).symm
  obtain ⟨z, Q, hQ, hQC, hz, cv8, ejL, hzA, oW⟩ :=
    acRr e hC hAC L J hL hJ B' G hG anu
      hBG' hJA ell nlF
  refine ⟨z, Q, hQ, hQC.trans (interior_subset.trans hCW), hz, cv8, ejL, hzA, ?_⟩
  intro c hc hc1
  obtain ⟨hP, hO, hAO, hOP, hPC, a, H, ha, hpos, hzero, al5⟩ := oW c hc hc1
  have bzQ : range a = {x : {y : M | c < z y} | (x : M) ∈ A} := by
    change Subtype.val '' range a = A at ha
    ext x
    constructor
    · intro hx
      exact ha.subset (mem_image_of_mem Subtype.val hx)
    · intro hx
      obtain ⟨y, hy, hyx⟩ := ha.superset hx
      exact (Subtype.ext hyx : y = x) ▸ hy
  refine ⟨hP, hO, hAO, hOP, hPC.trans (interior_subset.trans hCW),
    a, H, bzQ, ?_, ?_, al5⟩
  · intro t x hx
    simpa only [gfz] using hpos t x (by simpa only [gfz] using hx)
  · intro t x hx
    simpa only [gfz] using hzero t x (by simpa only [gfz] using hx)
end OpenPartialHomeomorph
end
section
open Set alF
namespace OpenPartialHomeomorph
variable {E : Type*} [Qa E] [Qc ℝ E]
theorem rNt
    (H : Qb E ((ℝ × ℝ) × ℝ))
    (f : ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E) {R c k : ℝ} (hk : 0 < k)
    (yI : ∀ u ∈ box R,
      H (f u) = ((u.1.1, c + k * u.1.2), u.2))
    {y : (ℝ × ℝ) × ℝ} (hy : y ∈ H.target)
    (j8 : H.symm y ∈ f '' box R) :
    (f.symm (H.symm y)).1.1 = y.1.1 ∧
      (f.symm (H.symm y)).2 = y.2 ∧
      y.1.2 = c + k * (f.symm (H.symm y)).1.2 ∧
      (0 ≤ (f.symm (H.symm y)).1.2 ↔ c ≤ y.1.2) ∧
      ((f.symm (H.symm y)).1.2 ≤ 0 ↔ y.1.2 ≤ c) := by
  obtain ⟨u, hu, hfu⟩ := j8
  have jU : f.symm (H.symm y) = u := by
    rw [← hfu, f.symm_apply_apply]
  have hvalue : ((u.1.1, c + k * u.1.2), u.2) = y :=
    (yI u hu).symm.trans ((congrArg H hfu).trans (H.right_inv hy))
  have ht := congrArg (fun x : (ℝ × ℝ) × ℝ => x.1.1) hvalue
  change u.1.1 = y.1.1 at ht
  have hz := congrArg (fun x : (ℝ × ℝ) × ℝ => x.2) hvalue
  change u.2 = y.2 at hz
  have hs := congrArg (fun x : (ℝ × ℝ) × ℝ => x.1.2) hvalue
  change c + k * u.1.2 = y.1.2 at hs
  rw [jU]
  refine ⟨ht, hz, hs.symm, ?_, ?_⟩
  · constructor
    · intro h
      have hm := mul_nonneg hk.le h
      linarith
    · intro h
      exact nonneg_of_mul_nonneg_right (by linarith) hk
  · constructor
    · intro h
      have hm := mul_nonpos_of_nonneg_of_nonpos hk.le h
      linarith
    · intro h
      exact nonpos_of_mul_nonpos_right (by linarith) hk
theorem acQ5
    (H₀ H₁ : Qb E ((ℝ × ℝ) × ℝ))
    (f : ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E) {r R a₀ b₀ a₁ b₁ k₀ k₁ : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hab₀ : a₀ ≤ b₀) (hab₁ : a₁ ≤ b₁)
    (hk₀ : 0 < k₀) (hk₁ : 0 < k₁)
    (hP₀ : (Icc (-r) r ×ˢ Icc a₀ b₀) ×ˢ Icc (-r) r ⊆ H₀.target)
    (hP₁ : (Icc (-r) r ×ˢ Icc a₁ b₁) ×ˢ Icc (-r) r ⊆ H₁.target)
    (gaU : f '' box R ⊆ H₀.source) (gaV : f '' box R ⊆ H₁.source)
    (rNu : ∀ u ∈ box R,
      H₀ (f u) = ((u.1.1, b₀ + k₀ * u.1.2), u.2))
    (jjs : ∀ u ∈ box R,
      H₁ (f u) = ((u.1.1, a₁ + k₁ * u.1.2), u.2))
    (eq7 :
      (H₀.symm '' ((Icc (-r) r ×ˢ Icc a₀ b₀) ×ˢ Icc (-r) r)) ∩
        (H₁.symm '' ((Icc (-r) r ×ˢ Icc a₁ b₁) ×ˢ Icc (-r) r)) ⊆ f '' box R) :
    (H₀.symm '' ((Icc (-r) r ×ˢ Icc a₀ b₀) ×ˢ Icc (-r) r)) ∩
      (H₁.symm '' ((Icc (-r) r ×ˢ Icc a₁ b₁) ×ˢ Icc (-r) r)) =
        f '' ((Icc (-r) r ×ˢ {0}) ×ˢ Icc (-r) r) := by
  have ahM : Icc (-r) r ⊆ Icc (-R) R := by
    intro x hx
    exact ⟨(neg_le_neg hrR).trans hx.1, hx.2.trans hrR⟩
  ext x
  constructor
  · intro hx
    have bIB := eq7 hx
    obtain ⟨y₀, hy₀, rNv⟩ := hx.1
    obtain ⟨y₁, hy₁, rNw⟩ := hx.2
    have hc₀ := H₀.rNt f hk₀ rNu (hP₀ hy₀)
      (rNv.symm ▸ bIB)
    have hc₁ := H₁.rNt f hk₁ jjs (hP₁ hy₁)
      (rNw.symm ▸ bIB)
    rw [rNv] at hc₀
    rw [rNw] at hc₁
    have hs₀ : (f.symm x).1.2 ≤ 0 := hc₀.2.2.2.2.mpr hy₀.1.2.2
    have hs₁ : 0 ≤ (f.symm x).1.2 := hc₁.2.2.2.1.mpr hy₁.1.2.1
    have ht : (f.symm x).1.1 ∈ Icc (-r) r := hc₀.1.symm ▸ hy₀.1.1
    have hz : (f.symm x).2 ∈ Icc (-r) r := hc₀.2.1.symm ▸ hy₀.2
    exact ⟨f.symm x, ⟨⟨ht, le_antisymm hs₀ hs₁⟩, hz⟩, f.apply_symm_apply x⟩
  · rintro ⟨u, hu, rfl⟩
    have hs : u.1.2 = 0 := hu.1.2
    have hR : 0 ≤ R := hr.le.trans hrR
    have huR : u ∈ box R :=
      ⟨⟨ahM hu.1.1, hs.symm ▸ ⟨neg_nonpos.mpr hR, hR⟩⟩, ahM hu.2⟩
    have e5j : H₀ (f u) = ((u.1.1, b₀), u.2) := by
      rw [rNu u huR, hs, mul_zero, add_zero]
    have dKo : H₁ (f u) = ((u.1.1, a₁), u.2) := by
      rw [jjs u huR, hs, mul_zero, add_zero]
    constructor
    · refine ⟨((u.1.1, b₀), u.2), ⟨⟨hu.1.1, hab₀, le_rfl⟩, hu.2⟩, ?_⟩
      rw [← e5j]
      exact H₀.left_inv (gaU ⟨u, huR, rfl⟩)
    · refine ⟨((u.1.1, a₁), u.2), ⟨⟨hu.1.1, le_rfl, hab₁⟩, hu.2⟩, ?_⟩
      rw [← dKo]
      exact H₁.left_inv (gaV ⟨u, huR, rfl⟩)
end OpenPartialHomeomorph
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [Qf E]
  {ι : Type*} [Finite ι] [Nonempty ι]
theorem ac4S
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hz : (0 : E) ∈ K.vertices) (hint : (0 : E) ∈ interior K.space)
    (c : E ≃L[ℝ] (ι → ℝ)) :
    c8 E (K.jZ 0).space (K.link 0).space := by
  obtain ⟨C, L, _, hC, hcv, hC0, hCU, hdisj, hlocal, hL, hrep, _, _⟩ :=
    K.fuz hK hz isOpen_interior hint c
  have oL : (K.jZ 0).space ∩ frontier C = frontier C := by
    apply inter_eq_right.mpr
    intro x hx
    have hxC := hC.isClosed.frontier_subset hx
    exact (hlocal.subset ⟨interior_subset (hCU hxC), hxC⟩).1
  obtain ⟨e, he⟩ := K.rMT
    hK hC hcv hC0 hdisj L hL hrep
  let d := e.trans (Homeomorph.setCongr oL)
  have hd : d.f8 := he.setCongr rfl oL
  obtain ⟨x, hx⟩ := nonempty_frontier_iff.mpr
    ⟨⟨0, interior_subset hC0⟩, hC.ne_univ⟩
  have hne : (K.link 0).space.Nonempty := ⟨d.symm ⟨x, hx⟩, (d.symm ⟨x, hx⟩).property⟩
  exact hd.rI1 K hK hz hne hC hcv hC0
theorem f8D
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {p : E} (hp : p ∈ K.vertices) (hint : p ∈ interior K.space)
    (c : E ≃L[ℝ] (ι → ℝ)) :
    c8 E (K.jZ p).space (K.link p).space := by
  classical
  let a : E ≃ᴬ[ℝ] E := ContinuousAffineEquiv.constVAdd ℝ E (-p)
  have hap : a p = 0 := by change -p + p = 0; exact neg_add_cancel p
  let hf := K.wY a.toContinuousAffineMap
  have hinj : InjOn (a.toContinuousAffineMap : E → E) K.space :=
    fun _ _ _ _ h => a.injective h
  let J := hf.afc hinj
  have hJ : J.faces.Finite := hf.apx hinj hK
  have bpr : (J.jZ 0).space = a '' (K.jZ p).space := by
    have h := hf.df7 hinj hp
    change (J.jZ (a p)).space = a '' (K.jZ p).space at h
    simpa only [hap] using h
  have a2e : (J.link 0).space = a '' (K.link p).space := by
    have h := hf.blI hinj hp
    change (J.link (a p)).space = a '' (K.link p).space at h
    simpa only [hap] using h
  have hzJ : (0 : E) ∈ J.vertices := by
    rw [hf.aTS hinj]
    exact ⟨p, hp, hap⟩
  have dmh : (0 : E) ∈ interior J.space := by
    change (0 : E) ∈ interior (hf.afc hinj).space
    rw [hf.akX hinj]
    change (0 : E) ∈ interior (a.toHomeomorph '' K.space)
    rw [← a.toHomeomorph.image_interior]
    exact ⟨p, hint, hap⟩
  have hball := J.ac4S hJ hzJ dmh c
  have wL (S : Set E) : a.symm '' (a '' S) = S := by simp
  have himage := hball.affine_image a.symm.toContinuousAffineMap a.symm.injective.injOn
  change c8 E
    (a.symm '' (J.jZ 0).space) (a.symm '' (J.link 0).space) at himage
  simpa only [bpr, a2e, wL] using himage
end Geometry.SimplicialComplex
end
section
open Set
namespace Set
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem c8.ftW
    {U V : Set E} {a b : E}
    (hU : c8 ℝ U {a, b})
    (hV : c8 ℝ V {a, b})
    (hUV : U ⊆ V) (hab : a ≠ b) : U = V := by
  obtain ⟨e, _, hea, heb⟩ := hV.aDH hab
  let f : U → ℝ := fun x => (e.symm ⟨x, hUV x.property⟩ : ℝ)
  have hf : Qi f := continuous_subtype_val.comp
    (e.symm.continuous.comp (continuous_subtype_val.subtype_mk fun x => hUV x.property))
  letI : ConnectedSpace U := isConnected_iff_connectedSpace.mp hU.isConnected
  have apV (t : Icc (0 : ℝ) 1) (ht : (e t : E) ∈ U) :
      (t : ℝ) ∈ range f := by
    refine ⟨⟨e t, ht⟩, ?_⟩
    change ((e.symm (e t) : Icc (0 : ℝ) 1) : ℝ) = t
    rw [e.symm_apply_apply]
  have hzero : (0 : ℝ) ∈ range f :=
    apV ⟨0, ⟨le_rfl, zero_le_one⟩⟩ (hea.symm ▸ hU.1 (by simp))
  have hone : (1 : ℝ) ∈ range f :=
    apV ⟨1, ⟨zero_le_one, le_rfl⟩⟩ (heb.symm ▸ hU.1 (by simp))
  have hall : Icc (0 : ℝ) 1 ⊆ range f :=
    (isPreconnected_range hf).Icc_subset hzero hone
  apply Subset.antisymm hUV
  intro x hx
  obtain ⟨u, hu⟩ := hall (e.symm ⟨x, hx⟩).property
  have heq : e.symm ⟨u, hUV u.property⟩ = e.symm ⟨x, hx⟩ := Subtype.ext hu
  have hux : (u : E) = x := congrArg Subtype.val (e.symm.injective heq)
  exact hux ▸ u.property
theorem c8.bG2
    {s q U : Set E} {a b : E}
    (hs : c8 (ℝ × ℝ) s q)
    (hU : c8 ℝ U {a, b})
    (hUq : U ⊆ q) (hab : a ≠ b) :
    ∃ V : Set E, c8 ℝ V {a, b} ∧
      U ∪ V = q ∧ U ∩ V = {a, b} := by
  obtain ⟨V, W, hV, hW, hVW, hinter⟩ := hs.b3g
    (hUq (hU.1 (by simp))) (hUq (hU.1 (by simp))) hab
  have hcover : U \ {a, b} ⊆ V ∪ W := sdiff_subset.trans (hUq.trans hVW.symm.subset)
  have kH : U ⊆ V ∨ U ⊆ W := by
    by_cases hsub : U \ {a, b} ⊆ V
    · left
      intro x hx
      by_cases hm : x ∈ ({a, b} : Set E)
      · exact hV.1 hm
      · exact hsub ⟨hx, hm⟩
    · right
      obtain ⟨x, hx, hxV⟩ := not_subset.mp hsub
      have hxW : x ∈ W := (hcover hx).resolve_left hxV
      intro y hy
      by_cases hym : y ∈ ({a, b} : Set E)
      · exact hW.1 hym
      · by_contra hyW
        have hyV : y ∈ V := (hcover ⟨hy, hym⟩).resolve_right hyW
        obtain ⟨z, hz, mKm⟩ :=
          isPreconnected_closed_iff.mp hU.bnp.isPreconnected V W
            hV.isCompact.isClosed hW.isCompact.isClosed hcover
            ⟨y, ⟨hy, hym⟩, hyV⟩ ⟨x, hx, hxW⟩
        exact hz.2 (hinter.subset mKm)
  rcases kH with hUV | hUW
  · have heq := hU.ftW hV hUV hab
    exact ⟨W, hW, heq.symm ▸ hVW, heq.symm ▸ hinter⟩
  · have heq := hU.ftW hW hUW hab
    refine ⟨V, hV, ?_, ?_⟩
    · rw [heq, union_comm]
      exact hVW
    · rw [heq, inter_comm]
      exact hinter
end Set
end
section
open Set
theorem IsPreconnected.e1s
    {X : Type*} [Qd X] {S D : Set X}
    (hS : IsPreconnected S) (hdis : Disjoint S (frontier D))
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) : x ∈ D ↔ y ∈ D := by
  have lU {z : X} (hzS : z ∈ S) (hzD : z ∈ D) : z ∈ interior D := by
    by_contra hz
    exact disjoint_left.mp hdis hzS ⟨subset_closure hzD, hz⟩
  have cW : Disjoint (frontier (interior D)) S :=
    disjoint_left.mpr (fun _ hz hzS =>
      disjoint_left.mp hdis hzS (frontier_interior_subset hz))
  constructor
  · intro hxD
    exact interior_subset ((hS.aTT isOpen_interior cW
      ⟨x, hx, lU hx hxD⟩) hy)
  · intro hyD
    exact interior_subset ((hS.aTT isOpen_interior cW
      ⟨y, hy, lU hy hyD⟩) hx)
namespace Set
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem c8.rK2
    {d q T : Set E} (hd : c8 (ℝ × ℝ) d q)
    (A : E →ᵃ[ℝ] ℝ) (hA : A.linear ≠ 0) (hdim : Module.finrank ℝ E = 3)
    (aiW : d ⊆ {x | A x = 0})
    (hT : IsPreconnected T) (rN9 : T ⊆ {x | A x = 0})
    (kO : Disjoint T q) {x y : E} (hx : x ∈ T) (hy : y ∈ T) :
    x ∈ d ↔ y ∈ d := by
  obtain ⟨a, R, _, hleft, _⟩ := A.ccX (F := ℝ × ℝ) hA
    (by simpa [Module.finrank_prod] using hdim)
  have hR : InjOn R {x | A x = 0} := hleft.injOn
  have hdR := hd.affine_image R (hR.mono aiW)
  have hTR : IsPreconnected (R '' T) := hT.image R R.continuous.continuousOn
  have hdis : Disjoint (R '' T) (frontier (R '' d)) := by
    rw [hdR.aGR rfl]
    apply disjoint_left.mpr
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, heq⟩
    have hvu : v = u := hR (aiW (hd.1 hv)) (rN9 hu) heq
    exact disjoint_left.mp kO hu (hvu ▸ hv)
  have hmem {z : E} (hz : z ∈ T) : R z ∈ R '' d ↔ z ∈ d := by
    constructor
    · rintro ⟨v, hv, heq⟩
      have hvz : v = z := hR (aiW hv) (rN9 hz) heq
      exact hvz ▸ hv
    · intro hzD
      exact mem_image_of_mem R hzD
  exact (hmem hx).symm.trans
    ((hTR.e1s hdis (mem_image_of_mem R hx)
      (mem_image_of_mem R hy)).trans (hmem hy))
end Set
end
section
open Set Geometry
namespace OpenPartialHomeomorph
theorem q21
    {M E ι : Type*} [Qd M]
    [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    (e : ι → Qb M E)
    {w : M → ℝ} (hw : Qi w) {R : Set M} (hR : IsClosed R) {t : ℝ}
    (fq : ∀ x ∈ frontier R,
      ∃ (ell : E →ᴬ[ℝ] ℝ) (v : E) (B : Qb M E),
        ell.contLinear v = 1 ∧ x ∈ B.source ∧ ell (B x) = 0 ∧
        (∀ i, (e i).symm.trans B ∈ jz E) ∧
        ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y))
    (oW : ∀ x : M, w x = t →
      ∃ (ell : E →ᴬ[ℝ] ℝ) (v : E) (B : Qb M E),
        ell.contLinear v = 1 ∧ x ∈ B.source ∧
        (∀ i, (e i).symm.trans B ∈ jz E) ∧
        ∀ y ∈ B.source, ell (B y) = w y)
    (aij : ∀ x ∈ frontier R, w x = t →
      ∃ (ell : E →ᴬ[ℝ] ℝ) (v : E) (B : Qb M E),
        ell.contLinear v = 1 ∧ x ∈ B.source ∧ ell (B x) = 0 ∧
        (∀ i, (e i).symm.trans B ∈ jz E) ∧
        ∀ y ∈ B.source, (y ∈ R ∧ t ≤ w y) ↔ 0 ≤ ell (B y)) :
    ∀ x ∈ frontier {y | y ∈ R ∧ t ≤ w y},
      ∃ (ell : E →ᴬ[ℝ] ℝ) (v : E) (B : Qb M E),
        ell.contLinear v = 1 ∧ x ∈ B.source ∧ ell (B x) = 0 ∧
        (∀ i, (e i).symm.trans B ∈ jz E) ∧
        ∀ y ∈ B.source, (y ∈ R ∧ t ≤ w y) ↔ 0 ≤ ell (B y) := by
  have arT (B : Qb M E)
      (hB : ∀ i, (e i).symm.trans B ∈ jz E) (U : Set M) :
      ∀ i, (e i).symm.trans (B.restr U) ∈ jz E := by
    intro i
    apply (amL _).mpr
    exact ((amL _).mp (hB i)).mono
      ((e i).symm.trans (B.restr U)).open_source (fun z hz => ⟨hz.1, hz.2.1⟩)
  have hclosed : IsClosed {y | y ∈ R ∧ t ≤ w y} :=
    hR.inter (isClosed_le continuous_const hw)
  intro x hx
  have hxN : x ∈ R ∧ t ≤ w x := hclosed.closure_subset hx.1
  by_cases hxt : w x = t
  · by_cases ajL : x ∈ frontier R
    · exact aij x ajL hxt
    · have aga : x ∈ interior R := by
        by_contra hxnot
        exact ajL ⟨subset_closure hxN.1, hxnot⟩
      obtain ⟨ell, v, B, b5D, hxB, aXD, ju⟩ := oW x hxt
      let a0C := ell - ContinuousAffineMap.const ℝ E t
      let C := B.restr (interior R)
      have hxC : x ∈ C.source := ⟨hxB, by simpa only [interior_interior] using aga⟩
      refine ⟨a0C, v, C, ?_, hxC, ?_, arT B aXD _, ?_⟩
      · simpa only [a0C, ContinuousAffineMap.sub_contLinear,
          ContinuousAffineMap.const_contLinear, sub_zero] using b5D
      · change ell (B x) - t = 0
        rw [ju x hxB, hxt, sub_self]
      · intro y hy
        have hyR : y ∈ R := interior_subset (interior_subset hy.2)
        change (y ∈ R ∧ t ≤ w y) ↔ 0 ≤ ell (B y) - t
        rw [ju y hy.1]
        simp only [hyR, true_and, sub_nonneg]
  · have hstrict : t < w x := lt_of_le_of_ne hxN.2 (Ne.symm hxt)
    let U : Set M := {y | t < w y}
    have hU : IsOpen U := isOpen_lt continuous_const hw
    have ajL : x ∈ frontier R := by
      refine ⟨subset_closure hxN.1, ?_⟩
      intro aga
      apply hx.2
      exact interior_maximal
        (show interior R ∩ U ⊆ {y | y ∈ R ∧ t ≤ w y} from
          fun y hy => ⟨interior_subset hy.1, (show t < w y from hy.2).le⟩)
        (isOpen_interior.inter hU) ⟨aga, hstrict⟩
    obtain ⟨ell, v, B, b5D, hxB, egM, aXD, hBR⟩ := fq x ajL
    let C := B.restr U
    have hxC : x ∈ C.source := ⟨hxB, hU.interior_eq.symm ▸ hstrict⟩
    refine ⟨ell, v, C, b5D, hxC, egM, arT B aXD U, ?_⟩
    intro y hy
    have hyU : y ∈ U := interior_subset hy.2
    have ac4N : t < w y := hyU
    change (y ∈ R ∧ t ≤ w y) ↔ 0 ≤ ell (B y)
    simp only [ac4N.le, and_true, hBR y hy.1]
end OpenPartialHomeomorph
end
section
open Set Geometry
namespace Homeomorph
variable {E F : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F]
theorem f8.acTZ {s : Set E} {t : Set F}
    {e : s ≃ₜ t} (he : e.f8) (H : E ≃ₜ E)
    (hH : ∀ (K : SimplicialComplex ℝ E), K.faces.Finite →
      fF (H : E → E) K.space) :
    ∃ g : (H '' s : Set E) ≃ₜ t, g.f8 := by
  have hcopy := he
  obtain ⟨_, ⟨K, hK, hKs, _⟩, _⟩ := hcopy
  have hHs := hH K hK
  rw [hKs] at hHs
  obtain ⟨F, hF, _⟩ := hHs.akI H.injective.injOn
  exact ⟨F.symm.trans e, hF.symm.trans he⟩
end Homeomorph
namespace Set
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem c8.kuJ
    {s d b : Set E} (hs : c8 (ℝ × ℝ) s b)
    (hd : c8 (ℝ × ℝ) d b) (nZ : s ∩ d = b)
    (H : E ≃ₜ E) (hH : ∀ (K : SimplicialComplex ℝ E), K.faces.Finite →
      fF (H : E → E) K.space) :
    ∃ g : (H '' (s ∪ d) : Set E) ≃ₜ frontier (aoI.aqr 1),
      g.f8 := by
  obtain ⟨e, he, _⟩ := hs.ehc hd nZ
  exact he.acTZ H hH
end Set
end
section
open Set
namespace Set
variable {X ι : Type*} [Qd X] [Finite ι]
theorem IsConnected.acW6 {S : Set X}
    (hS : IsConnected S) (D : ι → Set X) (hD : ∀ i, IsClosed (D i))
    (hdisj : Pairwise (fun i j => Disjoint (D i) (D j)))
    (hcover : S = ⋃ i, D i) : ∃ i, S = D i := by
  classical
  obtain ⟨x, hxS⟩ := hS.nonempty
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcover ▸ hxS)
  let R : Set X := ⋃ j : {j : ι // j ≠ i}, D j
  have hR : IsClosed R := isClosed_iUnion_of_finite (fun j => hD j)
  have hinter : D i ∩ R = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro y ⟨hyi, hyR⟩
    obtain ⟨j, hyj⟩ := mem_iUnion.mp hyR
    exact Set.disjoint_left.mp (hdisj (Ne.symm j.property)) hyi hyj
  have hsub : S ⊆ D i ∪ R := by
    intro y hy
    obtain ⟨j, hyj⟩ := mem_iUnion.mp (hcover ▸ hy)
    by_cases hji : j = i
    · exact Or.inl (hji ▸ hyj)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j, hji⟩, hyj⟩)
  have kH := isPreconnected_iff_subset_of_disjoint_closed.mp hS.isPreconnected
    (D i) R (hD i) hR hsub (by rw [hinter, inter_empty])
  have hleft : S ⊆ D i := kH.resolve_right (fun h => by
    have hx : x ∈ D i ∩ R := ⟨hxi, h hxS⟩
    rw [hinter] at hx
    exact hx)
  refine ⟨i, Subset.antisymm hleft ?_⟩
  intro y hy
  rw [hcover]
  exact mem_iUnion.mpr ⟨i, hy⟩
end Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem abED (K : SimplicialComplex ℝ E)
    (hdim : Module.finrank ℝ E = 3) (A : E →ᵃ[ℝ] ℝ) (hK : K.faces.Finite)
    (hreg : ∀ v ∈ K.vertices, A v ≠ 0)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ e ∈ K.faces, e.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2)
    (hconn : IsConnected (K.space ∩ {x | A x = 0})) :
    ∃ D : Set E, c8 (ℝ × ℝ) D (K.space ∩ {x | A x = 0}) ∧
      D ⊆ {x | A x = 0} ∧ D ∩ K.space = K.space ∩ {x | A x = 0} := by
  classical
  obtain ⟨a, r, hleft, hright, ha⟩ := A.ccX
    (K.abGs A hreg hconn.nonempty)
    (F := ℝ × ℝ) (by simp [hdim, Module.finrank_prod])
  obtain ⟨n, Q, hQ, hcover, hdisj⟩ := K.abQI
    A hK hreg hpure k9 a r hleft hright ha
  have r8 : a ⁻¹' K.space = r '' (K.space ∩ {x | A x = 0}) := by
    ext y
    constructor
    · intro hy
      exact ⟨a y, ⟨hy, ha y⟩, hleft y⟩
    · rintro ⟨x, hx, rfl⟩
      change a (r x) ∈ K.space
      rw [hright hx.2]
      exact hx.1
  have adH : IsConnected (a ⁻¹' K.space) := by
    rw [r8]
    exact hconn.image r r.continuous.continuousOn
  let := K.m3t A hK
  obtain ⟨i, hi⟩ := adH.acW6
    (fun i => (Q i).boundary ℝ) (fun i => (Q i).isClosed_boundary) hdisj hcover
  have fq : a '' (Q i).boundary ℝ = K.space ∩ {x | A x = 0} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hi.symm.subset hy, ha y⟩
    · intro hx
      refine ⟨r x, ?_, hright hx.2⟩
      rw [← hi]
      change a (r x) ∈ K.space
      rw [hright hx.2]
      exact hx.1
  have aj9 := ((Q i).aK1 (hQ i).2 (hQ i).1).affine_image
    a hleft.injective.injOn
  rw [fq] at aj9
  refine ⟨a '' closure (Q i).inside, aj9, ?_, ?_⟩
  · rintro _ ⟨y, _, rfl⟩
    exact ha y
  · apply Subset.antisymm
    · rintro x ⟨⟨y, _, rfl⟩, hxK⟩
      exact ⟨hxK, ha y⟩
    · intro x hx
      exact ⟨aj9.1 hx, hx.1⟩
end Geometry.SimplicialComplex
end
section
open Set Metric Geometry
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F]
  [FiniteDimensional ℝ F]
theorem aapw
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {C : Set E} (hC : Qe C) (hcv : Convex ℝ C)
    (hC0 : (0 : E) ∈ interior C) (oD : K.space = C)
    (A : E →ₗ[ℝ] ℝ) (v : E) (hv : A v = 1)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F + 1) :
    c8 F (frontier C ∩ {x | 0 ≤ A x})
        (frontier C ∩ {x | A x = 0}) ∧
      c8 F (C ∩ {x | A x = 0})
        (frontier C ∩ {x | A x = 0}) := by
  have hA : A ≠ 0 := by
    intro h
    simp [h] at hv
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 hC0
  let r := ε / (‖v‖ + 1)
  have hr : 0 < r := div_pos hε (by positivity)
  have hrv : r * ‖v‖ < ε := by
    change ε / (‖v‖ + 1) * ‖v‖ < ε
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg v]
  have hq : -r • v ∈ interior C := by
    apply hball
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_neg, abs_of_pos hr]
    exact hrv
  have hqA : A (-r • v) < 0 := by
    rw [map_smul, hv, smul_eq_mul, mul_one]
    exact neg_lt_zero.mpr hr
  exact ⟨K.ciR hK hC hcv oD
    A.toAffineMap ⟨-r • v, hq, hqA⟩ ⟨0, hC0, map_zero A⟩ hdim,
    K.qQI hK hC hcv oD A.toAffineMap
      hA ⟨0, hC0, map_zero A⟩ hdim⟩
end Geometry.SimplicialComplex
end
section
open Set
namespace Polygon
local notation "V" => (ℝ × ℝ)
local notation "Z" => (Set.preimage (Prod.snd : (ℝ × ℝ) → ℝ) ({0} : Set ℝ))
theorem coQ {u v : V} (hu : u ∈ Z) (hv : v ∈ Z) :
    segment ℝ u v ⊆ Z := by
  have hZ : Convex ℝ Z := by
    intro x hx y hy a b _ha _hb _hab
    change a * x.2 + b * y.2 = 0
    rw [show x.2 = 0 from hx, show y.2 = 0 from hy, mul_zero, mul_zero, add_zero]
  exact hZ.segment_subset hu hv
theorem kcf {n : ℕ} (P : Polygon V (n + 3))
    (hP : P.vH) (hi : Function.Injective P)
    (hup : ∀ i, 0 ≤ (P i).2) {A : Set V} {u v : V}
    (fq : P.boundary ℝ = A ∪ segment ℝ u v)
    (mJ : A ∩ Z = {u, v}) :
    closure P.inside ∩ Z = segment ℝ u v := by
  have hu : u ∈ Z := (mJ.symm.subset (by simp)).2
  have hv : v ∈ Z := (mJ.symm.subset (by simp)).2
  have kS : closure P.inside ∩ Z = P.boundary ℝ ∩ Z :=
    P.qQg hP hi hup
  rw [kS, fq,
    union_inter_distrib_right, mJ,
    inter_eq_left.mpr (coQ hu hv)]
  exact union_eq_right.mpr (by
    intro x hx
    rcases hx with rfl | rfl
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _)
theorem aayo {n : ℕ} (P : Polygon V (n + 3))
    (hP : P.vH) (hi : Function.Injective P)
    (hup : ∀ i, 0 ≤ (P i).2) : Disjoint P.inside Z := by
  exact disjoint_left.mpr fun _ hx hz =>
    hx.1 (((P.qQg hP hi hup).subset ⟨subset_closure hx, hz⟩).1)
theorem qMQ {m n : ℕ}
    (P : Polygon V (m + 3)) (Q : Polygon V (n + 3))
    (hP : P.vH) (hiP : Function.Injective P)
    (hQ : Q.vH) (hiQ : Function.Injective Q)
    (hup : ∀ i, 0 ≤ (P i).2)
    {A B : Set V} {u v a b : V}
    (hPB : P.boundary ℝ = A ∪ segment ℝ u v)
    (hQB : Q.boundary ℝ = B ∪ segment ℝ a b)
    (hAz : A ∩ Z = {u, v}) (hBz : B ∩ Z = {a, b})
    (hB : c8 ℝ B {a, b}) (hAB : Disjoint A B) :
    Q.inside ⊆ P.inside ∨ Disjoint P.inside (Q.boundary ℝ) := by
  have hu : u ∈ Z := (hAz.symm.subset (by simp)).2
  have hv : v ∈ Z := (hAz.symm.subset (by simp)).2
  have ha : a ∈ Z := (hBz.symm.subset (by simp)).2
  have hb : b ∈ Z := (hBz.symm.subset (by simp)).2
  have kO : B \ {a, b} ⊆ (P.boundary ℝ)ᶜ := by
    intro x hx hxP
    rcases hPB ▸ hxP with hxA | aPP
    · exact disjoint_left.mp hAB hxA hx.1
    · exact hx.2 (hBz.subset ⟨hx.1, coQ hu hv aPP⟩)
  have kH := hB.bnp.isPreconnected.subset_or_subset
    (P.aP6 hP hiP) (P.c4H hP hiP) P.bjK
    (by rw [← P.cwy]; exact kO)
  rcases kH with hin | hout
  · have bLN : B ⊆ closure P.inside := by
      rw [← hB.closure_sdiff]
      exact closure_mono hin
    have mJ := P.kcf hP hiP hup hPB hAz
    have haP : a ∈ segment ℝ u v := mJ.subset ⟨bLN (hB.1 (by simp)), ha⟩
    have hbP : b ∈ segment ℝ u v := mJ.subset ⟨bLN (hB.1 (by simp)), hb⟩
    have acW : segment ℝ a b ⊆ closure P.inside := by
      intro x hx
      exact (mJ.symm.subset ((convex_segment u v).segment_subset haP hbP hx)).1
    apply Or.inl (P.iN2 Q hP hiP hQ hiQ ?_)
    rw [hQB]
    exact union_subset bLN acW
  · have bLN : B ⊆ closure P.outside := by
      rw [← hB.closure_sdiff]
      exact closure_mono hout
    right
    rw [hQB, disjoint_union_right]
    exact ⟨(P.bjK.closure_right (P.aP6 hP hiP)).mono_right bLN,
      (P.aayo hP hiP hup).mono_right
        (coQ ha hb)⟩
end Polygon
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [Qf E]
theorem aarL
    (K N P M : SimplicialComplex ℝ E)
    [Fintype K.faces] [Fintype P.faces] [Fintype M.faces] [Finite N.faces]
    (hPK : P ≤ K) (hMK : M ≤ K) (hNP : N ≤ P) (hNM : N ≤ M)
    (hcover : ∀ p ∈ N.vertices, (K.jZ p).space ⊆ P.space ∪ M.space)
    (hinter : P.space ∩ M.space = N.space) :
    (K.ai9 N).space =
        (P.ai9 N).space ∪ (M.ai9 N).space ∧
      (P.ai9 N).space ∩ (M.ai9 N).space =
        N.space := by
  have hNK : N ≤ K := fun _ ha => hPK (hNP ha)
  constructor
  · rw [K.cVy N,
      P.cVy N,
      M.cVy N]
    apply Subset.antisymm
    · intro x hx
      obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp hx
      have hpK : p ∈ K.vertices := hNK hp
      have ciO : x ∈ (K.jZ p).space := by
        apply K.mGX hpK
        rwa [← K.bNp hpK]
      rcases hcover p hp ciO with hxP | hxM
      · exact Or.inl (mem_iUnion₂.mpr ⟨p, hp,
          (K.aQO P hPK {p}).subset ⟨hxp, hxP⟩⟩)
      · exact Or.inr (mem_iUnion₂.mpr ⟨p, hp,
          (K.aQO M hMK {p}).subset ⟨hxp, hxM⟩⟩)
    · intro x hx
      rcases hx with hxP | hxM
      · obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp hxP
        exact mem_iUnion₂.mpr ⟨p, hp,
          zV (K.bG0 P hPK {p}) hxp⟩
      · obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp hxM
        exact mem_iUnion₂.mpr ⟨p, hp,
          zV (K.bG0 M hMK {p}) hxp⟩
  · apply Subset.antisymm
    · rintro x ⟨hxP, hxM⟩
      apply hinter.subset
      exact ⟨P.azA.aaN.subset
          (zV (P.bJ4 N) hxP),
        M.azA.aaN.subset
          (zV (M.bJ4 N) hxM)⟩
    · intro x hx
      exact ⟨P.c4t hNP hx,
        M.c4t hNM hx⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Homeomorph
variable {E F : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F]
  [FiniteDimensional ℝ F]
theorem f8.aaKB
    {S : Set E} {T : Set F} {e : S ≃ₜ frontier T} (he : e.f8)
    (hne : S.Nonempty) (hT : Qe T) (hcv : Convex ℝ T)
    (hTi : (interior T).Nonempty) :
    c8 F
      (convexJoin ℝ {((0 : E), (1 : ℝ))} ((fun x : E => (x, (0 : ℝ))) '' S))
      ((fun x : E => (x, (0 : ℝ))) '' S) := by
  classical
  let u : E →ᴬ[ℝ] E × ℝ :=
    (ContinuousAffineMap.id ℝ E).prod (ContinuousAffineMap.const ℝ E 1)
  have hui : Function.Injective u := fun x y h => congrArg Prod.fst h
  have cEn : fF u S := by
    obtain ⟨_, ⟨K, hK, hKs, _⟩, _⟩ := he
    exact ⟨K, hK, hKs, K.wY u⟩
  obtain ⟨U, hU, _⟩ := cEn.akI hui.injOn
  have he' := hU.symm.trans he
  let C : Set (E × ℝ) := Prod.snd ⁻¹' Iic (1 : ℝ)
  have a3t : Convex ℝ C :=
    (convex_Iic (1 : ℝ)).linear_preimage (LinearMap.snd ℝ E ℝ)
  have hC0 : (0 : E × ℝ) ∈ interior C := by
    apply mem_interior_iff_mem_nhds.mpr
    exact Filter.mem_of_superset
      ((isOpen_lt continuous_snd continuous_const).mem_nhds (by norm_num))
      (fun x hx => le_of_lt hx)
  have hSC : u '' S ⊆ frontier C := by
    have cW := (ContinuousLinearMap.snd ℝ E ℝ).frontier_preimage
      (fun y => ⟨(0, y), rfl⟩) (Iic (1 : ℝ))
    rw [frontier_Iic] at cW
    intro x hx
    rw [show C = (ContinuousLinearMap.snd ℝ E ℝ) ⁻¹' Iic (1 : ℝ) from rfl,
      cW]
    rcases hx with ⟨y, hy, rfl⟩
    rfl
  have hcap := he'.iPf a3t hC0 hSC
    (hne.image u) hT hcv hTi
  let a : E × ℝ →ᴬ[ℝ] E × ℝ :=
    (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap.prod
      (ContinuousAffineMap.const ℝ (E × ℝ) 1 -
        (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap)
  have hai : Function.Injective a := by
    intro x y h
    apply Prod.ext
    · simpa [a] using congrArg Prod.fst h
    · have hz := congrArg Prod.snd h
      change 1 - x.2 = 1 - y.2 at hz
      linarith
  have kff : a '' (u '' S) = (fun x : E => (x, (0 : ℝ))) '' S := by
    rw [image_image]
    apply image_congr
    intro x hx
    simp [a, u]
  have hcone : a '' convexJoin ℝ {0} (u '' S) =
      convexJoin ℝ {((0 : E), (1 : ℝ))} ((fun x : E => (x, (0 : ℝ))) '' S) := by
    change (a : E × ℝ →ᵃ[ℝ] E × ℝ) '' _ = _
    rw [AffineMap.gQU, image_singleton]
    change convexJoin ℝ {a 0} (a '' (u '' S)) = _
    rw [kff]
    simp [a]
  have h := hcap.affine_image a hai.injOn
  rwa [hcone, kff] at h
end Homeomorph
end
section
open Set Geometry aoI
namespace Set
local notation "P2" => (ℝ × ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
local notation "I" => Icc (0 : ℝ) 1
theorem aaYE
    {E M : Type*} [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    [Qa M] [Qc ℝ M] [FiniteDimensional ℝ M]
    (B : Bool → Set E) (caps : Bool → Bool → Set E) (q : Bool → Set E)
    {rE : Set E}
    (hB : ∀ b, c8 M (B b) (rE ∪ (caps b false ∪ caps b true)))
    (adJ : ∀ b s, c8 P2 (caps b s) (q s))
    (nZ : ∀ b s, caps b s ∩ rE = q s)
    (hdis : ∀ b, Disjoint (caps b true) (caps b false))
    (kS : B false ∩ B true = rE)
    (e : rE ≃ₜ (q false ×ˢ I : Set (E × ℝ))) (he : e.f8)
    (hmem : ∀ s (x : rE), (x : E) ∈ q s ↔
      (e x : E × ℝ) ∈ q false ×ˢ {if s then (1 : ℝ) else 0}) :
    ∃ H : (B false ∪ B true : Set E) ≃ₜ
        (frontier (aqr 1) ×ˢ I : Set (P3 × ℝ)), H.f8 ∧
      ∀ s (x : (B false ∪ B true : Set E)),
        (x : E) ∈ caps false s ∪ caps true s ↔
          (H x : P3 × ℝ).2 = if s then (1 : ℝ) else 0 := by
  have b5G (b s : Bool) : caps b s ⊆ B b := by
    apply subset_trans _ (hB b).1
    cases s
    · exact subset_union_left.trans subset_union_right
    · exact subset_union_right.trans subset_union_right
  have hbase : caps false false ∩ caps true false = q false := by
    apply Subset.antisymm
    · intro x hx
      exact (nZ false false).subset ⟨hx.1,kS.subset
        ⟨b5G false false hx.1,b5G true false hx.2⟩⟩
    · exact fun _ hx => ⟨(adJ false false).1 hx,(adJ true false).1 hx⟩
  have bJL (b : Bool) := (hB b).mLp
    (caps b) q (adJ b) (nZ b) (hdis b) e he hmem
  choose F hF aas f5H b4n using bJL
  let P := fun b => caps b false ×ˢ I
  have c30 : P false ∩ P true = q false ×ˢ I := by
    ext z
    change ((z.1 ∈ caps false false ∧ z.2 ∈ I) ∧
      z.1 ∈ caps true false ∧ z.2 ∈ I) ↔ z.1 ∈ q false ∧ z.2 ∈ I
    constructor
    · exact fun hz => ⟨hbase.subset ⟨hz.1.1,hz.2.1⟩,hz.1.2⟩
    · exact fun hz => ⟨⟨(hbase.symm.subset hz.1).1,hz.2⟩,
        (hbase.symm.subset hz.1).2,hz.2⟩
  have adq (x : B false) : (x : E) ∈ B true ↔ (F false x : E × ℝ) ∈ P true := by
    constructor
    · intro hx
      have hb := (b4n false x).mp (kS.subset ⟨x.property,hx⟩)
      exact ⟨(adJ true false).1 hb.1,hb.2⟩
    · intro hx
      have hb := (b4n false x).mpr (c30.subset ⟨(F false x).property,hx⟩)
      exact (kS.symm.subset hb).2
  have hagree (x : E) (hx : x ∈ B false) (hy : x ∈ B true) :
      (F false ⟨x,hx⟩ : E × ℝ) = F true ⟨x,hy⟩ := by
    have hb := kS.subset ⟨hx,hy⟩
    exact (aas false ⟨x,hb⟩).trans (aas true ⟨x,hb⟩).symm
  obtain ⟨U,hU,mNT,mNU⟩ :=
    Homeomorph.a8h (F false) (F true) (hF false) (hF true) adq hagree
  have kgU (b : Bool) (x : B b) :
      (U ⟨x,by cases b; exact Or.inl x.property; exact Or.inr x.property⟩ : E × ℝ) = F b x := by
    cases b
    · exact mNT x
    · exact mNU x
  have dQf : P false ∪ P true = (caps false false ∪ caps true false) ×ˢ I := by
    exact union_prod.symm
  let U' := U.trans (Homeomorph.setCongr dQf)
  have hU' : U'.f8 := hU.setCongr rfl dQf
  have ju (s : Bool) (x : (B false ∪ B true : Set E)) :
      (x : E) ∈ caps false s ∪ caps true s ↔
        (U' x : E × ℝ).2 = if s then (1 : ℝ) else 0 := by
    constructor
    · intro hx
      have kH (b : Bool) (hb : (x : E) ∈ caps b s) :
          (U' x : E × ℝ).2 = if s then (1 : ℝ) else 0 := by
        have hv := kgU b ⟨x,b5G b s hb⟩
        exact (congrArg Prod.snd hv).trans ((f5H b s ⟨x,b5G b s hb⟩).mp hb).2
      rcases hx with hx | hx
      · exact kH false hx
      · exact kH true hx
    · intro hx
      have kH (b : Bool) (hb : (x : E) ∈ B b) : (x : E) ∈ caps b s := by
        apply (f5H b s ⟨x,hb⟩).mpr
        refine ⟨(F b ⟨x,hb⟩).property.1,?_⟩
        exact (congrArg Prod.snd (kgU b ⟨x,hb⟩)).symm.trans hx
      rcases x.property with hb | hb
      · exact Or.inl (kH false hb)
      · exact Or.inr (kH true hb)
  obtain ⟨S,hS,_,_⟩ := (adJ false false).ehc
    (adJ true false) hbase
  have hI := aa2 (by norm_num : (0 : ℝ) < 1)
  obtain ⟨_,_,_,_,_,_,⟨_,⟨L,hL,hLs,_⟩,_⟩,_⟩ := hI
  have hid : (Homeomorph.refl (I : Set ℝ)).f8 :=
    ⟨id,⟨L,hL,hLs,L.wY (ContinuousAffineMap.id ℝ ℝ)⟩,fun _ => rfl⟩
  let V := (Homeomorph.Set.prod (caps false false ∪ caps true false) I).trans
    ((S.prodCongr (Homeomorph.refl I)).trans (Homeomorph.Set.prod (frontier (aqr 1)) I).symm)
  refine ⟨U'.trans V,hU'.trans (hS.prod hid),?_⟩
  intro s x
  exact ju s x
end Set
end
section
open Set Geometry Topology
namespace Set
local notation "V3" => (Fin 3 → ℝ)
theorem aaBz
    {E κ : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Finite κ]
    {P : Set E} (D B : κ → Set E)
    (hP : IsClosed P) (hD : ∀ i, c8 V3 (D i) (B i))
    (hdis : Pairwise fun i j => Disjoint (D i) (D j))
    (aph : ∀ i, P ∩ D i = B i) {x : E} (hx : x ∈ P) :
    connectedComponentIn (P ∪ ⋃ i, D i) x = connectedComponentIn P x ∪
      ⋃ i ∈ {i | (B i ∩ connectedComponentIn P x).Nonempty}, D i := by
  obtain ⟨H, hH⟩ := qZJ
    D B hP hD hdis aph
  have hold {y : E} (hy : y ∈ P) :
      y ∈ connectedComponentIn (P ∪ ⋃ i, D i) x ↔
        y ∈ connectedComponentIn P x := by
    rw [cU7 (P := P ∪ ⋃ i, D i)
        (x := x) (y := y) (Or.inl hx) (Or.inl hy),
      cU7 (P := P) (x := x) (y := y) hx hy,
      ← hH ⟨y, hy⟩, ← hH ⟨x, hx⟩]
    exact H.injective.eq_iff
  have hcap {i : κ} {y : E} (hy : y ∈ D i) :
      D i ⊆ connectedComponentIn (P ∪ ⋃ j, D j) y :=
    (hD i).isConnected.isPreconnected.subset_connectedComponentIn hy
      (fun _ hz => Or.inr (mem_iUnion.mpr ⟨i, hz⟩))
  apply Subset.antisymm
  · intro y hy
    rcases connectedComponentIn_subset _ _ hy with hyP | hyD
    · exact Or.inl ((hold hyP).mp hy)
    · obtain ⟨i, hyi⟩ := mem_iUnion.mp hyD
      obtain ⟨b, hb⟩ := (hD i).mMW.nonempty
      have qZ3 := (aph i).symm.subset hb
      have eUT : b ∈ connectedComponentIn (P ∪ ⋃ j, D j) x := by
        rw [connectedComponentIn_eq hy]
        exact hcap hyi qZ3.2
      exact Or.inr (mem_iUnion₂.mpr ⟨i, ⟨b, hb, (hold qZ3.1).mp eUT⟩, hyi⟩)
  · apply union_subset
    · exact connectedComponentIn_mono x subset_union_left
    · intro y hy
      obtain ⟨i, ⟨b, hb, hbx⟩, hyi⟩ := mem_iUnion₂.mp hy
      have eUT := connectedComponentIn_mono x
        (show P ⊆ P ∪ ⋃ j, D j from subset_union_left) hbx
      rw [connectedComponentIn_eq eUT]
      exact hcap ((aph i).symm.subset hb).2 hyi
end Set
end
section
open Set Geometry
namespace PoincareMT.aY
variable {E F X : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
  [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
  [Qd X]
omit [FiniteDimensional ℝ F] in
theorem gRh
    (K : SimplicialComplex ℝ E) (g : E → X) (hgi : InjOn g K.space)
    {s : Finset E} (hs : s ∈ K.faces)
    (Q : Qb X F) (A : E →ᴬ[ℝ] F)
    (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E))) :
    Qo ℝ ((↑) : ↥(A '' (s : Set E)) → F) := by
  have hAi : InjOn A (convexHull ℝ (s : Set E)) := by
    intro x hx y hy hxy
    exact hgi (K.convexHull_subset_space hs hx) (K.convexHull_subset_space hs hy)
      (Q.injOn (hmap hx) (hmap hy) ((hA hx).trans (hxy.trans (hA hy).symm)))
  have hrange : range ((↑) : s → E) = (s : Set E) := Subtype.range_coe
  have h := A.toAffineMap.c4o
    (p := ((↑) : s → E)) (K.indep hs) (by rwa [hrange])
  have hr : range (A.toAffineMap ∘ ((↑) : s → E)) = A '' (s : Set E) := by
    ext y
    simp
  have h' := h.range
  change AffineIndependent ℝ ((↑) : range (A.toAffineMap ∘ ((↑) : s → E)) → F) at h'
  rwa [hr] at h'
theorem aauw [Qf F]
    (K : SimplicialComplex ℝ E) (g : E → X) (hgi : InjOn g K.space)
    {s : Finset E} (hs : s ∈ K.faces) (hs3 : s.card = 3)
    (Q : Qb X F) (A : E →ᴬ[ℝ] F)
    (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E)))
    (G : SimplicialComplex ℝ F) (hG : G.faces.Finite)
    (hdim : ∀ a ∈ G.faces, a.card ≤ 2)
    (hsub : G.space ⊆ convexHull ℝ (A '' (s : Set E)))
    (hfinite : (G.space ∩ intrinsicFrontier ℝ (convexHull ℝ (A '' (s : Set E)))).Finite)
    (hinterior : ∀ v : G.vertices,
      (v : F) ∈ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) →
        (G.lJ.pZ.neighborSet v).ncard = 2)
    (ayC : ∀ v : G.vertices,
      (v : F) ∉ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) →
        (G.lJ.pZ.neighborSet v).ncard = 1) :
    G.space = ⋃ C : G.lJ.pZ.ConnectedComponent,
      C.toSimpleGraph.akK (fun v => (v.val : F)) ∧
    Pairwise (fun C D : G.lJ.pZ.ConnectedComponent =>
      Disjoint (C.toSimpleGraph.akK (fun v => (v.val : F)))
        (D.toSimpleGraph.akK (fun v => (v.val : F)))) ∧
    ∀ C : G.lJ.pZ.ConnectedComponent,
      (∃ (n : ℕ) (e : Fin (n + 2) ≃ C),
        C.toSimpleGraph.akK (fun v => (v.val : F)) =
          Polygon.auJ (fun i => ((e i).val : F)) ∧
        c8 ℝ (C.toSimpleGraph.akK (fun v => (v.val : F)))
          (C.toSimpleGraph.akK (fun v => (v.val : F)) ∩
            intrinsicFrontier ℝ (convexHull ℝ (A '' (s : Set E)))) ∧
        C.toSimpleGraph.akK (fun v => (v.val : F)) ∩
            intrinsicFrontier ℝ (convexHull ℝ (A '' (s : Set E))) =
          {((e 0).val : F), ((e (Fin.last (n + 1))).val : F)} ∧
        ∀ v w : C, C.toSimpleGraph.Adj v w ↔ ∃ i : Fin (n + 1),
          (e i.castSucc = v ∧ e i.succ = w) ∨
          (e i.castSucc = w ∧ e i.succ = v)) ∨
      (∃ (n : ℕ) (P : Polygon F (n + 3)), Function.Injective P ∧ P.vH ∧
        P.boundary ℝ = C.toSimpleGraph.akK (fun v => (v.val : F)) ∧
        P.boundary ℝ ⊆ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E)))) := by
  classical
  let t := s.image A
  have ht : t.Nonempty := (Finset.card_pos.mp (show 0 < s.card by omega)).image A
  have hind : Qo ℝ ((↑) : t → F) := by
    change AffineIndependent ℝ ((↑) : ↥((s.image A : Finset F) : Set F) → F)
    rw [Finset.coe_image]
    exact gRh K g hgi hs Q A hmap hA
  simpa only [t, Finset.coe_image] using G.kcZ hG hdim t ht hind
    (by simpa only [t, Finset.coe_image] using hsub)
    (by simpa only [t, Finset.coe_image] using hfinite)
    (by simpa only [t, Finset.coe_image] using hinterior)
    (by simpa only [t, Finset.coe_image] using ayC)
end PoincareMT.aY
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qf E]
  {ι : Type*} [Finite ι] [Nonempty ι]
theorem aayM
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hz : (0 : E) ∈ K.vertices) (hne : (K.link 0).space.Nonempty)
    {C : Set E} (hC : Qe C) (hcv : Convex ℝ C)
    (hC0 : (0 : E) ∈ interior C) (hdisj : Disjoint C (K.link 0).space)
    (L : ι → E →ₗ[ℝ] ℝ) (hL : ∀ i, L i ≠ 0)
    (hrep : C = {x | ∀ i, L i x ≤ 1}) :
    ∃ H : (K.jZ 0).space ≃ₜ ((K.jZ 0).space ∩ C : Set E),
      H.f8 ∧
      (∀ x : (K.jZ 0).space,
        (x : E) ∈ (K.link 0).space ↔ (H x : E) ∈ frontier C) ∧
      ∀ A : E →ₗ[ℝ] ℝ, (K.link 0).aTV A.toAffineMap →
        ∀ x : (K.jZ 0).space,
          (A (H x : E) = 0 ↔ A (x : E) = 0) ∧
          (0 ≤ A (H x : E) ↔ 0 ≤ A (x : E)) := by
  obtain ⟨e, he, heA⟩ := K.qQv
    hK hC hcv hC0 hdisj L hL hrep
  obtain ⟨g, H, hH, hHg, hg0, hbase, acX⟩ :=
    he.aakW K hK hz hne hC hcv hC0 hdisj
  have hsub := zV (K.c4x 0)
  have htarget : (K.jZ 0).space ∩ frontier C ⊆
      (K.jZ 0).space ∩ C :=
    fun _ hx => ⟨hx.1, hC.isClosed.frontier_subset hx.2⟩
  have aas (x : (K.link 0).space) :
      H ⟨x, hsub x.property⟩ = ⟨e x, htarget (e x).property⟩ := by
    apply Subtype.ext
    exact (hHg ⟨x, hsub x.property⟩).trans (hbase x)
  refine ⟨H, hH, ?_, ?_⟩
  · intro x
    have hb := H.aH0 e hsub htarget aas x
    exact hb.trans (and_iff_right (H x).property.1)
  · intro A hA y
    by_cases hy0 : (y : E) = 0
    · have hHy : (H y : E) = 0 := (hHg y).trans (by rw [hy0, hg0])
      constructor <;> rw [hHy, hy0]
    · obtain ⟨z, bps, r, hr, hyr⟩ := dts y.property hy0
      have hval : (H y : E) = r • (e ⟨z, bps⟩ : E) := by
        rw [hHg y, hyr]
        exact acX ⟨z, bps⟩ r ⟨hr.1.le, hr.2⟩
      have hmarks := heA A hA ⟨z, bps⟩
      rw [hval, hyr, map_smul, map_smul]
      simpa only [smul_eq_mul, mul_eq_zero, hr.1.ne', false_or,
        mul_nonneg_iff_of_pos_left hr.1] using hmarks
end Geometry.SimplicialComplex
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem j3.aay0
    {X ι : Type*} [Qd X] [T2Space X]
    {e : ι → Qb X V3} {R : Set X}
    (he : j3 e R) (hne : (interior R).Nonempty) :
    ∃ B : Set X, B ⊆ interior R ∧ Nonempty (adW e B (frontier B)) := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨i,hi⟩ := he.cover x
  let Q := e i
  let U := Q.target ∩ Q.symm ⁻¹' interior R
  have hU : IsOpen U := Q.continuousOn_symm.isOpen_inter_preimage Q.open_target isOpen_interior
  have hxU : Q x ∈ U := ⟨Q.map_source hi,by simpa only [mem_preimage,Q.left_inv hi] using hx⟩
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hxU)
  let a : V3 →ᴬ[ℝ] V3 := (r/2) • ContinuousAffineMap.id ℝ V3 +
    ContinuousAffineMap.const ℝ V3 (Q x)
  have hai : Function.Injective a := by
    intro z w h
    have h' : (r/2) • z = (r/2) • w := add_right_cancel h
    exact (smul_right_injective _ (by positivity : (r/2:ℝ) ≠ 0)) h'
  have haU : a '' closedBall (0 : V3) 1 ⊆ U := by
    rintro _ ⟨z,hz,rfl⟩
    apply hrU
    rw [mem_ball,dist_eq_norm]
    change ‖(r/2) • z + Q x - Q x‖ < r
    rw [add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    have hn : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    nlinarith
  have hpair := (arl (ι := Fin 3)).affine_image a hai.injOn
  obtain ⟨b⟩ := iNI e Q
    (fun y _ => he.cover y) (fun j => he.compatible j i)
    (ContinuousLinearEquiv.refl ℝ V3) hpair (haU.trans inter_subset_left)
  refine ⟨Q.symm '' (a '' closedBall (0 : V3) 1),?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact (haU hz).2
  · exact ⟨b.frontier_eq ▸ b⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qf E]
theorem aapA
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {p a b : E} (hp : p ∈ K.vertices)
    (hI : c8 ℝ (K.link p).space {a, b}) :
    c8 (ℝ × ℝ) (K.jZ p).space
      ((K.link p).space ∪ convexJoin ℝ {p} {a, b}) := by
  classical
  let t : E ≃ᴬ[ℝ] E := ContinuousAffineEquiv.constVAdd ℝ E (-p)
  have htp : t p = 0 := by change -p + p = 0; exact neg_add_cancel p
  have mDP : t.symm 0 = p := by rw [← htp, t.symm_apply_apply]
  let hf := K.wY t.toContinuousAffineMap
  let J := hf.afc t.injective.injOn
  have hJ : J.faces.Finite := hf.apx t.injective.injOn hK
  have bpr : (J.jZ 0).space = t '' (K.jZ p).space := by
    have h := hf.df7 t.injective.injOn hp
    change (J.jZ (t p)).space = t '' (K.jZ p).space at h
    simpa only [htp] using h
  have a2e : (J.link 0).space = t '' (K.link p).space := by
    have h := hf.blI t.injective.injOn hp
    change (J.link (t p)).space = t '' (K.link p).space at h
    simpa only [htp] using h
  have hzJ : (0 : E) ∈ J.vertices := by
    rw [hf.aTS t.injective.injOn]
    exact ⟨p, hp, htp⟩
  have hIJ : c8 ℝ (J.link 0).space {t a, t b} := by
    rw [a2e]
    have h := hI.affine_image t.toContinuousAffineMap t.injective.injOn
    change c8 ℝ (t '' (K.link p).space) (t '' {a, b}) at h
    simpa only [image_pair] using h
  have hball := J.aapG hJ hzJ hIJ
  have wL (S : Set E) : t.symm '' (t '' S) = S := by simp
  have hcone : t.symm '' convexJoin ℝ {(0 : E)} {t a, t b} =
      convexJoin ℝ {p} {a, b} := by
    change t.symm.toAffineEquiv.toAffineMap '' convexJoin ℝ {(0 : E)} {t a, t b} = _
    rw [AffineMap.gQU]
    change convexJoin ℝ (t.symm '' {(0 : E)}) (t.symm '' {t a, t b}) = _
    simp only [image_singleton, image_pair, mDP, t.symm_apply_apply]
  have himage := hball.affine_image t.symm.toContinuousAffineMap t.symm.injective.injOn
  change c8 (ℝ × ℝ) (t.symm '' (J.jZ 0).space)
    (t.symm '' ((J.link 0).space ∪ convexJoin ℝ {0} {t a, t b})) at himage
  simpa only [image_union, bpr, a2e, wL, hcone] using himage
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qd X] [T2Space X]
theorem aaoE
    {e : ι → Qb X V3} {R D : Set X}
    (hR : Qe R) (he : j3 e R) (hDR : D ⊆ R)
    (b : adW e D (frontier D)) :
    ∃ (s : Finset R) (F : X → (s → ℝ × V3))
      (K : SimplicialComplex ℝ (s → ℝ × V3))
      (A : Fin 3 → SimplicialComplex ℝ (s → ℝ × V3)) (H : R ≃ₜ K.space),
      Qi F ∧
      (∀ i, k7 (F ∘ (e i).symm) (e i).target) ∧
      K.faces.Finite ∧
      (∀ i, A i ≤ K ∧ (A i).faces.Finite ∧
        ∀ t ∈ K.faces, (∀ v ∈ t, v ∈ (A i).vertices) → t ∈ (A i).faces) ∧
      K.space = F '' R ∧ (A 0).space = F '' frontier R ∧
      (A 1).space = F '' D ∧ (A 2).space = F '' frontier D ∧
      (∀ x : R, (H x : s → ℝ × V3) = F x) ∧
      (∀ x : R,
        ((H x : s → ℝ × V3) ∈ (A 0).space ↔ (x : X) ∈ frontier R) ∧
        ((H x : s → ℝ × V3) ∈ (A 1).space ↔ (x : X) ∈ D) ∧
        ((H x : s → ℝ × V3) ∈ (A 2).space ↔ (x : X) ∈ frontier D)) ∧
      ∀ x ∈ R, ∃ (i : ι) (V : Set X) (a : (s → ℝ × V3) →ᴬ[ℝ] V3),
        IsOpen V ∧ x ∈ V ∧ V ⊆ (e i).source ∧ EqOn (a ∘ F) (e i) V := by
  classical
  let : Qk X := he.locallyCompactSpace
  obtain ⟨s, F, K0, B0, H0, hFc, hF, hK0, _, hB0, aGr, bQJ, hH0, _, r8⟩ :=
    OpenPartialHomeomorph.dXB
      e he.compatible he.cover hR he.halfspace
  obtain ⟨P0, Q0, hP0, hQ0, bgh, kb9⟩ := b.aaoF F hF
  let J : Fin 3 → SimplicialComplex ℝ (s → ℝ × V3) := ![B0, P0, Q0]
  have hJ : ∀ i, (J i).faces.Finite := by
    intro i
    fin_cases i
    · exact hB0
    · exact hP0
    · exact hQ0
  have hJK : ∀ i, (J i).space ⊆ K0.space := by
    intro i
    fin_cases i
    · change B0.space ⊆ K0.space
      rw [bQJ, aGr]
      exact image_mono he.closed.frontier_subset
    · change P0.space ⊆ K0.space
      rw [bgh, aGr]
      exact image_mono hDR
    · change Q0.space ⊆ K0.space
      rw [kb9, aGr]
      exact image_mono (b.aoY.trans hDR)
  obtain ⟨K, A, hK, asp, hA⟩ :=
    K0.b27 hK0 J hJ hJK
  let H : R ≃ₜ K.space := H0.trans (Homeomorph.setCongr asp.aaN.symm)
  have hHF (x : R) : (H x : s → ℝ × V3) = F x := hH0 x
  have hB : (A 0).space = F '' frontier R := (hA 0).2.1.trans bQJ
  have hP : (A 1).space = F '' D := (hA 1).2.1.trans bgh
  have hQ : (A 2).space = F '' frontier D := (hA 2).2.1.trans kb9
  have hinj : InjOn F R := by
    intro x hx y hy hxy
    have hz : H0 ⟨x, hx⟩ = H0 ⟨y, hy⟩ := Subtype.ext
      ((hH0 ⟨x, hx⟩).trans (hxy.trans (hH0 ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (H0.injective hz)
  have hmem (T : Set X) (hTR : T ⊆ R) (x : R) :
      F x ∈ F '' T ↔ (x : X) ∈ T := by
    constructor
    · rintro ⟨y, hy, hyx⟩
      exact hinj (hTR hy) x.property hyx ▸ hy
    · exact fun hx => mem_image_of_mem F hx
  refine ⟨s, F, K, A, H, hFc, hF, hK, ?_, asp.aaN.trans aGr,
    hB, hP, hQ, hHF, ?_, r8⟩
  · exact fun i => ⟨(hA i).1, hK.subset (hA i).1, (hA i).2.2⟩
  · intro x
    rw [hHF, hB, hP, hQ]
    exact ⟨hmem _ he.closed.frontier_subset x, hmem _ hDR x,
      hmem _ (b.aoY.trans hDR) x⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qf E]
theorem qMy (K : SimplicialComplex ℝ E)
    {p : E} (hp : p ∈ K.vertices) (hne : (K.link p).space.Nonempty) :
    (K.jZ p).space = convexJoin ℝ {p} (K.link p).space := by
  classical
  let t : E ≃ᴬ[ℝ] E := ContinuousAffineEquiv.constVAdd ℝ E (-p)
  have htp : t p = 0 := by change -p + p = 0; exact neg_add_cancel p
  have mDP : t.symm 0 = p := by rw [← htp, t.symm_apply_apply]
  let hf := K.wY t.toContinuousAffineMap
  let J := hf.afc t.injective.injOn
  have bpr : (J.jZ 0).space = t '' (K.jZ p).space := by
    have h := hf.df7 t.injective.injOn hp
    change (J.jZ (t p)).space = t '' (K.jZ p).space at h
    simpa only [htp] using h
  have a2e : (J.link 0).space = t '' (K.link p).space := by
    have h := hf.blI t.injective.injOn hp
    change (J.link (t p)).space = t '' (K.link p).space at h
    simpa only [htp] using h
  have hzJ : (0 : E) ∈ J.vertices := by
    rw [hf.aTS t.injective.injOn]
    exact ⟨p, hp, htp⟩
  have aaou : (J.jZ 0).space = convexJoin ℝ {0} (J.link 0).space := by
    rw [← fsy J hzJ]
    exact (J.link 0).coL _ _ (a2e.symm ▸ hne.image t)
  have wL (S : Set E) : t.symm '' (t '' S) = S := by simp
  calc
    (K.jZ p).space = t.symm '' (J.jZ 0).space := by rw [bpr, wL]
    _ = t.symm '' convexJoin ℝ {0} (J.link 0).space := congrArg (image t.symm) aaou
    _ = convexJoin ℝ {p} (K.link p).space := by
      change t.symm.toAffineEquiv.toAffineMap '' convexJoin ℝ {(0 : E)} (J.link 0).space = _
      rw [AffineMap.gQU]
      change convexJoin ℝ (t.symm '' {(0 : E)}) (t.symm '' (J.link 0).space) = _
      rw [image_singleton, mDP, a2e, wL]
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qf E]
theorem aatd
    (G : SimplicialComplex ℝ E) (hG : G.faces.Finite)
    (hdim : ∀ s ∈ G.faces, s.card ≤ 2)
    (t : Finset E) (ht : t.Nonempty)
    (hind : Qo ℝ ((↑) : t → E))
    (hsub : G.space ⊆ convexHull ℝ (t : Set E))
    (hfinite : (G.space ∩ intrinsicFrontier ℝ (convexHull ℝ (t : Set E))).Finite)
    (hinterior : ∀ v : G.vertices,
      (v : E) ∈ intrinsicInterior ℝ (convexHull ℝ (t : Set E)) →
        (G.lJ.pZ.neighborSet v).ncard = 2)
    (ayC : ∀ v : G.vertices,
      (v : E) ∉ intrinsicInterior ℝ (convexHull ℝ (t : Set E)) →
        (G.lJ.pZ.neighborSet v).ncard = 1)
    (fq : ∀ C : G.lJ.pZ.ConnectedComponent,
      (C.toSimpleGraph.akK (fun v => (v.val : E)) ∩
        intrinsicFrontier ℝ (convexHull ℝ (t : Set E))).Nonempty) :
    G.space = ⋃ C : G.lJ.pZ.ConnectedComponent,
      C.toSimpleGraph.akK (fun v => (v.val : E)) ∧
    Pairwise (fun C D : G.lJ.pZ.ConnectedComponent =>
      Disjoint (C.toSimpleGraph.akK (fun v => (v.val : E)))
        (D.toSimpleGraph.akK (fun v => (v.val : E)))) ∧
    ∀ C : G.lJ.pZ.ConnectedComponent,
      ∃ (n : ℕ) (e : Fin (n + 2) ≃ C),
        C.toSimpleGraph.akK (fun v => (v.val : E)) =
          Polygon.auJ (fun i => ((e i).val : E)) ∧
        c8 ℝ (C.toSimpleGraph.akK (fun v => (v.val : E)))
          (C.toSimpleGraph.akK (fun v => (v.val : E)) ∩
            intrinsicFrontier ℝ (convexHull ℝ (t : Set E))) ∧
        C.toSimpleGraph.akK (fun v => (v.val : E)) ∩
            intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) =
          {((e 0).val : E), ((e (Fin.last (n + 1))).val : E)} ∧
        ∀ v w : C, C.toSimpleGraph.Adj v w ↔ ∃ i : Fin (n + 1),
          (e i.castSucc = v ∧ e i.succ = w) ∨
          (e i.castSucc = w ∧ e i.succ = v) := by
  obtain ⟨hcover, hdis, aqt⟩ := G.kcZ hG hdim
    t ht hind hsub hfinite hinterior ayC
  refine ⟨hcover, hdis, fun C => ?_⟩
  rcases aqt C with afn | ⟨n, P, _, _, hPC, hPi⟩
  · exact afn
  · obtain ⟨x, hxC, hxf⟩ := fq C
    rw [← intrinsicClosure_sdiff_intrinsicInterior] at hxf
    exact (hxf.2 (hPi (hPC.symm.subset hxC))).elim
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
def bui {X κ : Type*} [Qf κ]
    (S : κ → Set X) (i : κ) (new : Bool → Set X) (b : Bool) : κ → Set X :=
  Function.update S i (new b)
def dIp {κ : Type*} [Qf κ] (i : κ) (b : Bool)
    (j : κ) : {j : κ // j ≠ i} ⊕ Bool :=
  if h : j = i then Sum.inr b else Sum.inl ⟨j, h⟩
theorem aaMH {κ : Type*} [Qf κ]
    (i : κ) (b : Bool) : Function.Injective (dIp i b) := by
  intro j k hjk
  by_cases hj : j = i <;> by_cases hk : k = i
  · exact hj.trans hk.symm
  · simp only [dIp, dif_pos hj, dif_neg hk] at hjk
    cases hjk
  · simp only [dIp, dif_neg hj, dif_pos hk] at hjk
    cases hjk
  · simp only [dIp, dif_neg hj, dif_neg hk] at hjk
    exact congrArg Subtype.val (Sum.inl.inj hjk)
theorem dXH {X κ : Type*} [Qf κ]
    (S : κ → Set X) (i : κ) (new : Bool → Set X) (b : Bool) (j : κ) :
    bui S i new b j =
      aS0 S i new (dIp i b j) := by
  by_cases hj : j = i
  · subst j
    simp [bui, dIp, aS0]
  · simp [bui, dIp, aS0, hj]
theorem aaMI {X κ : Type*} [Qf κ]
    (S : κ → Set X) (i : κ) (new : Bool → Set X) (b : Bool) :
    (⋃ j, bui S i new b j) =
      (⋃ j : {j : κ // j ≠ i}, S j.val) ∪ new b := by
  ext x
  constructor
  · intro hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    by_cases hji : j = i
    · subst j
      exact Or.inr (by simpa [bui] using hj)
    · exact Or.inl (mem_iUnion.mpr ⟨⟨j, hji⟩,
        by simpa [bui, hji] using hj⟩)
  · rintro (hx | hx)
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨j.val,
        by simpa [bui, j.property] using hj⟩
    · exact mem_iUnion.mpr ⟨i, by simpa [bui] using hx⟩
theorem kfo {X κ : Type*} [Qf κ]
    (S : κ → Set X) (i : κ) (new : Bool → Set X) (b : Bool) :
    (⋃ j, bui S i new b j) ⊆ ⋃ j, aS0 S i new j := by
  intro x hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨dIp i b j,
    (dXH S i new b j).subset hj⟩
theorem qU3 {X κ : Type*} [Qf κ]
    (S : κ → Set X) (i : κ) (new : Bool → Set X) (b : Bool) :
    (⋃ j, bui S i new b j) ∪ new (!b) =
      ⋃ j, aS0 S i new j := by
  rw [aaMI, mK3, union_assoc]
  cases b
  · simp only [Bool.not_false]
    rw [union_comm (new false) (new true)]
  · rfl
theorem qU4 {X κ : Type*} [Qf κ]
    (S : κ → Set X) (i : κ) (new : Bool → Set X) (b : Bool)
    (kL : Pairwise fun j k => Disjoint (aS0 S i new j)
      (aS0 S i new k)) :
    Disjoint (⋃ j, bui S i new b j) (new (!b)) := by
  apply disjoint_left.mpr
  intro x hx aUm
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx
  have hne : dIp i b j ≠ Sum.inr (!b) := by
    by_cases hji : j = i
    · simpa only [dIp, dif_pos hji, ne_eq, Sum.inr.injEq] using
        Bool.self_ne_not b
    · simp only [dIp, dif_neg hji, ne_eq, Sum.inl_ne_inr, not_false_eq_true]
  exact disjoint_left.mp (kL hne)
    ((dXH S i new b j).subset hj) aUm
theorem qOq
    {X ι κ : Type*} [Qd X] [Qf κ] [Finite κ]
    {e : ι → Qb X V3} {Z : Set X}
    (S : κ → Set X) (i : κ) (new : Bool → Set X) (b : Bool)
    (b7H : ∀ j, oG e (aS0 S i new j))
    (kL : Pairwise fun j k => Disjoint (aS0 S i new j)
      (aS0 S i new k))
    (hmarked : Disjoint (⋃ j, aS0 S i new j) Z) :
    Nonempty (∀ j, oG e (bui S i new b j)) ∧
    (Pairwise fun j k => Disjoint (bui S i new b j)
      (bui S i new b k)) ∧
    Disjoint (⋃ j, bui S i new b j) Z ∧
    (⋃ j, bui S i new b j) ⊆ ⋃ j, aS0 S i new j ∧
    Nat.card (Set.range (bui S i new b)) = Nat.card κ := by
  have hs : ∀ j, oG e (bui S i new b j) := by
    intro j
    rw [dXH]
    exact b7H _
  have hd : Pairwise fun j k => Disjoint (bui S i new b j)
      (bui S i new b k) := by
    intro j k hjk
    rw [dXH, dXH]
    exact kL (fun h => hjk (aaMH i b h))
  have hinj : Function.Injective (bui S i new b) := by
    intro j k hjk
    by_contra hne
    obtain ⟨x, hx⟩ := (show (Metric.sphere (0 : V3) 1).Nonempty from
      NormedSpace.sphere_nonempty.mpr zero_le_one)
    let y := (hs j).parametrization ⟨x, hx⟩
    exact disjoint_left.mp (hd hne) y.property (hjk ▸ y.property)
  exact ⟨⟨hs⟩, hd,
    hmarked.mono_left (kfo S i new b),
    kfo S i new b, Nat.card_range_of_injective hinj⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace Set
local notation "I" => Icc (-1 : ℝ) 1
local notation "I+" => Icc (0 : ℝ) 1
local notation "I-" => Icc (-1 : ℝ) 0
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem c8.aakU
    {s q : Set E} (hs : c8 (ℝ × ℝ) s q)
    (e : s ≃ₜ s) (he : e.f8)
    (hfix : ∀ x : s, (x : E) ∈ q → e x = x) :
    ∃ H : (s ×ˢ I : Set (E × ℝ)) ≃ₜ (s ×ˢ I), H.f8 ∧
      (∀ x : s, (H ⟨((x : E), 0), x.property, by norm_num, zero_le_one⟩ : E × ℝ) =
        ((e x : E), 0)) ∧
      (∀ x : (s ×ˢ I : Set (E × ℝ)),
        (x : E × ℝ).1 ∈ q ∨ (x : E × ℝ).2 = -1 ∨ (x : E × ℝ).2 = 1 → H x = x) ∧
      ∀ x : (s ×ˢ I : Set (E × ℝ)),
        (H x : E × ℝ).2 = 0 ↔ (x : E × ℝ).2 = 0 := by
  obtain ⟨P, hP, a35, ba3, qLe⟩ :=
    hs.aakO e he hfix
  let j : E × ℝ →ᴬ[ℝ] E × ℝ :=
    (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap.prod
      (-(ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap)
  have hball := hs.prod (aa2 (show (-1 : ℝ) < 0 by norm_num))
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hball
  have hj : fF j (s ×ˢ I-) :=
    ⟨K, hK, hKs, K.wY j⟩
  have hji : InjOn j (s ×ˢ I-) := by
    intro x _ y _ h
    change (x.1, -x.2) = (y.1, -y.2) at h
    have fO := congrArg (fun z : E × ℝ => z.1) h
    have kJ := congrArg (fun z : E × ℝ => z.2) h
    exact Prod.ext fO (neg_injective kJ)
  have brG : j '' (s ×ˢ I-) = s ×ˢ I+ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨hy.1, ?_⟩
      change -y.2 ∈ I+
      constructor <;> linarith [hy.2.1, hy.2.2]
    · rintro ⟨hx, ht⟩
      refine ⟨(x.1, -x.2), ⟨hx, ?_⟩, ?_⟩
      · constructor <;> linarith [ht.1, ht.2]
      · change (x.1, - -x.2) = x
        simp only [neg_neg, Prod.mk.eta]
  have dsY := hj.akI hji
  rw [brG] at dsY
  obtain ⟨J, hJ, aPL⟩ := dsY
  have cU0 (x : (s ×ˢ I+ : Set (E × ℝ))) :
      (J.symm x : E × ℝ) = ((x : E × ℝ).1, -(x : E × ℝ).2) := by
    have h := aPL (J.symm x)
    rw [J.apply_symm_apply] at h
    change (x : E × ℝ) = ((J.symm x : E × ℝ).1, -(J.symm x : E × ℝ).2) at h
    refine Prod.ext (congrArg Prod.fst h).symm ?_
    have ht := congrArg Prod.snd h
    dsimp only at ht
    linarith
  let M := J.trans (P.trans J.symm)
  have hM : M.f8 := hJ.trans (hP.trans hJ.symm)
  have c0r (x : (s ×ˢ I- : Set (E × ℝ))) :
      (M x : E × ℝ) = ((P (J x) : E × ℝ).1, -(P (J x) : E × ℝ).2) :=
    cU0 (P (J x))
  have aakV (x : s) :
      (M ⟨((x : E), 0), x.property, by norm_num, le_rfl⟩ : E × ℝ) =
        ((e x : E), 0) := by
    have hz : J ⟨((x : E), 0), x.property, by norm_num, le_rfl⟩ =
        ⟨((x : E), 0), x.property, le_rfl, zero_le_one⟩ := by
      apply Subtype.ext
      rw [aPL]
      change ((x : E), -(0 : ℝ)) = ((x : E), 0)
      rw [neg_zero]
    rw [c0r, hz, a35]
    simp only [neg_zero]
  have qLf (x : (s ×ˢ I- : Set (E × ℝ))) :
      (M x : E × ℝ).2 = 0 ↔ (x : E × ℝ).2 = 0 := by
    rw [c0r]
    change -(P (J x) : E × ℝ).2 = 0 ↔ _
    rw [neg_eq_zero, qLe, aPL]
    change -(x : E × ℝ).2 = 0 ↔ _
    exact neg_eq_zero
  have mCP (x : (s ×ˢ I- : Set (E × ℝ)))
      (hx : (x : E × ℝ).1 ∈ q ∨ (x : E × ℝ).2 = -1) : M x = x := by
    have hJx : (J x : E × ℝ).1 ∈ q ∨ (J x : E × ℝ).2 = 1 := by
      rw [aPL]
      change (x : E × ℝ).1 ∈ q ∨ -(x : E × ℝ).2 = 1
      exact hx.elim Or.inl (fun h => Or.inr (by rw [h]; norm_num))
    change J.symm (P (J x)) = x
    rw [ba3 _ hJx, J.symm_apply_apply]
  have nZ (x : (s ×ˢ I- : Set (E × ℝ))) :
      (x : E × ℝ) ∈ s ×ˢ I+ ↔ (x : E × ℝ).2 = 0 := by
    constructor
    · exact fun h => le_antisymm x.property.2.2 h.2.1
    · intro h
      exact ⟨x.property.1, by rw [h]; exact ⟨le_rfl, zero_le_one⟩⟩
  have adq (x : (s ×ˢ I- : Set (E × ℝ))) :
      (x : E × ℝ) ∈ s ×ˢ I+ ↔ (M x : E × ℝ) ∈ s ×ˢ I+ := by
    rw [nZ, nZ, qLf]
  have hagree (x : E × ℝ) (hxM : x ∈ s ×ˢ I-) (hxP : x ∈ s ×ˢ I+) :
      (M ⟨x, hxM⟩ : E × ℝ) = P ⟨x, hxP⟩ := by
    have ht : x.2 = 0 := le_antisymm hxM.2.2 hxP.2.1
    have heM : (⟨x, hxM⟩ : (s ×ˢ I- : Set (E × ℝ))) =
        ⟨(x.1, 0), hxM.1, by norm_num, le_rfl⟩ := Subtype.ext (Prod.ext rfl ht)
    have heP : (⟨x, hxP⟩ : (s ×ˢ I+ : Set (E × ℝ))) =
        ⟨(x.1, 0), hxP.1, le_rfl, zero_le_one⟩ := Subtype.ext (Prod.ext rfl ht)
    rw [heM, heP]
    exact (aakV ⟨x.1, hxM.1⟩).trans (a35 ⟨x.1, hxP.1⟩).symm
  obtain ⟨G, hG, hGM, hGP⟩ := Homeomorph.a8h M P hM hP adq hagree
  have hsource : (s ×ˢ I-) ∪ (s ×ˢ I+) = s ×ˢ I := by
    ext x
    constructor
    · rintro (h | h)
      · exact ⟨h.1, h.2.1, h.2.2.trans zero_le_one⟩
      · exact ⟨h.1, (by linarith [h.2.1]), h.2.2⟩
    · intro h
      exact (le_total x.2 0).elim
        (fun ht => Or.inl ⟨h.1, h.2.1, ht⟩) (fun ht => Or.inr ⟨h.1, ht, h.2.2⟩)
  let H := (Homeomorph.setCongr hsource.symm).trans (G.trans (Homeomorph.setCongr hsource))
  have hH : H.f8 := hG.setCongr hsource hsource
  have hHM (x : (s ×ˢ I- : Set (E × ℝ))) :
      (H ⟨x, x.property.1, x.property.2.1, x.property.2.2.trans zero_le_one⟩ : E × ℝ) =
        M x := hGM x
  have hHP (x : (s ×ˢ I+ : Set (E × ℝ))) :
      (H ⟨x, x.property.1, by linarith [x.property.2.1], x.property.2.2⟩ : E × ℝ) =
        P x := hGP x
  refine ⟨H, hH, ?_, ?_, ?_⟩
  · intro x
    exact (hHP ⟨((x : E), 0), x.property, le_rfl, zero_le_one⟩).trans (a35 x)
  · intro x hx
    apply Subtype.ext
    rcases le_total (x : E × ℝ).2 0 with ht | ht
    · let y : (s ×ˢ I- : Set (E × ℝ)) := ⟨x, x.property.1, x.property.2.1, ht⟩
      have hy : (y : E × ℝ).1 ∈ q ∨ (y : E × ℝ).2 = -1 := by
        rcases hx with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · linarith
      exact (hHM y).trans (congrArg Subtype.val (mCP y hy))
    · let y : (s ×ˢ I+ : Set (E × ℝ)) := ⟨x, x.property.1, ht, x.property.2.2⟩
      have hy : (y : E × ℝ).1 ∈ q ∨ (y : E × ℝ).2 = 1 := by
        rcases hx with h | h | h
        · exact Or.inl h
        · linarith
        · exact Or.inr h
      exact (hHP y).trans (congrArg Subtype.val (ba3 y hy))
  · intro x
    rcases le_total (x : E × ℝ).2 0 with ht | ht
    · let y : (s ×ˢ I- : Set (E × ℝ)) := ⟨x, x.property.1, x.property.2.1, ht⟩
      have hv := congrArg Prod.snd (hHM y)
      exact hv ▸ qLf y
    · let y : (s ×ˢ I+ : Set (E × ℝ)) := ⟨x, x.property.1, ht, x.property.2.2⟩
      have hv := congrArg Prod.snd (hHP y)
      exact hv ▸ qLe y
end Set
end
section
open Set Geometry
namespace PoincareMT.aY
theorem j3.aaGg
    {X ι : Type*} [Qd X] [T2Space X]
    {e : ι → Qb X (Fin 3 → ℝ)} {R : Set X}
    (he : j3 e R) {f : ℝ → X}
    (hf : e5 e f (Icc (0 : ℝ) 1))
    (hi : InjOn f (Icc (0 : ℝ) 1))
    (hfr : f '' Icc (0 : ℝ) 1 ⊆ frontier R)
    {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    {W : Set X} (hW : IsOpen W) (hxW : f a ∈ W) :
    ∃ (T : Qb X (Fin 3 → ℝ))
      (ell psi : (Fin 3 → ℝ) →ᴬ[ℝ] ℝ) (b c : Fin 3 → ℝ),
      f a ∈ T.source ∧ T.source ⊆ W ∧ T (f a) = 0 ∧
      (∀ i,(e i).symm.trans T ∈ jz (Fin 3 → ℝ)) ∧
      ell.contLinear b = 0 ∧ psi.contLinear b = 1 ∧
      ell.contLinear c = 1 ∧ psi.contLinear c = 0 ∧
      (∀ y ∈ T.source,y ∈ frontier R ↔ ell (T y) = 0) ∧
      ∀ y ∈ T.source,y ∈ f '' Icc (0 : ℝ) 1 ↔
        ell (T y) = 0 ∧ psi (T y) = 0 := by
  obtain ⟨B,A,hxB,hzero,hA,dtD,_,cW⟩ :=
    he.gSf (hfr ⟨a,⟨ha.1.le,ha.2.le⟩,rfl⟩)
  obtain ⟨u,v,hu,hv,hne,δm,hδm,δp,hδp,egI,egJ,egK,egL⟩ :=
    hf.qSS hi ha B dtD hxB hzero
  let fm : ℝ → X := fun t => f (a - a * t)
  let fp : ℝ → X := fun t => f (a + (1 - a) * t)
  have ham : MapsTo (fun t : ℝ => a - a * t) (Icc 0 1) (Icc 0 1) := by
    intro t ht
    constructor <;> nlinarith [ht.1, ht.2, ha.1, ha.2]
  have hap : MapsTo (fun t : ℝ => a + (1 - a) * t) (Icc 0 1) (Icc 0 1) := by
    intro t ht
    constructor <;> nlinarith [ht.1, ht.2, ha.1, ha.2]
  have hcm : Ql fm (Icc (0 : ℝ) 1) :=
    hf.continuousOn.comp
      (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn ham
  have hcp : Ql fp (Icc (0 : ℝ) 1) :=
    hf.continuousOn.comp
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn hap
  have him : InjOn fm (Icc (0 : ℝ) 1) := by
    intro s hs t ht hst
    have heq := hi (ham hs) (ham ht) hst
    exact (mul_left_cancel₀ ha.1.ne') (by linarith)
  have hip : InjOn fp (Icc (0 : ℝ) 1) := by
    intro s hs t ht hst
    have heq := hi (hap hs) (hap ht) hst
    exact (mul_left_cancel₀ (sub_pos.mpr ha.2).ne') (by linarith)
  have hm0 : fm 0 = f a := by simp [fm]
  have hp0 : fp 0 = f a := by simp [fp]
  obtain ⟨Um, hUm, hxm, iOL, iOM⟩ := B.f7a hcm him
    (by simpa only [hm0] using hxB) (by simpa only [hm0] using hzero)
    hδm.1 hδm.2.le hu egI egK hW (by simpa only [hm0] using hxW)
  obtain ⟨Up, hUp, hxp, _, iON⟩ := B.f7a hcp hip
    (by simpa only [hp0] using hxB) (by simpa only [hp0] using hzero)
    hδp.1 hδp.2.le hv egJ egL hW (by simpa only [hp0] using hxW)
  have hsplit : f '' Icc (0 : ℝ) 1 = fm '' Icc 0 1 ∪ fp '' Icc 0 1 := by
    ext y
    constructor
    · rintro ⟨t, ht, hft⟩
      by_cases hta : t ≤ a
      · have hs : (a - t) / a ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (sub_nonneg.mpr hta) ha.1.le,
            (div_le_iff₀ ha.1).mpr (by nlinarith [ht.1])⟩
        refine Or.inl ⟨(a - t) / a, hs, ?_⟩
        change f (a - a * ((a - t) / a)) = y
        rw [mul_div_cancel₀ _ ha.1.ne', sub_sub_cancel]
        exact hft
      · have hpos : 0 < 1 - a := sub_pos.mpr ha.2
        have hs : (t - a) / (1 - a) ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith) hpos.le,
            (div_le_iff₀ hpos).mpr (by nlinarith [ht.2])⟩
        refine Or.inr ⟨(t - a) / (1 - a), hs, ?_⟩
        change f (a + (1 - a) * ((t - a) / (1 - a))) = y
        rw [mul_div_cancel₀ _ hpos.ne', show a + (t - a) = t by ring]
        exact hft
    · rintro (⟨t, ht, hft⟩ | ⟨t, ht, hft⟩)
      · exact ⟨a - a * t, ham ht, hft⟩
      · exact ⟨a + (1 - a) * t, hap ht, hft⟩
  have hAu : A u = 0 := by
    have hz := (cW _ (egI ⟨hδm.1.le,le_rfl⟩)).mp
      (hfr ⟨a-a*δm,ham ⟨hδm.1.le,hδm.2.le⟩,rfl⟩)
    rw [egK _ ⟨hδm.1.le,le_rfl⟩,map_smul,smul_eq_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left hδm.1.ne'
  have hAv : A v = 0 := by
    have hz := (cW _ (egJ ⟨hδp.1.le,le_rfl⟩)).mp
      (hfr ⟨a+(1-a)*δp,hap ⟨hδp.1.le,hδp.2.le⟩,rfl⟩)
    rw [egL _ ⟨hδp.1.le,le_rfl⟩,map_smul,smul_eq_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left hδp.1.ne'
  obtain ⟨T,ell,psi,b,c,hxT,hTs,hT0,hTc,hb,hpb,hc,hpc,hTF,hTL⟩ :=
    qST e B dtD A hA (L := f '' Icc 0 1) hxB hzero cW
      (hUm.inter hUp) ⟨by simpa only [hm0] using hxm,by simpa only [hp0] using hxp⟩
      hu hv hne hAu hAv (fun y hy => by
        rw [hsplit,mem_union,iOM y hy.1,iON y hy.2])
  exact ⟨T,ell,psi,b,c,hxT,fun y hy => (iOL (hTs hy).1).2,
    hT0,hTc,hb,hpb,hc,hpc,hTF,hTL⟩
theorem j3.qSU
    {X ι : Type*} [Qd X] [T2Space X]
    {e : ι → Qb X (Fin 3 → ℝ)} {R : Set X}
    (he : j3 e R) {f g : ℝ → X}
    (hf : e5 e f (Icc (0 : ℝ) 1))
    (hg : e5 e g (Icc (0 : ℝ) 1))
    (hfi : InjOn f (Icc (0 : ℝ) 1)) (hgi : InjOn g (Icc (0 : ℝ) 1))
    (hfr : f '' Icc (0 : ℝ) 1 ⊆ frontier R)
    (hgr : g '' Icc (0 : ℝ) 1 ⊆ frontier R)
    (h0 : f 0 = g 0)
    (hinter : f '' Icc (0 : ℝ) 1 ∩ g '' Icc (0 : ℝ) 1 ⊆ {f 0,f 1})
    {W : Set X} (hW : IsOpen W) (hxW : f 0 ∈ W) :
    ∃ (T : Qb X (Fin 3 → ℝ))
      (ell psi : (Fin 3 → ℝ) →ᴬ[ℝ] ℝ) (a b : Fin 3 → ℝ),
      f 0 ∈ T.source ∧ T.source ⊆ W ∧ T (f 0) = 0 ∧
      (∀ i,(e i).symm.trans T ∈ jz (Fin 3 → ℝ)) ∧
      ell.contLinear a = 0 ∧ psi.contLinear a = 1 ∧
      ell.contLinear b = 1 ∧ psi.contLinear b = 0 ∧
      (∀ y ∈ T.source,y ∈ frontier R ↔ ell (T y) = 0) ∧
      ∀ y ∈ T.source,y ∈ f '' Icc (0 : ℝ) 1 ∪ g '' Icc (0 : ℝ) 1 ↔
        ell (T y) = 0 ∧ psi (T y) = 0 := by
  obtain ⟨B,A,hxB,hzero,hA,hBc,_,cW⟩ :=
    he.gSf (hfr ⟨0,⟨le_rfl,zero_le_one⟩,rfl⟩)
  obtain ⟨u,hu,δm,hδm,egI,egK⟩ :=
    hf.iOO hfi B hBc hxB hzero
  obtain ⟨v,hv,δp,hδp,egJ,egL⟩ :=
    hg.iOO hgi B hBc (h0 ▸ hxB) (h0 ▸ hzero)
  have hAu : A u = 0 := by
    have hz := (cW _ (egI ⟨hδm.1.le,le_rfl⟩)).mp
      (hfr ⟨δm,⟨hδm.1.le,hδm.2.le⟩,rfl⟩)
    rw [egK _ ⟨hδm.1.le,le_rfl⟩,map_smul,smul_eq_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left hδm.1.ne'
  have hAv : A v = 0 := by
    have hz := (cW _ (egJ ⟨hδp.1.le,le_rfl⟩)).mp
      (hgr ⟨δp,⟨hδp.1.le,hδp.2.le⟩,rfl⟩)
    rw [egL _ ⟨hδp.1.le,le_rfl⟩,map_smul,smul_eq_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left hδp.1.ne'
  have hne : ∀ c : ℝ,0 < c → u ≠ c • v := by
    intro c hc huv
    let s : ℝ := min (δm / 2) (δp / (2 * c))
    have hs : 0 < s := lt_min (by linarith [hδm.1])
      (div_pos hδp.1 (mul_pos zero_lt_two hc))
    have hsm : s ≤ δm := (min_le_left _ _).trans (by linarith [hδm.1])
    have hsp : c * s ≤ δp := by
      have hbound := (le_div_iff₀ (mul_pos zero_lt_two hc)).mp
        (show s ≤ δp / (2*c) from min_le_right _ _)
      nlinarith [mul_pos hc hs]
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.le,hsm.trans hδm.2.le⟩
    have mJp : c*s ∈ Icc (0 : ℝ) 1 := ⟨(mul_pos hc hs).le,hsp.trans hδp.2.le⟩
    have hfg : f s = g (c*s) := B.injOn (egI ⟨hs.le,hsm⟩)
      (egJ ⟨(mul_pos hc hs).le,hsp⟩) (by
        rw [egK _ ⟨hs.le,hsm⟩,egL _ ⟨(mul_pos hc hs).le,hsp⟩,
          huv,smul_smul,mul_comm s c])
    have hm := hinter ⟨⟨s,hsI,rfl⟩,⟨c*s,mJp,hfg.symm⟩⟩
    rcases mem_insert_iff.mp hm with hm | hm
    · exact hs.ne' (hfi hsI ⟨le_rfl,zero_le_one⟩ hm)
    · have hs1 := hfi hsI ⟨zero_le_one,le_rfl⟩ (mem_singleton_iff.mp hm)
      linarith [hδm.2]
  obtain ⟨Um,hUm,hxm,iOL,iOM⟩ := B.f7a
    hf.continuousOn hfi hxB hzero hδm.1 hδm.2.le hu egI egK hW hxW
  obtain ⟨Up,hUp,hxp,_,iON⟩ := B.f7a
    hg.continuousOn hgi (h0 ▸ hxB) (h0 ▸ hzero) hδp.1 hδp.2.le hv egJ egL
    hW (h0 ▸ hxW)
  obtain ⟨T,ell,psi,a,b,hxT,hTs,hT0,hTc,ha,hpa,hb,hpb,hTF,hTL⟩ :=
    qST e B hBc A hA
      (L := f '' Icc 0 1 ∪ g '' Icc 0 1) hxB hzero cW
      (hUm.inter hUp) ⟨hxm,h0.symm ▸ hxp⟩ hu hv hne hAu hAv
      (fun y hy => by rw [mem_union,iOM y hy.1,iON y hy.2])
  exact ⟨T,ell,psi,a,b,hxT,fun y hy => (iOL (hTs hy).1).2,
    hT0,hTc,ha,hpa,hb,hpb,hTF,hTL⟩
theorem j3.qSV
    {X ι : Type*} [Qd X] [T2Space X]
    {e : ι → Qb X (Fin 3 → ℝ)} {R : Set X}
    (he : j3 e R) {f g : ℝ → X}
    (hf : e5 e f (Icc (0 : ℝ) 1))
    (hg : e5 e g (Icc (0 : ℝ) 1))
    (hfi : InjOn f (Icc (0 : ℝ) 1)) (hgi : InjOn g (Icc (0 : ℝ) 1))
    (hfr : f '' Icc (0 : ℝ) 1 ⊆ frontier R)
    (hgr : g '' Icc (0 : ℝ) 1 ⊆ frontier R)
    (h0 : f 0 = g 0) (h1 : f 1 = g 1)
    (hinter : f '' Icc (0 : ℝ) 1 ∩ g '' Icc (0 : ℝ) 1 ⊆ {f 0,f 1})
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {W : Set X} (hW : IsOpen W) (hxW : f t ∈ W) :
    ∃ (T : Qb X (Fin 3 → ℝ))
      (ell psi : (Fin 3 → ℝ) →ᴬ[ℝ] ℝ) (a b : Fin 3 → ℝ),
      f t ∈ T.source ∧ T.source ⊆ W ∧ T (f t) = 0 ∧
      (∀ i,(e i).symm.trans T ∈ jz (Fin 3 → ℝ)) ∧
      ell.contLinear a = 0 ∧ psi.contLinear a = 1 ∧
      ell.contLinear b = 1 ∧ psi.contLinear b = 0 ∧
      (∀ y ∈ T.source,y ∈ frontier R ↔ ell (T y) = 0) ∧
      ∀ y ∈ T.source,y ∈ f '' Icc (0 : ℝ) 1 ∪ g '' Icc (0 : ℝ) 1 ↔
        ell (T y) = 0 ∧ psi (T y) = 0 := by
  by_cases ht0 : t = 0
  · subst t
    exact he.qSU hf hg hfi hgi hfr hgr h0 hinter hW hxW
  by_cases ht1 : t = 1
  · subst t
    let r : ℝ →ᴬ[ℝ] ℝ := ContinuousAffineMap.const ℝ ℝ 1 - ContinuousAffineMap.id ℝ ℝ
    have hr (x : ℝ) : r x = 1-x := rfl
    have hrI : r '' Icc (0 : ℝ) 1 = Icc 0 1 := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        change 0 ≤ 1-y ∧ 1-y ≤ 1
        constructor <;> linarith [hy.1,hy.2]
      · intro hx
        exact ⟨1-x,⟨by linarith [hx.2],by linarith [hx.1]⟩,by simp [hr]⟩
    have aLk : MapsTo r (Icc (0 : ℝ) 1) (Icc 0 1) := fun x hx => hrI.subset ⟨x,hx,rfl⟩
    have hri : Function.Injective r := by intro x y h; change 1-x=1-y at h; linarith
    have himage (q : ℝ → X) : (q ∘ r) '' Icc (0 : ℝ) 1 = q '' Icc 0 1 := by
      rw [image_comp,hrI]
    have hPL (q : ℝ → X) (hq : e5 e q (Icc (0 : ℝ) 1)) :
        e5 e (q ∘ r) (Icc (0 : ℝ) 1) := by
      obtain ⟨_,_,_,_,_,_,⟨_,⟨K,hK,hKs,_⟩,_⟩,_⟩ := aa2 zero_lt_one
      rw [←hKs]
      exact hq.afH K hK
        ((K.wY r).afb hK)
        (fun x hx => aLk (hKs.subset hx))
    have hrev := he.qSU (hPL f hf) (hPL g hg)
      (hfi.comp hri.injOn aLk) (hgi.comp hri.injOn aLk)
      (by rwa [himage]) (by rwa [himage]) (by simpa [Function.comp_def,hr] using h1)
      (by rw [himage f,himage g]; simpa only [Function.comp_apply,hr,sub_zero,sub_self,pair_comm] using hinter)
      hW (by simpa [Function.comp_def,hr] using hxW)
    rw [himage f,himage g] at hrev
    simpa only [Function.comp_apply,hr,sub_zero] using hrev
  have htg : f t ∉ g '' Icc (0 : ℝ) 1 := by
    intro h
    rcases mem_insert_iff.mp (hinter ⟨⟨t,ht,rfl⟩,h⟩) with h | h
    · exact ht0 (hfi ht ⟨le_rfl,zero_le_one⟩ h)
    · exact ht1 (hfi ht ⟨zero_le_one,le_rfl⟩ (mem_singleton_iff.mp h))
  have hc : IsClosed (g '' Icc (0 : ℝ) 1) := (isCompact_Icc.image_of_continuousOn hg.continuousOn).isClosed
  obtain ⟨T,ell,psi,a,b,hxT,hTs,hT0,hTc,ha,hpa,hb,hpb,hTF,hTL⟩ :=
    he.aaGg hf hfi hfr
      ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0),lt_of_le_of_ne ht.2 ht1⟩
      (hW.inter hc.isOpen_compl) ⟨hxW,htg⟩
  refine ⟨T,ell,psi,a,b,hxT,fun y hy => (hTs hy).1,hT0,hTc,ha,hpa,hb,hpb,hTF,?_⟩
  intro y hy
  rw [mem_union,or_iff_left (hTs hy).2]
  exact hTL y hy
theorem qSW
    {E X ι : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qd X]
    {e : ι → Qb X (Fin 3 → ℝ)}
    {U : Set E} {a b : E} (hU : c8 ℝ U {a,b}) (hab : a ≠ b)
    {f : E → X} (hf : e5 e f U) (hfi : InjOn f U) :
    ∃ F : ℝ → X, e5 e F (Icc (0 : ℝ) 1) ∧
      InjOn F (Icc (0 : ℝ) 1) ∧ F '' Icc (0 : ℝ) 1 = f '' U ∧
      F 0 = f a ∧ F 1 = f b := by
  obtain ⟨p,⟨q,hq,hpq⟩,hp0,hp1⟩ := hU.aDH hab
  have hqU : q '' Icc (0 : ℝ) 1 = U := by
    ext y
    constructor
    · rintro ⟨t,ht,rfl⟩
      rw [←hpq ⟨t,ht⟩]
      exact (p ⟨t,ht⟩).property
    · intro hy
      exact ⟨p.symm ⟨y,hy⟩,(p.symm ⟨y,hy⟩).property,
        (hpq _).symm.trans (congrArg Subtype.val (p.apply_symm_apply ⟨y,hy⟩))⟩
  have hmap : MapsTo q (Icc (0 : ℝ) 1) U := fun x hx => hqU.subset ⟨x,hx,rfl⟩
  have hqi : InjOn q (Icc (0 : ℝ) 1) := by
    intro x hx y hy hxy
    have hp : p ⟨x,hx⟩ = p ⟨y,hy⟩ := Subtype.ext (by simpa only [hpq] using hxy)
    exact congrArg Subtype.val (p.injective hp)
  refine ⟨f ∘ q,?_,hfi.comp hqi hmap,by rw [image_comp,hqU],?_,?_⟩
  · obtain ⟨K,hK,hKs,hqa⟩ := hq
    rw [←hKs]
    exact hf.afH K hK ⟨K,hK,rfl,hqa⟩
      (fun x hx => hmap (hKs.subset hx))
  · change f (q 0) = f a
    rw [←hpq ⟨0,⟨le_rfl,zero_le_one⟩⟩,hp0]
  · change f (q 1) = f b
    rw [←hpq ⟨1,⟨zero_le_one,le_rfl⟩⟩,hp1]
theorem j3.aaGh
    {E F X ι : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F]
    [FiniteDimensional ℝ F] [Qd X] [T2Space X]
    {e : ι → Qb X (Fin 3 → ℝ)} {R : Set X}
    (he : j3 e R) {U : Set E} {V : Set F} {a b : E} {c d : F}
    (hU : c8 ℝ U {a,b}) (hV : c8 ℝ V {c,d})
    (hab : a ≠ b) (hcd : c ≠ d)
    {f : E → X} {g : F → X}
    (hf : e5 e f U) (hg : e5 e g V)
    (hfi : InjOn f U) (hgi : InjOn g V)
    (h0 : f a = g c) (h1 : f b = g d)
    (hinter : f '' U ∩ g '' V = {f a,f b})
    (cW : f '' U ∪ g '' V ⊆ frontier R)
    {x : X} (hx : x ∈ f '' U ∪ g '' V)
    {W : Set X} (hW : IsOpen W) (hxW : x ∈ W) :
    ∃ (T : Qb X (Fin 3 → ℝ))
      (ell psi : (Fin 3 → ℝ) →ᴬ[ℝ] ℝ) (u v : Fin 3 → ℝ),
      x ∈ T.source ∧ T.source ⊆ W ∧ T x = 0 ∧
      (∀ i,(e i).symm.trans T ∈ jz (Fin 3 → ℝ)) ∧
      ell.contLinear u = 0 ∧ psi.contLinear u = 1 ∧
      ell.contLinear v = 1 ∧ psi.contLinear v = 0 ∧
      (∀ y ∈ T.source,y ∈ frontier R ↔ ell (T y) = 0) ∧
      ∀ y ∈ T.source,y ∈ f '' U ∪ g '' V ↔ ell (T y) = 0 ∧ psi (T y) = 0 := by
  obtain ⟨p,hp,hpi,hpI,hp0,hp1⟩ := qSW hU hab hf hfi
  obtain ⟨q,hq,hqi,hqI,hq0,hq1⟩ := qSW hV hcd hg hgi
  have hpR : p '' Icc (0 : ℝ) 1 ⊆ frontier R := by
    rw [hpI]
    exact subset_union_left.trans cW
  have hqR : q '' Icc (0 : ℝ) 1 ⊆ frontier R := by
    rw [hqI]
    exact subset_union_right.trans cW
  have hpq0 : p 0 = q 0 := by rw [hp0,hq0,h0]
  have hpq1 : p 1 = q 1 := by rw [hp1,hq1,h1]
  have hpq : p '' Icc (0 : ℝ) 1 ∩ q '' Icc (0 : ℝ) 1 ⊆ {p 0,p 1} := by
    rw [hpI,hqI,hinter,hp0,hp1]
  rw [←hpI,←hqI] at hx
  rcases hx with ⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩
  · have h := he.qSV hp hq hpi hqi hpR hqR
      hpq0 hpq1 hpq ht hW hxW
    simpa only [hpI,hqI] using h
  · have hqp : q '' Icc (0 : ℝ) 1 ∩ p '' Icc (0 : ℝ) 1 ⊆ {q 0,q 1} := by
      simpa only [inter_comm,hpq0,hpq1] using hpq
    have h := he.qSV hq hp hqi hpi hqR hpR
      hpq0.symm hpq1.symm hqp ht hW hxW
    simpa only [hpI,hqI,union_comm] using h
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aaCP
    {X ι κ : Type*} [Qd X]
    (e : ι → Qb X V3)
    (d : κ → Qb X V3)
    {U : Set X} (hU : IsOpen U)
    (adx : ∀ i j, ((e i).restrOpen U hU).symm.trans (d j) ∈
      jz V3) :
    ∀ j i, ((d j).restrOpen U hU).symm.trans (e i) ∈ jz V3 := by
  intro j i
  have hrev := (jz V3).symm (adx i j)
  have heq : (((e i).restrOpen U hU).symm.trans (d j)).symm =
      ((d j).restrOpen U hU).symm.trans (e i) := by
    apply OpenPartialHomeomorph.ext
    · intro z
      rfl
    · intro z
      rfl
    · ext z
      change (z ∈ (d j).target ∧ (d j).symm z ∈ (e i).source ∩ U) ↔
        ((z ∈ (d j).target ∧ (d j).symm z ∈ U) ∧ (d j).symm z ∈ (e i).source)
      simp only [mem_inter_iff]
      tauto
  exact heq ▸ hrev
theorem qRH
    {X ι κ : Type*} [Qd X]
    (e : ι → Qb X V3)
    (d : κ → Qb X V3) {R : Set X}
    (he : j3 e R) (hd : j3 d R)
    {U : Set X} (hU : IsOpen U)
    (adx : ∀ i j, ((e i).restrOpen U hU).symm.trans (d j) ∈
      jz V3) :
    aIT e d (ContinuousMap.id R) ((Subtype.val : R → X) ⁻¹' U) := by
  classical
  refine ⟨he,hd,hU.preimage continuous_subtype_val,?_⟩
  intro x hx
  obtain ⟨i,hxi⟩ := he.cover x
  obtain ⟨j,hxj⟩ := hd.cover x
  obtain ⟨B,hxB,hB,ayi⟩ := he.f6L x
  let Q := (e i).restrOpen U hU
  let T := B.symm.trans Q
  let H := Q.symm.trans (d j)
  let D := T.trans H
  have hBi : B.symm.trans (e i) ∈ jz V3 := by
    simpa only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm] using (jz V3).symm (hB i)
  have hT : T ∈ jz V3 := by
    apply (amL T).mpr
    exact hBi.1.mono T.open_source (fun _ hz => ⟨hz.1,hz.2.1⟩)
  have hD : D ∈ jz V3 :=
    (jz V3).trans hT (adx i j)
  have hxT : B x ∈ T.source := by
    refine ⟨B.map_source hxB,?_⟩
    change B.symm (B x) ∈ (e i).source ∩ U
    rw [B.left_inv hxB]
    exact ⟨hxi,hx⟩
  have hxD : B x ∈ D.source := by
    refine ⟨hxT,?_⟩
    have hxv : T (B x) = e i x := by change e i (B.symm (B x)) = _; rw [B.left_inv hxB]
    change T (B x) ∈ H.source
    rw [hxv]
    refine ⟨⟨(e i).map_source hxi,?_⟩,?_⟩
    · change (e i).symm (e i x) ∈ U
      rwa [(e i).left_inv hxi]
    · change (e i).symm (e i x) ∈ (d j).source
      rwa [(e i).left_inv hxi]
  have hF := hT.1.mono D.open_source (fun _ hz => hz.1)
  obtain ⟨J,hJ,hxJ,hJD,q7⟩ := (hF.prod_mk hD.1) (B x) hxD
  have iOo : J.space ⊆ B.target := fun z hz => (hJD hz).1.1
  have aKo : ∃ P : SimplicialComplex ℝ V3, P.faces.Finite ∧
      P.space ⊆ J.space ∧ ∀ z ∈ J.space, z ∈ P.space ↔ B.symm z ∈ R := by
    rcases ayi with lU | ⟨ell,v,hv,hzero,kF⟩
    · refine ⟨J,hJ,subset_rfl,?_⟩
      intro z hz
      exact iff_of_true hz (lU (B.map_target (iOo hz)))
    · obtain ⟨P,hP,hPs⟩ := J.bKa hJ {-ell.toAffineMap}
      refine ⟨P,hP,hPs.subset.trans inter_subset_left,?_⟩
      intro z hz
      rw [hPs]
      simp only [mem_inter_iff,hz,true_and,mem_ofPred_eq,Finset.mem_singleton,forall_eq]
      rw [kF (B.symm z) (B.map_target (iOo hz)),B.right_inv (iOo hz)]
      change -ell z ≤ 0 ↔ 0 ≤ ell z
      exact neg_nonpos
  obtain ⟨P,hP,hPJ,hPR⟩ := aKo
  have hPR' (z : V3) (hz : z ∈ P.space) : B.symm z ∈ R := (hPR z (hPJ hz)).mp hz
  have hPT (z : V3) (hz : z ∈ P.space) : z ∈ T.source := (hJD (hPJ hz)).1
  have hTD (z : V3) (hz : z ∈ P.space) : D z = d j (B.symm z) := by
    change d j (Q.symm (Q (B.symm z))) = _
    have hzQ : B.symm z ∈ Q.source := (hPT z hz).2
    rw [Q.left_inv hzQ]
  have hTP : fF T P.space :=
    ((q7.postcomp (ContinuousLinearMap.fst ℝ V3 V3).toContinuousAffineMap).afb
      hJ).restrict P hP hPJ
  have hDP : fF D P.space :=
    ((q7.postcomp (ContinuousLinearMap.snd ℝ V3 V3).toContinuousAffineMap).afb
      hJ).restrict P hP hPJ
  have hinv := hTP.inverse (g := T.symm) (fun z hz => T.left_inv (hPT z hz))
  obtain ⟨K,hK,hKs,idW⟩ := hinv
  have hKP (z : V3) (hz : z ∈ K.space) : T.symm z ∈ P.space := by
    obtain ⟨w,hw,rfl⟩ := hKs.subset hz
    rwa [T.left_inv (hPT w hw)]
  have oA : fF (D ∘ T.symm) K.space :=
    hDP.comp (idW.afb hK) (fun z hz => hKP z hz)
  let V : Set R := (Subtype.val : R → X) ⁻¹'
    (B.source ∩ B ⁻¹' interior J.space)
  have hV : IsOpen V :=
    (B.isOpen_inter_preimage isOpen_interior).preimage continuous_subtype_val
  have hVP (y : R) (hy : y ∈ V) : B y ∈ P.space :=
    (hPR (B y) (interior_subset hy.2)).mpr (by rw [B.left_inv hy.1]; exact y.property)
  have hVT (y : R) (hy : y ∈ V) : T (B y) = e i y := by
    change e i (B.symm (B y)) = _
    rw [B.left_inv hy.1]
  have hVU : V ⊆ (Subtype.val : R → X) ⁻¹' U := by
    intro y hy
    have h := (hPT (B y) (hVP y hy)).2.2
    change B.symm (B y) ∈ U at h
    rwa [B.left_inv hy.1] at h
  refine ⟨i,j,K,V,D ∘ T.symm,hK,hV,⟨hxB,hxJ⟩,hVU,?_,?_,?_,?_,oA,?_⟩
  · intro y hy
    have h := (hPT (B y) (hVP y hy)).2.1
    change B.symm (B y) ∈ (e i).source at h
    rwa [B.left_inv hy.1] at h
  · rintro z ⟨y,hy,rfl⟩
    exact hKs.symm.subset ⟨B y,hVP y hy,hVT y hy⟩
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := hKs.subset hz
    exact (T.map_source (hPT w hw)).1.1
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := hKs.subset hz
    refine ⟨⟨B.symm w,hPR' w hw⟩,(hPT w hw).2.2,?_⟩
    exact ((e i).left_inv (hPT w hw).2.1).symm
  · intro y hy hyK
    obtain ⟨w,hw,heq⟩ := hKs.subset hyK
    have hwv : B.symm w = (y : X) := (e i).injOn (hPT w hw).2.1 hy heq
    have hsource := (hJD (hPJ hw)).2.2
    change Q.symm (Q (B.symm w)) ∈ (d j).source at hsource
    have hwQ : B.symm w ∈ Q.source := (hPT w hw).2
    rw [Q.left_inv hwQ,hwv] at hsource
    refine ⟨hsource,?_⟩
    change D (T.symm (e i y)) = d j y
    rw [← heq,T.left_inv (hPT w hw),hTD w hw,hwv]
theorem ked
    {X ι κ : Type*} [Qd X]
    (e : ι → Qb X V3)
    (d : κ → Qb X V3) {R : Set X}
    (he : j3 e R) (hd : j3 d R)
    {U : Set X} (hU : IsOpen U)
    (adx : ∀ i j, ((e i).restrOpen U hU).symm.trans (d j) ∈
      jz V3) :
    aIT e d (ContinuousMap.id R) ((Subtype.val : R → X) ⁻¹' U) ∧
    aIT d e (ContinuousMap.id R) ((Subtype.val : R → X) ⁻¹' U) :=
  ⟨qRH e d he hd hU adx,
    qRH d e hd he hU
      (aaCP e d hU adx)⟩
end PoincareMT.aY
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]
theorem qZj
    {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hst : s ⊆ t)
    (k9 : ∀ u ∈ K.faces, s ⊆ u → u = s ∨ u = t) :
    (K.m6 s).space =
      segment ℝ (s.centroid ℝ id) (t.centroid ℝ id) := by
  classical
  let c : Finset E → E := fun u => u.centroid ℝ id
  have u6 : {c s, c t} ∈ (K.m6 s).faces := by
    refine ⟨?_, ?_⟩
    · apply (K.bD8 _).mpr
      refine ⟨{s, t}, Finset.insert_nonempty _ _, ?_, ?_, ?_⟩
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact hs
        · exact Finset.mem_singleton.mp hu ▸ ht
      · intro u hu v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact Or.inl Subset.rfl
        · exact Or.inl hst
        · exact Or.inr hst
        · exact Or.inl Subset.rfl
      · simp only [Finset.image_insert, Finset.image_singleton]
        rfl
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨s, hs, Subset.rfl, rfl⟩
      · exact ⟨t, ht, hst, (Finset.mem_singleton.mp hx).symm⟩
  apply Subset.antisymm
  · intro x hx
    obtain ⟨a, ha, hxa⟩ := mem_space_iff.mp hx
    rw [← convexHull_pair]
    apply convexHull_mono (s := (a : Set E)) ?_ hxa
    intro z hz
    obtain ⟨u, hu, hsu, huz⟩ := ha.2 z hz
    rcases k9 u hu hsu with rfl | rfl
    · exact Or.inl huz.symm
    · exact Or.inr huz.symm
  · intro x hx
    apply (K.m6 s).convexHull_subset_space u6
    simpa only [Finset.coe_pair, convexHull_pair] using hx
theorem aaXc
    {s : Finset E} (hs : s ∈ K.faces)
    (hmax : ∀ t ∈ K.faces, s ⊆ t → t = s) :
    (K.m6 s).space = {s.centroid ℝ id} := by
  simpa only [segment_same] using
    K.qZj hs hs Subset.rfl
      (fun t ht hst => Or.inl (hmax t ht hst))
theorem aaxb
    (L : SimplicialComplex ℝ E) [Finite L.faces] (hLK : L ≤ K)
    {n : ℕ} (ciH : ∀ u ∈ K.faces, u.card ≤ n + 1)
    (aIs : ∀ u ∈ L.faces, u.card ≤ n)
    {s t : Finset E} (hs : s ∈ L.faces) (hscard : s.card = n)
    (ht : t ∈ K.faces) (htcard : t.card = n + 1) (hst : s ⊆ t)
    (hunique : ∀ u ∈ K.faces, u.card = n + 1 → s ⊆ u → u = t) :
    (K.m6 s).space =
        segment ℝ (s.centroid ℝ id) (t.centroid ℝ id) ∧
      (K.m6 s).space ∩ L.space = {s.centroid ℝ id} ∧
      s.centroid ℝ id ≠ t.centroid ℝ id := by
  let : Fintype L.faces := Fintype.ofFinite _
  have k9 (u : Finset E) (hu : u ∈ K.faces) (hsu : s ⊆ u) :
      u = s ∨ u = t := by
    by_cases hus : u = s
    · exact Or.inl hus
    · have hlt := Finset.card_lt_card
        (hsu.ssubset_of_ne (fun h => hus h.symm))
      have hle := ciH u hu
      exact Or.inr (hunique u hu (by omega) hsu)
  refine ⟨K.qZj (hLK hs) ht hst k9,
    ?_, ?_⟩
  · rw [K.aQO L hLK]
    apply L.aaXc hs
    intro u hu hsu
    exact (Finset.eq_of_subset_of_card_le hsu (by
      rw [hscard]
      exact aIs u hu)).symm
  · intro h
    have he : (⟨s, hLK hs⟩ : K.faces) = ⟨t, ht⟩ := K.aGt h
    have hst' : s = t := congrArg Subtype.val he
    rw [hst'] at hscard
    omega
end Geometry.SimplicialComplex
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem oG.kcy
    {X ι : Type*} [Qd X] [T2Space X]
    {e : ι → Qb X V3} {S : Set X}
    (s : oG e S) (Q : Qb X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (J P : SimplicialComplex ℝ V3) (hJ : J.faces.Finite)
    (hJQ : J.space ⊆ Q.target) (hP : P.faces.Finite)
    (hPs : P.space = Q '' (S ∩ Q.source) ∩ J.space) :
    ∃ g : V3 → V3, fF g P.space ∧
      MapsTo g P.space (sphere (0 : V3) 1) ∧ InjOn g P.space ∧
      (∀ w ∈ P.space, s.map (g w) = Q.symm w) ∧
      (∀ x ∈ sphere (0 : V3) 1, s.map x ∈ Q.source →
        Q (s.map x) ∈ J.space → g (Q (s.map x)) = x) ∧
      g '' P.space = {x | x ∈ sphere (0 : V3) 1 ∧
        s.map x ∈ Q.source ∧ Q (s.map x) ∈ J.space} := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨B, hB, hBs, _⟩, _⟩, _⟩ :=
    (arl : c8 V3
      (closedBall (0 : V3) 1) (sphere (0 : V3) 1))
  let K := B.aVZ (closedBall (0 : V3) 1)
  have hK : K.faces.Finite := B.a8i _ hB
  have hKs : K.space = sphere (0 : V3) 1 := by
    rw [B.a8j isClosed_closedBall (convex_closedBall _ _)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩ hBs,
      frontier_closedBall _ one_ne_zero]
  have hmap : s.map '' K.space = S := by
    rw [hKs]
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rw [s.map_eq ⟨x, hx⟩]
      exact (s.parametrization ⟨x, hx⟩).property
    · intro x hx
      obtain ⟨z, hz⟩ := s.parametrization.surjective ⟨x, hx⟩
      refine ⟨z, z.property, ?_⟩
      rw [s.map_eq z, hz]
  have hinj : InjOn s.map K.space := by
    intro x hx y hy hxy
    have hxS := hKs.subset hx
    have hyS := hKs.subset hy
    rw [s.map_eq ⟨x, hxS⟩, s.map_eq ⟨y, hyS⟩] at hxy
    exact congrArg Subtype.val (s.parametrization.injective (Subtype.ext hxy))
  have hf : e5 e s.map K.space := hKs.symm ▸ s.afd
  obtain ⟨L, g, _, hLs, hg, hgK, hright, hleft⟩ :=
    hf.egd K hK hinj Q hQ J hJ hJQ
  have hLP : L.space = P.space := by simpa only [hmap, ← hPs] using hLs
  have hgP := hg.restrict P hP hLP.symm.subset
  have jU (w : V3) (hw : w ∈ P.space) :
      s.map (g w) ∈ Q.source ∧ Q (s.map (g w)) = w :=
    hright w (hLP.symm.subset hw)
  have u7 (w : V3) (hw : w ∈ P.space) : s.map (g w) = Q.symm w := by
    exact (Q.left_inv (jU w hw).1).symm.trans
      (congrArg Q.symm (jU w hw).2)
  have hginj : InjOn g P.space := by
    intro a ha b hb hab
    exact ((jU a ha).2.symm.trans (congrArg (fun x => Q (s.map x)) hab)).trans
      (jU b hb).2
  refine ⟨g, hgP, fun w hw => hKs.subset (hgK (hLP.symm.subset hw)),
    hginj, u7, ?_, ?_⟩
  · intro x hx hsource ko
    exact hleft x (hKs.symm.subset hx) hsource ko
  · ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hKs.subset (hgK (hLP.symm.subset hw)), (jU w hw).1,
        (jU w hw).2.symm ▸ (hPs.subset hw).2⟩
    · rintro ⟨hx, hsource, ko⟩
      have hxS : s.map x ∈ S := by
        rw [s.map_eq ⟨x, hx⟩]
        exact (s.parametrization ⟨x, hx⟩).property
      exact ⟨Q (s.map x), hPs.symm.subset ⟨⟨s.map x, ⟨hxS, hsource⟩, rfl⟩,
        ko⟩, hleft x (hKs.symm.subset hx) hsource ko⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem f6k
    {X ι κ : Type*} [Qd X] [T2Space X] [Finite κ]
    {e : ι → Qb X V3}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdisjoint : Pairwise fun i j => Disjoint (S i) (S j))
    (Q : Qb X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (J : SimplicialComplex ℝ V3) (hJ : J.faces.Finite)
    (hJQ : J.space ⊆ Q.target) :
    ∃ P : SimplicialComplex ℝ V3, P.faces.Finite ∧
      P.space = Q '' ((⋃ i, S i) ∩ Q.source) ∩ J.space ∧
      (∀ a ∈ P.faces, a.card ≤ 3) ∧
      (∀ x ∈ J.space, Q.symm x ∈ ⋃ i, S i ↔ x ∈ P.space) ∧
      ∃ Pi : κ → SimplicialComplex ℝ V3,
        (∀ i, (Pi i).faces.Finite ∧
          (Pi i).space = Q '' (S i ∩ Q.source) ∩ J.space ∧
          (∀ a ∈ (Pi i).faces, a.card ≤ 3) ∧
          (∀ x ∈ J.space, Q.symm x ∈ S i ↔ x ∈ (Pi i).space) ∧ Pi i ≤ P) ∧
        (Pairwise fun i j => Disjoint (Pi i).space (Pi j).space) ∧
        P.faces = ⋃ i, (Pi i).faces ∧ P.space = ⋃ i, (Pi i).space := by
  classical
  choose Pi hPi kc0 jqL kc1 using
    fun i => (sS i).dHM Q hQ J hJ hJQ
  have qOK (i : κ) : (Pi i).space ⊆ J.space :=
    (kc0 i).subset.trans inter_subset_right
  have kc2 : Pairwise fun i j => Disjoint (Pi i).space (Pi j).space := by
    intro i j hij
    apply disjoint_left.mpr
    intro x hxi hxj
    exact disjoint_left.mp (hdisjoint hij)
      ((kc1 i x (qOK i hxi)).mpr hxi)
      ((kc1 j x (qOK j hxj)).mpr hxj)
  have mD : ∀ i j, ∀ s ∈ (Pi i).faces, ∀ t ∈ (Pi j).faces,
      convexHull ℝ (s : Set V3) ∩ convexHull ℝ (t : Set V3) ⊆
        convexHull ℝ ((s : Set V3) ∩ t) := by
    intro i j s hs t ht
    by_cases hij : i = j
    · subst j
      exact (Pi i).inter_subset_convexHull hs ht
    · rintro x ⟨hxs, hxt⟩
      exact (disjoint_left.mp (kc2 hij)
        ((Pi i).convexHull_subset_space hs hxs)
        ((Pi j).convexHull_subset_space ht hxt)).elim
  let P := SimplicialComplex.c4y Pi mD
  have cws : P.space = ⋃ i, (Pi i).space :=
    SimplicialComplex.eBK Pi mD
  have qOL : P.faces = ⋃ i, (Pi i).faces := rfl
  have oL : P.space = Q '' ((⋃ i, S i) ∩ Q.source) ∩ J.space := by
    rw [cws]
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      obtain ⟨⟨y, ⟨hyS, hyQ⟩, rfl⟩, hyJ⟩ := (kc0 i).subset hi
      exact ⟨⟨y, ⟨mem_iUnion.mpr ⟨i, hyS⟩, hyQ⟩, rfl⟩, hyJ⟩
    · rintro ⟨⟨y, ⟨hyS, hyQ⟩, rfl⟩, hyJ⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp hyS
      exact mem_iUnion.mpr ⟨i, (kc0 i).symm.subset ⟨⟨y, ⟨hi, hyQ⟩, rfl⟩, hyJ⟩⟩
  refine ⟨P, SimplicialComplex.kc3 Pi mD hPi,
    oL, ?_, ?_, Pi, ?_, kc2, qOL, cws⟩
  · intro a ha
    obtain ⟨i, hi⟩ := mem_iUnion.mp (qOL.subset ha)
    exact jqL i a hi
  · intro x hx
    rw [cws, mem_iUnion, mem_iUnion]
    exact exists_congr (fun i => kc1 i x hx)
  · intro i
    exact ⟨hPi i, kc0 i, jqL i, kc1 i,
      SimplicialComplex.kcO Pi mD i⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
theorem aaQx
    {E F : Type*} [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
    {D R : Set E} (hD : c8 (ℝ × ℝ) D R)
    (K J : SimplicialComplex ℝ F) (hK : K.faces.Finite) (hJ : J.faces.Finite)
    (hJK : J.space ⊆ K.space) (C : E × ℝ → F)
    (hC : fF C (D ×ˢ Icc (0 : ℝ) 1))
    (hCi : InjOn C (D ×ˢ Icc (0 : ℝ) 1))
    (bvz : MapsTo C (D ×ˢ Icc (0 : ℝ) 1) K.space)
    (hbase : ∀ x ∈ D, C (x, 0) ∈ J.space ↔ x ∈ R)
    {B : Set F} (cW : ∀ z ∈ D ×ˢ Icc (0 : ℝ) 1, C z ∈ B ↔ z.2 = 0) :
    ∃ k : E → F, fF k D ∧ InjOn k D ∧
      MapsTo k D K.space ∧ EqOn k (fun x => C (x, 0)) R ∧
      c8 (ℝ × ℝ) (k '' D) ((fun x => C (x, 0)) '' R) ∧
      (k '' D) ∩ J.space = (fun x => C (x, 0)) '' R ∧
      (k '' D) ∩ B = (fun x => C (x, 0)) '' R := by
  obtain ⟨f, hf, hzero⟩ := K.iPE J hK hJ hJK
    (show (0 : ℝ) < 1 by norm_num)
  have hFC : fF (f ∘ C) (D ×ˢ Icc (0 : ℝ) 1) :=
    hf.comp hC bvz
  obtain ⟨h, hh, kfU⟩ := aaQy hD hFC
    (fun z hz => (hzero (C z) (bvz hz)).1)
    (fun x hx => ((hzero (C (x, 0)) (bvz ⟨hx, by simp⟩)).2).trans (hbase x hx))
  obtain ⟨L, _, hL, hLD, _, _⟩ := hD.aN8
  have hid : fF (id : E → E) D :=
    ⟨L, hL, hLD, L.wY (ContinuousAffineMap.id ℝ E)⟩
  let a : E → E × ℝ := fun x => (x, h x)
  have aFg : MapsTo a D (D ×ˢ Icc (0 : ℝ) 1) := fun x hx => ⟨hx, (kfU x hx).1⟩
  let k := C ∘ a
  have hk : fF k D := hC.comp (hid.prod_mk hh) aFg
  have hki : InjOn k D := by
    intro x hx y hy hxy
    exact congrArg Prod.fst (hCi (aFg hx) (aFg hy) hxy)
  have hkr : EqOn k (fun x => C (x, 0)) R := by
    intro x hx
    change C (x, h x) = C (x, 0)
    rw [(kfU x (hD.1 hx)).2.1.mpr hx]
  have hkj (x : E) (hx : x ∈ D) : k x ∈ J.space ↔ x ∈ R := by
    exact ((hzero (k x) (bvz (aFg hx))).2).symm.trans (kfU x hx).2.2
  have hkb (x : E) (hx : x ∈ D) : k x ∈ B ↔ x ∈ R :=
    (cW (a x) (aFg hx)).trans (kfU x hx).2.1
  have hball := hD.image hk hki
  rw [image_congr hkr] at hball
  refine ⟨k, hk, hki, bvz.comp aFg, hkr, hball, ?_, ?_⟩
  · apply Subset.antisymm
    · rintro y ⟨⟨x, hx, hxy⟩, hy⟩
      have hxr := (hkj x hx).mp (hxy.symm ▸ hy)
      exact ⟨x, hxr, (hkr hxr).symm.trans hxy⟩
    · rintro y ⟨x, hx, hxy⟩
      have iPF := (hkr hx).trans hxy
      exact ⟨⟨x, hD.1 hx, iPF⟩, iPF ▸ (hkj x (hD.1 hx)).mpr hx⟩
  · apply Subset.antisymm
    · rintro y ⟨⟨x, hx, hxy⟩, hy⟩
      have hxr := (hkb x hx).mp (hxy.symm ▸ hy)
      exact ⟨x, hxr, (hkr hxr).symm.trans hxy⟩
    · rintro y ⟨x, hx, hxy⟩
      have iPF := (hkr hx).trans hxy
      exact ⟨⟨x, hD.1 hx, iPF⟩, iPF ▸ (hkb x (hD.1 hx)).mpr hx⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "Cube" => closedBall (0 : V3) 1
theorem adW.qRA
    {X ι : Type*} [Qd X]
    {e : ι → Qb X V3} {B R : Set X}
    (b : adW e B R)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3) :
    ∃ Q : Qb X V3,
      Q.source = interior B ∧ Q.target = ball (0 : V3) 1 ∧
      (∀ y, Q.symm y = b.map y) ∧
      (∀ x : B, Q x = (b.parametrization.symm x : V3)) ∧
      ∀ i, (e i).symm.trans Q ∈ jz V3 := by
  classical
  let q : X → V3 := fun x => if hx : x ∈ B then b.parametrization.symm ⟨x,hx⟩ else 0
  have abR (x : B) : q x = (b.parametrization.symm x : V3) := by
    simp only [q,dif_pos x.property]
  have dYr (x : X) (hx : x ∈ B) : q x ∈ Cube := by
    rw [abR ⟨x,hx⟩]
    exact (b.parametrization.symm ⟨x,hx⟩).property
  have hvalue (x : X) (hx : x ∈ B) : b.map (q x) = x := by
    rw [abR ⟨x,hx⟩,b.map_eq]
    exact congrArg Subtype.val (b.parametrization.apply_symm_apply ⟨x,hx⟩)
  have hqc : Ql q B := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    convert continuous_subtype_val.comp b.parametrization.symm.continuous using 1
    funext x
    exact abR x
  have hbi : InjOn b.map Cube := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (b.isEmbedding.injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) hxy)
  have hsource (x : X) (hx : x ∈ interior B) : q x ∈ ball (0 : V3) 1 := by
    apply (b.mem_interior_iff ⟨q x,dYr x (interior_subset hx)⟩).mp
    rw [←b.map_eq,hvalue x (interior_subset hx)]
    exact hx
  have htarget (y : V3) (hy : y ∈ ball (0 : V3) 1) : b.map y ∈ interior B :=
    b.image_ball.subset ⟨y,hy,rfl⟩
  let Q : Qb X V3 := {
    toFun := q
    invFun := b.map
    source := interior B
    target := ball (0 : V3) 1
    map_source' := hsource
    map_target' := htarget
    left_inv' := fun x hx => hvalue x (interior_subset hx)
    right_inv' := by
      intro y hy
      exact hbi (dYr _ (interior_subset (htarget y hy))) (ball_subset_closedBall hy)
        (hvalue _ (interior_subset (htarget y hy)))
    open_source := isOpen_interior
    open_target := isOpen_ball
    continuousOn_toFun := hqc.mono interior_subset
    continuousOn_invFun := b.afd.continuousOn.mono ball_subset_closedBall }
  refine ⟨Q,rfl,rfl,fun _ => rfl,abR,?_⟩
  intro i
  let T := (e i).symm.trans Q
  apply (amL _).mpr
  exact b.afd.gRy hbi (e i) (he i)
    (adV (ContinuousAffineMap.id ℝ V3) T.open_source)
    T.continuousOn
    (fun y hy => ball_subset_closedBall (Q.map_source hy.2))
    (fun _ hy => hy.1) (fun y hy => Q.left_inv hy.2)
end PoincareMT.aY
end
section
open Set Geometry
open scoped BigOperators
namespace PoincareMT.aY.aeQ
theorem aaUc
    {E ι : Type*} [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    [Finite ι]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (M r : ι → Set E) (hM : ∀ i, c8 (ℝ × ℝ) (M i) (r i))
    (L q : ι → Bool → Set E) (hL : ∀ i b, c8 ℝ (L i b) (q i b))
    (hMK : ∀ i, M i ⊆ K.space) (hLM : ∀ i b, L i b ⊆ M i)
    (hdis : ∀ i, Disjoint (L i false) (L i true))
    (kS : ∀ i, M i ∩ (⋃ j : {j // j ≠ i}, M j) = L i false ∪ L i true)
    (iP0 : ∀ i j k x, x ∈ M i → x ∈ M j → x ∈ M k →
      i = j ∨ i = k ∨ j = k) :
    ∃ R U : SimplicialComplex ℝ E, R.faces.Finite ∧ R.aqi K ∧
      U ≤ R ∧ U.space = ⋃ i, M i ∧
      (∀ s ∈ U.faces, s.card ≤ 3) ∧ U.aiu = 0 := by
  classical
  let := Fintype.ofFinite ι
  choose A a hA hAM ha har using fun i => (hM i).aN8
  choose B b hB hBL hb hbq using fun i c => (hL i c).aN8
  let J : ι ⊕ (ι × Bool) → SimplicialComplex ℝ E :=
    Sum.elim A (fun p => B p.1 p.2)
  have hJ (i : ι ⊕ (ι × Bool)) : (J i).faces.Finite := by
    cases i with
    | inl i => exact hA i
    | inr p => exact hB p.1 p.2
  have hJK (i : ι ⊕ (ι × Bool)) : (J i).space ⊆ K.space := by
    cases i with
    | inl i => exact (hAM i).subset.trans (hMK i)
    | inr p => exact (hBL p.1 p.2).subset.trans ((hLM p.1 p.2).trans (hMK p.1))
  obtain ⟨R,N,hR,hRK,hN⟩ := K.b27 hK J hJ hJK
  let C (i : ι) := N (Sum.inl i)
  let F (i : ι) (b : Bool) := N (Sum.inr (i,b))
  have hC (i : ι) : C i ≤ R := (hN (Sum.inl i)).1
  have hCs (i : ι) : (C i).space = M i := (hN (Sum.inl i)).2.1.trans (hAM i)
  have hF (i : ι) (b : Bool) : F i b ≤ R := (hN (Sum.inr (i,b))).1
  have hFs (i : ι) (b : Bool) : (F i b).space = L i b :=
    (hN (Sum.inr (i,b))).2.1.trans (hBL i b)
  let U := SimplicialComplex.c4y C (fun i j s hs t ht =>
    R.inter_subset_convexHull (hC i hs) (hC j ht))
  let D (i : ι) := SimplicialComplex.c4y (F i) (fun b c s hs t ht =>
    R.inter_subset_convexHull (hF i b hs) (hF i c ht))
  have hUR : U ≤ R := by
    intro s hs
    obtain ⟨i,hi⟩ := mem_iUnion.mp hs
    exact hC i hi
  have hDR (i : ι) : D i ≤ R := by
    intro s hs
    obtain ⟨b,hb⟩ := mem_iUnion.mp hs
    exact hF i b hb
  have hUs : U.space = ⋃ i, M i := by
    rw [SimplicialComplex.eBK]
    simp_rw [hCs]
  have hDs (i : ι) : (D i).space = L i false ∪ L i true := by
    rw [SimplicialComplex.eBK]
    simp only [hFs]
    ext x
    simp only [mem_iUnion,mem_union,Bool.exists_bool]
  have gvl (i : ι) := gS7 (hM i)
    (by simp [Module.finrank_prod]) (C i) (hR.subset (hC i)) (hCs i)
  have fur (i : ι) : (D i).aiu = 2 := by
    rw [(D i).iP7 (F i) (fun b => hR.subset (hF i b)) rfl]
    · have hc (b : Bool) : (F i b).aiu = 1 :=
        (gS7 (hL i b) (by simp) (F i b)
          (hR.subset (hF i b)) (hFs i b)).2
      simp [hc]
    · intro b c hbc
      simp only [hFs]
      cases b <;> cases c
      · exact (hbc rfl).elim
      · exact hdis i
      · exact (hdis i).symm
      · exact (hbc rfl).elim
  have hpoint (T : SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ T.faces) :
      (intrinsicInterior ℝ (convexHull ℝ (s : Set E))).Nonempty := by
    obtain ⟨v,hv⟩ := T.nonempty_of_mem_faces hs
    exact (show (convexHull ℝ (s : Set E)).Nonempty from
      ⟨v,subset_convexHull ℝ _ hv⟩).intrinsicInterior (convex_convexHull ℝ _)
  have hDc (i : ι) (s : Finset E) : s ∈ (D i).faces ↔
      s ∈ (C i).faces ∧ ∃ j, j ≠ i ∧ s ∈ (C j).faces := by
    constructor
    · intro hs
      obtain ⟨x,hx⟩ := hpoint (D i) hs
      have hxD := (D i).convexHull_subset_space hs (intrinsicInterior_subset hx)
      rw [hDs,←kS i] at hxD
      obtain ⟨j,hj⟩ := mem_iUnion.mp hxD.2
      exact ⟨R.bNj (C i) (hC i) (hDR i hs)
        hx ((hCs i).symm.subset hxD.1),j,j.2,
        R.bNj (C j) (hC j) (hDR i hs)
          hx ((hCs j).symm.subset hj)⟩
    · rintro ⟨hi,j,hji,hj⟩
      obtain ⟨x,hx⟩ := hpoint (C i) hi
      have hxD : x ∈ (D i).space := by
        rw [hDs,←kS i]
        exact ⟨(hCs i).subset ((C i).convexHull_subset_space hi (intrinsicInterior_subset hx)),
          mem_iUnion.mpr ⟨⟨j,hji⟩,(hCs j).subset
            ((C j).convexHull_subset_space hj (intrinsicInterior_subset hx))⟩⟩
      exact R.bNj (D i) (hDR i) (hC i hi) hx hxD
  have hcount := aaUd U (hR.subset hUR) C D
    (fun i s hs => mem_iUnion.mpr ⟨i,hs⟩) (fun _ hs => mem_iUnion.mp hs) hDc
    (by
      intro s hs i j k hi hj hk
      obtain ⟨x,hx⟩ := hpoint U hs
      exact iP0 i j k x
        ((hCs i).subset ((C i).convexHull_subset_space hi (intrinsicInterior_subset hx)))
        ((hCs j).subset ((C j).convexHull_subset_space hj (intrinsicInterior_subset hx)))
        ((hCs k).subset ((C k).convexHull_subset_space hk (intrinsicInterior_subset hx))))
  have hzero : U.aiu = 0 := by
    simp only [fun i => (gvl i).2,fur,mul_one,sub_self,Finset.sum_const_zero] at hcount
    omega
  refine ⟨R,U,hR,hRK,hUR,hUs,?_,hzero⟩
  intro s hs
  obtain ⟨i,hi⟩ := mem_iUnion.mp hs
  exact (gvl i).1 s hi
end PoincareMT.aY.aeQ
end
section
open Set Geometry
namespace PoincareMT.aY.aeQ
theorem aaUh
    {E : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qf E]
    (K : SimplicialComplex ℝ E) {t : Finset E} (ht : t ∈ K.faces) (ht4 : t.card = 4) :
    ∃ J : SimplicialComplex ℝ E, J.faces.Finite ∧
      J.space = intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) ∧
      (∀ s ∈ J.faces, s.card ≤ 3) ∧ J.aiu = 2 := by
  classical
  have c4U (p : t) : t.erase p ∈ K.faces := K.down_closed ht (Finset.erase_subset _ _)
    (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem p.2,ht4]; norm_num))
  let facet (p : t) : K.faces := ⟨t.erase p,c4U p⟩
  let F : Finset K.faces := Finset.univ.image facet
  let J := K.bD0 F
  have q7 (a : Finset E) : a ∈ J.faces ↔ a.Nonempty ∧ a ⊂ t := by
    rw [K.dYi]
    constructor
    · rintro ⟨ha,u,hu,hau⟩
      obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hu
      exact ⟨ha,Finset.ssubset_iff_exists_subset_erase.mpr ⟨p,p.2,hau⟩⟩
    · rintro ⟨ha,hat⟩
      obtain ⟨p,hpt,hap⟩ := Finset.ssubset_iff_exists_subset_erase.mp hat
      exact ⟨ha,facet ⟨p,hpt⟩,Finset.mem_image.mpr ⟨⟨p,hpt⟩,Finset.mem_univ _,rfl⟩,hap⟩
  have oD : J.space = intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨a,ha,hxa⟩ := SimplicialComplex.mem_space_iff.mp hx
      exact (K.indep ht).bGV ((q7 a).mp ha).2 hxa
    · intro hx
      obtain ⟨p,hp,hxp⟩ := ((K.indep ht).bYE
        (K.nonempty_of_mem_faces ht) x).mp hx
      exact J.convexHull_subset_space ((q7 _).mpr
        ⟨K.nonempty_of_mem_faces (c4U ⟨p,hp⟩),Finset.erase_ssubset hp⟩) hxp
  have hcard (n : ℕ) (hn0 : 0 < n) (hn4 : n < 4) :
      Nat.card (J.acf n) = Nat.choose 4 n := by
    have hmem (a : Finset E) : a ∈ t.powersetCard n ↔ a ∈ J.faces ∧ a.card = n := by
      rw [Finset.mem_powersetCard,q7]
      constructor
      · rintro ⟨hat,ha⟩
        refine ⟨⟨Finset.card_pos.mp (ha.symm ▸ hn0),?_⟩,ha⟩
        exact Finset.ssubset_iff_subset_ne.mpr ⟨hat,fun he => by
          have hc := congrArg Finset.card he
          omega⟩
      · rintro ⟨⟨_,hat⟩,ha⟩
        exact ⟨Finset.Subset.trans (le_of_lt hat) (Finset.Subset.refl _),ha⟩
    calc
      Nat.card (J.acf n) = (t.powersetCard n).card := Nat.subtype_card _ hmem
      _ = Nat.choose 4 n := by rw [Finset.card_powersetCard,ht4]
  refine ⟨J,K.egU F,oD,?_,?_⟩
  · intro a ha
    have hlt := Finset.card_lt_card ((q7 a).mp ha).2
    omega
  · rw [SimplicialComplex.aiu,hcard 1 (by omega) (by omega),
      hcard 2 (by omega) (by omega),hcard 3 (by omega) (by omega)]
    norm_num [Nat.choose]
end PoincareMT.aY.aeQ
end
section
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
theorem aaUJ
    {E ι : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Finite ι]
    (M : ι → Set E) (A : E → ℝ) (G : ∀ i, Square ≃ₜ M i)
    (hG : ∀ i, (G i).f8)
    (ju : ∀ i p, A (G i p) = (p : ℝ × ℝ).2)
    (hover : ∀ i j, i ≠ j → (M i ∩ M j).Nonempty →
      ∃ d : I ≃ₜ (M i ∩ M j : Set E), ∀ t, A (d t) = (t : ℝ))
    (fq : ∀ i j, i ≠ j → ∀ p, (G i p : E) ∈ M j →
      (p : ℝ × ℝ).1 = 0 ∨ (p : ℝ × ℝ).1 = 1)
    (j : ι) (J : ((M j ∩ {x | A x = 0}) ×ˢ I : Set (E × ℝ)) ≃ₜ M j)
    (hJ : J.f8) (hJA : ∀ p, A (J p) = (p : E × ℝ).2)
    (ffw : ∀ (x : E) (hx : x ∈ M j ∩ {x | A x = 0}),
      (J ⟨(x,0),hx,le_rfl,zero_le_one⟩ : E) = x)
    (b0o : ∀ i p, (J p : E) ∈ M i ↔ (p : E × ℝ).1 ∈ M i) :
    ∃ H : (((⋃ i, M i) ∩ {x | A x = 0}) ×ˢ I : Set (E × ℝ)) ≃ₜ (⋃ i, M i),
      H.f8 ∧ (∀ p, A (H p) = (p : E × ℝ).2) ∧
      (∀ (x : E) (hx : x ∈ (⋃ i, M i) ∩ {x | A x = 0}),
        (H ⟨(x,0),hx,le_rfl,zero_le_one⟩ : E) = x) ∧
      (∀ i p, (H p : E) ∈ M i ↔ (p : E × ℝ).1 ∈ M i) ∧
      ∀ p : ((M j ∩ {x | A x = 0}) ×ˢ I : Set (E × ℝ)),
        (H ⟨p,⟨mem_iUnion.mpr ⟨j,p.property.1.1⟩,p.property.1.2⟩,p.property.2⟩ : E) = J p := by
  classical
  have hex (i : ι) := (hG i).aaUK
    zero_lt_one A (ju i) (fun k : {k : ι // i ≠ k} => M k.val)
      (fun k => hover i k.val k.property) (fun k => fq i k.val k.property)
  choose C hC hCA hbase hmem using hex
  let D (i : ι) : ((M i ∩ {x | A x = 0}) ×ˢ I : Set (E × ℝ)) ≃ₜ M i :=
    if h : i = j then h.symm ▸ J else C i
  have hD (i : ι) : (D i).f8 := by
    by_cases hi : i = j
    · subst i
      simpa only [D,dif_pos rfl] using hJ
    · simpa only [D,dif_neg hi] using hC i
  have hDA (i : ι) (p : ((M i ∩ {x | A x = 0}) ×ˢ I : Set (E × ℝ))) :
      A (D i p) = (p : E × ℝ).2 := by
    by_cases hi : i = j
    · subst i
      simpa only [D,dif_pos rfl] using hJA p
    · simpa only [D,dif_neg hi] using hCA i p
  have hDb (i : ι) (x : E) (hx : x ∈ M i ∩ {x | A x = 0}) :
      (D i ⟨(x,0),hx,le_rfl,zero_le_one⟩ : E) = x := by
    by_cases hi : i = j
    · subst i
      simpa only [D,dif_pos rfl] using ffw x hx
    · simpa only [D,dif_neg hi] using hbase i x hx
  have hDm (i k : ι) (p : ((M i ∩ {x | A x = 0}) ×ˢ I : Set (E × ℝ))) :
      (D i p : E) ∈ M k ↔ (p : E × ℝ).1 ∈ M k := by
    by_cases hi : i = j
    · subst i
      simpa only [D,dif_pos rfl] using b0o k p
    · simp only [D,dif_neg hi]
      by_cases hik : i = k
      · subst k
        exact iff_of_true (C i p).property p.property.1.1
      · exact hmem i ⟨k,hik⟩ p
  have hinj (i k : ι) (hik : i ≠ k) : InjOn A (M i ∩ M k) := by
    intro x hx y hy hxy
    obtain ⟨d,hd⟩ := hover i k hik ⟨x,hx⟩
    have he : d.symm ⟨x,hx⟩ = d.symm ⟨y,hy⟩ := by
      apply Subtype.ext
      have hx' : A x = (d.symm ⟨x,hx⟩ : ℝ) := by
        simpa only [d.apply_symm_apply] using hd (d.symm ⟨x,hx⟩)
      have hy' : A y = (d.symm ⟨y,hy⟩ : ℝ) := by
        simpa only [d.apply_symm_apply] using hd (d.symm ⟨y,hy⟩)
      exact hx'.symm.trans (hxy.trans hy')
    exact congrArg Subtype.val (d.symm.injective he)
  obtain ⟨H,hH,hHA,hHb,hres⟩ :=
    Homeomorph.qYd M A zero_le_one D hD hDA hDb hDm hinj
  refine ⟨H,hH,hHA,hHb,?_,?_⟩
  · intro i p
    constructor
    · intro hp
      let q := (D i).symm ⟨H p,hp⟩
      let q' : (((⋃ i, M i) ∩ {x | A x = 0}) ×ˢ I : Set (E × ℝ)) :=
        ⟨q,⟨mem_iUnion.mpr ⟨i,q.property.1.1⟩,q.property.1.2⟩,q.property.2⟩
      have he : H q' = H p := Subtype.ext ((hres i q).trans
        (congrArg Subtype.val ((D i).apply_symm_apply _)))
      have hqp := congrArg (fun z : (((⋃ i, M i) ∩ {x | A x = 0}) ×ˢ I : Set (E × ℝ)) =>
        (z : E × ℝ).1) (H.injective he)
      exact hqp ▸ q.property.1.1
    · intro hp
      let q : ((M i ∩ {x | A x = 0}) ×ˢ I : Set (E × ℝ)) :=
        ⟨p,⟨hp,p.property.1.2⟩,p.property.2⟩
      exact (hres i q).symm ▸ (D i q).property
  · intro p
    simpa only [D,dif_pos rfl] using hres j p
theorem aaUL
    {E ι : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Finite ι]
    (M : ι → Set E) (A : E → ℝ) (G : ∀ i, Square ≃ₜ M i)
    (hG : ∀ i, (G i).f8)
    (ju : ∀ i p, A (G i p) = (p : ℝ × ℝ).2)
    (hover : ∀ i k, i ≠ k → (M i ∩ M k).Nonempty →
      ∃ d : I ≃ₜ (M i ∩ M k : Set E), ∀ t, A (d t) = (t : ℝ))
    (fq : ∀ i k, i ≠ k → ∀ p, (G i p : E) ∈ M k →
      (p : ℝ × ℝ).1 = 0 ∨ (p : ℝ × ℝ).1 = 1)
    (j : ι) :
    ∃ H : (((⋃ i, M i) ∩ {x | A x = 0}) ×ˢ I : Set (E × ℝ)) ≃ₜ (⋃ i, M i),
      H.f8 ∧ (∀ p, A (H p) = (p : E × ℝ).2) ∧
      (∀ (x : E) (hx : x ∈ (⋃ i, M i) ∩ {x | A x = 0}),
        (H ⟨(x,0),hx,le_rfl,zero_le_one⟩ : E) = x) ∧
      (∀ i p, (H p : E) ∈ M i ↔ (p : E × ℝ).1 ∈ M i) ∧
      ∀ (p : ((M j ∩ {x | A x = 0}) ×ˢ I : Set (E × ℝ))) (u : I),
        (G j ⟨(u,0),u.property,le_rfl,zero_le_one⟩ : E) = (p : E × ℝ).1 →
        (H ⟨p,⟨mem_iUnion.mpr ⟨j,p.property.1.1⟩,p.property.1.2⟩,p.property.2⟩ : E) =
          G j ⟨(u,(p : E × ℝ).2),u.property,p.property.2⟩ := by
  obtain ⟨J,hJ,hJA,ffw,oA⟩ :=
    (hG j).qYe zero_lt_one A (ju j)
  have b0o (i : ι) (p : ((M j ∩ {x | A x = 0}) ×ˢ I : Set (E × ℝ))) :
      (J p : E) ∈ M i ↔ (p : E × ℝ).1 ∈ M i := by
    by_cases hji : j = i
    · subst i
      exact iff_of_true (J p).property p.property.1.1
    by_cases nZ : (M j ∩ M i).Nonempty
    · obtain ⟨d,hd⟩ := hover j i hji nZ
      obtain ⟨k,_,hk⟩ := Homeomorph.qYf zero_le_one
        (G j) d inter_subset_left A (ju j) hd (fun t => by
          apply fq j i hji
          simpa only [(G j).apply_symm_apply] using (d t).property.2)
      let p₀ := (G j).symm ⟨(p : E × ℝ).1,p.property.1.1⟩
      have hp₀ : (G j p₀ : E) = (p : E × ℝ).1 :=
        congrArg Subtype.val ((G j).apply_symm_apply _)
      have ht : (p₀ : ℝ × ℝ).2 = 0 :=
        (ju j p₀).symm.trans ((congrArg A hp₀).trans p.property.1.2)
      let u : I := ⟨(p₀ : ℝ × ℝ).1,p₀.property.1⟩
      have hu : (G j ⟨(u,0),u.property,le_rfl,zero_le_one⟩ : E) =
          (p : E × ℝ).1 := by
        convert hp₀ using 1
        exact congrArg (fun z : Square => (G j z : E)) (Subtype.ext (Prod.ext rfl ht.symm))
      have hs := Homeomorph.mM1 (G j) k d hk
      have h₁ := hs (⟨(u,(p : E × ℝ).2),u.property,p.property.2⟩ : Square)
      have h₀ := hs (⟨(u,0),u.property,le_rfl,zero_le_one⟩ : Square)
      rw [oA p u hu]
      have hmem : (G j ⟨(u,(p : E × ℝ).2),u.property,p.property.2⟩ : E) ∈ M j ∩ M i ↔
          (G j ⟨(u,0),u.property,le_rfl,zero_le_one⟩ : E) ∈ M j ∩ M i := h₁.trans h₀.symm
      simpa only [mem_inter_iff,(G j _).property,true_and,hu,p.property.1.1] using hmem
    · exact iff_of_false (fun hi => nZ ⟨J p,(J p).property,hi⟩)
        (fun hi => nZ ⟨(p : E × ℝ).1,p.property.1.1,hi⟩)
  obtain ⟨H,hH,hHA,hHb,hHm,hres⟩ := aaUJ
    M A G hG ju hover fq j J hJ hJA ffw b0o
  exact ⟨H,hH,hHA,hHb,hHm,fun p u hu => (hres p).trans (oA p u hu)⟩
end PoincareMT.aY.aeQ
end
section
open Set Geometry unitInterval
namespace PoincareMT.aY
variable {X E ι κ : Type*} [Qd X] [T2Space X]
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
  {R C : Set X} {U : Set R}
theorem abtH
    (e : ι → Qb X (Fin 3 → ℝ))
    (d : κ → Qb X (Fin 3 → ℝ))
    (aro : aIT e d (ContinuousMap.id R) U)
    (hCR : C ⊆ interior R)
    (cW : frontier C ⊆ (Subtype.val : R → X) '' U)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (H : C ≃ₜ K.space) (F : X → E) (x0 : R)
    (hHF : ∀ x : C, (H x : E) = F x)
    (abp : ∀ x ∈ C,
      ∃ (i : ι) (V : Set X) (a : E →ᴬ[ℝ] (Fin 3 → ℝ)),
        IsOpen V ∧ x ∈ V ∧ V ⊆ (e i).source ∧ EqOn (a ∘ F) (e i) V) :
    ∃ (q : E → X) (T : C(I × K.space, X)) (V : Set C),
      e5 d q K.space ∧ MapsTo q K.space (interior R) ∧
      (∀ z, T z ∈ interior R) ∧ IsOpen V ∧
      (Subtype.val : C → X) ⁻¹' frontier C ⊆ V ∧
      (∀ z : K.space, T (0, z) = (H.symm z : X)) ∧
      (∀ z : K.space, T (1, z) = q z) ∧
      ∀ (t : I) (x : C), x ∈ V → T (t, H x) = (x : X) := by
  classical
  let : Qk X := aro.bh2.locallyCompactSpace
  let : CompactSpace K.space := isCompact_iff_compactSpace.mp
    (K.adC hK)
  obtain ⟨f, hfc, aeh, _⟩ := c4w
    e K hK H F (hCR.trans interior_subset) x0 hHF abp
  let fK : C(K.space, R) :=
    ⟨fun z => f z, hfc.comp_continuous continuous_subtype_val (fun z => z.property)⟩
  let Z : Set K.space := (fun z => (fK z : X)) ⁻¹' frontier C
  let O : Set K.space := fK ⁻¹' U
  have hZ : Qe Z :=
    (isClosed_frontier.preimage (continuous_subtype_val.comp fK.continuous)).isCompact
  have hO : IsOpen O := aro.acq.preimage fK.continuous
  have hZO : Z ⊆ O := by
    intro z hz
    obtain ⟨y, hy, heq⟩ := cW hz
    have hyf : y = fK z := Subtype.ext heq
    change fK z ∈ U
    rwa [← hyf]
  obtain ⟨L, V, hL, hLK, hV, hZV, hVL, hLO⟩ :=
    K.q4u hK hZ hO hZO
  have hfC : MapsTo (fun z => (f z : X)) L.space C := by
    intro z hz
    change (f z : X) ∈ C
    rw [aeh ⟨z, hLK hz⟩]
    exact (H.symm ⟨z, hLK hz⟩).property
  have hFf : EqOn (F ∘ (fun z => (f z : X))) id L.space := by
    intro z hz
    change F (f z) = z
    rw [aeh ⟨z, hLK hz⟩]
    exact (hHF (H.symm ⟨z, hLK hz⟩)).symm.trans
      (congrArg Subtype.val (H.apply_symm_apply ⟨z, hLK hz⟩))
  have hfe : e5 e (fun z => (f z : X)) L.space :=
    fuR e F C abp L hL
      (continuous_subtype_val.comp_continuousOn (hfc.mono hLK)) hfC
      ((L.wY (ContinuousAffineMap.id ℝ E)).afb hL) hFf
  have hfU : MapsTo f L.space U := fun z hz =>
    hLO (show (⟨z, hLK hz⟩ : K.space) ∈ Subtype.val ⁻¹' L.space from hz)
  have hfd : e5 d (fun z => (f z : X)) L.space :=
    aro.duM L hL f (hfc.mono hLK) hfe hfU
  have hfR : MapsTo (fun z => (f z : X)) K.space (interior R) := by
    intro z hz
    change (f z : X) ∈ interior R
    rw [aeh ⟨z, hz⟩]
    exact hCR (H.symm ⟨z, hz⟩).property
  obtain ⟨q, akv, _, hqR, T, hTR, hT0, hT1, bUC⟩ :=
    OpenPartialHomeomorph.rdF
      d aro.ciT.compatible aro.ciT.cover
      K L hK hL hLK (continuous_subtype_val.comp_continuousOn hfc)
      hfd isOpen_interior hfR
  refine ⟨q, T, H ⁻¹' V, akv, hqR, hTR, hV.preimage H.continuous,
    ?_, ?_, hT1, ?_⟩
  · intro x hx
    apply hZV
    change (f (H x) : X) ∈ frontier C
    rw [aeh (H x), H.symm_apply_apply]
    exact hx
  · intro z
    exact (hT0 z).trans (aeh z)
  · intro t x hx
    have hHL : (H x : E) ∈ L.space := hVL (mem_image_of_mem Subtype.val hx)
    exact (bUC t (H x) hHL).trans
      ((aeh (H x)).trans (congrArg Subtype.val (H.symm_apply_apply x)))
end PoincareMT.aY
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qf E]
  [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
theorem iTo
    (K : SimplicialComplex ℝ E) [Fintype K.faces]
    {s : Finset E} (hs : s ∈ K.faces) (hscard : s.card = Module.finrank ℝ F)
    {p : E} (hps : p ∈ s) (f : E → F)
    (hf : (K.jZ p).n9 f)
    (hi : InjOn f (K.jZ p).space)
    (hint : f p ∈ interior (f '' (K.jZ p).space)) :
    ∃ t ∈ K.faces, ∃ u ∈ K.faces,
      s ⊆ t ∧ s ⊆ u ∧ t.card = Module.finrank ℝ F + 1 ∧
      u.card = Module.finrank ℝ F + 1 ∧ t ≠ u ∧
      (∀ v ∈ K.faces, s ⊆ v → v.card = Module.finrank ℝ F + 1 → v = t ∨ v = u) ∧
      c8 ℝ (K.m6 s).space
        {t.centroid ℝ id, u.centroid ℝ id} ∧
      s.centroid ℝ id ∈ (K.m6 s).space \
        {t.centroid ℝ id, u.centroid ℝ id} ∧
      ((K.m6 s).link (s.centroid ℝ id)).space =
        {t.centroid ℝ id, u.centroid ℝ id} := by
  classical
  have hK : K.faces.Finite := Set.toFinite _
  obtain ⟨t, ht, u, hu, hst, hsu, htc, huc, htu, k9⟩ :=
    K.iXm hK hs hscard hps f hf hi hint
  let N := K.jZ p
  have hN : N.faces.Finite := hK.subset (fun _ hv => hv.1)
  let : Fintype N.faces := hN.fintype
  have hNK : N ≤ K := fun _ hv => hv.1
  have hcomplete (v : Finset E) (hv : v ∈ K.faces) (hsv : s ⊆ v) : v ∈ N.faces :=
    ⟨hv, by simpa only [Finset.insert_eq_of_mem (hsv hps)] using hv⟩
  have hsN : s ∈ N.faces := hcomplete s hs Subset.rfl
  have htN : t ∈ N.faces := hcomplete t ht hst
  have huN : u ∈ N.faces := hcomplete u hu hsu
  have hbound : ∀ v ∈ N.faces, v.card ≤ Module.finrank ℝ F + 1 :=
    fun _ hv => hf.cwR hi hv
  have rwv : ∀ v ∈ N.faces, s ⊆ v →
      v.card = Module.finrank ℝ F + 1 → v = t ∨ v = u :=
    fun v hv => k9 v hv.1
  have heq : N.m6 s = K.m6 s :=
    K.kmq N hNK s hcomplete
  have hpair := N.dgQ
    hbound hsN htN huN hscard htc huc hst hsu htu rwv
  have ace := N.ef6
    hbound hsN htN huN hscard htc huc hst hsu rwv
  rw [heq] at hpair ace
  exact ⟨t, ht, u, hu, hst, hsu, htc, huc, htu, k9, hpair.1, hpair.2, ace⟩
end Geometry.SimplicialComplex
end
section
open Set Metric
namespace PoincareMT.aY.adW
theorem ab9w {E X ι : Type*} [Qd E]
    [Qd X] [T2Space X]
    {e : ι → Qb X (Fin 3 → ℝ)} {D S : Set X}
    (b : adW e D S) (sph : oG e S)
    (A : Set E) (HB : A ≃ₜ S) (c : E × ℝ → X)
    {r : ℝ} (hr : 0 < r)
    (hc : Ql c (A ×ˢ Icc (-r) r))
    (hi : Topology.IsEmbedding (fun z : (A ×ˢ Icc (-r) r : Set (E × ℝ)) => c z))
    (hbase : ∀ z : A, c ((z : E), 0) = HB z)
    (hopen : IsOpen (c '' (A ×ˢ Ioo (-r) r))) :
    (c '' (A ×ˢ Ioc 0 r) ⊆ interior D ∧ Disjoint (c '' (A ×ˢ Ico (-r) 0)) D) ∨
      (c '' (A ×ˢ Ico (-r) 0) ⊆ interior D ∧ Disjoint (c '' (A ×ˢ Ioc 0 r)) D) := by
  have hzero : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
  have kZ (z : E × ℝ) (hz : z ∈ A ×ˢ Icc (-r) r) : c z ∈ S ↔ z.2 = 0 := by
    constructor
    · intro hzS
      let y := HB.symm ⟨c z, hzS⟩
      have hval : c ((y : E), 0) = c z := (hbase y).trans
        (congrArg Subtype.val (HB.apply_symm_apply ⟨c z, hzS⟩))
      have heq := hi.injective (a₁ := ⟨((y : E), 0), y.property, hzero⟩)
        (a₂ := ⟨z, hz⟩) hval
      exact (congrArg (fun w : (A ×ˢ Icc (-r) r : Set (E × ℝ)) => w.1.2) heq).symm
    · intro hz0
      have efo : z = (z.1, 0) := Prod.ext rfl hz0
      rw [efo, hbase ⟨z.1, hz.1⟩]
      exact (HB ⟨z.1, hz.1⟩).property
  have hA : IsConnected A := isConnected_iff_connectedSpace.mpr
    (HB.connectedSpace_iff.mpr (isConnected_iff_connectedSpace.mp sph.isConnected))
  have eH9 : A ×ˢ Ioc 0 r ⊆ A ×ˢ Icc (-r) r := by
    intro z hz
    exact ⟨hz.1, by linarith [hz.2.1], hz.2.2⟩
  have eIY : A ×ˢ Ico (-r) 0 ⊆ A ×ˢ Icc (-r) r := by
    intro z hz
    exact ⟨hz.1, hz.2.1, by linarith [hz.2.2]⟩
  apply Poincare.Topology.ab9x b.isCompact.isClosed
    b.aJn (b.frontier_eq.symm ▸ sph.isConnected.nonempty) hopen
  · intro x hx
    rw [b.frontier_eq] at hx
    let y := HB.symm ⟨x, hx⟩
    refine ⟨((y : E), 0), ⟨y.property, by constructor <;> linarith⟩, ?_⟩
    exact (hbase y).trans (congrArg Subtype.val (HB.apply_symm_apply ⟨x, hx⟩))
  · rintro x ⟨z, hz, rfl⟩
    rcases lt_trichotomy z.2 0 with hneg | hzero | hpos
    · exact Or.inr ⟨z, ⟨hz.1, hz.2.1.le, hneg⟩, rfl⟩
    · apply Or.inl ∘ Or.inl
      rw [b.frontier_eq]
      exact (kZ z ⟨hz.1, hz.2.1.le, hz.2.2.le⟩).mpr hzero
    · exact Or.inl (Or.inr ⟨z, ⟨hz.1, hpos, hz.2.2.le⟩, rfl⟩)
  · exact (hA.isPreconnected.prod isPreconnected_Ioc).image c (hc.mono eH9)
  · exact (hA.isPreconnected.prod isPreconnected_Ico).image c (hc.mono eIY)
  · rw [b.frontier_eq]
    apply disjoint_left.mpr
    rintro x ⟨z, hz, rfl⟩ hx
    exact hz.2.1.ne' ((kZ z (eH9 hz)).mp hx)
  · rw [b.frontier_eq]
    apply disjoint_left.mpr
    rintro x ⟨z, hz, rfl⟩ hx
    exact hz.2.2.ne ((kZ z (eIY hz)).mp hx)
end PoincareMT.aY.adW
end
section
open Set
namespace PoincareMT.aY
theorem m7N
    {ι ι' κ κ' α β : Type*} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
    {L : Submodule ℤ (κ → ℝ)} {L' : Submodule ℤ (κ' → ℝ)}
    {e : α → Qb (lY ι' κ' L') (Fin 3 → ℝ)}
    {d : β → Qb (lY ι' κ' L') (Fin 3 → ℝ)}
    (h : lY ι κ L ≃ₜ lY ι' κ' L')
    (g : abh ι κ L ≃ₜ abh ι' κ' L')
    (hR : h ⁻¹' p7 ι' κ' L' = p7 ι κ L)
    (hg : ∀ x, ((g x).1.val, (g x).2) = h (x.1.val, x.2))
    (hB : g ⁻¹' agD ι' κ' L' = agD ι κ L)
    (phi : C(abh ι' κ' L', abh ι' κ' L'))
    (psi : C(abh ι κ L, abh ι κ L))
    (hconj : ∀ x, g (psi x) = phi (g x))
    (F : (ContinuousMap.id (abh ι' κ' L')).HomotopyRel phi
      (agD ι' κ' L'))
    (f : abh ι κ L ≃ₜ abh ι κ L)
    (hf : bbz (fun i => h.transOpenPartialHomeomorph (e i))
      (fun i => h.transOpenPartialHomeomorph (d i)) (bjS ι κ L f))
    (H : psi.HomotopyRel ⟨f, f.continuous⟩ (agD ι κ L)) :
    ∃ f' : abh ι' κ' L' ≃ₜ abh ι' κ' L',
      bbz e d (bjS ι' κ' L' f') ∧
      Nonempty (phi.HomotopyRel ⟨f', f'.continuous⟩ (agD ι' κ' L')) ∧
      Nonempty ((ContinuousMap.id (abh ι' κ' L')).HomotopyRel
        ⟨f', f'.continuous⟩ (agD ι' κ' L')) := by
  let f' := (g.symm.trans f).trans g
  have hRi : h.symm ⁻¹' p7 ι κ L = p7 ι' κ' L' := by
    rw [← hR]
    ext y
    simp only [mem_preimage, h.apply_symm_apply]
  have hBi : g.symm ⁻¹' agD ι κ L = agD ι' κ' L' := by
    rw [← hB]
    ext y
    simp only [mem_preimage, g.apply_symm_apply]
  have hgi (x : abh ι' κ' L') :
      ((g.symm x).1.val, (g.symm x).2) = h.symm (x.1.val, x.2) := by
    apply h.injective
    rw [h.apply_symm_apply, ← hg, g.apply_symm_apply]
  have hfi (x) : g.symm (f' x) = f (g.symm x) := g.symm_apply_apply _
  have bfy (x) : g.symm (phi x) = psi (g.symm x) := by
    apply g.injective
    rw [g.apply_symm_apply, hconj, g.apply_symm_apply]
  have H' : phi.HomotopyRel ⟨f', f'.continuous⟩ (agD ι' κ' L') := by
    simpa only [hBi] using H.rwi
      (g₀ := phi) (g₁ := ⟨f', f'.continuous⟩) g.symm bfy hfi
  refine ⟨f', ?_, ⟨H'⟩, ⟨F.trans H'⟩⟩
  simpa only [rwx] using
    hf.i1T h.symm g.symm hRi hgi f' hfi
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY.acr
theorem rnB
    {X Y : Type*} [Qd X] [T2Space X] [Qd Y]
    {R : Set X} (hR : Qe R) (q : C(R, Y)) {A : Set Y} (hA : IsClosed A) :
    frontier (Subtype.val '' (q ⁻¹' A)) ⊆
      (Subtype.val '' (q ⁻¹' A)) ∩ frontier R ∪
        Subtype.val '' (q ⁻¹' frontier A) := by
  let : CompactSpace R := isCompact_iff_compactSpace.mp hR
  have hN : Qe (Subtype.val '' (q ⁻¹' A)) :=
    (hA.preimage q.continuous).isCompact.image continuous_subtype_val
  intro x hx
  have hxN := hN.isClosed.frontier_subset hx
  by_cases hxB : x ∈ frontier R
  · exact Or.inl ⟨hxN, hxB⟩
  · obtain ⟨y, hyA, rfl⟩ := hxN
    by_cases hyB : q y ∈ frontier A
    · exact Or.inr ⟨y, hyB, rfl⟩
    · have hyR : (y : X) ∈ interior R :=
        (mem_interior_iff_notMem_frontier y.property).mpr hxB
      have hyI : q y ∈ interior A :=
        (mem_interior_iff_notMem_frontier (show q y ∈ A from hyA)).mpr hyB
      obtain ⟨U, hU, hUq⟩ := isOpen_induced_iff.mp
        (isOpen_interior.preimage q.continuous)
      have hyU : (y : X) ∈ U := hUq.symm.subset hyI
      have hsub : interior R ∩ U ⊆ Subtype.val '' (q ⁻¹' A) := by
        intro z hz
        have hzq : q ⟨z, interior_subset hz.1⟩ ∈ interior A := hUq.subset hz.2
        exact ⟨⟨z, interior_subset hz.1⟩,
          show q ⟨z, interior_subset hz.1⟩ ∈ A from interior_subset hzq, rfl⟩
      have hyN : (y : X) ∈ interior (Subtype.val '' (q ⁻¹' A)) :=
        (interior_maximal hsub (isOpen_interior.inter hU)) ⟨hyR, hyU⟩
      exact False.elim (disjoint_left.mp disjoint_interior_frontier hyN hx)
end PoincareMT.aY.acr
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem abEE (K : SimplicialComplex ℝ E)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (A : E →ᵃ[ℝ] ℝ) {q : E} (hqK : q ∈ K.vertices) (hAq : A q = 0)
    {β : ℝ} (hβ : 0 < β) (o8 : ∀ v ∈ K.vertices, v ≠ q → β < A v)
    {d : Set E} (hd : c8 (ℝ × ℝ) d (K.space ∩ {x | A x = β}))
    (hAd : ∀ x ∈ d, A x = β) :
    c8 ((ℝ × ℝ) × ℝ) (convexJoin ℝ {q} d)
      (d ∪ (K.space ∩ {x | A x ≤ β})) := by
  have h := hd.abEK A q (by rw [hAq]; exact hβ.ne) hAd
  rwa [← K.abEL hpure A hqK hAq hβ o8] at h
end Geometry.SimplicialComplex
end
