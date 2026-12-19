/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part339
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.akl.Terminal
open ahp
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : OpenPartialHomeomorph E2 S2}
theorem zCE
    (d : alJ M P p e)
    (hsize : 2 * d.r < Real.sqrt d.scale * d.aPi)
    (zF : ∀ x ∈ e.source, inner Real (M.v : E3) (g (e x)) =
      inner Real (M.v : E3) (g p) - x 0 ^ 2 + x 1 ^ 2) :
    ∃ E : OpenPartialHomeomorph E2 S2,
      agC d.r ⊆ E.source ∧ 0 ∈ E.source ∧ E 0 = d.ap8 0 ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ E E.source ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ E.symm E.target ∧
      E.source ⊆ e.source ∧
      (∀ x ∈ E.source, d.aa7 (E x) = g (e x)) ∧
      ∀ x ∈ E.source, inner Real (M.v : E3) (d.aa7 (E x)) =
        inner Real (M.v : E3) (g p) - x 0 ^ 2 + x 1 ^ 2 := by
  let k := Real.sqrt d.scale
  have hk : 0 < k := Real.sqrt_pos.mpr d.iO
  let L : E2 ≃L[Real] E2 :=
    (LinearEquiv.smulOfNeZero Real E2 k⁻¹ (inv_ne_zero hk.ne')).toContinuousLinearEquiv
  let E₀ := d.ap8.restrOpen (ball (0 : E2) d.aPi) isOpen_ball
  let E := L.toHomeomorph.toOpenPartialHomeomorph.trans E₀
  have iHH (x : E2) (hx : x ∈ E.source) : L x ∈ closedBall 0 d.aPi :=
    ball_subset_closedBall hx.2.2
  have hL (x : E2) : k • L x = x := by
    change k • (k⁻¹ • x) = x
    simp [smul_smul, hk.ne']
  have hEs : E.source ⊆ e.source := by
    intro x hx
    have hm := d.dsa (L x) (iHH x hx)
    change k • L x ∈ e.source at hm
    rwa [hL] at hm
  have hmatch (x : E2) (hx : x ∈ E.source) : d.aa7 (E x) = g (e x) := by
    change d.transport (d.model (d.ap8 (L x))) = g (e x)
    rw [d.matching _ (iHH x hx)]
    change g (e (k • L x)) = g (e x)
    rw [hL]
  refine ⟨E, ?_, ?_, ?_, ?_, ?_, hEs, hmatch, ?_⟩
  · intro x hx
    have hn : ‖x‖ ≤ 2 * d.r :=
      mem_closedBall_zero_iff.mp (eeB d.r_pos.le hx)
    have hball : L x ∈ ball (0 : E2) d.aPi := by
      rw [mem_ball_zero_iff]
      change ‖k⁻¹ • x‖ < d.aPi
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk), ← div_eq_inv_mul]
      apply (div_lt_iff₀ hk).mpr
      simpa only [k, mul_comm] using hn.trans_lt hsize
    exact ⟨mem_univ _, d.eeR (ball_subset_closedBall hball), hball⟩
  · change 0 ∈ (Set.univ : Set E2) ∧ L 0 ∈ d.ap8.source ∩ ball 0 d.aPi
    simpa only [map_zero, mem_inter_iff, mem_ball, dist_self] using
      And.intro (mem_univ (0 : E2)) ⟨d.c3Q, d.cKT⟩
  · change d.ap8 (L 0) = d.ap8 0
    rw [map_zero]
  · exact (d.c3P.mono inter_subset_left).comp L.contDiff.contMDiff.contMDiffOn
      (fun _ hx => hx.2)
  · exact L.symm.contDiff.contMDiff.comp_contMDiffOn
      (d.dsb.mono (fun _ hx => hx.1.1))
  · intro x hx
    rw [hmatch x hx]
    exact zF x (hEs hx)
private theorem zCF
    (d : alJ M P p e)
    (zF : ∀ x ∈ e.source, inner Real (M.v : E3) (g (e x)) =
      inner Real (M.v : E3) (g p) - x 0 ^ 2 + x 1 ^ 2) :
    (∀ q : S2, d.model q 2 = d.model (d.ap8 0) 2 →
      mfderiv (𝓡 2) 𝓘(Real, Real) (fun y : S2 => d.model y 2) q = 0 →
        q = d.ap8 0) ∧
      IsPreconnected {q : S2 | d.model q 2 = d.model (d.ap8 0) 2} := by
  rcases d.aqJ with oq | oq
  · have hcenter := fq0 d oq zF
    have hh : d.model (d.ap8 0) 2 = -1 := by
      rw [oq, hcenter]
      exact Saddle.dWh
    constructor
    · intro q hq hc
      rw [hh, oq] at hq
      change Saddle.height q = -1 at hq
      rw [oq] at hc
      rw [hcenter]
      exact (Saddle.mqS q (by rw [hq]; norm_num)).mp hc
    · rw [hh, oq]
      exact qqw
  · have hc := eeP d zF
    rw [oq] at hc
    have hz := f3b d oq zF
    obtain ⟨q, hqz, hqh, hqc, _⟩ := Saddle.Nested.f2Y
    have hqp : q = d.ap8 0 := Saddle.Nested.gNP
      hqc hc (Ioo_subset_Icc_self hqz) (Ioo_subset_Icc_self hz)
    rw [hqp] at hqh
    constructor
    · intro y hy hcy
      rw [oq] at hy hcy
      apply (Saddle.Nested.gNO hc hz y ?_).mp hcy
      change Saddle.Nested.height y = Saddle.Nested.height (d.ap8 0) at hy
      rw [hy]
      exact ⟨hqh.1.le, by linarith [hqh.2]⟩
    · rw [oq]
      exact (Saddle.Nested.qo0 hc hz).isPreconnected
theorem qro
    (d : alJ M P p e)
    (zF : ∀ x ∈ e.source, inner Real (M.v : E3) (g (e x)) =
      inner Real (M.v : E3) (g p) - x 0 ^ 2 + x 1 ^ 2) :
    let h : S2 → Real := fun q => inner Real (M.v : E3) (d.aa7 q)
    ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ h ∧
      h (d.ap8 0) = inner Real (M.v : E3) (g p) ∧
      mfderiv (𝓡 2) 𝓘(Real, Real) h (d.ap8 0) = 0 ∧
      (∀ q : S2, h q = h (d.ap8 0) →
        mfderiv (𝓡 2) 𝓘(Real, Real) h q = 0 → q = d.ap8 0) ∧
      IsPreconnected {q : S2 | h q = h (d.ap8 0)} := by
  let h : S2 → Real := fun q => inner Real (M.v : E3) (d.aa7 q)
  let h₀ : S2 → Real := fun q => d.model q 2
  let c := inner Real (M.v : E3) (g p)
  let p₀ := d.ap8 0
  have hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ h :=
    (innerSL Real (M.v : E3)).contMDiff.comp
      (d.aa7.contMDiff.comp (contMDiff_coe_sphere (n := 2)))
  have hh₀ : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ h₀ :=
    (EuclideanSpace.proj (𝕜 := Real) (2 : Fin 3)).contMDiff.comp
      (d.model.contMDiff.comp (contMDiff_coe_sphere (n := 2)))
  have ju (q : S2) : h q = c + d.scale * (h₀ q - h₀ p₀) := d.bUz _
  have hcenter : h p₀ = c := by rw [ju]; ring
  let J : Real → Real := fun y => c + d.scale * (y - h₀ p₀)
  have hJ : ContDiff Real ∞ J := by dsimp [J]; fun_prop
  have hcomp : h = J ∘ h₀ := funext ju
  have aFj : mfderiv (𝓡 2) 𝓘(Real, Real) h p₀ = 0 := by
    rw [hcomp, mfderiv_comp p₀ ((hJ.contMDiff _).mdifferentiableAt (by simp))
      ((hh₀ p₀).mdifferentiableAt (by simp)), eeP d zF]
    ext x
    simp
  let j6w : Real → Real := fun y => (y - c) / d.scale + h₀ p₀
  have hJi : ContDiff Real ∞ j6w := by dsimp [j6w]; fun_prop
  have z8 : h₀ = j6w ∘ h := by
    funext q
    dsimp [j6w, comp_def]
    rw [ju]
    field_simp [d.iO.ne']
    ring
  have aqb (q : S2) (hq : mfderiv (𝓡 2) 𝓘(Real, Real) h q = 0) :
      mfderiv (𝓡 2) 𝓘(Real, Real) h₀ q = 0 := by
    rw [z8, mfderiv_comp q ((hJi.contMDiff _).mdifferentiableAt (by simp))
      ((hh q).mdifferentiableAt (by simp)), hq]
    ext x
    simp
  obtain ⟨hunique, hconnected⟩ := zCF d zF
  have oW (q : S2) : h q = h p₀ ↔ h₀ q = h₀ p₀ := by
    rw [ju, hcenter]
    constructor <;> intro he <;> nlinarith [d.iO]
  refine ⟨hh, hcenter, aFj, ?_, ?_⟩
  · intro q hq hqc
    exact hunique q ((oW q).mp hq) (aqb q hqc)
  · change IsPreconnected {q : S2 | h q = h p₀}
    have heq : {q : S2 | h q = h p₀} = {q : S2 | h₀ q = h₀ p₀} :=
      Set.ext fun q => oW q
    rw [heq]
    exact hconnected
end Poincare.Manifold.kG.akl.Terminal
end
end
