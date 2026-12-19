/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import PoincareCore.Part236
local notation:max "Qa" => EuclideanSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nD
private local instance {J : Set ℝ} {L : akC.{u} J} :
    TopologicalSpace L.carrier.carrier := L.carrier.topologicalSpace
private local instance {J : Set ℝ} {L : akC.{u} J} :
    ChartedSpace (Qa ℝ (Fin 3)) L.carrier.carrier := L.carrier.chartedSpace
private local instance {J : Set ℝ} {L : akC.{u} J} :
    IsManifold (𝓡 3) ∞ L.carrier.carrier := L.carrier.isManifold
variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (Qa ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [T3Space M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  {I : mO} {F : bY 3 M I.domain}
  (R : asF F.metric I)
local notation "G" => aza (I := I) (F := F) R
theorem wO9
    (p : ℕ → (G).point) (hp : ∀ k, 0 < (G).scalar (p k))
    (hd : Tendsto (fun k => (G).scalar (p k)) atTop atTop) {J : Set ℝ}
    (C : ab9 (bo4 (G) p hp hd) J)
    {K : Set C.limit.rS.carrier} (hK : IsCompact K) :
    ∀ᶠ k : ℕ in atTop, K ⊆ C.exhaustion.space k ∧
      let e := dpY R p hp hd C k
      let h : RiemannianMetric 3 M := M13.ado (F.metric (p (C.subsequence k)).1)
        ((G).scalar (p (C.subsequence k))) (hp (C.subsequence k))
      ∀ x ∈ K, ∀ v : TangentSpace (𝓡 3) x,
        h.cV (e x) (mfderiv (𝓡 3) (𝓡 3) e x v) ≤
          2 * (C.limit.flow.metric 0).cV x v ∧
        (C.limit.flow.metric 0).cV x v ≤
          2 * h.cV (e x) (mfderiv (𝓡 3) (𝓡 3) e x v) := by
  filter_upwards [C.jPe hK] with k hk
  refine ⟨hk.1, ?_⟩
  dsimp only
  intro x hx v
  let e := dpY R p hp hd C k
  let h : RiemannianMetric 3 M := M13.ado (F.metric (p (C.subsequence k)).1)
    ((G).scalar (p (C.subsequence k))) (hp (C.subsequence k))
  let w := mfderiv (𝓡 3) (𝓡 3) e x v
  obtain ⟨hl, hu⟩ := hk.2 x hx v
  rw [pss R p hp hd C k (hk.1 hx) v v] at hl hu
  have j4 : (1 / 2 : ℝ) * h.inner (e x) w w ≤
      (1 : ℝ) * (C.limit.flow.metric 0).inner x v v := by
    change h.inner (e x) w w ≤ 2 * (C.limit.flow.metric 0).inner x v v at hu
    linarith
  have jG : (1 / 2 : ℝ) * (C.limit.flow.metric 0).inner x v v ≤
      (1 : ℝ) * h.inner (e x) w w := by simpa only [one_mul] using hl
  constructor
  · simpa only [Real.sqrt_one, mul_one] using
      h.lNp (C.limit.flow.metric 0)
        w v (by norm_num : (0 : ℝ) ≤ 1) j4
  · simpa only [Real.sqrt_one, mul_one] using
      (C.limit.flow.metric 0).lNp h
        v w (by norm_num : (0 : ℝ) ≤ 1) jG
end PoincareMT.nD
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.af4.Closing
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
theorem zPz
    {g : E2 → E3} (hg : Continuous g) {r : Real} (hr : 1 < r)
    {U : Set E3} (hU : IsOpen U) (hgU : g '' closedBall (0 : E2) 1 ⊆ U) :
    ∃ s : Real, 1 < s ∧ s < r ∧ g '' closedBall (0 : E2) s ⊆ U := by
  have hunit : closedBall (0 : E2) 1 ⊆ g ⁻¹' U ∩ ball 0 r := by
    intro x hx
    exact ⟨hgU (mem_image_of_mem g hx), closedBall_subset_ball hr hx⟩
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (0 : E2) 1).exists_cthickening_subset_open
    ((hU.preimage hg).inter isOpen_ball) hunit
  rw [cthickening_closedBall hδ.le (by norm_num : (0 : Real) ≤ 1)] at hsub
  let s := 1 + min δ (r - 1) / 2
  have hs : 1 < s := by dsimp [s]; linarith [lt_min hδ (sub_pos.mpr hr)]
  have hsr : s < r := by dsimp [s]; linarith [min_le_right δ (r - 1)]
  have hsδ : s ≤ δ + 1 := by dsimp [s]; linarith [min_le_left δ (r - 1)]
  exact ⟨s, hs, hsr, fun _ hy => by
    obtain ⟨x, hx, rfl⟩ := hy
    exact (hsub (closedBall_subset_closedBall hsδ hx)).1⟩
private theorem qxW
    (B I : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (arx : I '' closedBall (0 : E3) 1 ⊆ B '' ball (0 : E3) 1 ∨
      Disjoint (I '' closedBall (0 : E3) 1) (B '' closedBall (0 : E3) 1)) :
    Disjoint (I '' closedBall (0 : E3) 1) (B '' sphere (0 : E3) 1) := by
  rcases arx with hn | hd
  · apply disjoint_left.mpr
    intro y hy hys
    obtain ⟨x, hx, heq⟩ := hn hy
    obtain ⟨z, hz, dPz⟩ := hys
    have h := B.injective (heq.trans dPz.symm)
    subst z
    exact (mem_ball_zero_iff.mp hx).ne (mem_sphere_zero_iff_norm.mp hz)
  · exact hd.mono_right (image_mono sphere_subset_closedBall)
theorem zPA
    (B₀ B₁ L₀ L₁ F₀ F₁ : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (zPB : F₀ '' (B₀ '' closedBall (0 : E3) 1) = L₀ '' closedBall (0 : E3) 1)
    (zPC : F₁ '' (B₁ '' closedBall (0 : E3) 1) = L₁ '' closedBall (0 : E3) 1)
    (zPD : ∃ K : Set E3, IsCompact K ∧ ∀ y ∉ K, F₀ y = y)
    {U C : Set E3} (hU : IsOpen U) (hC : IsClosed C) (hCU : C ⊆ U)
    (hF₀ : EqOn F₀ id U) (hF₁ : EqOn F₁ id U)
    (hsource : B₁ '' closedBall (0 : E3) 1 ⊆ B₀ '' ball (0 : E3) 1 ∨
      Disjoint (B₁ '' closedBall (0 : E3) 1) (B₀ '' closedBall (0 : E3) 1))
    (htarget : L₁ '' closedBall (0 : E3) 1 ⊆ L₀ '' ball (0 : E3) 1 ∨
      Disjoint (L₁ '' closedBall (0 : E3) 1) (L₀ '' closedBall (0 : E3) 1))
    (g : E2 → E3) (hg : ContDiff Real ∞ g) (hgi : Injective g)
    (hgd : ∀ x, Injective (fderiv Real g x))
    {r : Real} (hr : 1 < r)
    (hB : g '' closedBall (0 : E2) r ⊆ B₁ '' sphere (0 : E3) 1)
    (hL : g '' closedBall (0 : E2) r ⊆ L₁ '' sphere (0 : E3) 1)
    (hgU : g '' closedBall (0 : E2) 1 ⊆ U)
    (hBC : (B₁ '' closedBall (0 : E3) 1) ∩ C ⊆ g '' closedBall (0 : E2) 1)
    (hLC : (L₁ '' closedBall (0 : E3) 1) ∩ C ⊆ g '' closedBall (0 : E2) 1) :
    ∃ (K : Set E3) (G : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞),
      IsCompact K ∧ K ⊆ (C ∪ (L₀ '' sphere (0 : E3) 1))ᶜ ∧
      (∀ y ∉ K, G y = y) ∧
      EqOn G id (C ∪ (L₀ '' sphere (0 : E3) 1) ∪ (g '' closedBall (0 : E2) 1)) ∧
      G '' (F₀ '' (B₁ '' closedBall (0 : E3) 1)) = L₁ '' closedBall (0 : E3) 1 ∧
      G '' (F₀ '' ((B₁ '' sphere (0 : E3) 1) \ (g '' ball (0 : E2) 1))) =
        (L₁ '' sphere (0 : E3) 1) \ (g '' ball (0 : E2) 1) ∧
      (∃ J : Set E3, IsCompact J ∧ ∀ y ∉ J, (F₀.trans G) y = y) ∧
      EqOn (F₀.trans G) id C ∧
      (F₀.trans G) '' (B₀ '' sphere (0 : E3) 1) = L₀ '' sphere (0 : E3) 1 := by
  obtain ⟨s, hs, hsr, hsU⟩ := zPz hg.continuous hr hU hgU
  have cQ : g '' closedBall (0 : E2) s ⊆ g '' closedBall (0 : E2) r :=
    image_mono (closedBall_subset_closedBall hsr.le)
  let B' := B₁.trans F₀
  let H := F₀.symm.trans F₁
  have j8b : B' '' closedBall (0 : E3) 1 = F₀ '' (B₁ '' closedBall (0 : E3) 1) :=
    image_comp F₀ B₁ _
  have qxX : B' '' sphere (0 : E3) 1 = F₀ '' (B₁ '' sphere (0 : E3) 1) :=
    image_comp F₀ B₁ _
  have de1 : H '' (B' '' closedBall (0 : E3) 1) = L₁ '' closedBall (0 : E3) 1 := by
    rw [j8b]
    change (F₁ ∘ F₀.symm) '' (F₀ '' (B₁ '' closedBall (0 : E3) 1)) = _
    simpa only [image_image, Function.comp_apply, F₀.symm_apply_apply] using zPC
  have auH : EqOn H id U := by
    intro y hy
    have hsy : F₀.symm y = y := by
      apply F₀.injective
      change F₀ (F₀.symm y) = F₀ y
      rw [F₀.apply_symm_apply, hF₀ hy, id_eq]
    change F₁ (F₀.symm y) = y
    rw [hsy, hF₁ hy, id_eq]
  have hmark : g '' closedBall (0 : E2) s ⊆ B' '' sphere (0 : E3) 1 := by
    intro y hy
    rw [qxX]
    exact ⟨y, hB (cQ hy), hF₀ (hsU hy)⟩
  have o9 : F₀ '' (B₀ '' sphere (0 : E3) 1) = L₀ '' sphere (0 : E3) 1 :=
    Reverse.iI1 F₀ B₀ L₀ zPB
  have a8z : Disjoint (B' '' closedBall (0 : E3) 1) (L₀ '' sphere (0 : E3) 1) := by
    rw [j8b, ← o9]
    exact (disjoint_image_iff F₀.injective).mpr
      (qxW B₀ B₁ hsource)
  have bQl := qxW L₀ L₁ htarget
  have lSo : (B' '' closedBall (0 : E3) 1) ∩ (C ∪ (L₀ '' sphere (0 : E3) 1)) ⊆
      g '' closedBall (0 : E2) 1 := by
    rintro y ⟨hy, hyC | enp⟩
    · rw [j8b] at hy
      obtain ⟨x, hx, heq⟩ := hy
      have hxy : x = y := F₀.injective (heq.trans (hF₀ (hCU hyC)).symm)
      exact hBC ⟨hxy ▸ hx, hyC⟩
    · exact (disjoint_left.mp a8z hy enp).elim
  have j8c : (L₁ '' closedBall (0 : E3) 1) ∩ (C ∪ (L₀ '' sphere (0 : E3) 1)) ⊆
      g '' closedBall (0 : E2) 1 := by
    rintro y ⟨hy, hyC | enp⟩
    · exact hLC ⟨hy, hyC⟩
    · exact (disjoint_left.mp bQl hy enp).elim
  obtain ⟨K, W, hK, hKC, _, hCW, G, atp, hGW, cvO, b0u⟩ :=
    zPx B' L₁ H de1
      g hg hgi hgd hs hmark (cQ.trans hL) hU auH hsU
      (hC.union ((isCompact_sphere (0 : E3) 1).image L₀.continuous).isClosed) lSo j8c
  have efc : EqOn G id (C ∪ (L₀ '' sphere (0 : E3) 1) ∪ (g '' closedBall (0 : E2) 1)) :=
    fun _ hy => hGW _ (hCW hy)
  have f35 : F₀ '' (g '' ball (0 : E2) 1) = g '' ball (0 : E2) 1 := by
    rw [image_congr (hF₀.mono ((image_mono ball_subset_closedBall).trans hgU)), image_id]
  have zPE : G '' (F₀ '' ((B₁ '' sphere (0 : E3) 1) \ (g '' ball (0 : E2) 1))) =
      (L₁ '' sphere (0 : E3) 1) \ (g '' ball (0 : E2) 1) := by
    have hFi : Injective (F₀ : E3 → E3) := F₀.injective
    rw [image_sdiff hFi, f35, ← qxX]
    exact b0u
  refine ⟨K, G, hK, hKC, atp, efc, j8b ▸ cvO, zPE, ?_, ?_, ?_⟩
  · obtain ⟨J, hJ, hFJ⟩ := zPD
    refine ⟨J ∪ K, hJ.union hK, fun y hy => ?_⟩
    change G (F₀ y) = y
    rw [hFJ y (fun h => hy (Or.inl h)), atp y (fun h => hy (Or.inr h))]
  · intro y hy
    change G (F₀ y) = y
    rw [hF₀ (hCU hy), id_eq, efc (Or.inl (Or.inl hy)), id_eq]
  · change (G ∘ F₀) '' (B₀ '' sphere (0 : E3) 1) = _
    rw [image_comp, o9, image_congr (efc.mono (fun _ hy => Or.inl (Or.inr hy))), image_id]
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
noncomputable section
open Set Metric Filter Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
open Poincare.Geometry.Euclidean
private abbrev E1 := Qa Real (Fin 1)
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
local notation "Iprod" => ModelWithCorners.prod (𝓡 1) 𝓘(Real, Real)
private instance : Fact (Module.finrank Real E2 = 1 + 1) := ⟨by simp⟩
private instance : Nonempty S2 := by
  obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : E3))).mpr zero_le_one
  exact ⟨⟨x, hx⟩⟩
private theorem zVx
    {g : S2 → E3} (hg : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ g)
    {v : E3} {c ε : Real}
    (H : S1 × Real → E3) (hH : ContMDiff Iprod (𝓡 3) ∞ H)
    (himage : ∀ z ∈ univ ×ˢ Ioo (-ε) ε, H z ∈ range g)
    (ju : ∀ z, inner Real v (H z) = c + z.2)
    (Q : E3 → E2) (hQ : ContMDiff (𝓡 3) (𝓡 2) ∞ Q)
    (hQH : ∀ z, Q (H z) = (z.1 : E2)) :
    ∃ F : OpenPartialHomeomorph (S1 × Real) S2,
      F.source = univ ×ˢ Ioo (-ε) ε ∧
      ContMDiffOn Iprod (𝓡 2) ∞ F F.source ∧
      ContMDiffOn (𝓡 2) Iprod ∞ F.symm F.target ∧
      ∀ z ∈ F.source, g (F z) = H z := by
  let U : Set (S1 × Real) := univ ×ˢ Ioo (-ε) ε
  have hU : IsOpen U := isOpen_univ.prod isOpen_Ioo
  let K : S1 × Real → S2 := invFun g ∘ H
  have hKg : ∀ z ∈ U, g (K z) = H z := fun z hz => invFun_eq (himage z hz)
  have hK : ContMDiffOn Iprod (𝓡 2) ∞ K U := by
    intro z hz
    have heq : g ∘ K =ᶠ[𝓝 z] H := eventuallyEq_of_mem (hU.mem_nhds hz) hKg
    have hcomp : ContMDiffAt Iprod (𝓡 3) ∞ (g ∘ K) z :=
      (hH z).congr_of_eventuallyEq heq
    exact ((ContMDiffAt.iff_comp_isImmersionAt (hg.isImmersion.isImmersionAt (K z))).mpr
      ⟨hg.isEmbedding.isInducing.continuousAt_iff.mpr hcomp.continuousAt, hcomp⟩).contMDiffWithinAt
  have hKh : ∀ z ∈ U, inner Real v (g (K z)) = c + z.2 := by
    intro z hz
    rw [hKg z hz, ju]
  have hKinj : InjOn K U := by
    intro z hz w hw hzw
    have hHw : H z = H w := (hKg z hz).symm.trans ((congrArg g hzw).trans (hKg w hw))
    apply Prod.ext
    · apply Subtype.ext
      exact (hQH z).symm.trans ((congrArg Q hHw).trans (hQH w))
    · exact add_left_cancel ((ju z).symm.trans
        ((congrArg (inner Real v) hHw).trans (ju w)))
  have sO : ∀ z ∈ U,
      Injective (mfderiv (𝓡 1) (𝓡 2) (fun q => K (q, z.2)) z.1) := by
    intro z hz
    have hpair : ContMDiffAt (𝓡 1) Iprod ∞ (fun q : S1 => (q, z.2)) z.1 :=
      contMDiffAt_id.prodMk contMDiffAt_const
    have hKs : ContMDiffAt (𝓡 1) (𝓡 2) ∞ (fun q => K (q, z.2)) z.1 :=
      (hK.contMDiffAt (hU.mem_nhds hz)).comp
        (g := K) (f := fun q : S1 => (q, z.2)) z.1 hpair
    have heq : (Q ∘ g) ∘ (fun q => K (q, z.2)) = (Subtype.val : S1 → E2) := by
      funext q
      change Q (g (K (q, z.2))) = _
      rw [hKg (q, z.2) ⟨mem_univ _, hz.2⟩, hQH]
    have hchain := mfderiv_comp z.1
      ((hQ.comp hg.contMDiff).mdifferentiable (by simp) _) (hKs.mdifferentiableAt (by simp))
    rw [heq] at hchain
    have hinj : Injective (mfderiv (𝓡 1) (𝓡 2) (Subtype.val : S1 → E2) z.1) := by
      convert! injective_mvfderiv_subtypeVal_sphere z.1
    rw [hchain] at hinj
    intro u w huw
    apply hinj
    exact congrArg (mfderiv (𝓡 2) (𝓡 2) (Q ∘ g) (K z)) huw
  have hbij := mtw
    ((innerSL Real v).contMDiff.comp hg.contMDiff) hU hK c hKh sO
  obtain ⟨F, hFs, hFK, hF, hFi⟩ :=
    mtv hU hK hKinj hbij
  exact ⟨F, hFs, hF, hFi, fun z hz => by rw [hFK]; exact hKg z (hFs ▸ hz)⟩
private theorem qzX {s t δ : Real} (hs : s ≠ 0)
    (hδ : δ ≤ |s| / 2) (ht : t ∈ Ioo (-δ) δ) :
    (1 / 2 : Real) + t / s ∈ Ioo 0 1 := by
  have hb : |t / s| < (1 / 2 : Real) := by
    rw [abs_div, div_lt_iff₀ (abs_pos.mpr hs)]
    have h := abs_lt.mpr ht
    nlinarith
  obtain ⟨hl, hu⟩ := abs_lt.mp hb
  constructor <;> linarith
namespace adw
variable {v : E3} {g : S2 → E3} {B : Set Real}
theorem mwY (D : adw v g B)
    (hg : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ g)
    {δ : Real} (hδ : δ ≤ |D.scale| / 2) :
    ∃ (J : Hemisphere.Plane v ≃ₗᵢ[Real] E2)
      (F : OpenPartialHomeomorph (S1 × Real) S2),
      F.source = univ ×ˢ Ioo (-δ) δ ∧
      ContMDiffOn Iprod (𝓡 2) ∞ F F.source ∧
      ContMDiffOn (𝓡 2) Iprod ∞ F.symm F.target ∧
      (∀ q t, t ∈ Ioo (-δ) δ →
        g (F (q, t)) = (D.center + D.scale / 2 + t) • v +
          (D.aBK (J.symm (q : E2)) : E3)) ∧
      F.target = (D.chart '' closedBall 0 1) ∩
        {p : S2 | |inner Real v (g p) - (D.center + D.scale / 2)| < δ} ∧
      F.target ⊆ D.chart '' ball 0 1 := by
  let J : Hemisphere.Plane v ≃ₗᵢ[Real] E2 :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton 2 (by
      intro heq
      simpa [heq] using D.avY)).repr
  let H : S1 × Real → E3 := fun z => aDg D.avY
    (D.center + D.scale / 2 + z.2, D.aBK (J.symm (z.1 : E2)))
  let Q : E3 → E2 := fun y => J (D.aBK.symm
    ((Hemisphere.Plane v).orthogonalProjectionOnto y))
  have hγ : ContMDiff (𝓡 1) 𝓘(Real, Hemisphere.Plane v) ∞
      (fun q : S1 => D.aBK (J.symm (q : E2))) :=
    D.aBK.contMDiff.comp (J.symm.toContinuousLinearEquiv.contDiff.contMDiff.comp
      contMDiff_coe_sphere)
  have hH : ContMDiff Iprod (𝓡 3) ∞ H := by
    change ContMDiff Iprod (𝓡 3) ∞ (fun z : S1 × Real =>
      (D.center + D.scale / 2 + z.2) • v + (D.aBK (J.symm (z.1 : E2)) : E3))
    exact ((contMDiff_const.add contMDiff_snd).smul contMDiff_const).add
      ((Hemisphere.Plane v).subtypeL.contMDiff.comp (hγ.comp contMDiff_fst))
  have hQ : ContMDiff (𝓡 3) (𝓡 2) ∞ Q :=
    J.toContinuousLinearEquiv.contDiff.contMDiff.comp
      (D.aBK.symm.contMDiff.comp (Hemisphere.Plane v).orthogonalProjectionOnto.contMDiff)
  have ju : ∀ z, inner Real v (H z) = D.center + D.scale / 2 + z.2 :=
    fun z => cF8 D.avY _
  have hQH : ∀ z, Q (H z) = (z.1 : E2) := by
    intro z
    have hp : (Hemisphere.Plane v).orthogonalProjectionOnto (H z) =
        D.aBK (J.symm (z.1 : E2)) :=
      congrArg Prod.snd ((aDg D.avY).symm_apply_apply _)
    change J (D.aBK.symm ((Hemisphere.Plane v).orthogonalProjectionOnto (H z))) = _
    rw [hp, D.aBK.symm_apply_apply, J.apply_symm_apply]
  have lB (t : Real) : D.center + D.scale * (1 / 2 + t / D.scale) =
      D.center + D.scale / 2 + t := by field_simp [D.aIq]; ring
  have hcap : ∀ z ∈ univ ×ˢ Ioo (-δ) δ,
      H z ∈ D.parametrization '' closedBall 0 1 := by
    intro z hz
    have ht := qzX D.aIq hδ hz.2
    have hm : H z ∈ (fun x : Hemisphere.Plane v =>
        (D.center + D.scale * (1 / 2 + z.2 / D.scale)) • v + (D.aBK x : E3)) ''
          sphere (0 : Hemisphere.Plane v) 1 := by
      refine ⟨J.symm (z.1 : E2), ?_, ?_⟩
      · simp only [mem_sphere_zero_iff_norm, J.symm.norm_map, norm_eq_of_mem_sphere]
      · rw [lB]
        rfl
    rw [← eY7 D.avY D.center D.scale D.aIq
      D.aBK ⟨ht.1.le, ht.2⟩] at hm
    rw [D.range_eq]
    exact hm.1
  have himage : ∀ z ∈ univ ×ˢ Ioo (-δ) δ, H z ∈ range g := by
    intro z hz
    obtain ⟨x, hx, hxy⟩ := hcap z hz
    exact ⟨D.chart x, (D.bGJ x hx).trans hxy⟩
  obtain ⟨F, hFs, hF, hFi, hFg⟩ := zVx hg
    H hH himage ju Q hQ hQH
  have htarget : F.target = (D.chart '' closedBall 0 1) ∩
      {p : S2 | |inner Real v (g p) - (D.center + D.scale / 2)| < δ} := by
    rw [← F.image_source_eq_target]
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨x, hx, hxy⟩ := hcap z (hFs ▸ hz)
      refine ⟨⟨x, hx, hg.isEmbedding.injective ?_⟩, ?_⟩
      · exact (D.bGJ x hx).trans (hxy.trans (hFg z hz).symm)
      · change |inner Real v (g (F z)) - (D.center + D.scale / 2)| < δ
        rw [hFg z hz, ju, add_sub_cancel_left]
        exact abs_lt.mpr (hFs ▸ hz).2
    · rintro ⟨hpD, aVM⟩
      let t := inner Real v (g p) - (D.center + D.scale / 2)
      have ht : t ∈ Ioo (-δ) δ := abs_lt.mp aVM
      have eqJ := qzX D.aIq hδ ht
      have qzY : g p ∈ D.parametrization '' closedBall 0 1 :=
        D.image_closedBall ▸ mem_image_of_mem g hpD
      rw [D.range_eq] at qzY
      have zVy : inner Real v (g p) = D.center + D.scale * (1 / 2 + t / D.scale) := by
        rw [lB]
        dsimp [t]
        ring
      have sO : g p ∈ (fun x : Hemisphere.Plane v =>
          (D.center + D.scale * (1 / 2 + t / D.scale)) • v + (D.aBK x : E3)) ''
            sphere (0 : Hemisphere.Plane v) 1 := by
        rw [← eY7 D.avY D.center D.scale D.aIq
          D.aBK ⟨eqJ.1.le, eqJ.2⟩]
        exact ⟨qzY, zVy⟩
      obtain ⟨x, hx, hxp⟩ := sO
      let q : S1 := ⟨J x, by simpa only [mem_sphere_zero_iff_norm, J.norm_map] using hx⟩
      have hz : (q, t) ∈ F.source := by rw [hFs]; exact ⟨mem_univ _, ht⟩
      refine ⟨(q, t), hz, hg.isEmbedding.injective ?_⟩
      rw [hFg (q, t) hz]
      change (D.center + D.scale / 2 + t) • v +
        (D.aBK (J.symm (J x)) : E3) = g p
      rw [J.symm_apply_apply]
      simpa only [lB] using hxp
  refine ⟨J, F, hFs, hF, hFi, ?_, htarget, ?_⟩
  · intro q t ht
    exact hFg (q, t) (by rw [hFs]; exact ⟨mem_univ _, ht⟩)
  · intro p hp
    rw [htarget] at hp
    obtain ⟨x, hx, rfl⟩ := hp.1
    refine ⟨x, ?_, rfl⟩
    rw [mem_ball_zero_iff]
    have crL := mem_closedBall_zero_iff.mp hx
    by_contra hxnot
    have eSe : x ∈ sphere (0 : E2) 1 :=
      mem_sphere_zero_iff_norm.mpr (le_antisymm crL (le_of_not_gt hxnot))
    have heq : inner Real v (g (D.chart x)) = D.center :=
      (congrArg (inner Real v) (D.bGJ x hx)).trans (D.dWK x eSe)
    have hh := hp.2
    change |inner Real v (g (D.chart x)) - (D.center + D.scale / 2)| < δ at hh
    rw [heq, show D.center - (D.center + D.scale / 2) = -D.scale / 2 by ring,
      abs_div, abs_neg, abs_of_pos (by norm_num : (0 : Real) < 2)] at hh
    linarith [abs_pos.mpr D.aIq]
theorem qzZ (D : adw v g B)
    (hg : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ g)
    {p : S2} (hp : p ∈ D.chart '' closedBall 0 1)
    (hhp : |inner Real v (g p) - (D.center + D.scale / 2)| < |D.scale| / 2) :
    mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (g q)) p ≠ 0 := by
  obtain ⟨J, F, hFs, hF, _, hFg, htarget, _⟩ :=
    D.mwY hg le_rfl
  have hpF : p ∈ F.target := htarget ▸ ⟨hp, hhp⟩
  let z := F.symm p
  have hz : z ∈ F.source := F.map_target hpF
  have hFp : F z = p := F.right_inv hpF
  let h : S2 → Real := fun q => inner Real v (g q)
  have hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ h :=
    (innerSL Real v).contMDiff.comp hg.contMDiff
  have heq : h ∘ F =ᶠ[𝓝 z] (fun w : S1 × Real => D.center + D.scale / 2 + w.2) := by
    filter_upwards [F.open_source.mem_nhds hz] with w hw
    change inner Real v (g (F w)) = _
    rw [hFg w.1 w.2 (hFs ▸ hw).2]
    simp [inner_add_right, inner_smul_right, D.avY,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (D.aBK _).property]
  have hderiv : mfderiv Iprod 𝓘(Real, Real)
      (fun w : S1 × Real => D.center + D.scale / 2 + w.2) z =
        ContinuousLinearMap.snd Real E1 Real := by
    change mfderiv Iprod 𝓘(Real, Real)
      ((fun _ : S1 × Real => D.center + D.scale / 2) + Prod.snd) z = _
    rw [mfderiv_add mdifferentiableAt_const mdifferentiableAt_snd,
      mfderiv_const, zero_add, mfderiv_snd]
    rfl
  have hchain := mfderiv_comp z (hh.mdifferentiable (by simp) (F z))
    ((hF.contMDiffAt (F.open_source.mem_nhds hz)).mdifferentiableAt (by simp))
  rw [heq.mfderiv_eq, hderiv, hFp] at hchain
  intro hzero
  change mfderiv (𝓡 2) 𝓘(Real, Real) h p = 0 at hzero
  rw [hzero, ContinuousLinearMap.zero_comp] at hchain
  have hbad := congrArg (fun L : E1 × Real →L[Real] Real => L (0, 1)) hchain
  norm_num at hbad
end adw
end Poincare.Manifold.kG
end
end
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.adw
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {v : E3} {g : S2 -> E3} {B : Set Real}
theorem zVv (D : adw v g B) :
    D.chart '' closedBall 0 1 ≠ univ := by
  intro heq
  have cW := D.chart.bF5 D.source rfl
  rw [heq, frontier_univ] at cW
  obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (E := E2)).mpr (show (0 : Real) ≤ 1 by norm_num)
  have : D.chart x ∈ D.chart '' sphere (0 : E2) 1 := mem_image_of_mem _ hx
  simp only [cW, mem_empty_iff_false] at this
theorem zVw
    (L : List (adw v g B))
    (hpair : L.Pairwise (fun D E => Disjoint
      (D.chart '' closedBall 0 1) (E.chart '' closedBall 0 1)))
    {C : Set S2} (hC : C = (⋃ D ∈ L, D.chart '' ball 0 1)ᶜ) :
    (interior C).Nonempty := by
  classical
  let V : Set S2 := ⋃ D ∈ L, D.chart '' closedBall 0 1
  have hfinite : {D : adw v g B | D ∈ L}.Finite := by
    simpa only [List.coe_toFinset] using L.toFinset.finite_toSet
  have hclosed (D : adw v g B) :
      IsClosed (D.chart '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image_of_continuousOn
      (D.chart.continuousOn.mono D.source)).isClosed
  have hV : IsClosed V := hfinite.isClosed_biUnion (fun D _ => hclosed D)
  have kZ : V ≠ univ := by
    intro hcover
    by_cases hL : L = []
    · have hempty : V = ∅ := by simp [V, hL]
      exact Set.univ_nonempty.ne_empty (hcover ▸ hempty)
    obtain ⟨D, hD⟩ := List.exists_mem_of_ne_nil L hL
    let J : Set (adw v g B) := {E | E ∈ L ∧ E ≠ D}
    let W : Set S2 := ⋃ E ∈ J, E.chart '' closedBall 0 1
    have hJ : J.Finite := hfinite.subset (fun _ h => h.1)
    have hW : IsClosed W := hJ.isClosed_biUnion (fun E _ => hclosed E)
    have hdis : Disjoint (D.chart '' closedBall 0 1) W := by
      apply Set.disjoint_left.mpr
      intro p hp hpW
      simp only [W, mem_iUnion] at hpW
      obtain ⟨E, hE, hpE⟩ := hpW
      exact Set.disjoint_left.mp (hpair.forall hD hE.1 hE.2.symm) hp hpE
    have asK : (univ : Set S2) ⊆ D.chart '' closedBall 0 1 ∪ W := by
      intro p hp
      have hpV : p ∈ V := hcover ▸ hp
      simp only [V, mem_iUnion] at hpV
      obtain ⟨E, hE, hpE⟩ := hpV
      by_cases heq : E = D
      · exact Or.inl (heq ▸ hpE)
      · exact Or.inr (mem_iUnion_of_mem E (mem_iUnion_of_mem ⟨hE, heq⟩ hpE))
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_univ
      (D.chart '' closedBall 0 1) W (hclosed D) hW asK
      (by rw [hdis.inter_eq, inter_empty]) with h | h
    · exact D.zVv (Set.eq_univ_of_univ_subset h)
    · exact Set.disjoint_left.mp hdis
        (mem_image_of_mem D.chart (mem_closedBall_self zero_le_one)) (h (mem_univ _))
  have hne : Vᶜ.Nonempty := Set.nonempty_compl.mpr kZ
  apply hne.mono
  apply interior_maximal ?_ hV.isOpen_compl
  intro p hp
  rw [hC]
  intro hpo
  apply hp
  simp only [V, mem_iUnion] at hpo ⊢
  obtain ⟨D, hD, x, hx, hxp⟩ := hpo
  exact ⟨D, hD, x, ball_subset_closedBall hx, hxp⟩
end Poincare.Manifold.kG.adw
end
end
