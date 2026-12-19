/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Geometry.Manifold.SmoothEmbedding
import PoincareCore.Part055
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.ahp
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
def bJR {v : E3} (J : E2 ≃ₗᵢ[Real] (Real ∙ v)ᗮ) (y : E3) : E2 :=
  J.symm ((Real ∙ v)ᗮ.orthogonalProjectionOnto y)
@[simp] theorem qvN {v : E3}
    (J : E2 ≃ₗᵢ[Real] (Real ∙ v)ᗮ) (x : E2) (t : Real) :
    bJR J ((J x : E3) + t • v) = x := by
  simp [bJR]
private theorem qvO {v : E3} (hv : ‖v‖ = 1)
    (J : E2 ≃ₗᵢ[Real] (Real ∙ v)ᗮ) (x : E2) (t : Real) :
    inner Real v ((J x : E3) + t • v) = t := by
  have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (J x).property
  simp [inner_add_right, inner_smul_right, h, hv]
private theorem zLs {v : E3} (hv : ‖v‖ = 1)
    (J : E2 ≃ₗᵢ[Real] (Real ∙ v)ᗮ) (y : E3) :
    y = (J (bJR J y) : E3) + inner Real v y • v := by
  simpa [bJR, add_comm] using
    ((Poincare.Geometry.Euclidean.aDg hv).apply_symm_apply y).symm
theorem zLt
    {f : S2 -> E3} (hf : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    {v : E3} (hv : ‖v‖ = 1) (p : S2)
    (e : OpenPartialHomeomorph E2 S2) (hep : e 0 = p)
    {a : Real} (ha : 0 < a) (has : closedBall (0 : E2) a ⊆ e.source)
    (J : E2 ≃ₗᵢ[Real] (Real ∙ v)ᗮ)
    (D : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (axY : ∀ y : E3, inner Real v (D y) = inner Real v y)
    (r7 : ∀ x ∈ closedBall (0 : E2) a,
      D (f (e x)) = (J x : E3) +
        (inner Real v (f p) - x 0 ^ 2 + x 1 ^ 2) • v)
    {ε : Real} (hε : 0 < ε) :
    ∃ r : Real, 0 < r ∧ r < ε ∧ agC r ⊆ ball (0 : E2) a ∧
      (∀ q : S2, inner Real v (f q) = inner Real v (f p) ->
        (bJR J (D (f q)) ∈ agC r ↔ q ∈ e '' agC r)) ∧
      (∀ q : S2, inner Real v (f q) = inner Real v (f p) ->
        (bJR J (D (f q)) ∈ aiU r ↔ q ∈ e '' aiU r)) ∧
      {q : S2 | inner Real v (f q) = inner Real v (f p) ∧
        bJR J (D (f q)) ∈ agC r \ aiU r} =
          range (fun i : Fin 2 × Fin 2 => e (contact r i)) ∧
      Function.Injective (fun i : Fin 2 × Fin 2 => e (contact r i)) := by
  let F : S2 -> E3 := D ∘ f
  let c := inner Real v (f p)
  have hFi : Topology.IsEmbedding F := D.toHomeomorph.isEmbedding.comp hf.isEmbedding
  have hU : IsOpen (e '' ball (0 : E2) a) :=
    e.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans has)
  obtain ⟨V, hV, hFV⟩ := hFi.isInducing.isOpen_iff.mp hU
  have hpV : F p ∈ V := by
    change p ∈ F ⁻¹' V
    rw [hFV]
    exact ⟨0, mem_ball_self ha, hep⟩
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hpV)
  let r := min ε (min a δ) / 4
  have hr : 0 < r := by dsimp [r]; positivity
  have hrε : r < ε := by
    have := min_le_left ε (min a δ)
    dsimp [r]
    linarith
  have hra : 2 * r < a := by
    have := (min_le_right ε (min a δ)).trans (min_le_left a δ)
    dsimp [r]
    linarith
  have hrδ : 2 * r < δ := by
    have := (min_le_right ε (min a δ)).trans (min_le_right a δ)
    dsimp [r]
    linarith
  have hrs : agC r ⊆ ball (0 : E2) a := by
    intro x hx
    exact (eeB hr.le hx).trans_lt hra
  have c87 : agC r ⊆ closedBall (0 : E2) a := hrs.trans ball_subset_closedBall
  have r8 (x : E2) (hx : x ∈ closedBall (0 : E2) a) :
      bJR J (F (e x)) = x := by
    change bJR J (D (f (e x))) = x
    rw [r7 x hx, qvN]
  have hcenter : F p = c • v := by
    simpa [F, hep, c] using r7 0 (mem_closedBall_self ha.le)
  have hlocal (q : S2) (hq : inner Real v (f q) = c)
      (hπ : bJR J (F q) ∈ agC r) :
      q ∈ e '' ball (0 : E2) a := by
    have hdec := zLs hv J (F q)
    have hh : inner Real v (F q) = c := (axY (f q)).trans hq
    rw [hh] at hdec
    have hdist : dist (F q) (F p) = ‖bJR J (F q)‖ := by
      calc
        dist (F q) (F p) = ‖(J (bJR J (F q)) : E3)‖ := by
          rw [hcenter]
          nth_rw 1 [hdec]
          rw [dist_eq_norm, add_sub_cancel_right]
        _ = ‖bJR J (F q)‖ := J.norm_map _
    have hnorm := mem_closedBall_zero_iff.mp (eeB hr.le hπ)
    have hqV : F q ∈ V := hδV (by
      rw [mem_ball, hdist]
      exact hnorm.trans_lt hrδ)
    change q ∈ F ⁻¹' V at hqV
    rwa [hFV] at hqV
  have hclosed (q : S2) (hq : inner Real v (f q) = c) :
      bJR J (F q) ∈ agC r ↔ q ∈ e '' agC r := by
    constructor
    · intro hπ
      obtain ⟨x, hx, rfl⟩ := hlocal q hq hπ
      exact ⟨x, (r8 x (ball_subset_closedBall hx)) ▸ hπ, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      rwa [r8 x (c87 hx)]
  have hopen (q : S2) (hq : inner Real v (f q) = c) :
      bJR J (F q) ∈ aiU r ↔ q ∈ e '' aiU r := by
    constructor
    · intro hπ
      obtain ⟨x, hx, rfl⟩ := hlocal q hq (bJP r hπ)
      exact ⟨x, (r8 x (ball_subset_closedBall hx)) ▸ hπ, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      rwa [r8 x (c87 (bJP r hx))]
  refine ⟨r, hr, hrε, hrs, hclosed, hopen, ?_, ?_⟩
  · ext q
    constructor
    · rintro ⟨hq, hπ, qvP⟩
      obtain ⟨x, hx, rfl⟩ := (hclosed q hq).mp hπ
      have atQ : x ∉ aiU r := by
        change bJR J (F (e x)) ∉ aiU r at qvP
        simpa only [r8 x (c87 hx)] using qvP
      have a7N : x 0 ^ 2 = x 1 ^ 2 := by
        have hh := congrArg (inner Real v) (r7 x (c87 hx))
        rw [axY, qvO hv] at hh
        linarith
      have j7y : x ∈ range (contact r) :=
        (iG1 hr) ▸ (show x ∈
          (agC r \ aiU r) ∩ {x : E2 | x 0 ^ 2 = x 1 ^ 2} from
          ⟨⟨hx, atQ⟩, a7N⟩)
      obtain ⟨i, rfl⟩ := j7y
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      have hi := c3N hr i
      have hh := congrArg (inner Real v) (r7 (contact r i) (c87 hi.1.1))
      rw [axY, qvO hv] at hh
      refine ⟨?_, ?_⟩
      · linarith [hi.2]
      · change bJR J (F (e (contact r i))) ∈ _
        rw [r8 _ (c87 hi.1.1)]
        exact hi.1
  · intro i j hij
    apply qvA hr
    exact e.injOn (has (c87 (c3N hr i).1.1))
      (has (c87 (c3N hr j).1.1)) hij
end Poincare.Manifold.kG.ahp
end
end
