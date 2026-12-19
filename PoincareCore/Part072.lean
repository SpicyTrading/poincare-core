/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part065
import PoincareCore.Part062
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.ahp
private abbrev E2 := EuclideanSpace Real (Fin 2)
def bbf (r t : Real) (j : Fin 2 × Fin 2) : E2 :=
  WithLp.toLp 2 ![
    if j.1 = 0 then Real.sqrt (r ^ 2 - max t 0) else -Real.sqrt (r ^ 2 - max t 0),
    if j.2 = 0 then Real.sqrt (r ^ 2 + min t 0) else -Real.sqrt (r ^ 2 + min t 0)]
theorem qv7 (r : Real) (j : Fin 2 × Fin 2) :
    Continuous (fun t => bbf r t j) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => Real)).comp
  apply continuous_pi
  intro k
  fin_cases k
  · change Continuous (fun t : Real =>
      if j.1 = 0 then Real.sqrt (r ^ 2 - max t 0) else -Real.sqrt (r ^ 2 - max t 0))
    split_ifs
    · exact (continuous_const.sub (continuous_id.max continuous_const)).sqrt
    · exact (continuous_const.sub (continuous_id.max continuous_const)).sqrt.neg
  · change Continuous (fun t : Real =>
      if j.2 = 0 then Real.sqrt (r ^ 2 + min t 0) else -Real.sqrt (r ^ 2 + min t 0))
    split_ifs
    · exact (continuous_const.add (continuous_id.min continuous_const)).sqrt
    · exact (continuous_const.add (continuous_id.min continuous_const)).sqrt.neg
@[simp] theorem j7D {r : Real} (hr : 0 < r) (j : Fin 2 × Fin 2) :
    bbf r 0 j = contact r j := by
  ext k
  fin_cases k <;> simp [bbf, contact, Real.sqrt_sq_eq_abs, abs_of_pos hr]
theorem j7B {r t : Real} (hr : 0 < r) (ht : 0 ≤ t)
    (j : Fin 2 × Fin 2) :
    bbf r t j = eAl r t (j.2, Fin.rev j.1) := by
  rcases j with ⟨j, k⟩
  fin_cases j <;> fin_cases k <;> ext l <;> fin_cases l <;>
    simp [bbf, eAl, aFW, max_eq_left ht,
      min_eq_right ht, Real.sqrt_sq_eq_abs, abs_of_pos hr, Fin.rev]
theorem j7C {r t : Real} (hr : 0 < r) (ht : t ≤ 0)
    (j : Fin 2 × Fin 2) :
    bbf r t j = f3R r (-t) (j.1, Fin.rev j.2) := by
  rcases j with ⟨j, k⟩
  fin_cases j <;> fin_cases k <;> ext l <;> fin_cases l <;>
    simp [bbf, f3R, eAl, b2L,
      aFW, max_eq_right ht, min_eq_left ht, Real.sqrt_sq_eq_abs,
      abs_of_pos hr, Fin.rev]
theorem zL4 {r t : Real} (hr : 0 < r) (ht : 0 ≤ t) :
    range (bbf r t) = range (eAl r t) := by
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨(j.2, Fin.rev j.1), (j7B hr ht j).symm⟩
  · rintro ⟨⟨j, k⟩, rfl⟩
    refine ⟨(Fin.rev k, j), ?_⟩
    rw [j7B hr ht]
    simp
theorem zL5 {r t : Real} (hr : 0 < r) (ht : t ≤ 0) :
    range (bbf r t) = range (f3R r (-t)) := by
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨(j.1, Fin.rev j.2), (j7C hr ht j).symm⟩
  · rintro ⟨⟨j, k⟩, rfl⟩
    refine ⟨(j, Fin.rev k), ?_⟩
    rw [j7C hr ht]
    simp
theorem muH {r t : Real}
    (hr : 0 < r) (ht : |t| < r ^ 2) :
    (agC r \ aiU r) ∩ {x : E2 | -(x 0) ^ 2 + (x 1) ^ 2 = t} =
      range (bbf r t) := by
  rcases lt_trichotomy 0 t with ht0 | ht0 | ht0
  · rw [zL4 hr ht0.le]
    exact zLw hr ht0 ((le_abs_self t).trans_lt ht)
  · subst t
    rw [show bbf r 0 = contact r from funext (j7D hr)]
    simpa only [show ∀ x : E2,
      (-(x 0) ^ 2 + (x 1) ^ 2 = 0) ↔ ((x 0) ^ 2 = (x 1) ^ 2) by
        intro x; constructor <;> intro h <;> linarith] using iG1 hr
  · rw [zL5 hr ht0.le]
    simpa only [neg_neg] using
      zLA hr (neg_pos.mpr ht0) ((neg_le_abs t).trans_lt ht)
theorem qv8 {r t : Real} (hr : 0 < r) (ht : |t| < r ^ 2)
    (j : Fin 2 × Fin 2) :
    bbf r t j ∈ agC r \ aiU r :=
  ((muH hr ht).superset (mem_range_self j)).1
theorem zL3 {r t : Real} (hr : 0 < r) (ht : |t| < r ^ 2)
    (j : Fin 2 × Fin 2) :
    -(bbf r t j 0) ^ 2 + (bbf r t j 1) ^ 2 = t :=
  ((muH hr ht).superset (mem_range_self j)).2
theorem qv0 {M : Type*} [TopologicalSpace M]
    (e : OpenPartialHomeomorph E2 M) {r t : Real}
    (hr : 0 < r) (hrs : agC r ⊆ e.source) (ht : |t| < r ^ 2)
    (j : Fin 2 × Fin 2) : e (bbf r t j) ∉ e '' aiU r := by
  rintro ⟨x, hx, he⟩
  have hc := qv8 hr ht j
  have hxc := e.injOn (hrs (bJP r hx)) (hrs hc.1) he
  exact hc.2 (hxc ▸ hx)
theorem qvZ {M : Type*} [TopologicalSpace M] [T2Space M]
    (e : OpenPartialHomeomorph E2 M) {r : Real}
    (hr : 0 < r) (hrs : agC r ⊆ e.source) :
    closure (e '' aiU r) ⊆ e '' agC r :=
  closure_minimal (image_mono (bJP r))
    ((gNM hr.le).image_of_continuousOn
      (e.continuousOn.mono hrs)).isClosed
theorem zLR {M : Type*}
    [TopologicalSpace M] [T2Space M]
    (e : OpenPartialHomeomorph E2 M) {r c t : Real}
    (hr : 0 < r) (hrs : agC r ⊆ e.source)
    {h : M → Real}
    (zF : ∀ x ∈ e.source, h (e x) = c - x 0 ^ 2 + x 1 ^ 2)
    (ht : |t| < r ^ 2) :
    frontier (e '' aiU r) ∩ h ⁻¹' {c + t} ⊆
      range (fun j => e (bbf r t j)) := by
  have hopen := e.isOpen_image_of_subset_source (drY r)
    ((bJP r).trans hrs)
  rintro q ⟨hq, hqh⟩
  obtain ⟨x, hx, rfl⟩ := qvZ e hr hrs
    (frontier_subset_closure hq)
  have hxo : x ∉ aiU r := fun hxo =>
    (hopen.frontier_eq ▸ hq).2 ⟨x, hxo, rfl⟩
  have oW : -(x 0) ^ 2 + (x 1) ^ 2 = t := by
    change h (e x) = c + t at hqh
    rw [zF x (hrs hx)] at hqh
    linarith
  obtain ⟨j, rfl⟩ := (muH hr ht).subset ⟨⟨hx, hxo⟩, oW⟩
  exact ⟨j, rfl⟩
end Poincare.Manifold.kG.ahp
end
end
