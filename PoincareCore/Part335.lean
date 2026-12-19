/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part325
import PoincareCore.Part323
local notation:max "Qa" => OpenPartialHomeomorph
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle.af4.Closing
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
open ahp
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : Qa E2 S2}
theorem zOE
    (data : ayn M P p e) (q : S2)
    (hq : mfderiv (𝓡 2) 𝓘(Real, Real)
      (fun y : S2 => inner Real (M.v : E3)
        (data.toalJ.aa7 y)) q = 0) :
    ∃ C : Qa E2 S2, ∃ σ : Fin 2 → Real,
      (∀ j, σ j = -1 ∨ σ j = 1) ∧ 0 ∈ C.source ∧ C 0 = q ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ C C.source ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ C.symm C.target ∧
      ∀ x ∈ C.source,
        inner Real (M.v : E3) (data.toalJ.aa7 (C x)) =
          inner Real (M.v : E3) (data.toalJ.aa7 q) +
            ∑ j : Fin 2, σ j * x j ^ 2 := by
  have hc := (qw8 data q).mp hq
  obtain ⟨C, σ, hσ, hC0, hCq, hC, hCi, zF⟩ :
      ∃ C : Qa E2 S2, ∃ σ : Fin 2 → Real,
        (∀ j, σ j = -1 ∨ σ j = 1) ∧ 0 ∈ C.source ∧ C 0 = q ∧
        ContMDiffOn (𝓡 2) (𝓡 2) ∞ C C.source ∧
        ContMDiffOn (𝓡 2) (𝓡 2) ∞ C.symm C.target ∧
        ∀ x ∈ C.source, data.model (C x) 2 = data.model q 2 +
          ∑ j : Fin 2, σ j * x j ^ 2 := by
    rcases data.aqJ with hstd | ake
    · rw [hstd] at hc ⊢
      exact Model.zOs q hc
    · rw [ake] at hc ⊢
      exact Model.zOz q hc
  let h : S2 → Real := fun y => inner Real (M.v : E3)
    (data.toalJ.aa7 y)
  have xg (x : E2) (hx : x ∈ C.source) :
      h (C x) = h q + (data.scale*σ 0)*(x 0)^2 + (data.scale*σ 1)*(x 1)^2 := by
    change inner Real (M.v : E3) (data.transport (data.model (C x))) =
      inner Real (M.v : E3) (data.transport (data.model q)) +
        (data.scale*σ 0)*(x 0)^2 + (data.scale*σ 1)*(x 1)^2
    rw [data.bUz, data.bUz, zF x hx]
    simp only [Fin.sum_univ_two]
    ring
  have jg (j : Fin 2) : data.scale*σ j ≠ 0 :=
    mul_ne_zero data.iO.ne' (by rcases hσ j with hs | hs <;> rw [hs] <;> norm_num)
  obtain ⟨Q, s, t, hs, ht, hQ0, hQz, hQU, hQ, hQi, mvh⟩ :=
    Model.mvi C.open_source hC0
      (contDiffOn_const (c := data.scale*σ 0))
      (contDiffOn_const (c := data.scale*σ 1)) (jg 0) (jg 1) xg
  let D := Q.trans C
  let τ : Fin 2 → Real := ![s, t]
  refine ⟨D, τ, ?_, ⟨hQ0, hQU hQ0⟩,
    by change C (Q 0) = q; rw [hQz, hCq], ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact hs
    · exact ht
  · exact hC.comp (hQ.contMDiffOn.mono inter_subset_left) (fun _ hx => hx.2)
  · exact hQi.contMDiffOn.comp (hCi.mono inter_subset_left) (fun _ hx => hx.2)
  · intro x hx
    change h (C (Q x)) = _
    rw [mvh x hx.1]
    simp only [τ, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
theorem zOC
    (data : ayn M P p e) (i : Fin 3) :
    let h : S2 → Real := fun q => inner Real (M.v : E3)
      (data.toalJ.aa7 q)
    ∃ q ∈ data.toalJ.a8e i,
      mfderiv (𝓡 2) 𝓘(Real, Real) h q = 0 ∧
      ∃ C : OpenPartialHomeomorph E2 S2,
        0 ∈ C.source ∧ C 0 = q ∧
        ContMDiffOn (𝓡 2) (𝓡 2) ∞ C C.source ∧
        ContMDiffOn (𝓡 2) (𝓡 2) ∞ C.symm C.target ∧
        ((h q < data.ends.adT ∧
            ∀ x ∈ C.source, h (C x) = h q + ‖x‖^2) ∨
          (data.ends.adM < h q ∧
            ∀ x ∈ C.source, h (C x) = h q - ‖x‖^2)) := by
  let h : S2 → Real := fun q => inner Real (M.v : E3)
    (data.toalJ.aa7 q)
  obtain ⟨q, hqK, hqc, hcases⟩ := zNV data i
  obtain ⟨C, σ, hσ, hC0, hCq, hC, hCi, zF⟩ :=
    zOE data q hqc
  have j76 : ∀ x ∈ C.source, h (C x) = h q + ∑ j : Fin 2, σ j*x j^2 := zF
  refine ⟨q, hqK, hqc, C, hC0, hCq, hC, hCi, ?_⟩
  rcases hcases with ⟨hlo, hmin, _⟩ | ⟨hhi, hmax, _⟩
  · have hm : IsLocalMin h q := hmin
    have hsign := f3F (h := h) C hC0 σ hσ
      (by simpa only [hCq] using j76) (by rw [hCq]; exact hm)
    refine Or.inl ⟨hlo, ?_⟩
    intro x hx
    simpa only [hsign, one_mul, ← EuclideanSpace.real_norm_sq_eq] using j76 x hx
  · have zOF (x : E2) (hx : x ∈ C.source) :
        (-h) (C x) = (-h) (C 0) + ∑ j : Fin 2, (-σ j)*x j^2 := by
      rw [hCq]
      change -h (C x) = -h q + _
      rw [j76 x hx]
      simp only [Fin.sum_univ_two]
      ring
    have hm : IsLocalMax h q := hmax
    have hsign := f3F (h := -h) C hC0 (fun j => -σ j)
      (fun j => by rcases hσ j with hs | hs <;> rw [hs] <;> simp) zOF
      (by rw [hCq]; exact hm.neg)
    have d4C (j : Fin 2) : σ j = -1 := by have := hsign j; linarith
    refine Or.inr ⟨hhi, ?_⟩
    intro x hx
    simpa only [d4C, neg_one_mul, Finset.sum_neg_distrib,
      ← EuclideanSpace.real_norm_sq_eq, sub_eq_add_neg] using j76 x hx
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.akl.Terminal
open ahp
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : Qa E2 S2}
theorem zBe
    (d : alJ M P p e) (hg : g ∈ M.tree.leaves)
    (Φ : Real → Real → Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞)
    (hΦ : ContDiff Real ∞ (fun q : Real × Real × E2 => Φ q.1 q.2.1 q.2.2))
    (hΦi : ContDiff Real ∞ (fun q : Real × Real × E2 => (Φ q.1 q.2.1).symm q.2.2))
    (apm : ∀ z ∈ d.I, Φ 1 z '' d.A z = d.B z)
    (B : Fin 3 → S1 → E3) (hB : ∀ i, Continuous (B i))
    (avM : Pairwise (fun i j => Disjoint (range (B i)) (range (B j))))
    (mrb : (⋃ i, range (B i)) =
      Saddle.slice (d.B d.ends.adT) d.ends.adT ∪
      Saddle.slice (d.B d.ends.adM) d.ends.adM) :
    ∃ E : Fin 3 ≃ Fin 3, ∀ i,
      ayP Φ 1 '' (d.C i ∩ d.aKX) = range (B (E i)) := by
  have yI : ContDiff Real ∞ (fun q : Real × E2 => Φ 1 q.1 q.2) :=
    hΦ.comp (contDiff_const.prodMk contDiff_id)
  have yQ : ContDiff Real ∞ (fun q : Real × E2 => (Φ 1 q.1).symm q.2) :=
    hΦi.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨H, hH, _, _, sO⟩ := Saddle.j6j (Φ 1) yI yQ
  have aYL : (H : E3 → E3) = ayP Φ 1 := funext hH
  let A : Fin 3 → S1 → E3 := fun i => H ∘ eYv d i
  have hA (i) : Continuous (A i) :=
    H.contMDiff.continuous.comp (zz3 d hg i)
  have hr (i) : range (A i) = H '' range (eYv d i) :=
    range_comp _ _
  have aSX : Pairwise (fun i j => Disjoint (range (A i)) (range (A j))) := by
    intro i j hij
    rw [hr i, hr j]
    exact (zz6 d hij).image
      H.injective.injOn (subset_univ _) (subset_univ _)
  have hunion : (⋃ i, range (A i)) = ⋃ i, range (B i) := by
    simp_rw [hr]
    rw [← image_iUnion, zz4, image_union,
      sO, sO,
      apm d.ends.adT ⟨le_rfl, d.ends.bwz.le⟩,
      apm d.ends.adM ⟨d.ends.bwz.le, le_rfl⟩]
    exact mrb.symm
  obtain ⟨E, hE⟩ := zA2 A B hA hB aSX avM hunion
  refine ⟨E, fun i => ?_⟩
  rw [← zz5 d hg i, ← aYL, ← hr i]
  exact hE i
end Poincare.Manifold.kG.akl.Terminal
end
end
