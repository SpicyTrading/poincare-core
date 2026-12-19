/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part384
import PoincareCore.Part386
import PoincareCore.Part300
import PoincareCore.Part381
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.af4.Closing
open ahp adw Poincare.Geometry.Euclidean
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : OpenPartialHomeomorph E2 S2}
theorem zPX
    (data : ayn M P p e) (hg : g ∈ M.tree.leaves)
    (Φ : Real → Real → Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞)
    (χ : Real → Real)
    (H : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hH : ∀ y, H y = ayP Φ (χ (y 2)) y)
    (hχ : ∀ z ∈ data.toalJ.I, χ z = 1)
    (apm : ∀ z ∈ data.toalJ.I,
      Φ 1 z '' data.toalJ.A z = data.toalJ.B z)
    (ae0 : ∀ i, ayP Φ 1 ''
      (data.toalJ.C i ∩ data.toalJ.aKX) =
        data.toalJ.awq i ∩ data.toalJ.aqh)
    (E F : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (aRv : ∀ y, inner Real (M.v : E3) (E y) = inner Real (M.v : E3) y)
    (cUB : ∀ D ∈ data.ends.caps, EqOn (E ∘ g) g (D.chart '' closedBall (0 : E2) 1))
    (brA : EqOn F id data.toalJ.aqh)
    (bkx : ∀ q : S2, F (H (data.toalJ.flatten (g q))) =
      data.toalJ.flatten (E (g q)))
    (btA : ∀ i, ∃ U : Set E3, IsOpen U ∧
      (fun x => data.toalJ.aa7 (data.am9 i x)) ''
        sphere (0 : E2) 1 ⊆ U ∧
      (E '' range g) ∩ U =
        (data.toalJ.aa7 '' sphere (0 : E3) 1) ∩ U)
    {c : Real} (_hlc : data.ends.adT < c) (hcu : c < data.ends.adM)
    : ∃ K : Set E3, IsCompact K ∧
      ∃ R : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
        (∀ y ∉ K, R y = y) ∧
        EqOn R id (data.toalJ.flatten.symm ''
          data.toalJ.aqh ∪ {y | inner Real (M.v : E3) y ≤ c}) ∧
        ∀ j : data.ends.aLu,
          R '' ((E ∘ g) '' aQL data.ends (.inr j)) =
            data.toalJ.flatten.symm ''
              data.toalJ.awq (data.labels.symm (.inr j)) := by
  classical
  obtain ⟨r, δ, hr, hδ, hδr, Q, C, hQ, hQc, bTi, lP, hCs,
      aAA, bwB, coi, hconstant, dm3⟩ :=
    zO0 data hg Φ χ H hH hχ
      apm ae0 E F aRv cUB brA bkx btA
  choose l s hs hl A Na Nm mvN mvO adr hA hNa hNm using dm3
  choose η hη kF using adr
  let idx : data.ends.aLu → Fin 3 := fun j => data.labels.symm (.inr j)
  have hidx : Injective idx := data.labels.symm.injective.comp Sum.inr_injective
  have agN (j : data.ends.aLu) : data.labels (idx j) = .inr j :=
    data.labels.apply_symm_apply _
  let actual (j : data.ends.aLu) : Set E3 :=
    (E ∘ g) '' aQL data.ends (.inr j)
  let model (j : data.ends.aLu) : Set E3 :=
    (fun q : S2 => data.toalJ.aa7 q) ''
      data.toalJ.a8e (idx j)
  let rE := data.toalJ.flatten.symm '' data.toalJ.aqh
  let mvP := rE ∪ {y | inner Real (M.v : E3) y ≤ c}
  have hv : ‖-(M.v : E3)‖ = 1 := by simpa only [norm_neg] using norm_eq_of_mem_sphere M.v
  have bog (y : E3) : inner Real (-(M.v : E3)) (Q y) = inner Real (-(M.v : E3)) y := by
    simp only [inner_neg_left, hQ]
  have zPY : Pairwise (fun i j => Disjoint (actual i) (actual j)) := by
    intro i j hij
    simpa only [actual, agN] using
      qx4 data E (fun h => hij (hidx h))
        (i := idx i) (j := idx j)
  have zPZ : Pairwise (fun i j => Disjoint (model i) (model j)) := by
    intro i j hij
    exact qx5 data (fun h => hij (hidx h))
  have f2T : ∀ j, ∀ y ∈ actual j,
      inner Real (-(M.v : E3)) y ≤ -data.ends.adM := by
    rintro j y ⟨q, hq, rfl⟩
    simp only [inner_neg_left, Function.comp_apply, aRv, neg_le_neg_iff]
    exact qx3 data j hq
  have mrD : ∀ j, ∀ y ∈ model j,
      inner Real (-(M.v : E3)) y ≤ -data.ends.adM := by
    rintro j y ⟨q, hq, rfl⟩
    rw [inner_neg_left, neg_le_neg_iff]
    exact zP0 data (idx j)
      (j71 data Φ χ H hH hχ apm ae0
        (idx j) j (agN j)).1 hq
  have zP1 : IsClosed mvP :=
    (zP2 data).union (isClosed_le (by fun_prop) continuous_const)
  have mvQ (y : E3) (hy : y ∈ rE) :
      -data.ends.adM ≤ inner Real (-(M.v : E3)) y := by
    have zP3 : data.toalJ.flatten y ∈ data.toalJ.aqh := by
      obtain ⟨x, hx, rfl⟩ := hy
      simpa only [Diffeomorph.apply_symm_apply] using hx
    have hh := ((frw data y).mp zP3).2.2
    rwa [inner_neg_left, neg_le_neg_iff]
  have zP4 : ∀ y ∈ mvP, -data.ends.adM ≤ inner Real (-(M.v : E3)) y := by
    intro y hy
    rcases hy with hy | hy
    · exact mvQ y hy
    · rw [inner_neg_left, neg_le_neg_iff]
      exact hy.trans hcu.le
  have dWE (j : data.ends.aLu) : Na j '' actual j =
      agE hv (l j) (s j) (hs j).ne (A j) ''
        ah3 (-(M.v : E3)) ∪
      aYk (A j '' sphere (0 : Hemisphere.Plane (-(M.v : E3))) 1)
        (l j) (-data.ends.adM) := by
    simpa only [actual, data.labels.apply_symm_apply, ← hA j] using hNa j
  have eY6 (j : data.ends.aLu) : Nm j '' model j =
      agE hv (l j) (s j) (hs j).ne (A j) ''
        ah3 (-(M.v : E3)) ∪
      aYk (A j '' sphere (0 : Hemisphere.Plane (-(M.v : E3))) 1)
        (l j) (-data.ends.adM) := by
    simpa only [model, idx, ← hA j] using hNm j
  have kO (i : data.ends.aLu)
      (arx : ∀ j, j ≠ i →
        Disjoint (A i '' closedBall 0 1) (A j '' closedBall 0 1) ∨
          A i '' closedBall 0 1 ⊆ A j '' ball 0 1) :
      ∃ R : Real, 0 < R ∧ ∀ y ∈ mvP,
        inner Real (-(M.v : E3)) y ≤ -data.ends.adM + 2 * R →
          (Hemisphere.Plane (-(M.v : E3))).orthogonalProjectionOnto (Q y) ∉ A i '' ball 0 1 := by
    obtain ⟨R, hR, _, ha⟩ := zO6
      data Φ χ H hH hχ apm ae0 hr Q hQ C hCs aAA bwB A
      (fun j => (hA j).symm) i arx
    obtain ⟨w, hw, _, _, lcr⟩ := qxN
      (neg_lt_neg hcu) Q (A i) hR ha
    refine ⟨w, hw, ?_⟩
    intro y hy hh
    apply lcr y _ hh
    simpa only [inner_neg_left, neg_le_neg_iff] using hy
  have hcard : Nat.card data.ends.aLu = 1 ∨ Nat.card data.ends.aLu = 2 :=
    (qw6 data).elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)
  obtain ⟨K, hK, R, iJc, zP5, eAu⟩ :=
    qx0 hcard hv
      (-data.ends.adM) A actual model zPY zPZ f2T mrD
      l s hl hs Na Nm Q bog η hη
      (fun j y hy => (kF j y hy).1) (fun j y hy => (kF j y hy).2)
      mvN mvO dWE eY6 zP1 zP4 kO
  refine ⟨K, hK, R, iJc, zP5, ?_⟩
  intro j
  rw [j8d]
  exact eAu j
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
