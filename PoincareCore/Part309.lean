/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part295
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.akl.Terminal
open ahp
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
theorem qpW
    {f : S2 → E3} (M : ama f)
    {g : S2 → E3} (hg : g ∈ M.tree.leaves)
    (P : amr (M.v : E3) (fun q => M.D (f q)) g)
    (hP : P.aIS ((fun q => inner Real (M.v : E3) (M.D (f q))) ''
      {q | mfderiv (𝓡 2) 𝓘(Real, Real)
        (fun y => inner Real (M.v : E3) (M.D (f y))) q = 0}))
    (adJ : P.a4M) {p : S2} (hp : p ∈ P.core)
    (hc : mfderiv (𝓡 2) 𝓘(Real, Real)
      (fun q => inner Real (M.v : E3) (g q)) p = 0)
    (e : OpenPartialHomeomorph E2 S2) (he0 : 0 ∈ e.source) (hep : e 0 = p)
    (he : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (zF : ∀ x ∈ e.source, inner Real (M.v : E3) (g (e x)) =
      inner Real (M.v : E3) (g p) - x 0 ^ 2 + x 1 ^ 2)
    (d : alJ M P p e) {ε : Real} (hε : 0 < ε) :
    ∃ d' : alJ M P p e,
      0 < d'.eta ∧ d'.eta < ε ∧ d'.eta < d.eta ∧ d'.ends.caps.length = 3 ∧
      d'.D = d.D ∧ d'.frame = d.frame ∧ d'.r = d.r ∧ d'.delta = d.delta ∧
      d'.strips = d.strips ∧ d'.a = d.a ∧ d'.b = d.b ∧
      d'.blB = d.blB ∧ d'.blC = d.blC ∧
      d'.model = d.model ∧ d'.transport = d.transport ∧ d'.scale = d.scale ∧
      d'.ap8 = d.ap8 ∧ d'.aPi = d.aPi ∧
      d'.aZa = d.aZa ∧
      d'.flatten = d.flatten ∧ d'.aa7 = d.aa7 ∧
      d'.A = d.A ∧ d'.B = d.B ∧
      d'.I ⊆ Ioo (inner Real (M.v : E3) (g p) - ε)
        (inner Real (M.v : E3) (g p) + ε) ∧ d'.I ⊆ d.I := by
  classical
  obtain ⟨_, eeS, _, _, _, mri, _, _, rP⟩ :=
    M.mrj hg P hP adJ hp hc
      e he0 hep he hei zF zero_lt_one
  let η := min ε (min d.eta eeS) / 2
  have hmin : 0 < min ε (min d.eta eeS) := lt_min hε (lt_min d.aIP mri)
  have hη : 0 < η := half_pos hmin
  have hηε : η < ε := (half_lt_self hmin).trans_le (min_le_left _ _)
  have qrb : η < d.eta := (half_lt_self hmin).trans_le
    ((min_le_right ε (min d.eta eeS)).trans (min_le_left _ _))
  have zB6 : η ≤ eeS := (half_lt_self hmin).le.trans
    ((min_le_right ε (min d.eta eeS)).trans (min_le_right _ _))
  obtain ⟨ends, jG, j4, j6m, _⟩ := rP η hη zB6
  have hcard : Fintype.card ends.a67 = 3 := by
    rw [← Nat.card_eq_fintype_card, ends.mrk, j6m]
  let d' : alJ M P p e := {
    d with
    ends := ends
    eta := η
    aIP := hη
    dWi := qrb.trans d.dWi
    bYi := jG
    bYj := j4
    labels := (Fintype.equivFinOfCardEq hcard).symm
    dGP := by
      intro i hi
      apply d.dGP i
      rw [jG, j4] at hi
      rw [d.bYi, d.bYj]
      exact ⟨by linarith [hi.1], by linarith [hi.2]⟩ }
  refine ⟨d', hη, hηε, qrb, j6m, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro z hz
    change z ∈ Icc ends.adT ends.adM at hz
    rw [jG, j4] at hz
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  · intro z hz
    change z ∈ Icc ends.adT ends.adM at hz
    change z ∈ Icc d.ends.adT d.ends.adM
    rw [jG, j4] at hz
    rw [d.bYi, d.bYj]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
end Poincare.Manifold.kG.akl.Terminal
end
end
